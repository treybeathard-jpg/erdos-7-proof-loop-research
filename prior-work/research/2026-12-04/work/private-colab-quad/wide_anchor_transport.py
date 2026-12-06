"""Compute conservative two-anchor transport at the archived 32,000 cutoff."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path
import platform
import runpy
import sys


root = Path(__file__).resolve().parent
archive = root if (root / "check_s4_saturated_rolling.py").is_file() else root.parent / "private-root-balance"


def pinned(path, expected):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == expected
    return data


core_path = archive / "check_s4_saturated_rolling.py"
pinned(core_path, "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27")
core = runpy.run_path(str(core_path))
schedule = json.loads(pinned(archive / "s4-k4-late-refined.json", "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"))
reference_hash = "4fa0c554317178dece37f7d71ff7c5b371c2be77e9320d9d7277fc27d7634da6"
reference = json.loads(pinned(root / "wide-prefix-32000.json", reference_hash))
original = next(row for row in reference["cases"] if row["shape"] == [4])
assert reference["cutoff"] == 32000 and F(original["delta19"]) == F(2, 7)
unit = core["UNIT"]
scale = 10**24


def lower_baselines(stages):
    boundary = max(2, *(ceil(1+(p-5)*delta/(4*(1-F(1, p*p)))) for p, delta in stages))
    low = dict.fromkeys(core["smooth_states"](boundary, 2), 0)
    slope, intercept = 0, 0
    baselines = {}

    def at(n):
        return low[n] if n < boundary else slope*n+intercept

    for p, delta in reversed(stages):
        v = min(unit, max(0, low[1]))
        baselines[p] = F(v, unit)
        beta = 1-baselines[p]
        density = 1/(1-delta)
        gamma = F(p-1, p-5)
        f, g = gamma/p, gamma/(p*p)
        low_load = 4*(f+g)
        updated = {}
        for n in low:
            a = (n-1)*low_load
            kappa = 1/(1-min(a, delta))
            gain = (f-g)*at(2*n) + g*at(3*n) - f*low[n]
            joint = max(kappa*gain, density*gain-(density-kappa)*unit*beta/density)
            head = unit*beta*density*max(0, a-delta)
            updated[n] = floor(low[n]+head+joint)
        linear = unit*beta*density*low_load
        slope = floor(slope*(1+density*(f+g))+linear)
        intercept = floor(intercept-linear-unit*beta*density*delta)
        low = updated
    return {19: F(min(unit, max(0, low[1])), unit), **baselines}


tiny = [(23, F(2, 9)), (29, F(1, 6)), (31, F(2, 13)), (37, F(1, 4))]
tiny_expected = dict(core["centered_backward"](tiny, 2)[1]["first_axes"])
assert all(v == F(tiny_expected[p]) for p, v in lower_baselines(tiny).items() if p != 19)
stages = {
    p: F(schedule["stages"].get(str(p), schedule["default"]))
    for p in core["primes_through"](reference["cutoff"]) if p >= 19
}
baselines = lower_baselines([(p, delta) for p, delta in stages.items() if p != 19])
assert set(baselines) == set(stages) and len(baselines) == reference["baseline_count"]
assert all(0 <= v < 1 for v in baselines.values())
print("Verified lower baselines:", len(baselines), flush=True)


def law(p, density):
    gamma = F(p-1, p-5)
    weights = (1-density*gamma/p,
               *(density*gamma*F(p-1, p**d) for d in (2, 3, 4)),
               density*gamma/p**4)
    assert min(weights) > 0 and sum(weights) == 1
    return weights


def reward(anchor, product, cut):
    return max(0, min((anchor - 1)*product, anchor*product-cut))


def extraction(anchor, exact, skip):
    largest_break = max(1+F(p-5, 4)*delta for p, delta in stages.items())
    boundary = ceil(largest_break)+2
    mass, head, total = {1: scale}, 0, 0
    for p, delta in stages.items():
        density = 1/(1-delta)
        word = F(4, p-5)
        real_break = 1 + delta/word
        cut = real_break if exact else ceil(real_break)
        beta = 1-baselines[p]
        if skip:
            mass = {m: v for m, v in mass.items() if anchor*m >= real_break}
        available = (anchor-1)*head + sum(v*reward(anchor, m, cut) for m, v in mass.items())
        total += floor(available*word*beta*density)

        full_law = law(p, density)
        moment = sum(d*w for d, w in enumerate(full_law, 1))
        next_head = floor(head*moment)
        next_mass = {}
        for m, v in mass.items():
            lower_load = word*(anchor*m-1)
            weights = full_law if lower_load >= delta else law(p, 1/(1-lower_load))
            for d, w in enumerate(weights, 1):
                weight = v*w.numerator // w.denominator
                if m*d >= boundary:
                    next_head += m*d*weight
                elif weight:
                    next_mass[m*d] = next_mass.get(m*d, 0) + weight
        mass, head = next_mass, next_head
    return F(total, scale)


def saving(exact, skip):
    by_anchor = {anchor: extraction(anchor, exact, skip) for anchor in (2, 3, 4, 5)}
    return sum(mask*sum(by_anchor[d]*w for d, w in enumerate(law(p, F(1))[1:], 2))
               for p, mask in ((11, F(3, 143)), (13, F(3, 121))))


assert reward(2, 1, 3) == 0 and reward(2, 2, 3) == 1
assert saving(False, True) == F(original["saving"])
uncorrected = sum(F(original[key]) for key in ("prefix", "finite_suffix", "analytic_tail"))
rows = []
for exact in (False, True):
    lower = saving(exact, False)
    upper = uncorrected - lower
    assert lower > F(original["saving"])
    rows.append({"exact_hinge": exact, "saving": str(lower), "upper": str(upper), "strict": upper < 1})
    print("Wide lower-kernel strict:", exact, str(upper), upper < 1, flush=True)
output = root / "wide-anchor-transport.json"
receipt = {"system": platform.system(), "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__))],
           "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(), "cutoff": reference["cutoff"],
           "source_receipt_sha256": reference_hash, "exit_code": 0, "primes": len(stages),
           "raw_upper": str(uncorrected), "control_saving": original["saving"], "cases": rows}
output.write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
print("Wide anchor transport SHA256:", sha256(output.read_bytes()).hexdigest(), flush=True)
