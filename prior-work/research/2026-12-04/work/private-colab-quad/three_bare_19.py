"""Screen three bare 19 classes in the four-bare-17 donor branch."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
archive = root.parent / "private-root-balance"
source = runpy.run_path(str(root / "compare.py"))
for name, expected in source["PINS"].items():
    assert sha256((archive / name).read_bytes()).hexdigest() == expected
bare = (root / "bare-19-response.json").read_bytes()
assert sha256(bare).hexdigest() == "7957465295e70ab6ad6359e521370efd92fc4bcdb25670c21726f52f8c62d6d7"
reference = next(r for r in json.loads(bare)["results"] if (r["bare19_at_most"], r["bare17_at_most"]) == (3, 4))
axis_reference = (root.parent.parent / "outputs/S4-pure17-mass-native.jsonl").read_bytes()
assert sha256(axis_reference).hexdigest() == "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
ordinary_baseline = next(row for row in map(json.loads, axis_reference.splitlines()) if row.get("case") == "bare17_at_most_3")
archived_axes = {int(p): F(x) for p, x in ordinary_baseline["directed_trace"]["first_axes"]}
core = runpy.run_path(str(archive / "check_s4_saturated_rolling.py"))
rb = runpy.run_path(str(archive / "hosted-root-balance.py"))
schedule = json.loads((archive / "s4-k4-late-refined.json").read_bytes())
raw = F(reference["upper"])
special = tuple(map(F, reference["caps"][-1]))
ordinary = source["ordinary"]
delta19 = F(reference["threshold19"])
assert special == (F(9,142), F(171,142)) and delta19 == F(19,71)
delta_at = {p: delta19 if p == 19 else F(schedule["stages"].get(str(p), schedule["default"]))
            for p in core["primes_through"](16000) if p >= 19}
scale = 10**24


def caps(p):
    return special if p == 19 else ordinary(p)


def width(p):
    return rb["cylinder_sum"](p, *caps(p))


def mask_floor(p):
    # The two deletion profiles on each axis are zero loss and all loss in one digit.
    def profiles(q):
        live = q-4
        loss = F(4, q-1)
        return [[F(1, live)]*live, [(1-loss)/(live-loss)]+[1/(live-loss)]*(live-1)]

    weights = [sum(sorted(a*b for a in px for b in p17)[:4])
               for px in profiles(p) for p17 in profiles(17)]
    return min(weights), tuple(map(str, weights))


m13, controls13 = mask_floor(13)
m11, controls11 = mask_floor(11)
assert m13 >= F(3,143) and m11 >= F(3,121)


def baselines():
    depth = 2
    boundary = max(2, *(ceil(1+delta/(4*(1-F(1,p**depth))*width(p))) for p, delta in delta_at.items()))
    table = dict.fromkeys(core["smooth_states"](boundary, depth), 0)
    slope, intercept = 0, 0
    result = {}
    unit = core["UNIT"]
    for p, delta in reversed(delta_at.items()):
        result[p] = F(min(unit,max(0,table[1])), unit)
        beta = 1-result[p]
        density = 1/(1-delta)
        f, gamma = caps(p)
        second = gamma/p**2
        whole = 4*(f+second)
        updated = {}
        for n in table:
            a = whole*(n-1)
            kappa = 1/(1-min(delta,a))
            val2, val3 = (table[i] if i < boundary else slope*i+intercept for i in (2*n,3*n))
            gain = (f-second)*val2+second*val3-f*table[n]
            joint = max(kappa*gain,density*gain-(density-kappa)*unit*beta/density)
            updated[n] = floor(table[n]+unit*beta*density*max(0,a-delta)+joint)
        linear = unit*beta*density*whole
        slope = floor(slope*(1+density*(f+second))+linear)
        intercept = floor(intercept-linear-unit*beta*density*delta)
        table = updated
    result[17] = F(min(unit,max(0,table[1])), unit)
    assert all(value == result[p] for p, value in archived_axes.items() if p >= 19)
    return result


def law(p, density):
    f, gamma = caps(p)
    weights = (1-density*f, density*(f-gamma/p**2),
               *(density*gamma*F(p-1,p**d) for d in (3,4)), density*gamma/p**4)
    assert min(weights) > 0 and sum(weights) == 1
    return weights


def saving(anchor, lower, rounded, baseline):
    cap = ceil(max(1+d/(4*width(p)) for p,d in delta_at.items()))+2
    mass, head, total = {1: scale}, 0, 0
    for p, delta in delta_at.items():
        density = 1/(1-delta)
        word = 4*width(p)
        break_at = 1+delta/word
        boundary = ceil(break_at) if rounded else break_at
        coefficient = (1-baseline[p])*density*word
        available = (anchor-1)*head+sum(v*max(0,min((anchor-1)*m,anchor*m-boundary)) for m,v in mass.items())
        total += floor(available*coefficient)
        full_law = law(p,density)
        next_head = floor(head*sum(d*w for d,w in enumerate(full_law,1)))
        update = {}
        for m,v in mass.items():
            capacity = word*(anchor*m-1)
            if capacity < delta and lower == "discard":
                continue
            if capacity >= delta:
                weights = full_law
            else:
                kappa = 1 if lower == "one" else 1/(1-capacity)
                weights = law(p,kappa)
            for k,w in enumerate(weights,1):
                km = k*m
                part = v*w.numerator//w.denominator
                if km >= cap:
                    next_head += km*part
                elif part:
                    update[km] = update.get(km,0)+part
        mass,head = update,next_head
    return F(total,scale)


baseline = baselines()
beta17 = 1-baseline[17]
rounding_upper = F(8, core["UNIT"])
missing = {
    "187": raw - beta17*ordinary(17)[0]*ordinary(11)[0] + rounding_upper,
    "221": raw - beta17*ordinary(17)[0]*ordinary(13)[0] + rounding_upper,
}
print("Missing-slot totals", {k: str(v) for k,v in missing.items()}, {k: v<1 for k,v in missing.items()}, flush=True)
results = []
for kernel, rounded in (("discard", True), ("one", True), ("one", False), ("virtual", False)):
    gains = {a: saving(a,kernel,rounded,baseline) for a in (2,3,4,5)}
    first = sum(gains[a]*w for a,w in enumerate(law(11,F(1))[1:],2))
    second = sum(gains[a]*w for a,w in enumerate(law(13,F(1))[1:],2))
    bound = raw-m13*first-m11*second
    results.append({"kernel": kernel, "integer_hinge": rounded, "upper_both_counts_four": str(bound),
                    "strict": bound<1, "11_expected_saving": str(first), "13_expected_saving": str(second)})
    print(kernel, rounded, str(bound), bound<1, flush=True)
record = {"path": str(Path(__file__)), "sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "command": [sys.executable,"-B","-I","-X","utf8",str(Path(__file__))], "exit_code": 0,
          "raw_upper": str(raw), "missing_slot_uppers": {k: str(v) for k,v in missing.items()},
          "mask_221": str(m13), "mask_187": str(m11), "vertex_controls": [controls13, controls11],
          "beta17": str(beta17), "results": results}
(root / "three-bare-19.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
