"""Transport anchor savings using a lower kernel of both Bellman branches."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
base = runpy.run_path(str(root / "close_three_bare_17.py"))
scale = base["scale"]
reward = base["reward"]
raw = base["raw"]
baseline = base["axis_baselines"]
schedule = base["schedule"]
primes = base["primes"]
clipped_law = base["clipped_law"]
big = base["boundary"]

assert reward(2, 1, 3) == 0 and reward(2, 2, 3) == 1


def forward(anchor, exact, baselines, skip):
    mass, head = {1: scale}, 0
    earned = 0
    for p in primes:
        delta = F(schedule[str(p)])
        density = 1/(1-delta)
        whole_word = F(4, p-5)
        threshold = 1 + delta/whole_word
        cut = threshold if exact else ceil(threshold)
        coefficient = whole_word*(1-baselines.get(p, baselines[41]))*density
        if skip:
            mass = {m: v for m, v in mass.items() if anchor*m >= threshold}
        earned += ((anchor-1)*head + sum(v*reward(anchor, m, cut) for m, v in mass.items()))*coefficient // 1
        full_law = clipped_law(p, density)
        full_moment = sum(d*w for d, w in enumerate(full_law, 1))
        new_head = head*full_moment.numerator // full_moment.denominator
        new_mass = {}
        for m, v in mass.items():
            guaranteed_load = whole_word*(anchor*m - 1)
            kappa = 1/(1-min(delta, guaranteed_load))
            law = full_law if kappa == density else clipped_law(p, kappa)
            for d, w in enumerate(law, 1):
                next_m = m*d
                charge = v*w.numerator // w.denominator
                if next_m >= big:
                    new_head += next_m*charge
                elif charge:
                    new_mass[next_m] = new_mass.get(next_m, 0) + charge
        mass, head = new_mass, new_head
    return F(earned, scale)


def aggregate(exact, baselines, skip=False):
    by_anchor = {d: forward(d, exact, baselines, skip) for d in range(2, 6)}
    return sum(mask*sum(by_anchor[d]*w for d, w in enumerate(clipped_law(p, F(1))[1:], 2))
               for p, mask in ((11, F(3, 143)), (13, F(3, 121))))


assert aggregate(False, baseline, True) == base["discarded"]
out = root / "anchor-transport-replay.json"
record = {"path": str(Path(__file__)), "sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__))],
          "base_sha256": sha256((root / "close_three_bare_17.py").read_bytes()).hexdigest(),
          "raw_upper": str(raw), "controls_match": True, "cases": []}


def save(name, saving, done=False):
    upper = raw - saving
    row = {"variant": name, "saving": str(saving), "upper": str(upper), "strict": upper < 1}
    record["cases"].append(row)
    if done:
        record["exit_code"] = 0
    out.write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8")
    print(name, str(upper), upper < 1, sha256(out.read_bytes()).hexdigest(), flush=True)


save("normalized lower kernel and integer thresholds", aggregate(False, baseline))
save("normalized lower kernel and exact thresholds", aggregate(True, baseline))

core_path = root.parent / "private-root-balance/check_s4_saturated_rolling.py"
assert sha256(core_path.read_bytes()).hexdigest() == "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
core = runpy.run_path(str(core_path))
engine = core["centered_backward"]
captured = []


def receiver(frame, event, _value):
    if frame.f_code is engine.__code__ and event == "return":
        captured.extend(frame.f_locals["baselines"])


previous = sys.getprofile()
try:
    sys.setprofile(receiver)
    engine([(p, F(schedule[str(p)])) for p in primes if p > 19], 2)
finally:
    sys.setprofile(previous)
complete = {p: F(x, core["UNIT"]) for p, x in captured}
complete[19] = baseline[19]
assert set(complete) == set(primes)
assert all(value == complete[p] for p, value in baseline.items() if p >= 19)
save("normalized lower kernel, exact thresholds and actual stage baselines", aggregate(True, complete), done=True)
