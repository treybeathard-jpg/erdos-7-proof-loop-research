"""Replay the fully saturated three-bare-17 two-anchor bound exactly."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil
from pathlib import Path
import sys


root = Path(__file__).resolve().parent
work = root.parent
inputs = {
    work.parent / "outputs/S4-pure17-mass-native.jsonl": "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794",
    work / "private-root-balance/s4-k4-late-refined.json": "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a",
    root / "agy-anchor-response.json": "f64462dc0591024166369524a1948571a4f4a5984b868eea3885be5e80a5a7a5",
}
checked = {}
for path, expected in inputs.items():
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == expected
    checked[path.name] = raw

archived = next(row for row in map(json.loads, checked["S4-pure17-mass-native.jsonl"].splitlines())
                if row.get("case") == "bare17_at_most_3")
ordinary_case = next(row for row in json.loads(checked["agy-anchor-response.json"])["results"]
                     if row["shape"] == [4])
axis_baselines = {int(p): F(value) for p, value in archived["directed_trace"]["first_axes"]}
schedule = json.loads(checked["s4-k4-late-refined.json"])["stages"]
primes = sorted(int(p) for p in schedule if 19 <= int(p) <= 16000)
scale = 10**24


def clipped_law(prime, density):
    gamma = F(prime - 1, prime - 5)
    law = (1-density*gamma/prime,
           *(density*gamma*F(prime - 1, prime**d) for d in (2, 3, 4)),
           density*gamma/prime**4)
    assert sum(law) == 1 and min(law) > 0
    return law


def reward(anchor_factor, product, integer_break):
    return max(0, min((anchor_factor - 1)*product, anchor_factor*product - integer_break))


def transition(mass, head_moment, law, boundary):
    first_moment = sum(factor*weight for factor, weight in enumerate(law, 1))
    updated_head = head_moment*first_moment.numerator // first_moment.denominator
    updated = {}
    for product, numerator in mass.items():
        for factor, weight in enumerate(law, 1):
            new_product = factor*product
            charge = numerator*weight.numerator // weight.denominator
            if new_product >= boundary:
                updated_head += new_product*charge
            elif charge:
                updated[new_product] = updated.get(new_product, 0) + charge
    return updated, updated_head


assert reward(2, 1, 3) == 0 and reward(2, 2, 3) == 1 and reward(2, 2, 4) == 0
assert transition({1: scale}, 0, (F(0), F(1)), 3) == ({2: scale}, 0)
assert transition({1: scale}, 0, (F(0), F(1)), 2) == ({}, 2*scale)

stages = []
for p in primes:
    delta = F(schedule[str(p)])
    density = 1/(1-delta)
    cylinder_sum = F(1, p-5)
    real_break = 1 + delta/(4*cylinder_sum)
    beta_lower = 1-axis_baselines.get(p, axis_baselines[41])
    assert 0 < beta_lower <= 1
    stages.append((real_break, ceil(real_break), 4*beta_lower*density*cylinder_sum, clipped_law(p, density)))
boundary = max(integer_break for _, integer_break, _, _ in stages) + 2


def anchor_saving(anchor_factor, keep_zero_history):
    mass, head = {1: scale}, 0
    earned = 0
    for real_break, integer_break, coefficient, law in stages:
        if not keep_zero_history:
            mass = {m: v for m, v in mass.items() if anchor_factor*m >= real_break}
        stage_mass = (anchor_factor - 1)*head
        stage_mass += sum(v*reward(anchor_factor, m, integer_break) for m, v in mass.items())
        earned += stage_mass*coefficient.numerator // coefficient.denominator
        mass, head = transition(mass, head, law, boundary)
    return F(earned, scale)


def weighted_saving(keep_history):
    scores = {d: anchor_saving(d, keep_history) for d in range(2, 6)}
    return sum(mask*sum(scores[d]*w for d, w in enumerate(clipped_law(p, F(1))[1:], 2))
               for p, mask in ((11, F(3, 143)), (13, F(3, 121))))


discarded = weighted_saving(False)
assert discarded == F(ordinary_case["agy_saving"])
retained = weighted_saving(True)
raw = F(archived["total_upper"])
upper = raw - retained
assert 0 < discarded < retained < raw
assert upper < 1
record = {"path": str(Path(__file__)), "sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__))],
          "exit_code": 0, "inputs": {path.name: h for path, h in inputs.items()},
          "stages": len(stages), "raw_archived_upper": str(raw), "original_saving": str(discarded),
          "retained_history_saving": str(retained), "upper": str(upper), "gap_below_one": str(1-upper)}
output = root / "close-three-bare-17.json"
output.write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8")
print("Strict upper:", upper, flush=True)
print("SHA256:", sha256(output.read_bytes()).hexdigest(), flush=True)
