"""Use the finite ternary height in the occupancy and repeat budgets."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
base = runpy.run_path(str(root / "weighted_repeat_pairs.py"))
factor = base["finite_height_factor"]
budget = base["budget"]
caps = base["candidate"]
source = base["source"]
occupancy_primes = source["S_PRIMES"]


def improved_budget(height):
    gain = 0
    for p in occupancy_primes:
        stage = source["stage_parameters"](p)
        a = stage.bare_cap
        full_qe, full_e = F(3)**(2-a), F(3)**(1-a)
        finite_qe, finite_e = factor(height,a-2), factor(height,a-1)
        difference = min(full_qe-finite_qe, full_e-finite_e)
        assert difference >= 0
        gain += stage.cylinder_at_first*difference
    return budget+gain


records = []
for case in base["survive"]:
    cofactors = case["cofactors"]
    starts = case["minimum_ternary_levels"]
    total = F(case["cap_sum_at_unbounded_height"])
    h = case["first_possible_ternary_height"]
    while sum(caps[d]*factor(h,r) for d,r in zip(cofactors,starts)) < improved_budget(h):
        h += 1
    mandatory = []
    for d,r in zip(cofactors,starts):
        mandatory.append(3**r*d)
        level = r+1
        while total-2*caps[d]/3**level <= budget:
            mandatory.append(3**level*d)
            level += 1
    records.append({**case,"first_height_with_occupancy_correction":h,
                    "necessary_actual_moduli_at_all_heights":sorted(mandatory)})


summary = {str(h):sum(row["first_height_with_occupancy_correction"] <= h for row in records) for h in range(10)}
new_dead = [row for row in records if row["first_height_with_occupancy_correction"] > row["first_possible_ternary_height"]]
summary.update({"cases_raised_by_finite_occupancy":len(new_dead),
                "max_mandatory_moduli":max(len(row["necessary_actual_moduli_at_all_heights"]) for row in records)})
out = root / "weighted-repeat-height.json"
data = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
        "source_sha256":sha256((root/"weighted-repeat-pairs.json").read_bytes()).hexdigest(),
        "height_budget":{str(h):str(improved_budget(h)) for h in range(10)},
        "summary":summary,"records":records}
out.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
print(json.dumps(summary,indent=2),flush=True)
