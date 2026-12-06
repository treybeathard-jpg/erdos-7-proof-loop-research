"""Correct the fixed pure charge using the finite ternary height."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
height = runpy.run_path(str(root / "weighted_repeat_height.py"))
source, factor = height["source"], height["factor"]
whole_budget = height["improved_budget"]
caps = height["caps"]
group = height["occupancy_primes"]
primes = [p for p in source["sieve_primes"](60000) if p >= 5]
assert len(primes) == 6055
parameter = {p: source["stage_parameters"](p) for p in primes}
choices = tuple((p,parameter[p].bare_cap,parameter[p].higher_cap,parameter[p].cylinder_at_first) for p in primes)


def gain(h):
    def correction(k):
        infinite = F(3)**(1-k)
        finite = factor(h,k-1)
        assert 0 <= finite <= infinite
        return infinite-finite

    by_k = {k: correction(k) for k in {k for _,a,b,_ in choices for k in (a,b)}}
    return sum(c*((by_k[a] if p not in group else 0)+by_k[b]/(p-1)) for p,a,b,c in choices)


budget = {h: whole_budget(h)+gain(h) for h in range(10)}
records = []
for original in height["records"]:
    case = dict(original)
    ds = case["cofactors"]
    depths = case["minimum_ternary_levels"]
    h = case["first_height_with_occupancy_correction"]
    while sum(caps[d]*factor(h,r) for d,r in zip(ds,depths)) < budget[h]:
        h += 1
        if h not in budget:
            budget[h] = whole_budget(h)+gain(h)
    case["first_height_with_all_finite_corrections"] = h
    records.append(case)


summary = {str(h):sum(row["first_height_with_all_finite_corrections"] <= h for row in records) for h in range(10)}
summary["cases_raised_again"] = sum(row["first_height_with_all_finite_corrections"] > row["first_height_with_occupancy_correction"] for row in records)
data = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
        "source_sha256":sha256((root/"weighted-repeat-height.json").read_bytes()).hexdigest(),
        "pure_prime_cutoff":60000,"count_primes":len(primes),"summary":summary,"records":records,
        "height_budget_lower_decimal_1e8":{str(h):str((b*10**8)//1) for h,b in budget.items()}}
(root/"weighted-repeat-pure.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
print(json.dumps(summary,indent=2),flush=True)
