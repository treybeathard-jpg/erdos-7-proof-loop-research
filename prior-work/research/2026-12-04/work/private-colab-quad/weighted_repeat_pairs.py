"""Exact candidate list for two repeating exterior mixed cofactors."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
archive = Path("C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation")
pins = {
    "PROOF_NOTE.md": "f7552eb0e0a9669e5b30e2d03aab53142baeb9b6925155e95610f5507848f06d",
    "schedule_and_caps.py": "dd0040d6d50bda443b94b408c1f9d0d2367cb0f2ab43eb4aac6c0226861a3830",
    "mixed_separation_certificate.py": "0b3e5b354840c9a7954228596de8005f3d1c391233da7cc5ef835a9f503aebb1",
}
for name, wanted in pins.items():
    assert sha256((archive / name).read_bytes()).hexdigest() == wanted
source = runpy.run_path(str(archive / "schedule_and_caps.py"))
bound = F(846935029196585294745611823716591, 903526123500000000000000000000000)
budget = 1-bound
global_cap = F(2,35)
smallest_member_cap = budget-global_cap
assert F(4,15)*F(3,157) < smallest_member_cap
assert F(4,15)*F(3,14)**3 < smallest_member_cap
assert global_cap/25 < smallest_member_cap

primes = [p for p in source["sieve_primes"](151) if p >= 5]
first = {p: source["stage_parameters"](p).cylinder_at_first for p in primes}
assert first[5] == F(4,15) and first[7] == F(3,14)
assert all(0 < value <= (F(4,15) if p == 5 else F(3,14)) for p,value in first.items())

candidate = {}
for width in (2,3):
    for ps in combinations(primes,width):
        radical = prod(ps)
        cap = prod(first[p] for p in ps)
        for extra in (1,*ps):
            if cap/extra >= smallest_member_cap:
                candidate[radical*extra] = cap/extra
assert candidate[35] == global_cap

best_without35 = max(cap for d,cap in candidate.items() if d != 35)
assert best_without35+global_cap/9 < budget
assert global_cap+best_without35/9 < budget
assert best_without35+global_cap/3 < budget


def finite_height_factor(h, start):
    return F(3**(h-start)-1,3**h+1) if start <= h else F(0)


assert finite_height_factor(0,0) == 0
assert finite_height_factor(1,0) == F(1,2)
assert finite_height_factor(2,1) == F(1,5)
assert (global_cap+best_without35)/2 < budget
survive = []
for d,e in combinations(sorted(candidate),2):
    for r,s in product((0,1),repeat=2):
        total = candidate[d]/3**r+candidate[e]/3**s
        if total < budget:
            continue
        # A finite height yields a strictly smaller sum, even at equality.
        if total == budget:
            continue
        h = 0
        while candidate[d]*finite_height_factor(h,r)+candidate[e]*finite_height_factor(h,s) < budget:
            h += 1
        survive.append({"cofactors":[d,e],"minimum_ternary_levels":[r,s],
                        "cap_sum_at_unbounded_height":str(total),"first_possible_ternary_height":h})

assert all(row["first_possible_ternary_height"] >= 2 for row in survive)
assert all((35,0) in zip(row["cofactors"],row["minimum_ternary_levels"])
           for row in survive if any(row["minimum_ternary_levels"]))
summary = {"unshifted_pairs":sum(not any(r["minimum_ternary_levels"]) for r in survive),
           "shifted_pairs":sum(any(r["minimum_ternary_levels"]) for r in survive),
           "number_of_surviving_cofactor_labels":len(set(d for row in survive for d in row["cofactors"])),
           "heights":{str(h):sum(row["first_possible_ternary_height"] <= h for row in survive) for h in range(7)}}
record = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
          "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
          "pinned_sources":pins,"occupancy_bound":str(bound),"repeat_budget":str(budget),
          "minimum_individual_cap":str(smallest_member_cap),"best_cap_excluding_35":str(best_without35),
          "summary":summary,"surviving_cases":survive}
(root / "weighted-repeat-pairs.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
print(json.dumps(summary,indent=2),flush=True)
