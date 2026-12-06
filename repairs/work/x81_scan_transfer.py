"""Evaluate the published X81 margin in the saved eight-prime support test."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[1]
checker = root / "work/x27/supports.py"
inputs = root / "outputs/Krishiv-eight-prime-supports.json"
screen = runpy.run_path(str(checker))
tuples = json.loads(inputs.read_bytes())["results"]["X81"]["surviving_eight_prime_supports"]
assert len(tuples) == len(set(map(tuple, tuples))) == 36
den = 671837
old = Fraction(5349, 1658)
coarse = Fraction(2128896, den)
margin = 12625927
h_max = 2169
fixed = coarse - Fraction(margin, den*h_max)
cases = {}
for name, bound in [("old", old), ("five_prime_sign", coarse), ("fixed_anchor_margin", fixed)]:
    remaining = []
    for qs in tuples:
        values, _ = screen["integer_table"](screen["make_atoms"](bound, qs))
        assert len(values) == 512 and min(values[:-1]) > 0
        assert values[-1] == screen["polynomial"](screen["make_atoms"](bound, qs))
        if values[-1] <= 0:
            remaining.append(qs)
    cases[name] = {"R_upper_used": str(bound), "cleared": len(tuples)-len(remaining), "remaining": remaining}

hardest = [13, 17, 19, 23, 29, 31, 37, 41]
at_one = screen["polynomial"](screen["make_atoms"](Fraction(1), hardest))
at_two = screen["polynomial"](screen["make_atoms"](Fraction(2), hardest))
slope = at_one-at_two
target = 1+Fraction(at_one,slope)
assert screen["polynomial"](screen["make_atoms"](target, hardest)) == 0
assert min(screen["integer_table"](screen["make_atoms"](target, hardest))[0][:-1]) > 0
assert all(all(a <= b for a,b in zip(hardest, qs)) for qs in tuples)
print(json.dumps({"status":"exact arithmetic conditional on published objective and model identification",
    "public_board_note":1437066,"source_hashes":{p.name:sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),checker,inputs)},
    "coarse_anchor_counts":{"all":49100,"nonpositive":1815,"positive":49100-1815,"strengthened":1,"unresolved_at_five":1814},
    "candidates":len(tuples),"smallest_support":hardest,"strict_target":str(target),"results":cases},indent=2))
