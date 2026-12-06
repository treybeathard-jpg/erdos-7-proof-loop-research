"""Check the old-hole bound against each previously unresolved eight-prime support."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy

root=Path(__file__).resolve().parents[1]
orbit_file=root/"outputs/X81-all-orbits-native.json"
inputs=root/"outputs/Krishiv-eight-prime-supports.json"
checker=root/"work/x27/supports.py"
screen=runpy.run_path(str(checker))
orbit=json.loads(orbit_file.read_bytes())
ratio=Fraction(orbit["old_unit_plus_nonunit_ratio_upper"])
sets=json.loads(inputs.read_bytes())["results"]["X81"]["surviving_eight_prime_supports"]
previous=json.loads((root/"outputs/X81-public-scan-transfer.json").read_bytes())
last_five=previous["results"]["fixed_anchor_margin"]["remaining"]
assert len(sets)==len(set(map(tuple,sets)))==36 and len(last_five)==5

def check_subset(primes):
    atoms=screen["make_atoms"](ratio,primes)
    numerators,denominators=screen["integer_table"](atoms)
    assert len(numerators)==512
    for mask,numerator in enumerate(numerators):
        sub=[a for i,a in enumerate(atoms) if mask & (1<<i)]
        if numerator!=screen["polynomial"](sub) or numerator<=0:
            raise ArithmeticError(f"subset certificate failed for {primes} at {mask}")
    return min(Fraction(n,d) for n,d in zip(numerators,denominators))

values={tuple(qs):check_subset(qs) for qs in sets}
print(json.dumps({"old_ratio_upper":str(ratio),"number_of_supports":len(values),
    "total_subset_checks":512*len(values),"strictly_positive":True,
    "smallest_subset_probability":str(min(values.values())),
    "last_five":[{"primes":q,"minimum_subset_probability":str(values[tuple(q)])} for q in last_five],
    "command":"python -B -I -X utf8 work/x81_fixed_supports.py",
    "source_hashes":{p.name:sha256(p.read_bytes()).hexdigest() for p in (Path(__file__),checker,orbit_file,inputs)}},indent=2))
