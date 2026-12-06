"""Bound any one further pullback modulus, including mixed moduli."""

from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from math import prod
from pathlib import Path
import sys


root = Path(__file__).resolve().parent
prior = root / "astra-pullback.json"
prior_hash = sha256(prior.read_bytes()).hexdigest()
assert prior_hash == "88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933"
previous = json.loads(prior.read_bytes())
delta3, delta4 = map(F, previous["deficits"])
caps = [tuple(map(F, row))[:3] for row in previous["conditional_caps"]]
u13,u17,u19 = caps[0]
other = F(1,12)
# For p>=29, 2(p-1)/(p(p-5)) <= 2(1+4/(29-5))/29 = 7/87.
assert 2*(1+F(4,24))/29 == F(7,87) < other
assert all(c < other for c in (F(4,51), F(11,161), u13/13, u19/19, u13*u19))
assert caps[1][1]+u19 < delta4 and u19+other < delta4
assert F(1,5) < delta3


def mass(v, cap):
    # The last modulus may share primes with the three named events.
    return min(F(1), 1-prod(1-e*a for e,a in zip(v[:3],cap)) + v[3]*other)


qualifying_pairs = []
for i,j in combinations_with_replacement(range(4),2):
    pair = tuple((i==x)+(j==x) for x in range(4))
    if mass(pair,caps[0]) >= delta3:
        qualifying_pairs.append((i,j))
assert qualifying_pairs == [(0,0)]

minimal = []
for v in sorted(product(range(5),repeat=4),key=sum):
    second = (v[0],max(0,v[1]-1),v[2],v[3])
    if mass(v,caps[0]) >= delta3 and mass(second,caps[1]) >= delta4:
        if not any(all(e<=f for e,f in zip(w,v)) for w in minimal):
            minimal.append(v)


@cache
def feasible(budget):
    choices = [(v,)+feasible(tuple(e-f for e,f in zip(budget,v))) for v in minimal
               if all(f<=e for e,f in zip(budget,v))]
    return max(choices,key=len,default=())


witness = feasible((4,4,4,4))
assert len(witness) == 5
report = {"path": str(Path(__file__).resolve()), "command": [sys.executable,"-B","-I","-X","utf8",str(Path(__file__).resolve())],
          "exit_code": 0, "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "prior_path": str(prior), "prior_sha256": prior_hash, "arbitrary_other_row_cap": str(other),
          "only_qualifying_pair": "two 143 rows", "delta4_minus_19_and_other": str(delta4-u19-other),
          "delta4_minus_17_and_19": str(delta4-caps[1][1]-u19), "max_clean_fibres": len(witness),
          "minimal_patterns": minimal, "feasible_relaxation_example": witness}
dest = root / "astra-pullback-uniform.json"
dest.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print("Max clean fibres",len(witness),"Result SHA256",sha256(dest.read_bytes()).hexdigest())
