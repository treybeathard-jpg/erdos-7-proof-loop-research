"""Bound the minimum number of repeat labels at small ternary heights."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import prod
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
context = runpy.run_path(str(root / "weighted_repeat_pure.py"))
source, factor, budgets = context["source"], context["factor"], context["budget"]
largest_unenumerated = max(F(4,15)*F(3,157),F(4,15)*F(3,14)**3,F(2,35)/25)
first = {p:source["stage_parameters"](p).cylinder_at_first for p in source["sieve_primes"](151) if p>=5}
finite = {}
for width in (2,3):
    for qs in combinations(first,width):
        cap = prod(first[p] for p in qs)
        if cap < largest_unenumerated:
            continue
        n = prod(qs)
        for p in (1,*qs):
            if cap/p >= largest_unenumerated:
                finite[n*p] = cap/p
leading = sorted(finite.items(),key=lambda item:(-item[1],item[0]))
assert leading[0] == (35,F(2,35))
rows = []
for h in range(1,10):
    accumulated = F(0)
    k = 0
    weight = factor(h,0)
    while accumulated*weight < budgets[h]:
        accumulated += leading[k][1] if k < len(leading) else largest_unenumerated
        k += 1
    rows.append({"height":h,"minimum_repeat_labels":k,"uses_tail_bound":k>len(leading)})
assert rows[3]["minimum_repeat_labels"] >= 3
record = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
          "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
          "remaining_cap_upper":str(largest_unenumerated),"exact_leading_caps":len(leading),
          "source_sha256":sha256((root/"weighted-repeat-pure.json").read_bytes()).hexdigest(),"rows":rows}
(root/"weighted-repeat-counts.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
print([(row["height"],row["minimum_repeat_labels"]) for row in rows],flush=True)
