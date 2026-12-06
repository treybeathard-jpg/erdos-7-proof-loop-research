"""Validate the downloaded private result and reduce it to its largest forbidden profiles."""
from fractions import Fraction as F
from itertools import product
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

root = Path(__file__).resolve().parent
published = json.loads((root/"payload.json").read_bytes())
raw = (root/"result.json").read_bytes()
record = json.loads(raw)
log = (root/"hosted.log").read_text(encoding="utf-8-sig")
output_hash = hashlib.sha256(raw).hexdigest()
assert re.search("Result SHA256 "+output_hash+"\\b", log)
assert record["driver_sha256"] == published["driver_sha256"]
assert record["linux"] == "Linux"
assert F(record["controls"]["ordinary"]) == F(2586034510858107796779,2500000000000000000000)
run = runpy.run_path(str(root/"compare.py"))
shapes = run["SHAPES"]
rows = {tuple(shapes.index(tuple(p)) for p in r["shapes"]): r for r in record["records"]}
assert set(rows) == set(product(range(5),repeat=4))
assert len(record["records"]) == 625
for indices,r in rows.items():
    assert r["strict"] == (F(r["bound"]) < 1) and F(r["bound"]) <= F(r["grid_bound"])
    for p,i,pair in zip(run["PRIMES"],indices,r["caps"]):
        first,gamma = map(F,pair)
        if (first,gamma) != run["ordinary"](p):
            assert gamma >= run["scale"](p,shapes[i],first)
direct = {k for k,r in rows.items() if r["strict"]}
inherited = {k for k in rows if any(all(i<=j for i,j in zip(k,s)) for s in direct)}
ceilings = sorted(k for k in direct if not any(k != j and all(x<=y for x,y in zip(k,j)) for j in direct))
assert len(ceilings) and inherited >= direct
assert all((0,0,i,0) in direct for i in range(5))
assert (0,1,0,0) in direct
prior = {(0,0,i,0) for i in range(5)} | {(0,1,0,0)}
prior |= {(0,0,i,j) for i in (0,1) for j in range(5)}
eligible = inherited | prior
def dominating_bound(k):
    witnesses = [j for j in direct if all(i<=v for i,v in zip(k,j))]
    if not witnesses:
        return None
    witness = min(witnesses, key=lambda j:F(rows[j]["bound"]))
    return {"profile":rows[witness]["shapes"],"bound":rows[witness]["bound"]}

short = {
    "path":str(root/"result.json"),"command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
    "exit_code":0,"sha256":output_hash,"input_sha256":published["payload_sha256"],
    "direct_strict":len(direct),"strict_using_shape_dominance":len(inherited),
    "prior_exclusions":len(prior),"new_vs_known_tables":len(inherited-prior),
    "strict_after_combining_with_prior":len(eligible),
    "baseline_grid_strict":sum(F(r["grid_bound"])<1 for r in rows.values()),
    "strict_by_19_partition":[sum(k[3]==i for k in direct) for i in range(5)],
    "strict_by_19_partition_with_dominance":[sum(k[3]==i for k in inherited) for i in range(5)],
    "maximal_exclusions":[{"profile":rows[k]["shapes"],"bound":rows[k]["bound"]} for k in ceilings],
    "newly_excluded_profiles":[{"profile":rows[k]["shapes"],"strict_witness":dominating_bound(k)}
                               for k in sorted(inherited-prior)],
    "balanced_11_13_rows":[{"p17":shapes[i],"p19":shapes[j],"strict":(0,0,i,j) in eligible,
                            "own_upper":rows[(0,0,i,j)]["bound"],
                            "strict_witness":dominating_bound((0,0,i,j)),
                            "covered_by_prior":(0,0,i,j) in prior} for i,j in product(range(5),repeat=2)],
    "closest_open":[{"profile":r["shapes"],"upper":r["bound"]} for _,r in
                    sorted(((k,r) for k,r in rows.items() if k not in eligible),key=lambda x:F(x[1]["bound"]))[:5]],
}
(root/"receipt.json").write_text(json.dumps(short,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:v for k,v in short.items() if isinstance(v,(str,int))}))
