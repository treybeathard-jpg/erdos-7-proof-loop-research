from fractions import Fraction
from pathlib import Path
import json,runpy

root=Path(__file__).resolve().parents[1]
screen=runpy.run_path(str(root/"work/x27/supports.py"))
out={}
for name,m in (("X81",6237),("X49",14553)):
    path=root/"outputs"/f"{name}-global-nine-anchor.json"
    w=json.loads(path.read_bytes())["worst"]
    r=Fraction(w["weighted"][0])
    qs=screen["allowed"](m,100)
    row={"M":m,"ratio":str(r),"eight":screen["record"](r,qs[:8]),"nine":screen["record"](r,qs[:9])}
    for k in (8,9):
        assert row["eight" if k==8 else "nine"]["subsets"] == 2**(k+1)
    assert row["eight"]["all_positive"]
    row["candidates_nine"]=screen["candidates"](m,r,9)
    out[name]=row
print(json.dumps(out,sort_keys=True))
