"""Exact rectangular inventory obstruction on simultaneous 11 and 13 restrictions."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
raw=(root/"replay-winner-result.json").read_bytes()
source_hash=sha256(raw).hexdigest()
assert source_hash=="12e6de4717879cd8022fd0be4229ebc141f3fe1af30b66b2e123edd4cbba9435"
cases={r["case"]:F(r["upper"]) for r in json.loads(raw)["cases"]}
delta3=1-cases["no_bare_11_13_three_at_17"]
delta4=1-cases["no_bare_11_13_four_at_17"]

# If at least one new bare 17 residue occurs, retain one and charge the
# remaining rows in the four-bare core. At most three charged rows cannot fill it.
assert 3*max(F(4,51),F(9,95),F(11,161)) < delta4
# With zero new bare 17 residues, the integrated 19 marginal applies using
# clean 11 and 13. Four 19/23 rows cannot fill the three-bare core.
W11,W13,W17=F(11,106),F(13,152),F(17,220)
u19=F(9,133)*(1+F(2,5)*((1+W11)*(1+W13)*(1+W17)-1))
assert 4*max(u19,F(11,161)) < delta3

R,C,STOCK,DEMAND=6,8,12,5


@lru_cache(None)
def partitions(width,remaining,ceiling):
    if not width:
        return ((),)
    return tuple((x,)+tail for x in range(min(remaining,ceiling)+1)
                 for tail in partitions(width-1,remaining-x,x))


def served_by_points(requirements,budget):
    served=0
    for need in sorted(requirements):
        if need>budget:
            break
        served+=1
        budget-=need
    return served


controls=[]
for demand in (4,DEMAND):
    best=max((served_by_points((max(0,demand-a-b) for a in rows for b in columns),STOCK),
              rows,columns) for rows in partitions(R,STOCK,STOCK)
              for columns in partitions(C,STOCK,STOCK))
    controls.append({"lifted_rows_required_per_cell":demand,"max_fillable_cells":best[0],
                     "relaxed_maximum_strips_11":best[1],"relaxed_maximum_strips_13":best[2]})
assert [r["max_fillable_cells"] for r in controls]==[42,30]
masked=3*4
clean=R*C-masked
more=clean-controls[-1]["max_fillable_cells"]
assert more==6
out={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
     "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
     "source_sha256":source_hash,"delta3":str(delta3),"delta4":str(delta4),
     "integrated_19_cap_in_three_core":str(u19),"controls":controls,
     "board":[R,C],"potentially_masked_cells":masked,"min_clean_cells":clean,
     "min_cells_with_another_overflow_label":more}
(root/"joint-11-13-cells.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print("at least",more,"cells require overflow outside induced 17, 19 and 23")
