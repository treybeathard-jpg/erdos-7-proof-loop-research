"""Exact inventory certificates for an outside source that uses the 17 coordinate."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
input_path=ROOT/"astra-pullback.json"
raw=input_path.read_bytes()
assert sha256(raw).hexdigest()=="88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933"
deficit3,deficit4=map(F,json.loads(raw)["deficits"])


def sufficient(row,label):
    x,y,z,boxes,last=row
    a,c,d=F(3,26),F(9,95),F(11,161)
    for kept,b,deficit in ((0,F(4,55),deficit3),(1,F(4,51),deficit4)):
        if kept and not y:
            continue
        gap=(1-a*x)*(1-b*(y-kept))*(1-c*z)
        if label==221:
            overlap_upper=boxes*a*b*(1-c*z)
        elif label==323:
            overlap_upper=boxes*b*c*(1-a*x)
        else:
            raise ValueError(label)
        union=min(F(1),1-gap+overlap_upper)
        union+=d*last*(1-union)
        if union<deficit:
            return False
    return True


def witness(num,label,last_budget,last_support,named_budget=(4,4,4,4)):
    remaining=(*named_budget,last_budget)
    allowed={r for r in product(*(range(n+1) for n in remaining)) if sufficient(r,label)}
    minimal=[r for r in allowed if not any(n and r[:i]+(n-1,)+r[i+1:] in allowed
                                            for i,n in enumerate(r))]

    @cache
    def find(k,space,allowed_support):
        if not k:
            return ()
        for row in sorted(minimal):
            used=bool(row[-1])
            if used>allowed_support or any(x>y for x,y in zip(row,space)):
                continue
            nxt=tuple(a-b for a,b in zip(space,row))
            found=find(k-1,nxt,allowed_support-used)
            if found is not None:
                return (row,)+found
        return None
    return find(num,remaining,last_support)


rows=[]
for n,label,count,support in ((5,221,0,0),(5,323,0,0),
                              *((6,221,k,1) for k in range(1,5))):
    found=witness(n,label,count,support)
    rows.append({"clean_digits":n,"nonpersistent_induced_label":label,
                 "max_23_rows":count,"max_digits_with_23":support,"witness":found})
    print(n,label,count,found,flush=True)
assert rows[1]["witness"] is None
assert all(row["witness"] is None for row in rows[2:5])
assert rows[-1]["witness"] is not None
depleted=[]
for axis in range(4):
    demand=(4,)*axis+(3,)+(4,)*(3-axis)
    assert witness(6,221,4,1,demand) is None
    depleted.append(demand)
out={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
     "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
     "source_sha256":sha256(raw).hexdigest(),"records":rows,"infeasible_depleted_named_budgets":depleted}
(ROOT/"nonpersistent-sources.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
