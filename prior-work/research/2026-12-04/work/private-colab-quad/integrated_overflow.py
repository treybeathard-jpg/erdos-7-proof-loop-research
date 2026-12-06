"""Directed inventory bounds using the actual mean of the stage-19 load."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
source=(root/"astra-pullback.json").read_bytes()
source_hash=sha256(source).hexdigest()
assert source_hash=="88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933"
deficit3,deficit4=map(F,json.loads(source)["deficits"])


def bound(row):
    x,y,z,boxes,n23=row
    paired=[]
    for kept,u,w17,deficit in ((0,F(4,55),F(17,220),deficit3),(1,F(4,51),F(1,12),deficit4)):
        if kept and not y:
            continue
        early=1-(1-F(3,26)*x)*(1-u*(y-kept))+F(3,26)*u*boxes
        prior_load=(1+F(11,106))*(1+F(1,8))*(1+w17)-1
        assert 0<=early<1 and prior_load < 1
        factor=F(9,133)*z
        # The averaged density correction is additive, including on the
        # complement of the preceding events. It is not a conditional cap.
        after19=early+(1-early+F(2,5)*prior_load)*factor
        assert 0<=after19<1 and factor<1
        after23=after19+(1-after19)*F(11,161)*n23
        paired.append(after23-deficit)
    return min(paired)


def screen(n,n23,support):
    stock=(4,4,4,4,n23)
    available={row:bound(row) for row in product(*(range(k+1) for k in stock))}

    @cache
    def solve(remaining,total,supported):
        if not remaining:
            return F(1),()
        out=[]
        for row in product(*(range(k+1) for k in total)):
            used=bool(row[-1])
            if used>supported:
                continue
            new_total=tuple(a-b for a,b in zip(total,row))
            value,tail=solve(remaining-1,new_total,supported-used)
            out.append((min(value,available[row]),(row,)+tail))
        return max(out)

    best,witness=solve(n,stock,support)
    assert best<0
    assert min(available[row] for row in witness)==best
    # Independent strict obstruction at zero, using reachable inventory totals.
    viable=[row for row,c in available.items() if c>=0]
    reachable={(0,0,0,0,0,0)}
    for _ in range(n):
        nxt=set()
        for state,row in product(reachable,viable):
            combined=tuple(a+b for a,b in zip(state,(*row,bool(row[-1]))))
            if all(a<=b for a,b in zip(combined,(*stock,support))):
                nxt.add(combined)
        reachable=nxt
    assert not reachable
    return {"clean_digits":n,"23_row_cap":n23,"23_digit_cap":support,
            "best_worst_slack":str(best),"relaxed_extremizer":witness}


records=[screen(*case) for case in ((5,0,0),(6,4,1))]
out={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
     "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
     "exit_code":0,"source_sha256":source_hash,"records":records}
(root/"integrated-overflow.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
for record in records:
    print(record["clean_digits"],record["best_worst_slack"])
