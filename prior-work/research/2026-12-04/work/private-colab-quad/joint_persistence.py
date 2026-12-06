"""Check both-coordinate persistence of outside overflow on the six clean digits."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

root=Path(__file__).resolve().parent
reference={
    "astra-pullback.json":"88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933",
    "outside-source-thresholds.json":"26dd652eac4ce1e0d56cf96bbca262624b91beb56587027ad47506e9037656bd",
}


def read(name):
    data=(root/name).read_bytes()
    assert sha256(data).hexdigest()==reference[name]
    return json.loads(data)


deficit3,deficit4=map(F,read("astra-pullback.json")["deficits"])
records=read("outside-source-thresholds.json")["records"]
five=next(r for r in records if (r["clean_fibres"],r["max_extra_labels"])==(5,1))
candidates={int(m) for m in five["permitted_induced_labels"] if gcd(int(m),13*17)>1}
assert candidates=={169,221,247,299,323}


def bound(row,m):
    x,y,z,boxes=row
    values=[]
    for kept,b,w,deficit in ((0,F(4,55),F(17,220),deficit3),(1,F(4,51),F(1,12),deficit4)):
        if kept and not y:
            continue
        a=F(3,26)
        extra_at_13=F(3,338)*boxes if m==169 else 0
        pre=1-(1-a*x-extra_at_13)*(1-b*(y-kept))
        if m==221:
            pre+=a*b*boxes
        assert 0<=pre<1
        correction=F(2,5)*((1+F(11,106))*(1+F(1,8))*(1+w)-1)
        union=pre+(1-pre+correction)*F(9,133)*z
        # For a box ending at or after 19, charge the simple uniform
        # rectangle upper. This permits arbitrary overlap with the head.
        later_box={247:a*F(9,95),299:a*F(11,161),323:b*F(9,95)}
        union+=boxes*later_box.get(m,0)
        values.append(union-deficit)
    return min(values)


def test(label):
    stock=(4,4,4,4)
    cost={r:bound(r,label) for r in product(range(5),repeat=4)}

    @cache
    def optimize(n,space):
        if not n:
            return F(1),()
        return max((min(value,cost[r]),(r,)+rest)
                   for r in product(*(range(x+1) for x in space))
                   for value,rest in [optimize(n-1,tuple(a-b for a,b in zip(space,r)))])
    best,witness=optimize(5,stock)
    assert best<0 and min(cost[r] for r in witness)==best
    # A separate bounded reachability check uses only capacities and feasibility.
    eligible=[r for r,v in cost.items() if v>=0]
    reachable={(0,0,0,0)}
    for _ in range(5):
        nxt=set()
        for a,b in product(reachable,eligible):
            point=tuple(u+v for u,v in zip(a,b))
            if all(u<=v for u,v in zip(point,stock)):
                nxt.add(point)
        reachable=nxt
    assert not reachable
    return {"induced_label":label,"best_worst_slack":str(best),"relaxed_extremizer":witness}


payload={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
         "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
         "exit_code":0,"inputs":reference,"records":[test(m) for m in sorted(candidates)]}
(root/"joint-persistence.json").write_text(json.dumps(payload,indent=2)+"\n",encoding="utf-8")
for record in payload["records"]:
    print(record["induced_label"],record["best_worst_slack"])
