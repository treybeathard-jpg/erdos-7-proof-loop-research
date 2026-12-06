"""Adversarial finite checks for the private 11/13/17 root-balanced inference."""

import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform


HOST_SHA = "177b0b88684735e7d710293c1bea0d94acd54041a4ccfeaec9b8674dc5f5fbf5"
DRIVER_SHA = "3594025c1ecd894b2134aa73cc595d630bb44b5a5664899463f058fd8b77daf3"


def architecture(p,b,depth,kind):
    bare = set(range(p-b,p))
    pure = [(p,r) for r in bare]
    if depth>=2:
        pure += [(p*p,r) for r in range(4)]
    continuation=p
    for e in range(3,depth+1):
        if kind=="disjoint":
            pure += [(p**e,continuation+d*p**(e-1)) for d in range(4)]
            continuation += 4*p**(e-1)
        elif kind=="shadowed":
            pure += [(p**e,d*p**(e-1)) for d in range(4)]
        elif kind=="split":
            pure += [(p**e,r+p) for r in range(4)]
        elif kind=="bare_shadows":
            parent = max(bare) if bare else 0
            pure += [(p**e,parent+d*p**(e-1)) for d in range(4)]
        else:
            raise AssertionError(kind)
    assert max(Counter(m for m,_ in pure).values(),default=0)<=4
    return bare,pure


def physical_grid(p,b,depth,kind):
    bare,pure=architecture(p,b,depth,kind)
    period=p**depth
    live=[x for x in range(period) if all(x%m!=a for m,a in pure)]
    per_root=Counter(x%p for x in live)
    assert set(per_root)==set(range(p))-bare
    gamma=F(p*p*(p-1),(p-4)*(p-3)*(p+1))
    residual=1-F(1,p)-F(4,p*(p-1))
    assert all(F(n,p**(depth-1))>=residual for n in per_root.values())
    root_count=len(per_root)
    assert F(1,root_count)<=F(1,p-4)
    cylinders=0
    for e in range(2,depth+1):
        q=p**e
        for child,n in Counter(x%q for x in live).items():
            assert F(n,root_count*per_root[child%p])<=gamma/p**e
            cylinders+=1
    return cylinders


def counterexample(p):
    # In live digit zero two squares and four disjoint cubic classes remove
    # more than the one-square budget. A separate square cylinder stays whole.
    removed={2*p+d*p*p for d in range(4)}
    survivors=[x for x in range(0,p**3,p) if x%(p*p) not in (0,p) and x not in removed]
    observed=F(sum(x%(p*p)==3*p for x in survivors),(p-4)*len(survivors))
    asserted=F(p-1,(p-4)*(p-3)*(p+1))
    assert observed>asserted
    return str(observed),str(asserted)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("hosted_receipt",type=Path)
    args=parser.parse_args()
    raw=args.hosted_receipt.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==HOST_SHA
    hosted=json.loads(raw)
    assert hosted["driver_sha256"]==DRIVER_SHA
    target=next(row for row in hosted["results"] if row["case"]=="balanced_11_13_17")
    assert target["balanced_axes"]==[11,13,17]
    upper=sum(F(target[key]) for key in ("rolling_prefix","finite_suffix","analytic_tail"))
    assert upper==F(target["total"])==F(1996599437347420022183,2*10**21)<1
    checked=0
    examples={}
    for p in (11,13,17):
        examples[p]={"two_square_rows":counterexample(p)}
        for b in (0,1,4):
            for depth in (1,2,3,4):
                for kind in ("disjoint","shadowed","split","bare_shadows"):
                    checked+=physical_grid(p,b,depth,kind)
    print(json.dumps({
        "system":platform.system(),"python":platform.python_version(),
        "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "hosted_receipt_sha256":HOST_SHA,"strict_total":str(upper),
        "physical_rosters":144,"deeper_cylinders_checked":checked,"negative_controls":examples,
    },indent=2,sort_keys=True))


if __name__=="__main__":
    main()
