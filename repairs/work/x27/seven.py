"""List every seven-prime support left by a certified worst-state ratio."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
import json

# From the joint-anchor run. The verification receipt cross-checks all five.
ratios = {"X27": (27027,6217,1579), "X49": (14553,12198,3575),
          "X81": (6237,97,29), "X189": (2079,1773,544), "X297": (2079,1777,548)}


def cap(r, primes):
    xs = [Fraction(1,p-2) for p in primes]
    return r*(prod(1+x for x in xs)-1)-sum(xs)


def inventory(M,r):
    first=[p for p in (13,17,19,23,29,31,37) if M%p][:6]
    gap=1-cap(r,first)
    slope=r*prod(1+Fraction(1,p-2) for p in first)-1
    assert gap>0 and slope>0
    # Replacing the six smallest elements by the globally smallest possible
    # six only increases the relaxed capacity, including the singleton deduction.
    largest=int(2+slope/gap)
    pool=[p for p in range(13,largest+1) if M%p and all(p%d for d in range(2,isqrt(p)+1))]
    candidates=[]
    def search(prefix,start):
        need=7-len(prefix)
        if need==0:
            assert cap(r,prefix)>=1
            candidates.append(prefix)
            return
        for i in range(start,len(pool)-need+1):
            if cap(r,prefix+pool[i:i+need])<1:
                break
            search(prefix+[pool[i]],i+1)
    search([],0)
    # Independent exhaustive oracle on the first ten possible primes.
    small=pool[:10]
    assert [tuple(s) for s in candidates if s[-1] in small]==[
        t for t in combinations(small,7) if cap(r,t)>=1]
    return dict(ratio=str(r),largest_allowed_by_bound=largest,candidates=candidates,count=len(candidates))


if __name__=="__main__":
    print("RESULT",json.dumps({n:inventory(M,Fraction(a,b)) for n,(M,a,b) in ratios.items()},sort_keys=True))
