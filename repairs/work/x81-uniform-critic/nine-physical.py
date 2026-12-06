"""Direct 6,237-point checks of cellwise strip deletion, rooted weights, and support signs."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from pathlib import Path
import json
from random import Random
import runpy
import numpy as np

mod=runpy.run_path(str(Path(__file__).with_name("nine.py")))
rand=Random(623709)
ds,free=mod["ds"],mod["free"]
sites=np.arange(6237)
tern=sites%81
all_tern=list(range(81))
K=len(ds)
caps_checked=0; replaced=0; old_pair_cut=0; old_pair_live=0
for j in range(96):
    g=1+j%2
    b=rand.choice([d for d in range(27) if d%3 and d%9!=1])
    c=rand.choice([d for d in range(81) if d%3 and d%9!=1 and d%27!=b])
    live=[d for d in all_tern if d%3 and d%9!=1 and d%27!=b and d!=c]
    T=tuple(tuple(max(sum(x%d==r for x in live) for r in range(z,d,9)) for z in range(9))
            for d in (9,27,81))
    strip_ok=np.ones(len(sites),bool)
    external_ok=np.ones(len(sites),bool)
    axes=[]
    strip_labels=[]
    pair_values=[]
    for p in (7,11):
        t,deep=rand.choice([1,2]),rand.choice([2,4,5,7,8])
        a,deep_label,pair=(rand.randrange(1,p) for _ in range(3))
        strip=rand.choice([0,pair,a,deep_label,rand.randrange(p)])
        strip_labels.append(strip)
        pair_values.append(pair)
        rows=[sorted(set(range(1,p))-({a} if z%3==t else set())-({deep_label} if z==deep else set()))
              for z in range(9)]
        entry=(tuple(map(len,rows)),tuple(int(pair in row) for row in rows),
               tuple(p-1-(z%3==t) for z in range(9)))
        axes.append(np.array([entry]))
        external_ok &= (sites%p!=0)&~((sites%3==t)&(sites%p==a))&~((sites%9==deep)&(sites%p==deep_label))
        for z in range(g,9,3):
            dropped=strip if strip in rows[z] else rows[z][0]
            replaced+=int(dropped!=strip)
            strip_ok &= ~((sites%9==z)&(sites%p==dropped))
    A=np.isin(tern,live)&external_ok
    pair=(sites%7==pair_values[0])&(sites%11==pair_values[1])
    after=A&strip_ok&~pair
    avoided=(sites%3==g)&((sites%7==strip_labels[0])|(sites%11==strip_labels[1]))
    assert not np.any(after&avoided)
    old_pair_cut+=int(np.count_nonzero(A&pair&~strip_ok))
    old_pair_live+=int(np.count_nonzero(A&pair&strip_ok))
    a,b=6,rand.randrange(2,20)
    weights=np.array([np.where(np.arange(9)%3==1,a,b)])
    site_w=weights[0,sites%9]
    actual_mass=int(site_w[after].sum())
    lo,upper=mod["data"](T,*axes,g,True)
    bound_n,bound_h=mod["get_score"](lo,upper,weights,0,g)
    assert int((lo*weights).sum())<=actual_mass
    final=after.copy()
    for i in free:
        d=ds[i]
        final &= sites%d!=rand.randrange(d)
    h=int(site_w[final].sum())
    mx=lambda d:int(np.bincount(sites[final]%d,weights=site_w[final],minlength=d).max())
    cost=sum(mx(d) for d in ds)
    assert h>=bound_h[0]>0 and cost*int(bound_h[0])<=h*int(bound_n[0])
    caps_checked+=K
assert min(replaced,old_pair_cut,old_pair_live)>0

# Two exact forms of the signed disjoint-support polynomial. The first chooses
# the least element of a nonempty block; the second uses the exponential
# generating function exp(1+x-exp(x)) for ordered labelled vertices.
ratio=Fraction(2133,742)
qs=[13,17,19,23,29,31,37,41,43]
atoms=[ratio-1]+[Fraction(1,p-2) for p in qs]
n=len(atoms)
Z={0:Fraction(1)}
coeff=[1]
for k in range(n):
    coeff.append(-sum(comb(k,j)*coeff[k-j] for j in range(1,k+1)))
mins=Fraction(1)
for mask in range(1,1<<n):
    v=mask&-mask
    rest=mask^v
    sub=rest
    value=Z[rest]
    while sub:
        block=sub|v
        value-=Z[rest^sub]*prod(a for j,a in enumerate(atoms) if block>>j&1)
        sub=(sub-1)&rest
    Z[mask]=value
    subset=[a for j,a in enumerate(atoms) if mask>>j&1]
    check=sum(coeff[k]*sum(prod(s) for s in combinations(subset,k)) for k in range(len(subset)+1))
    assert value==check and value>0
    mins=min(value,mins)
print(json.dumps(dict(physical_cases=96,weighted_marginal_terms=caps_checked,
                      fallback_label_uses=replaced,old_pair_points_removed_by_strip=old_pair_cut,
                      old_pair_points_retained_after_strip=old_pair_live,
                      subset_signs=len(Z),minimum=str(mins),primes=qs),sort_keys=True))
