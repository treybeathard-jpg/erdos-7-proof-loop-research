"""Screen the case of exactly two outside labels on the six clean 11 digits."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy
import sys

ROOT=Path(__file__).resolve().parent
BUDGET=(4,4,4,4,4)
SIX=6


def read_pinned(path,wanted):
    data=path.read_bytes()
    assert sha256(data).hexdigest()==wanted
    return json.loads(data)


receipt=read_pinned(ROOT/"astra-pullback.json",
                   "88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933")
minimums=read_pinned(ROOT/"outside-source-thresholds.json",
                     "26dd652eac4ce1e0d56cf96bbca262624b91beb56587027ad47506e9037656bd")
archive=ROOT.parent/"private-root-balance"
schedule=read_pinned(archive/"s4-k4-late-refined.json",
                     "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a")
prime_path=archive/"check_s4_saturated_rolling.py"
assert sha256(prime_path.read_bytes()).hexdigest()=="7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
sieve=runpy.run_path(str(prime_path))["primes_through"]
eligible_first={int(p):F(c) for p,c in minimums["records"][-1]["permitted_induced_labels"].items()}
delta3,delta4=map(F,receipt["deficits"])
all_rows=list(product(range(5),repeat=5))


def max_capacity(q, exponent):
    d=F(schedule["stages"].get(str(q),schedule["default"]))
    return F(q-1,(q-5)*q**exponent)/(1-d)


def required_second(row,first_mass,second_is_prime):
    x,y,z,f,s=row
    complement=(1-F(3,26)*x)*(1-F(9,95)*z)*(1-f*first_mass)
    deficits=[(delta3,complement*(1-F(4,55)*y))]
    if y:
        deficits.append((delta4,complement*(1-F(4,51)*(y-1))))
    shortfall=max(F(0),*(delta-1+c for delta,c in deficits))
    if not s:
        return F(0) if not shortfall else None
    return max(F(0),*((delta-1+c)/(s*c if second_is_prime else s) for delta,c in deficits))


def optimum(first_mass,second_is_prime):
    costs = {row:required_second(row,first_mass,second_is_prime) for row in all_rows}
    levels = sorted({x for x in costs.values() if x is not None})

    def witness(level,strict=False):
        allowed={row for row,value in costs.items() if value is not None and
                 (value < level if strict else value <= level)}
        # Maintaining each budget short of its cap never hurts. Keep only cells
        # whose immediate componentwise predecessors are absent.
        minimal=[row for row in allowed if not any(n and row[:i]+(n-1,)+row[i+1:] in allowed
                                                  for i,n in enumerate(row))]

        @cache
        def pick(left,remaining):
            if not left:
                return ()
            for row in minimal:
                if any(a>b for a,b in zip(row,remaining)):
                    continue
                found=pick(left-1,tuple(a-b for a,b in zip(remaining,row)))
                if found is not None:
                    return (row,)+found
            return None
        return pick(SIX,BUDGET)

    hi=len(levels)-1
    lo=0
    assert witness(levels[hi]) is not None
    while lo<hi:
        mid=(hi+lo)//2
        if witness(levels[mid]) is None:
            lo=mid+1
        else:
            hi=mid
    threshold=levels[lo]
    example=witness(threshold)
    assert example is not None and max(costs[row] for row in example)==threshold
    assert witness(threshold,strict=True) is None
    return threshold,example


def labels_above(needed):
    assert needed>0
    last=29
    while F(2*(last-1),last*(last-5))>=needed:
        last+=1
    powers=[]
    for q in sieve(last):
        if q<13:
            continue
        retained=[]
        e=1
        while max_capacity(q,e)>=needed:
            retained.append((q**e,max_capacity(q,e)))
            e+=1
        if retained:
            powers.append(retained)
    caps={}

    def visit(i, label, mass):
        if label>1:
            caps[label]=mass
        for j in range(i,len(powers)):
            for power,cap in powers[j]:
                if cap*mass>=needed:
                    visit(j+1,label*power,cap*mass)
    visit(0,1,F(1))
    return caps,set(sieve(last))


rows=[]
all_pairs=set()
for first,mass in sorted(eligible_first.items()):
    prime_cut,prime_witness=optimum(mass,True)
    composite_cut,composite_witness=optimum(mass,False)
    candidates,primes=labels_above(min(prime_cut,composite_cut))
    selection={p:str(w) for p,w in sorted(candidates.items()) if p not in (13,17,19,first)
               and w>=(prime_cut if p in primes else composite_cut)}
    all_pairs.update(tuple(sorted((first,p))) for p in selection)
    rows.append({"first":first,"first_cap":str(mass),"second_prime_mass_cut":str(prime_cut),
                 "second_composite_mass_cut":str(composite_cut),"prime_extremal_inventory":prime_witness,
                 "composite_extremal_inventory":composite_witness,"second_labels":selection})
result={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
        "pair_count":len(all_pairs),"candidate_pairs":sorted(all_pairs),"screen":rows}
(ROOT/"paired-outside-labels.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print("Admissible pairs under the relaxed coverage test:",len(all_pairs))
