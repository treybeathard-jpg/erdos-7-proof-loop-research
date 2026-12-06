"""Exact normalized fixed-head distortion for the S22 three-label control."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import lcm, prod
import platform
from time import perf_counter

S22_SOURCE_SHA = "3a0356761fa81844038c59dcb6b83340fbe2f30baaa74d3d6c02e67356042b1c"
S22_BOUND = F("6438905367115699963789015456977529862157806474172941426512052965904561/7152856638037853456295153328630949307189658701000000000000000000000000")
DELTA = {5:F(0),7:F(0),11:F(1,9),13:F(2,11)}
CAPS = {5:(1,1),7:(2,2),11:(3,2),13:(3,3)}
PURE_T = ((3,0),(9,1),(27,4))
PALETTE = ((7,0,2),(11,1,2),(13,2,7))
POWERS = {5:125,7:49,11:121,13:169}


def crt(congruences):
    modulus=prod(m for m,a in congruences)
    residue=sum(a*(modulus//m)*pow(modulus//m,-1,m)
                for m,a in congruences if m!=1)%modulus
    assert all(residue%m==a for m,a in congruences)
    return modulus,residue


def pure_specifications():
    rows=[(5,e,a,1,0) for e,a in enumerate((4,3,8),1)]
    for p,_,leaf in PALETTE:
        rows.extend(((p,1,p-1,1,0),(p,1,p-2,3,leaf%3),
                     (p,2,p-3,1,0),(p,2,2*p-3,3,leaf%3)))
    return rows


def mixed_specifications():
    return {p:[(3**i,leaf%(3**i),five,i) for i in range(4)]
            for p,five,leaf in PALETTE}


def original_rows(pure,mixed):
    result=list(PURE_T)
    result.extend(crt(((p**e,a),(m,b))) for p,e,a,m,b in pure)
    for p,rows in mixed.items():
        result.extend(crt(((m,b),(5,five),(p,digit))) for m,b,five,digit in rows)
    assert len(result)==30==len(set(m for m,_ in result))
    assert all(m>1 and m%2 and 0<=a<m for m,a in result)
    period=lcm(*(m for m,_ in result))
    assert period==27*prod(POWERS.values())
    _,hole=crt(((27,2),(125,13),(49,0),(121,0),(169,0)))
    assert all(hole%m!=a for m,a in result)
    return tuple(result),period,hole


def bare_marginal(p,leaf,pure):
    active=[(depth,a) for axis,depth,a,m,b in pure if axis==p and leaf%m==b]
    counts=Counter(depth for depth,a in active)
    assert all(count<=CAPS[p][depth!=1] for depth,count in counts.items())
    survivors=[x for x in range(POWERS[p])
               if all(x%(p**depth)!=a for depth,a in active)]
    mass=tuple(F(sum(x%p==digit for x in survivors),len(survivors))
               for digit in range(p))
    assert sum(mass)==1
    return mass


def conditional_law(reference,hit,delta):
    alpha=sum(reference[a] for a in hit)
    yes=F(0) if not alpha else max(F(0),alpha-delta)/(alpha*(1-delta))
    no=1/(1-min(alpha,delta))
    law=tuple(value*(yes if digit in hit else no)
              for digit,value in enumerate(reference))
    assert sum(law)==1 and min(law)>=0
    return law


def leaf_charge(leaf,pure,mixed):
    live={p:tuple((five,digit) for m,b,five,digit in specs if leaf%m==b)
          for p,specs in mixed.items()}
    assert all(len(phases)==len(set(phases))>=1 for phases in live.values())
    base={p:bare_marginal(p,leaf,pure) for p in POWERS}
    phases=[items for items in live.values()]
    charges=[]
    local_values={7:set(),11:set(),13:set()}
    for selection in product(*phases):
        kept=dict(zip(mixed,selection))
        discarded={p:set(live[p])-{kept[p]} for p in mixed}
        retained_words=[{5:five,p:digit} for p,(five,digit) in kept.items()]
        dropped_words=[{5:five,p:digit} for p,items in discarded.items() for five,digit in items]
        # A disagreement on at least one common coordinate proves disjointness.
        for a in dropped_words:
            assert all(any(a[p]!=b[p] for p in a.keys() & b.keys())
                       for b in retained_words)
        for j,a in enumerate(dropped_words):
            assert all(any(a[p]!=b[p] for p in a.keys() & b.keys())
                       for b in dropped_words[:j])

        mass=F(0)
        joint_normalization=F(0)
        for five,w5 in enumerate(base[5]):
            # At the p stage there is exactly one retained p-word. Its hit set
            # depends only on the already exposed quinary digit and on x_p.
            laws={}
            for p in mixed:
                q,target=kept[p]
                laws[p]=conditional_law(base[p],{target} if five==q else set(),DELTA[p])
                for q,digit in discarded[p]:
                    if five==q:
                        local_values[p].add(laws[p][digit])
                        mass += w5*laws[p][digit]
            joint_normalization += w5*prod(sum(law) for law in laws.values())
        assert joint_normalization==1
        charges.append(mass)
    return min(charges),max(charges),len(charges),live,local_values,base[5]


def main():
    started=perf_counter()
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}",flush=True)
    pure=pure_specifications()
    mixed=mixed_specifications()
    original,period,hole=original_rows(pure,mixed)
    leaves=[t for t in range(27) if all(t%m!=a for m,a in PURE_T)]
    assert len(leaves)==14
    expected_totals={7:13,11:13,13:9}
    totals=dict.fromkeys(mixed,0)
    local_values={7:set(),11:set(),13:set()}
    rows=[]
    for t in leaves:
        lo,hi,choices,phases,cylinders,mass5=leaf_charge(t,pure,mixed)
        repeats=[p for p in phases if len(phases[p])>1]
        assert len(repeats)<=2
        assert all(mass5[q]==F(25,94) for q in (0,1,2))
        for p in mixed:
            totals[p]+=len(phases[p])-1
            local_values[p].update(cylinders[p])
        assert lo==hi
        rows.append({"leaf":t,"choices":choices,"minimum":str(lo),"maximum":str(hi),
                     "repeating_labels":[5*p for p in repeats]})
    assert totals==expected_totals
    assert local_values=={7:{F(7,33)},11:{F(99,776)},13:{F(13,128)}}
    assert sum(row["choices"] for row in rows)==72
    mean=sum(F(row["minimum"]) for row in rows)/len(leaves)
    assert mean==F(7799675,77028864)
    slack=1-S22_BOUND
    assert mean>slack
    report={"official_s22_sha256":S22_SOURCE_SHA,
            "s22_bound":str(S22_BOUND),"slack":str(slack),"mean_min_masked":str(mean),
            "excess":str(mean-slack),"period":period,"uncovered_residue":hole,
            "rows":original,"leaves":rows,"live":len(leaves),
            "phase_choices":sum(row["choices"] for row in rows),
            "extras_by_label":{5*p:n for p,n in totals.items()},
            "discarded_cylinders":{5*p:str(next(iter(v))) for p,v in local_values.items()}}
    print("SUMMARY "+json.dumps(report,sort_keys=True,separators=(",",":")),flush=True)
    print(f"VERIFIED mean {mean} = {float(mean):.12f}; slack {float(slack):.12f}",flush=True)
    print(f"FINISH {perf_counter()-started:.3f} s",flush=True)


if __name__=="__main__":
    main()
