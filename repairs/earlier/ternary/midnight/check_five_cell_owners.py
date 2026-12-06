"""Exact, finite relaxation of onset placement for the six edges on 5,7,11,13."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import lcm
from pathlib import Path
import json
import runpy

HERE=Path(__file__).resolve().parent
engine=runpy.run_path(str(HERE/"check_early_labels.py"))


def table():
    src=engine["SOURCE"]
    bg=engine["BACKGROUND"]
    assert sha256(src.read_bytes()).hexdigest()=="9a64ab9a19c3a7e78d2e019239357735b5bd33acad128a9a1148cd4e09578b70"
    assert sha256(bg.read_bytes()).hexdigest()=="48f7c359e685a8b314779c2053cb211b940d3c5cb68f59d7ce1e1bcb96c87e5f"
    s=runpy.run_path(str(src))
    b=json.loads(bg.read_bytes())
    B,T=F(b["baseline"]),F(b["savings_coefficient"])
    cs={p:s["first_cap"](p) for p in s["sieve"]()}
    order=sorted(cs,key=cs.get,reverse=True)
    head=order[:4]
    assert head==[5,7,11,13] and cs[11]<F(1,5)
    m=(sum(v>F(3,60000) for v in cs.values())//2)*2
    assert m>8 and cs[order[m-1]]>F(3,60000)
    tail=sum(engine["up"](cs[p]**2/2) for p in order[m:])+F(9,120000)
    rest={m:tail}
    for i in range(m-2,3,-2):
        rest[i]=rest[i+2]+engine["up"](cs[order[i]]*cs[order[i+1]])
    edges=list(combinations(head,2))
    allmask=(1<<len(edges))-1
    packs={}
    for mask in range(allmask+1):
        hit=[p for i,edge in enumerate(edges) if mask>>i&1 for p in edge]
        if len(set(hit))==len(hit):
            free=[p for p in head if p not in hit]
            r=len(free)
            packs[mask]=rest[4+r]+sum(cs[p]*cs[q] for p,q in zip(free,order[4:4+r]))
    weights=[cs[p]*cs[q] for p,q in edges]
    caps={}
    for fixed in packs:
        for optional in range(allmask+1):
            allowed=fixed|optional
            key=fixed,allowed
            if key in caps:
                continue
            vals=[]
            for mask,completion in packs.items():
                if mask&fixed != fixed:
                    continue
                # A different label represented by the same pair is discounted:
                # it contains a higher power or a third prime of cap <= c11 < 1/5.
                score=completion+sum(w if allowed>>i&1 else w/5
                                     for i,w in enumerate(weights) if mask>>i&1)
                vals.append(score)
            caps[key]=max(vals)
    unit=lcm(*(q.denominator for q in caps.values()))
    return B,T,unit,{key:int(q*unit) for key,q in caps.items()},set(packs),[p*q for p,q in edges]


def check():
    B,T,unit,cap,packs,labels=table()
    # States 0,1 are full depth-one onsets. States 2..6 permit a deeper
    # onset in precisely one of the 2+3 available height-two cells. An absent
    # label may be placed in any optional cell. Its presence there is optional.
    cases={}
    total=0
    for locations in product(range(7),repeat=len(labels)):
        masks=[0]*7
        for i,where in enumerate(locations):
            masks[where]|=1<<i
        f1,f2=masks[:2]
        if f1 not in packs or f2 not in packs:
            continue
        total+=1
        live=[cap[f1,f1|deep] for deep in masks[2:4]]+[cap[f2,f2|deep] for deep in masks[4:7]]
        low=min(live)
        # For fixed shallow masks only retain coefficients that are not
        # dominated. The data are integers in units of 1/unit.
        c=3*sum(live)+cap[f1,f1]-10*low
        key=f1,f2,low
        if key not in cases or c>cases[key][0]:
            cases[key]=(c,locations)
    bounds={}
    for (f1,f2,low),(c,loc) in cases.items():
        # On five cells lambda of live mass plus half the 5/9 ambient mass.
        # On deleted 9-cell only the parent digit's shallow labels are eligible.
        # At most 1/6 for each live cell; subtract missing mass times lowest cap.
        assert 1-B+T>F(low,unit)
        v=(T/2+F(c,18*unit))/(1-B+T-F(low,unit))
        k=f1,f2
        if k not in bounds or v>bounds[k][0]:
            bounds[k]=(v,loc)
    def names(mask):
        return [d for i,d in enumerate(labels) if mask>>i&1]
    details=[dict(D1=names(f1),D2=names(f2),upper=str(v),display=float(v),locations=loc)
             for (f1,f2),(v,loc) in sorted(bounds.items())]
    thresholds=[F(1,2),F(245,486),F(83,162),F(29,54),F(89,162)]
    summary=[]
    for level in thresholds:
        feasible=[r for r in details if F(r["upper"])>=level]
        # Record minimum number, and the exact surviving shallow alternatives.
        s=dict(lambda_lower=str(level),surviving_configs=len(feasible))
        if feasible:
            s["min_shallow_head_labels"]=min(len(r["D1"])+len(r["D2"]) for r in feasible)
            s["smallest_hitting_sets"]=[]
            for size in range(1,len(labels)+1):
                hits=[list(ds) for ds in combinations(labels,size)
                      if all(set(ds).intersection(r["D1"]+r["D2"]) for r in feasible)]
                if hits:
                    s["smallest_hitting_sets"]=hits
                    break
            if len(feasible)<=25:
                s["survivors"]=[{k:r[k] for k in ("D1","D2")} for r in feasible]
        summary.append(s)
    largest=max(F(r["upper"]) for r in details)
    return dict(assignment_count=total,shallow_configurations=len(details),head_edges=labels,
                lambda_upper=str(largest),display=float(largest),summary=summary,cases=details)


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
