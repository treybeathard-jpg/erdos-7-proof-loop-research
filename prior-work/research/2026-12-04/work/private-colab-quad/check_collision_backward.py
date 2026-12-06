"""Cross-check the fibre obstruction using the archived backward profile endpoints."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy


def controls():
    # Concrete partial CRT system: three labels share 5 on digit 0 while
    # their sets of exterior residues modulo 5 are pairwise disjoint.
    classes = []
    for a,d in enumerate((35,55,65)):
        r = next(n for n in range(3*d) if n%3==0 and n%d==a+5)
        classes.extend(((d,a),(3*d,r)))
        assert (r-a)%d and (r-a)%5==0
    assert len({m for m,r in classes})==6
    for i in range(3):
        for j in range(i):
            assert all((a-b)%5 for _,a in classes[2*i:2*i+2] for _,b in classes[2*j:2*j+2])
    return classes


def check(s):
    schedule, cap, sieve = s["settings"], s["first_cap"], s["sieve"]
    archived = s["AGY"]
    unit = s["SCALE"]
    full = F(archived["sat_hi"]+archived["fixed_up"],unit)
    saving = F(1,3)
    for p in s["AXES"]:
        a = schedule(p)[0]
        edges = [F(n,unit) for n in archived["edge_lower"][str(p)]]
        assert len(edges)==a-1 and edges==sorted(edges) and 0<edges[0]<=edges[-1]<=cap(p)
        # All suffix inequalities can be equal simultaneously. Abel summation
        # gives nonnegative coefficients for the suffix sums and bare excess.
        q = [2*F(3)**(1-j) for j in range(2,a+1)]
        e = F(3)**(1-a)
        for i,j in enumerate(range(2,a+1)):
            assert sum(q[i:])+e==F(3)**(2-j)
        pos = sum(v*prob for v,prob in zip(edges,q))+cap(p)*e
        full += pos-sum(edges)
        saving += pos
    caps = sorted(((cap(p),p) for p in sieve()),reverse=True)
    assert [p for _,p in caps[:3]]==[5,7,11] and F(3,60000)<caps[2][0]
    a,b,c = [v for v,_ in caps[:3]]
    price5 = a*b-b*b/2
    round_unit = 10**16
    def up(y):
        return -(-y.numerator*round_unit//y.denominator)
    dual = F(up(price5)+sum(up(v*v/2) for v,p in caps[1:]),round_unit)+F(9,120000)
    new5,new7 = a*c-c*c/2,b*c-c*c/2
    assert 0<c<F(1,5) and a*b/5<=new5+new7
    assert all(new5+v*v/2 >= a*v and new7+v*v/2 >= b*v for v,p in caps[2:])
    discount = price5+b*b/2-new5-new7
    assert discount>0 and 0<dual<1
    cases = {}
    for name,rho,usable,k in (
        ("three_shared_without_3",F(3,5),F(1),2),
        ("two_shared_without_3",F(3,5),F(1),1),
        ("two_shared_without_effective_9",F(9,11),F(2,3),1),
        ("control_disjoint_3_9",F(1),F(2,3),1),
    ):
        cases[name] = (1-full+(1-rho)*saving-k*dual*(1+rho*usable))/(1-k*dual)
    # At most one root can own the earliest onset for 35. Upper-bound both
    # undeleted digits, then discount one of their ambient tail allowances.
    basic = 1-full-F(5,3)*dual
    cases["bad_5_15_or_45_head"] = (basic+F(8,135)+discount/4)/(1-dual)
    assert basic+F(8,135)<0<cases["bad_5_15_or_45_head"]
    return {"background_backward":str(full),"saving":str(saving),"dual":str(dual),
            "discount_without_35":str(discount),"controls_crt":controls(),
            "density_by_head":{key:{"lower":str(v),"floor_ppm":(v*10**6).__floor__()}
                               for key,v in cases.items()}}


if __name__=="__main__":
    path = Path("C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/outputs/check_s13_forward_interval.py")
    assert sha256(path.read_bytes()).hexdigest()=="9a64ab9a19c3a7e78d2e019239357735b5bd33acad128a9a1148cd4e09578b70"
    print(json.dumps(check(runpy.run_path(str(path))),sort_keys=True))
