"""Rebuild the old catalogue, replay the new integer witnesses, then check every support sign."""
from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
WORK = HERE.parent


def load(name):
    return json.loads((HERE/name).read_bytes())


def replay_cert(mat,cert,p,q):
    mass,blocks = mat["mass"],mat["blocks"]
    if cert["status"]=="strict":
        w=cert["weights"]
        assert len(w)==len(mass) and all(type(v) is int and v>0 for v in w)
        caps = []
        for _,rows in blocks:
            caps.append(max(sum(x*y for x,y in zip(row,w,strict=True)) for row in rows))
        h = sum(x*y for x,y in zip(mass,w,strict=True))
        for (free,_),val in zip(blocks,caps,strict=True):
            h -= free*val
        n = h+sum(caps)
        assert h>0 and (n,h,p*h-q*n)==(cert["n"],cert["h"],cert["margin"])
        assert p*h-q*n>0
        return Fraction(n,h)
    assert cert["status"]=="barrier"
    lhs=[Fraction(-(p-q)*m) for m in mass]
    for (free,rows),dist in zip(blocks,cert["distributions"],strict=True):
        prob={r:Fraction(v) for r,v in dist}
        assert sum(prob.values())==1 and min(prob.values())>0 and len(prob)==len(dist)
        assert all(0<=r<len(rows) for r in prob)
        for i in range(len(lhs)):
            lhs[i]+=(q+(p-q)*free)*sum(v*rows[r][i] for r,v in prob.items())
    assert min(lhs)==Fraction(cert["column_lower_bound"]) and min(lhs)>=0
    return None


def main():
    job,manifest,certs=load("inputs.json"),load("manifest.json"),load("native.json")["cases"]
    p,q=job["target"]
    assert job["cases"].keys()==manifest.keys()==certs.keys()
    refined={}
    for key,mat in job["cases"].items():
        value = replay_cert(mat,certs[key],p,q)
        case=manifest[key]
        if "geometry" in case:
            assert value is not None
            group = (case["profile"],case["root"],case["axis_pair"])
            refined.setdefault(group,[]).append(value)
    assert len(refined)==4 and sum(map(len,refined.values()))==16
    solver=run_path(str(WORK/"x81-ten-directed/replay_coupled.py"))
    table=solver["nine"]
    original_score=table["get_score"]
    threshold,primes=solver["ten_threshold"]()
    assert threshold==Fraction(p,q)
    old_bad=set()
    accepted=[]
    batches=0
    def track(mass,caps,w,u,root):
        nonlocal batches
        n,h=original_score(mass,caps,w,u,root)
        if w.shape==(1521,9):
            t,r=divmod(batches,2)
            assert root==r+1
            for j,(nn,hh) in enumerate(zip(n,h,strict=True)):
                rat=Fraction(int(nn),int(hh))
                if rat < threshold:
                    accepted.append(rat)
                else:
                    old_bad.add((t,root,j))
            batches+=1
        return n,h
    table["get_score"]=track
    out=StringIO()
    with redirect_stdout(out):
        solver["search"]()
    old=json.loads(out.getvalue())
    assert old==json.loads((WORK/"x81-ten-directed/result_coupled.json").read_bytes())
    assert batches==50 and len(accepted)==76046 and old_bad==set(refined)
    worst=max(max(accepted),max(max(rows) for rows in refined.values()))
    signs=solver["supports"]["record"](worst,primes)
    assert signs["all_positive"] and signs["subsets"]==2048
    print(json.dumps(dict(old_cases=len(accepted),old_worst=str(max(accepted)),
          four_refined_cases={str(case):str(max(vals)) for case,vals in refined.items()},
          refined_geometries=16,worst=str(worst),threshold=str(threshold),
          gap=str(threshold-worst),total_cases=len(accepted)+len(refined),signs=signs,
          scope="Finite strip-sampler coefficient model. Transfer to all odd covers requires its physical and support reductions.",
          coefficient_sha256=sha256((HERE/"inputs.json").read_bytes()).hexdigest()),indent=2))


if __name__=="__main__":
    main()
