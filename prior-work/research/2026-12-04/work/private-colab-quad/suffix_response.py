"""Build a directed reusable scalar response and refine one private frontier."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from math import ceil, floor, prod
from pathlib import Path
import platform
import runpy
import subprocess

ROOT = Path(__file__).resolve().parent
MODULE = runpy.run_path(str(ROOT/"optimize_frontier.py"))
CORE = MODULE["SOURCE"]
P = MODULE["PRIMES"]
PROFILE = MODULE["PROFILE"]
SCALE = 10**16
MOMENT = 10**22
FRONTIER = "81354d3f4604535324a5b8dda9a977a1f8d7536a3c91741a7d32785caa8db098"


def probabilities(p, f, gamma, delta, cutoff):
    c = 1/(1-delta)
    tail = [F(1),c*f]+[c*gamma/p**k for k in range(2,cutoff)]
    probabilities = [a-b for a,b in zip(tail,tail[1:])]+tail[-1:]
    assert min(probabilities) >= 0 and sum(probabilities) == 1
    return probabilities


def integer_up(values, scale):
    return tuple(ceil(x*scale) for x in values)


def compile_put(binary, primes, stages, rb):
    later=[(p,d) for p,d in stages if p>=23]
    boundary=ceil(max(1 + d * (p-5)/4 for p,d in later if p>16000))
    states={1}
    for p in primes:
        if p>19:
            break
        spread=set()
        for n in states:
            while n<boundary:
                spread.add(n)
                n*=p
        states=spread
    positions=sorted(states)
    ab,bs,mean,cubic=0,0,MOMENT,MOMENT
    matrix=[]
    for p,delta in later:
        c=1/(1-delta)
        f,gamma=CORE["ordinary"](p)
        w=F(1,p-5)
        slope, intercept=c*4*w,c*(4*w+delta)
        if p>16000:
            ab+=ceil(slope*mean)
            bs+=floor(intercept*MOMENT)
            a,b=ceil(intercept*SCALE),floor(slope*SCALE)
        else:
            a,b=0,0
        weights=integer_up(probabilities(p,f,gamma,delta,9),SCALE)
        matrix.append(" ".join(map(str,(a,b,*weights))))
        mean=ceil(mean*(1+c*w))
        cubic=ceil(cubic*(1+c*(CORE["cube"](p,(f,gamma))-1)))
    components=[f"{len(positions)} {len(matrix)} {boundary}"," ".join(map(str,positions)),*reversed(matrix)]
    matrix_path=ROOT/"suffix-response.in"
    matrix_path.write_text("\n".join(components)+"\n",encoding="ascii")
    output_path=ROOT/"suffix-response.tsv"
    with matrix_path.open("rb") as input_file, output_path.open("wb") as output_file:
        subprocess.run([str(binary)],stdin=input_file,stdout=output_file,check=True,timeout=150)
    values=dict(tuple(map(int,row.split())) for row in output_path.read_text(encoding="ascii").splitlines())
    assert sorted(values)==positions
    rank=len(primes)-1
    ell=8
    while 11**(ell+1)<rank*4**(ell+1):
        ell+=1
    limit=rb["LIMIT"]
    assert 11**ell<rank*4**ell and 14*(limit+1)**2<15*(limit-4)*limit
    factor=F(2048,27)*F(limit,limit-4)**3/(rank**2*ell**2*(2*ell-12))
    final=(F(ab,MOMENT),F(bs,MOMENT),F(cubic,MOMENT)*factor)
    return values,boundary,final


def toy_control(binary):
    first=[F(1,2),F(1,2)]+[F(0)]*7
    second=[F(1,3),F(0),F(2,3)]+[F(0)]*6
    stages=[(F(2),F(1,4),first),(F(1),F(1,3),second)]
    params=["7 2 8","1 2 3 4 5 6 7"]
    for a,b,weights in reversed(stages):
        params.append(" ".join(map(str,(ceil(a*SCALE),floor(b*SCALE),*integer_up(weights,SCALE)))))
    tool=subprocess.run([str(binary)],input="\n".join(params)+"\n",text=True,capture_output=True,check=True)
    records=tool.stdout.splitlines()
    assert len(records)==7
    for row in records:
        n,out=map(int,row.split())
        a,b,weights=stages[1]
        expected=max(F(0),2-F(n,4))+sum(m*max(F(0),a-b*n*d) for d,m in enumerate(first,1))
        assert 0<=F(out,SCALE)-expected<F(1,10**12)


def run():
    old=MODULE["load"]("frontier-result.json",FRONTIER)
    binary=ROOT/"suffix_put"
    command=["g++","-O3","-std=c++17","-Wall","-Wextra",str(ROOT/"suffix_put.cpp"),"-o",str(binary)]
    subprocess.run(command,check=True,timeout=90)
    toy_control(binary)
    rb, primes, stages, frozen, late=CORE["setup"]()
    values,boundary,(a,b,cubic)=compile_put(binary,primes,stages,rb)
    print("Suffix response complete",len(values),"states",flush=True)
    reached=[{1}]
    for _ in P:
        reached.append({n*d for n in reached[-1] for d in range(1,21) if n*d<boundary})
    assert reached[-1] <= values.keys()

    @cache
    def put(i, later_caps, later_delta):
        if i==4:
            return values
        previous=put(i+1,later_caps[1:],later_delta[1:])
        weights=integer_up(probabilities(P[i],*later_caps[0],later_delta[0],20),SCALE)
        # The upper of the weighted sum uses only nonnegative payoffs and masses.
        return {n:(sum(w*previous.get(n*d,0) for d,w in enumerate(weights,1))+SCALE-1)//SCALE
                for n in reached[i]}

    @cache
    def prefix_tail(pairs,deltas):
        if not pairs:
            return late
        p=P[4-len(pairs)]
        previous=prefix_tail(pairs[1:],deltas[1:])
        return rb["stage"](previous,p,deltas[0],*pairs[0])[0]

    def score(caps,deltas):
        state=prefix_tail(caps[1:],deltas[1:])
        table,slope,intercept=(state[k] for k in ("upper","high_slope","high_intercept"))
        f,gamma=caps[0]
        prefix=F(rb["ceil"]((1-f)*table[1]+rb["positive"](table,slope,intercept,1,11,f,gamma)),MOMENT)
        data=[MODULE["moments"](p,k,d) for p,k,d in zip(P,caps,deltas)]
        t=F(put(0,caps,deltas)[1],SCALE)
        finite=a*prod(stops[0] for stops,_ in data)-b+t
        tail=cubic*prod(third for _,third in data)
        assert finite>0 and tail>0
        return prefix+finite+tail,(prefix,finite,tail,t)

    seed_caps=tuple(tuple(map(F,c)) for c in old["caps"])
    seed_delta=tuple(map(F,old["thresholds"]))
    seed,seed_components=score(seed_caps,seed_delta)
    assert abs(F(old["direct_bound"])-seed)<F(1,1000)
    best,best_parts,best_caps,best_delta=seed,seed_components,seed_caps,seed_delta
    tried=set()
    print("Same-law reference",str(seed),flush=True)

    def consider(c,d):
        nonlocal best,best_parts,best_caps,best_delta
        if (c,d) in tried:
            return
        tried.add((c,d))
        value,parts=score(c,d)
        if value<best:
            best,best_parts,best_caps,best_delta=value,parts,c,d
            print("Improved suffix exact",str(best),flush=True)

    for axis in (3,2,1,0,3):
        p=P[axis]
        shape=PROFILE[axis]
        start=best_caps
        base=best_delta
        f,_=start[axis]
        lo,hi=F(1,p-4),CORE["ordinary"](p)[0]
        nearby={f+F(i,1120)*(hi-lo) for i in range(-36,37,3)}
        candidates={(x,CORE["scale"](p,shape,x)) for x in nearby if lo<=x<=hi}
        candidates |= {start[axis]}
        for pair in sorted(candidates):
            deltas={base[axis]}
            if axis==3:
                u,gamma=pair
                deltas |= {4*(u+gamma/p**2),4*(u+gamma/(p*(p-1)))}
                deltas |= {base[axis]+F(k,2240) for k in (-8,-4,-2,2,4,8)}
            for delta in sorted(d for d in deltas if 0<=d<=F(1,2)):
                consider(start[:axis]+(pair,)+start[axis+1:],base[:axis]+(delta,)+base[axis+1:])
    result={"system":platform.system(),"driver_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
            "cpp_sha256":sha256((ROOT/"suffix_put.cpp").read_bytes()).hexdigest(),"compile_command":command,
            "put_table_sha256":sha256((ROOT/"suffix-response.tsv").read_bytes()).hexdigest(),
            "stage_matrix_sha256":sha256((ROOT/"suffix-response.in").read_bytes()).hexdigest(),
            "source_frontier_sha256":FRONTIER,"profile":PROFILE,"boundary":boundary,"states":len(values),
            "trial_count":len(tried),"seed_bound":str(seed),"bound":str(best),"strict":best<1,
            "components":tuple(map(str,best_parts)),"response_coefficients":tuple(map(str,(a,b,cubic))),
            "caps":[tuple(map(str,x)) for x in best_caps],"thresholds":tuple(map(str,best_delta))}
    path=ROOT/"suffix-optimized-result.json"
    path.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("Suffix-result SHA256",sha256(path.read_bytes()).hexdigest(),flush=True)


if __name__ == "__main__":
    run()
