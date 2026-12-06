"""Private fixed-schedule root-balance comparison for cap-four donors."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from math import lcm
from pathlib import Path
import platform
import runpy
import time


CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
HELPER_SHA = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
UNIT = 10**22
LIMIT = 300_000
PREFIX = 16_000
CASES = (("ordinary_saturated_control",()),("balanced_11_13_17",(11,13,17)),
         ("balanced_11_13_17_19",(11,13,17,19)))


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def ceil(x):
    return -(-x.numerator//x.denominator)


def floor(x):
    return x.numerator//x.denominator


def caps(p, balanced):
    if p in balanced:
        surviving_fraction = 1-F(1,p)-F(4,p*(p-1))
        assert surviving_fraction > 0
        first = F(1,p-4)
        gamma = p*first/surviving_fraction
    else:
        gamma = F(p-1,p-5)
        first = gamma/p
    assert 0 < gamma/p**2 < first < 1
    return first,gamma


def cylinder_sum(p, first, gamma):
    return first+gamma/(p*(p-1))


def cube(p, first, gamma):
    residual = F(7*p*p-2*p+1,(p-1)**3)-F(7,p)
    return 1+7*first+gamma*residual


def affine_at(table, slope, intercept, n):
    return table[n] if n < len(table) else slope*n+intercept


def positive(table,slope,intercept,n,p,first,gamma):
    value2 = affine_at(table,slope,intercept,2*n)
    first_affine = max(3,(len(table)+n-1)//n)
    middle = sum(gamma*F(p-1,p**d)*table[n*d] for d in range(3,first_affine))
    tail = gamma/p**(first_affine-1)
    tail_mean = first_affine+F(1,p-1)
    return (first-gamma/p**2)*value2+middle+tail*(slope*n*tail_mean+intercept)


def stage(state,p,delta,first,gamma):
    high,s,h = state["upper"],state["high_slope"],state["high_intercept"]
    low,sl,hl = state["low"],state["low_slope"],state["low_intercept"]
    boundary = len(high)
    c = 1/(1-delta)
    beta = 1-F(max(0,min(UNIT,low[1])),UNIT)
    W = cylinder_sum(p,first,gamma)
    lowW = first+gamma/p**2
    threshold = UNIT*beta/c
    assert c*first < 1 and 4*(boundary-1)*lowW >= delta

    def continuation(a,split):
        kappa = 1/(1-min(a,delta))
        return max(kappa*split,c*split-(c-kappa)*threshold)

    high_next = [0]*boundary
    for n in range(1,boundary):
        a = 4*(n-1)*W
        difference = positive(high,s,h,n,p,first,gamma)-first*high[n]
        high_next[n] = ceil(high[n]+UNIT*beta*c*max(F(0),a-delta)+continuation(a,difference))
    lower_next = {}
    for n,f in low.items():
        a = 4*(n-1)*lowW
        d2,d3 = (low[k] if k<boundary else sl*k+hl for k in (2*n,3*n))
        difference = (first-gamma/p**2)*d2+gamma/p**2*d3-first*f
        lower_next[n] = floor(f+UNIT*beta*c*max(F(0),a-delta)+continuation(a,difference))
    high_head = UNIT*4*beta*c*W
    low_head = UNIT*4*beta*c*lowW
    return {
        "upper":high_next,"high_slope":ceil(s*(1+c*W)+high_head),
        "high_intercept":ceil(h-high_head-UNIT*beta*c*delta),
        "low":lower_next,"low_slope":floor(sl*(1+c*lowW)+low_head),
        "low_intercept": floor(hl-low_head-UNIT*beta*c*delta),
    },beta


def prefix(late,delta,balanced):
    early = late
    trace = {}
    for p in (19,17,13):
        early,beta = stage(early,p,delta[p],*caps(p,balanced))
        trace[p] = str(beta)
    f,g = caps(11,balanced)
    t,s,a = early["upper"],early["high_slope"],early["high_intercept"]
    return F(ceil((1-f)*t[1]+positive(t,s,a,1,11,f,g)),UNIT),trace


def scalar_suffix(primes,stages,balanced):
    thresholds = {p:1+delta/(4*cylinder_sum(p,*caps(p,balanced))) for p,delta in stages}
    boundary = max(thresholds.values())
    f,g = caps(11,balanced)
    seed = {1:1-f,2:f-g/11**2}
    seed.update({d:g*F(10,11**d) for d in range(3,21)})
    states = {n for n in seed if n<boundary}
    for factor in (2,3,5,7):
        expanded=set()
        for n in states:
            while n<boundary:
                expanded.add(n)
                n*=factor
        states=expanded
    grid=sorted(states)
    index={n:i for i,n in enumerate(grid)}
    moves=[[index[n*d] for n in grid if n*d<boundary] for d in range(2,9)]
    masses=[ceil(seed.get(n,F(0))*UNIT) for n in grid]
    omitted=ceil((1-sum(seed.values()))*UNIT)
    mean=ceil((1+cylinder_sum(11,f,g))*UNIT)
    third=ceil(cube(11,f,g)*UNIT)
    charge=0
    for p,delta in stages:
        f,g=caps(p,balanced)
        W=cylinder_sum(p,f,g)
        c=1/(1-delta)
        w,d=W.as_integer_ratio()
        a,b=delta.as_integer_ratio()
        if p>PREFIX:
            threshold=4*w*b+d*a
            put=threshold*omitted
            for n,mass in zip(grid,masses):
                if 4*w*b*n>=threshold:
                    break
                put+=(threshold-4*w*b*n)*mass
            charge+=ceil(F(4*w*b*mean-threshold*UNIT+put,d*(b-a)))
        law=[1-c*f,c*(f-g/p**2),*(c*g*F(p-1,p**k) for k in range(3,9))]
        assert min(law)>=0
        omitted+=ceil((1-sum(law))*UNIT)
        radix=lcm(*(x.denominator for x in law))
        weights=[int(radix*x) for x in law]
        new=[weights[0]*m for m in masses]
        for k,targets in enumerate(moves,1):
            for m,i in zip(masses,targets):
                new[i]+=weights[k]*m
        masses=[-(-m//radix) for m in new]
        mean=ceil(mean*(1+c*W))
        third=ceil(third*(1+c*(cube(p,f,g)-1)))
    rank=len(primes)-1
    ell=8
    while 11**(ell+1)<rank*4**(ell+1):
        ell+=1
    assert 11**ell<rank*4**ell
    assert 14*(LIMIT+1)**2<15*(LIMIT-4)*LIMIT
    coefficient=F(2048,27)*F(LIMIT,LIMIT-4)**3/(rank**2*ell**2*(2*ell-12))
    return F(charge,UNIT),F(ceil(third*coefficient),UNIT)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--core",type=Path,default=Path("check_s4_saturated_rolling.py"))
    parser.add_argument("--schedule",type=Path,default=Path("s4-k4-late-refined.json"))
    parser.add_argument("--helpers",type=Path,default=Path("check-donor-221-branch-native.py"))
    parser.add_argument("--output",type=Path,default=Path("root-balance-result.json"))
    args=parser.parse_args()
    pin(args.core,CORE_SHA)
    pin(args.helpers,HELPER_SHA)
    frozen=json.loads(pin(args.schedule,SCHEDULE_SHA))
    core=runpy.run_path(str(args.core))
    helpers=runpy.run_path(str(args.helpers))
    primes=core["primes_through"](LIMIT)
    stages=[(p,F(frozen["stages"].get(str(p),frozen["default"]))) for p in primes if p>=13]
    delta=dict(stages)
    assert delta[13]==delta[17]==0 and delta[19]==F(2,7)
    assert F(11,665)>caps(11,(11,))[1]/121
    print("Capturing frozen post-19 continuation.",flush=True)
    late=helpers["capture_tables"](core["centered_backward"],[(p,d) for p,d in stages if 23<=p<=PREFIX])
    records=[]
    for name,balanced in CASES:
        start=time.monotonic()
        upper,betas=prefix(late,delta,balanced)
        finite,tail=scalar_suffix(primes,stages,balanced)
        U=upper+finite+tail
        if not balanced:
            assert upper==F(2562230562167824380043,2500000000000000000000)
            assert finite==F(67779094374704670901,UNIT)
            assert tail==F(27436700386428996043,UNIT)
            assert U==F(2586034510858107796779,2500000000000000000000)
        records.append({
            "case":name,"balanced_axes":balanced,"early_beta":betas,
            "factor_caps":{p:[str(a) for a in caps(p,balanced)] for p in (11,13,17,19)},
            "rolling_prefix":str(upper),"finite_suffix":str(finite),"analytic_tail":str(tail),
            "total":str(U),"approx":float(U),"strict":U<1,
        })
        print(f"{name}: {float(U):.12f}, {time.monotonic()-start:.2f}s",flush=True)
    args.output.write_text(json.dumps({
        "system":platform.system(),"machine":platform.machine(),"python":platform.python_version(),
        "driver_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "core_sha256":CORE_SHA,"schedule_sha256":SCHEDULE_SHA,"helper_sha256":HELPER_SHA,
        "prefix":PREFIX,"finite_scalar_limit":LIMIT,"results":records,
    },indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
