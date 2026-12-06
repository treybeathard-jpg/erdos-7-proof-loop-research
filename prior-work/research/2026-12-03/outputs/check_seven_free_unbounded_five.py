"""Exact unrestricted-v5 exterior comparison and same-schedule lower discount."""

import json
from pathlib import Path
import sys
from fractions import Fraction as F
from math import isqrt, lcm


UNIT = 10**27
STAGE11_TO97 = (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17,
                23, 23, 23, 23)


def upper(value, divisor):
    return -(-value // divisor)


def primes_up_to(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p, live in enumerate(sieve) if live]


def cap_mass(p):
    # Unconditioned-inflation survival cap at the first positive p-depth.
    return F(p-1, p*(p-2))


def cut_law(p, c, maximum):
    first = c * cap_mass(p)
    assert first <= 1
    return [F(1)-first] + [first * F(p-1, p**(d-1)) for d in range(2, maximum+1)]


def moment_increment(p):
    # sum_{e>=1} ((e+1)^3 - e^3) (p-1)/(p-2) p^(-e)
    r = F(1, p)
    return F(p-1, p-2)*(7*r-2*r*r+r*r*r)/(1-r)**3


def scalar_comparison(caps3, limit, density5):
    all_primes = primes_up_to(limit)
    ps = [p for p in all_primes if p >= 11]
    schedule = exterior_schedule(ps)
    assert max(schedule) <= F(1,2)
    max_put = max(1+(p-2)*delta for p, delta in zip(ps, schedule))
    smooth = {1}
    for prime in (2,3,5,7):
        enlarged = set()
        for n in smooth:
            while n < max_put:
                enlarged.add(n)
                n *= prime
        smooth = enlarged
    values = sorted(smooth)
    index = {n:i for i,n in enumerate(values)}
    maps = [[index[d*n] for n in values if d*n < max_put] for d in range(2,9)]

    # Let Y <= X be the restarted product. On a discarded large factor,
    # restart the whole product at 1. Thus its put always upper bounds X's.
    a,b,c3 = caps3
    law3 = (1-a,a-b,b-c3,c3)
    r = F(1, 5)
    # Reset initial tail products to one for the put; keep full moments.
    law5 = [1-density5*r] + [density5*(1-r)*r**(d-1) for d in range(2,9)]
    mean5 = 1+density5*r/(1-r)
    cube5 = 1+density5*(7*r-2*r*r+r*r*r)/(1-r)**3
    raw = [F(1)-sum(law5)] + [F(0)]*(len(values)-1)
    for i, m3 in enumerate(law3,1):
        for j, m5 in enumerate(law5,1):
            raw[index[i*j]] += m3*m5
    state = [upper(UNIT*x.numerator,x.denominator) for x in raw]
    mean = (1+sum(caps3))*mean5
    mean = upper(mean.numerator*UNIT,mean.denominator)
    cube = sum(d**3*m for d,m in enumerate(law3,1))*cube5
    cube = upper(cube.numerator*UNIT,cube.denominator)

    loss = 0
    for p, delta in zip(ps, schedule):
        x,y = delta.numerator,delta.denominator
        num_cut = y+(p-2)*x
        put_numerator = 0
        for n,m in zip(values,state):
            if n*y >= num_cut:
                break
            put_numerator += (num_cut-n*y)*m
        loss += upper(y*mean-num_cut*UNIT+put_numerator, (p-2)*(y-x))

        c = F(y,y-x)
        geometric = cut_law(p,c,8)
        reset = 1-sum(geometric)
        den = lcm(*(t.denominator for t in geometric),reset.denominator)
        probs = [t.numerator*(den//t.denominator) for t in geometric]
        new = [m*probs[0] for m in state]
        new[0] += UNIT*reset.numerator*(den//reset.denominator)
        for inds,weight in zip(maps,probs[1:]):
            for m,k in zip(state,inds):
                new[k] += m*weight
        state = [upper(m,den) for m in new]
        f = 1+c/(p-2)
        mean = upper(mean*f.numerator,f.denominator)
        f = 1+c*moment_increment(p)
        cube = upper(cube*f.numerator,f.denominator)

    b = len(all_primes)-1
    log_bound = 8
    while 11**(log_bound+1) < b*4**(log_bound+1):
        log_bound += 1
    assert 11**log_bound < b*4**log_bound  # e < 11/4 and log(b) > log_bound
    assert 14*(limit+1)**2 < 15*(limit-1)*limit
    # For p>LIMIT and delta=1/2, third-moment growth is bounded by
    # 1+15/(p-1). DLLY Lemma 2.10 with L=8, beta=15 then bounds the tail.
    cubic = F(32,27)
    coefficient = cubic*F(limit,limit-1)**3 / (b*b*log_bound**2*(2*log_bound-15+3))
    tail = upper(cube*coefficient.numerator,coefficient.denominator)
    return F(loss, UNIT), F(tail, UNIT), len(all_primes), log_bound



INPUTS = json.loads(Path(__file__).with_name("seven-free-unbounded-five-inputs.json").read_text(encoding="utf-8"))
EARLY_OVERRIDE = {int(p):F(v) for p,v in INPUTS["early_overrides"].items()}
BINS = [(a,b,F(v)) for a,b,v in INPUTS["threshold_bins"]]


def exterior_schedule(primes):
    base = dict(zip((p for p in primes if p <= 97), STAGE11_TO97, strict=True))
    result = []
    for p in primes:
        default = F(base[p],p-2) if p <= 97 else F(31,100) if p <= 3000 else F(89,200) if p <= 60_000 else F(1,2)
        delta = EARLY_OVERRIDE.get(p,default)
        result.append(next((v for a,b,v in BINS if a < p <= b),delta))
    return result



JOINT_UNIT=10**23


def down(z):
    return z.numerator//z.denominator


def integer_coefficients(seq):
    den=lcm(*(f.denominator for f in seq))
    return den,[f.numerator*(den//f.denominator) for f in seq]


def finite_discounts(future, end):
    ps=[p for p in primes_up_to(future) if p>=11]
    schedule=exterior_schedule(ps)
    cuts=[1+(p-2)*t for p,t in zip(ps,schedule)]
    H=int(max(cuts))+1
    h=int(max(cut for p,cut in zip(ps,cuts) if p<=end))+1
    low=[0]*(H+1)
    high=low.copy()
    slope=0
    result={}
    for p,delta,cut in zip(reversed(ps),reversed(schedule),reversed(cuts)):
        c=1/(1-delta)
        first=cap_mass(p)
        base=[first*F(p-1,p**(d-1)) for d in range(2,17)]
        if p<=end:
            drops={}
            pref=[(0,F(0))]*(h+1)
            den, coeff=integer_coefficients([first,F(1,p-2),*base])
            for n in range(1,h+1):
                a=F(n-1,p-2)
                k=1/(1-min(a,delta))
                pref[n]=(n,k)
                if n>=cut:
                    continue
                put_diff=sum(coef*low[n*d] for d,coef in enumerate(coeff[2:],2) if n*d<=H)
                b=max(0,(coeff[1]*slope*n-coeff[0]*high[n]+put_diff)//den)
                drops[n]=down((c-k)*min(F(b),JOINT_UNIT/c))
            result[p]=(drops,pref,1-c*first,base)

        q=[1-c*first,*[c*x for x in base],c*first/p**15]
        assert sum(q)==1
        den,coeff=integer_coefficients(q)
        # A cutoff beyond H gives zero put. On discarded large factors bound
        # the upper put by its value at zero and lower put by zero.
        lo_sum=[coeff[0]*x for x in low]
        hi_sum=[coeff[0]*x+coeff[-1]*high[0] for x in high]
        for d,w in enumerate(coeff[1:-1],2):
            for n in range(H//d+1):
                lo_sum[n]+=w*low[n*d]
                hi_sum[n]+=w*high[n*d]
        cut_num,cut_den=cut.as_integer_ratio()
        step_den=(p-2)*(delta.denominator-delta.numerator)*cut_den
        step_num=JOINT_UNIT*delta.denominator
        low=[a//den+max(0,cut_num-n*cut_den)*step_num//step_den for n,a in enumerate(lo_sum)]
        high=[upper(a,den)+upper(max(0,cut_num-n*cut_den)*step_num,step_den) for n,a in enumerate(hi_sum)]
        slope=down((1+c/(p-2))*slope+JOINT_UNIT*c/(p-2))
    return h,result


def lower_discount(caps, h, result, density5):
    chain3=[F(1),*caps,F(0)]
    # All initial products above h are discarded from the positive lower kernel.
    chain5=[F(1)] + [density5/F(5**i) for i in range(1,h+1)]
    mass = [F(0) for _ in range(h+1)]
    for i,(a,b) in enumerate(zip(chain3,chain3[1:]),1):
        for j,(c,d) in enumerate(zip(chain5,chain5[1:]),1):
            if i*j <= h: mass[i*j]+=(a-b)*(c-d)
    state=[down(JOINT_UNIT*m) for m in mass]
    accumulated=0
    for p in sorted(result):
        drops,pref,stay,base=result[p]
        accumulated+=sum(state[n]*f for n,f in drops.items())//JOINT_UNIT
        nxt=[down(stay*m) for m in state]
        for n,k in pref[1:]:
            if state[n]:
                for d,w in enumerate(base,2):
                    if n*d>h:
                        break
                    nxt[n*d]+=down(state[n]*k*w)
        state=nxt
    return F(accumulated,JOINT_UNIT)



if __name__ == "__main__":
    if sys.argv[1:] == ["--head-prerequisites"]:
        h, discounts = finite_discounts(INPUTS["joint_future"],INPUTS["joint_end"])
        density = F(4,3)
        cases = (("45 avoidable", (F(1,2),F(1,4),F(1,8)), F(9,40)),
                 ("15 absent or in the short branch", (F(9,14),F(3,14),F(1,14)), F(13,42)-F(2,35)))
        for name,caps3,head in cases:
            finite,tail,_,_ = scalar_comparison(caps3,INPUTS["exterior_cutoff"],density)
            bound = finite+tail+head-lower_discount(caps3,h,discounts,density)
            print(name, bound, float(bound), flush=True)
            assert bound < 1
        raise SystemExit(0)
    caps3 = (F(9,14), F(3,14), F(1,14))
    density = F(INPUTS["quinary_density"])
    assert density == F(20,11)
    assert INPUTS["head_put_retention"] == 8 and INPUTS["head_put_tail_reset"] == 1
    head = (1-density*F(7,20))/14 + sum(caps3)*density/20
    assert head == F(INPUTS["head_bound"]) == F(17,154)
    finite,tail,j,log_bound = scalar_comparison(caps3, INPUTS["exterior_cutoff"], density)
    assert finite == F(91245647479904000386956879, 100000000000000000000000000)
    assert tail == F(3974251199019075838671029, 1000000000000000000000000000)
    print("Finite sum and infinite tail upper bounds:",finite,tail,flush=True)
    h, discounts = finite_discounts(INPUTS["joint_future"],INPUTS["joint_end"])
    improvement = lower_discount(caps3,h,discounts,density)
    assert improvement == F(2750215382147629028771,100000000000000000000000)
    bound = head + finite + tail - improvement
    assert bound == F(76947500057596874785380796063,77000000000000000000000000000) < 1
    print("Lower joint saving on the same schedule:",improvement)
    print("Conditional seven-free upper bound:",bound,float(bound))
