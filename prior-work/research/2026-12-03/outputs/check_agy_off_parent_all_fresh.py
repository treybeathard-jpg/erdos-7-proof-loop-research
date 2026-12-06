"""Directed coupled core/fresh DLLY comparison for an interleaved core."""

from fractions import Fraction as F
from math import factorial, lcm
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
FRESH = run_path(str(HERE/'check_agy_terminal_large_fresh.py'))
PRIMES = FRESH['PRIMES']
UNIT = 10**24
FACTOR = 24
CORE = (3,5,7,11,13,17,23,19,29)
AUX = frozenset((3,5,23,29))
CORE_DELTAS = (F(0),F(0),F(1,6),F(3,10),F(5,12),F(7,16),F(1,3),F(4,9),F(5,9))
FIRST_FRESH = 31
COUPLED_END = 20000
SCALAR_END = 1200000
CROSSING_CUTOFF = 10000000


def up(n,d):
    return -(-n//d)


def adjustment(n, grade, den, a, b, lo_B, hi_B):
    # All quantities passed in lo_B and hi_B are already in UNIT multiples.
    height = den - grade*n + 1
    num = b*height - den*(b-a)
    if num <= 0:
        return 0, 0
    denom = (b-a)*height
    lo = min(max(0,lo_B),UNIT*(b-a)//b)
    hi = min(max(0,hi_B),up(UNIT*(b-a),b))
    return lo*num//denom, up(hi*num,denom)


def geom(stage, p, delta, grade):
    alo,ahi,blo,bhi,lo,hi = stage
    H = len(lo)-1
    den = p-2
    x,y = delta.as_integer_ratio()
    cd = y-x
    assert F(p-1,p*den) <= 1-delta
    first = F(p-1,p*den)
    q = [first*F(p-1,p**(d-1)) for d in range(2,FACTOR+1)]
    omitted=first/p**(FACTOR-1)
    assert sum(q)+omitted==first
    wden=lcm(den,first.denominator,omitted.denominator,*(w.denominator for w in q))
    w0=int(first*wden)
    qweights=[int(w*wden) for w in q]
    omit=int(omitted*wden)
    accum_lo=[omit*min(lo)]*(H+1)
    accum_hi=[omit*max(hi)]*(H+1)
    for d,w in enumerate(qweights,2):
        for n in range(1,H//d+1):
            accum_lo[n]+=w*lo[d*n]
            accum_hi[n]+=w*hi[d*n]
    cut=y+den*x
    area_den=den*cd
    mix_den=wden*cd
    stay=mix_den-y*w0
    assert stay>=0
    next_lo=[0]*(H+1)
    next_hi=[0]*(H+1)
    for n in range(1,H+1):
        lower=(stay*lo[n]+y*accum_lo[n])//mix_den
        upper=up(stay*hi[n]+y*accum_hi[n],mix_den)
        put=cut-y*grade*n
        if put>0:
            B_lo=((wden//den)*alo*n-w0*hi[n]+accum_lo[n])//wden
            B_hi=up((wden//den)*ahi*n-w0*lo[n]+accum_hi[n],wden)
            gain_lo,gain_hi=adjustment(n,grade,den,x,y,B_lo,B_hi)
            lower+=UNIT*put//area_den-gain_hi
            upper+=up(UNIT*put,area_den)-gain_lo
        next_lo[n],next_hi[n]=lower,upper
    slope_lo=((area_den+y)*alo+UNIT*y*grade)//area_den
    slope_hi=up((area_den+y)*ahi+UNIT*y*grade,area_den)
    return (slope_lo,slope_hi,blo-(up(UNIT*cut,area_den)),bhi-UNIT*cut//area_den,
            next_lo,next_hi)


def donor(lower_count, higher_count, p, delta, grade):
    alo,ahi,blo,bhi,lo,hi=lower_count
    clo,chi,dlo,dhi,other_lo,other_hi=higher_count
    H=len(lo)-1
    den=p-1
    x,y=delta.as_integer_ratio()
    mixden=den*(y-x)
    assert mixden>=y
    stay=mixden-y
    cut=y+den*x
    next_lo=[0]*(H+1)
    next_hi=[0]*(H+1)
    for n in range(1,H+1):
        lower=(stay*lo[n]+y*other_lo[n])//mixden
        upper=up(stay*hi[n]+y*other_hi[n],mixden)
        put=cut-y*n*grade
        if put>0:
            lower_B=((clo-ahi)*n+dlo-bhi+other_lo[n]-hi[n])//den
            upper_B=up((chi-alo)*n+dhi-blo+other_hi[n]-lo[n],den)
            gain_lo,gain_hi=adjustment(n,grade,den,x,y,lower_B,upper_B)
            lower+=UNIT*put//mixden-gain_hi
            upper+=up(UNIT*put,mixden)-gain_lo
        next_lo[n],next_hi[n]=lower,upper
    A0=(stay*alo+y*clo+UNIT*y*grade)//mixden
    A1=up(stay*ahi+y*chi+UNIT*y*grade,mixden)
    B0=(stay*blo+y*dlo-UNIT*cut)//mixden
    B1=up(stay*bhi+y*dhi-UNIT*cut,mixden)
    return A0,A1,B0,B1,next_lo,next_hi


def coupled(schedule):
    primes=[p for p in PRIMES(COUPLED_END) if p>=FIRST_FRESH]
    fresh=[(p,schedule.get(p,F(1,2))) for p in primes]
    largest=max(int(1+(p-2)*delta)+1 for p,delta in fresh)
    assert largest>32
    zero=[0]*(largest+1)
    state=(0,0,0,0,zero,zero)
    for p,delta in reversed(fresh):
        state=geom(state,p,delta,1)
    states=[state]*(len(CORE)-len(AUX)+1)
    for p,delta in reversed(tuple(zip(CORE,CORE_DELTAS))):
        if p in AUX:
            states=[geom(v,p,delta,2**j) for j,v in enumerate(states)]
        else:
            states=[donor(a,b,p,delta,2**j) for j,(a,b) in enumerate(zip(states,states[1:]))]
    a,b,c,d,lo,hi=states[0]
    return F(a+c+lo[1],UNIT),F(b+d+hi[1],UNIT)


def crossing_tail(schedule, cutoff, gamma):
    """All admissible crossing labels are allowed above cutoff."""
    scale=10**26
    donor=F(1)
    for p,delta in zip(CORE,CORE_DELTAS):
        if p not in AUX:
            donor*=1+F(7,p-1)/(1-delta)
    initial=donor
    for p in AUX:
        initial*=1+gamma[p]*F(p-2,p-1)*FRESH['CUBE'](p)
    cube=up(scale*initial.numerator,initial.denominator)
    primes=PRIMES(cutoff)
    for p in primes:
        if p<FIRST_FRESH:
            continue
        delta=schedule.get(p,F(1,2))
        f=1+FRESH['CUBE'](p)/(1-delta)
        cube=up(cube*f.numerator,f.denominator)
    b=len(primes)-1
    e_upper=F(271829,100000)
    assert sum(F(1,factorial(k)) for k in range(11))+F(12,11*factorial(11))<e_upper
    units=40
    while e_upper**(units+1)<b**5:
        units+=1
    assert e_upper**units<b**5
    log_b=F(units,5)
    # Growth beyond the cutoff is 14+(38*p-26)/((p-2)*(p-1))
    # when expressed as the coefficient of 1/(p-1).
    assert (cutoff-1)*cutoff>380000*(cutoff+1)
    beta=F(140001,10000)
    factor=F(32,27)*F(cutoff,cutoff-1)**3/(b*b*log_b**2*(2*log_b-beta+3))
    return F(up(cube*factor.numerator,factor.denominator),scale)


if __name__=='__main__':
    data=json.loads((HERE/'agy-off-parent-fresh31-schedule.json').read_text(encoding='utf-8'))
    schedule={int(p):F(c,100) for p,c in data.items()}
    low,upper=coupled(schedule)
    assert upper==F(248950268126741187629209,250000000000000000000000)
    print('Coupled finite prefix enclosure:',low,upper,float(low),float(upper),flush=True)
    density={p:F(p-1,p-2)/(1-d) for p,d in zip(CORE,CORE_DELTAS) if p in AUX}
    assert density == {3:F(2),5:F(4,3),23:F(11,7),29:F(7,3)}
    finite,tail=FRESH['replay'](FIRST_FRESH,SCALAR_END,schedule,density=density,charge_after=COUPLED_END)
    assert finite+tail==F(277755953421407200416607,10**26)
    print('Late scalar and infinite tail, upper:',finite,tail,float(finite+tail),flush=True)
    result=upper+finite+tail
    print('Core and all fresh, upper:',result,float(result),flush=True)
    assert result < 1
    crossing=crossing_tail(schedule,CROSSING_CUTOFF,density)
    assert crossing==F(122384355223146189031337,10**26)
    localised=result+crossing
    print('Extra unrestricted crossing tail:',crossing,float(crossing),flush=True)
    print('Localised crossing upper:',localised,float(localised),flush=True)
    assert localised < 1
