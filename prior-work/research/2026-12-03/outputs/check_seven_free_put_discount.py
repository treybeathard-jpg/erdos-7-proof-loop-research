"""Directed-integer DLLY joint discount on the finite head at height (3,3)."""

from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path


BASE=run_path(str(Path(__file__).with_name('check_seven_free_small_exponents.py')))
STAGE11_TO97=BASE['STAGE11_TO97']
cap_mass=BASE['cap_mass']
primes_up_to=BASE['primes_up_to']
upper=BASE['upper']


UNIT=10**23
FUTURE=6000
END=1259


def down(z):
    return z.numerator//z.denominator


def integer_coefficients(seq):
    den=lcm(*(f.denominator for f in seq))
    return den,[f.numerator*(den//f.denominator) for f in seq]


def finite_discounts(overrides=None, future=FUTURE, end=END):
    ps=[p for p in primes_up_to(future) if p>=11]
    early=dict(zip((p for p in ps if p<=97),STAGE11_TO97,strict=True))
    schedule=[F(early[p],p-2) if p<=97 else F(31,100) if p<=3000 else F(89,200) for p in ps]
    if overrides:
        schedule = [overrides.get(p,delta) for p,delta in zip(ps,schedule)]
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
                drops[n]=down((c-k)*min(F(b),UNIT/c))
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
        step_num=UNIT*delta.denominator
        low=[a//den+max(0,cut_num-n*cut_den)*step_num//step_den for n,a in enumerate(lo_sum)]
        high=[upper(a,den)+upper(max(0,cut_num-n*cut_den)*step_num,step_den) for n,a in enumerate(hi_sum)]
        slope=down((1+c/(p-2))*slope+UNIT*c/(p-2))
    return h,result


def replay(caps, h, result, factor5=F(1), caps5=None, last_tail=F(0)):
    chain3=[F(1),*caps,F(0)]
    caps5 = (factor5*F(25,94),factor5*F(5,94),factor5*F(1,94)) if caps5 is None else caps5
    chain5=[F(1),*caps5,last_tail]
    mass = [F(0) for _ in range(h+1)]
    for i,(a,b) in enumerate(zip(chain3,chain3[1:]),1):
        for j,(c,d) in enumerate(zip(chain5,chain5[1:]),1):
            mass[i*j]+=(a-b)*(c-d)
    state=[down(UNIT*m) for m in mass]
    accumulated=0
    for p in sorted(result):
        drops,pref,stay,base=result[p]
        accumulated+=sum(state[n]*f for n,f in drops.items())//UNIT
        nxt=[down(stay*m) for m in state]
        for n,k in pref[1:]:
            if state[n]:
                for d,w in enumerate(base,2):
                    if n*d>h:
                        break
                    nxt[n*d]+=down(state[n]*k*w)
        state=nxt
    return F(accumulated,UNIT)


if __name__=='__main__':
    h,result=finite_discounts()
    for caps in ((F(1,2),F(1,4),F(1,8)), (F(3,5),F(1,5),F(1,10)),(F(9,14),F(3,14),F(1,14))):
        discount=replay(caps,h,result)
        print(caps,discount,float(discount))
