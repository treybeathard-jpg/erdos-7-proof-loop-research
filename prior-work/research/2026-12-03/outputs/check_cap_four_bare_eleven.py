"""Exact necessary bare-11 multiplicity for a cap-four odd seed."""
from bisect import bisect_right
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path
from sys import argv
outputs=Path(__file__).resolve().parent
base=run_path(str(outputs/'check_cap_three_septenary_seed.py'))
sieve=base['BASE']['sieve']
CUTS=(17,37,73,149,293,587,1171,2341,4679,9371,18743,37483,74959)
UNIT=10**22

def ceil(a,b):
    return -(-a//b)

def scaled(x):
    return ceil(UNIT*x.numerator,x.denominator)

def schedule(p):
    raw=4*((1<<bisect_right(CUTS,p))-1)
    return F(7,20) if p>151 else min(F(1,2),F(17*raw,20*(p-5)))


def three_class_schedule(p):
    return F(7,20) if p > 73 else schedule(p)

def factors(g):
    start=[1-g/11]+[g*F(10,11**d) for d in range(2,21)]
    return start

def scalar(first,limit,g,finite_only,thresholds=schedule):
    ps=sieve(limit)
    stages=[(p,thresholds(p)) for p in ps if p>=first]
    cutoff=max(1+(p-5)*delta/4 for p,delta in stages)
    init={d:m for d,m in enumerate(factors(g),1) if m}
    possible=set(init)
    for q in (2,3,5,7):
        fresh=set()
        for n in possible:
            while n<cutoff:
                fresh.add(n);n*=q
        possible=fresh
    possible=sorted(possible)
    index={n:i for i,n in enumerate(possible)}
    maps=[[index[d*n] for n in possible if d*n<cutoff] for d in range(2,9)]
    state=[scaled(init.get(n,F(0))) for n in possible]
    dropped=scaled(1-sum(init.values()))
    mean=scaled(1+g/10)
    cube=scaled(1+g*F(826,1000))
    total=0
    for p,delta in stages:
        d=p-5
        x,y=delta.as_integer_ratio()
        cut=4*y+d*x
        put=cut*dropped
        for n,m in zip(possible,state):
            if 4*y*n>=cut:break
            put+=(cut-4*y*n)*m
        total+=ceil(4*y*mean-cut*UNIT+put,d*(y-x))
        first_mass=F(y*(p-1),(y-x)*p*d)
        probs=[1-first_mass]+[first_mass*F(p-1,p**(j-1)) for j in range(2,9)]
        dropped+=scaled(1-sum(probs))
        denom=lcm(*(p.denominator for p in probs))
        weights=[int(denom*w) for w in probs]
        moved=[weights[0]*v for v in state]
        for w,out in zip(weights[1:],maps):
            for v,i in zip(state,out):
                moved[i]+=w*v
        state=[ceil(v,denom) for v in moved]
        mean=ceil(mean*((y-x)*d+y),(y-x)*d)
        f=1+F(y*(p-1),y-x)/d*F(7*p*p-2*p+1,(p-1)**3)
        cube=ceil(cube*f.numerator,f.denominator)
    if finite_only:return F(total,UNIT)
    b=len(ps)-1
    ell=8
    while 11**(ell+1)<b*4**(ell+1):ell+=1
    assert 11**ell<b*4**ell
    assert 14*(limit+1)**2<15*(limit-4)*limit
    coef=F(2048,27)*F(limit,limit-4)**3/(b*b*ell**2*(2*ell-12))
    tail=ceil(cube*coef.numerator,coef.denominator)
    return F(total+tail,UNIT)

if __name__=='__main__':
    assert not argv[1:]
    gamma = F(55,43)
    bound = scalar(13,120000,gamma,False,thresholds=three_class_schedule)
    assert bound == F(10838257047549775956731,10**22)
    helper = run_path(str(outputs/'check_seven_free_joint_discount.py'))
    future = helper['backward'](three_class_schedule,12000,3000,multiplicity=4,first_prime=13)
    saving = helper['forward'](*future,(1,),None,quinary_probabilities=factors(gamma))
    assert saving == F(461223975063006473697,5000000000000000000000)
    final = bound-saving
    assert final == F(9915809097423763009337,10**22) < 1
    print("At most two bare 11 classes:", final, float(final))
