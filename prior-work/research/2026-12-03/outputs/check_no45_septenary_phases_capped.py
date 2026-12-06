"""Independent capped-product arithmetic for the common mod-7 mixed phase."""

from fractions import Fraction as F
from math import comb,lcm
from pathlib import Path
from runpy import run_path
import json

ROOT=Path(__file__).resolve().parent
M=run_path(str(ROOT/'check_seven_free_unbounded_five.py'))
J=run_path(str(ROOT/'check_seven_free_put_discount.py'))
U=10**23
CAPS=(F(2),F(4,3),F(42,29))
P=(3,5,7)
H=16
LIMIT=120000


def moments_nonnegative(p,g):
    return (F(1),g/(p-1),g*F(p+1,(p-1)**2),g*F(p*p+4*p+1,(p-1)**3))


def add(a,b):
    return tuple(sum(comb(k,j)*a[j]*b[k-j] for j in range(k+1)) for k in range(4))


def start(capped):
    laws=[[1-g/p]+[g*F(p-1,p**d) for d in range(2,H+1)] for p,g in zip(P,CAPS)]
    if capped:
        for row in laws: row[-1]+=1-sum(row)
    raw={}
    for i, ma in enumerate(laws[0]):
        for j, mb in enumerate(laws[1]):
            for k, mc in enumerate(laws[2]):
                n=1+i+(1+int(i>0))*j+k
                raw[n]=raw.get(n,F(0))+ma*mb*mc
    return raw


def moment_count():
    a,b,c=[moments_nonnegative(p,g) for p,g in zip(P,CAPS)]
    full=add(add((F(1),)*4,b),c)
    full=[(1-CAPS[0]/3)*t for t in full]
    a=(CAPS[0]/3,*a[1:])
    rest=add(add(add((F(1),)*4,a),tuple(2**k*r for k,r in enumerate(b))),c)
    return tuple(x+y for x,y in zip(full,rest))


def scalar(schedule):
    primes=M['primes_up_to'](LIMIT)
    stages=[(p,schedule[p]) for p in primes if p>=11]
    cutoff=max(1+(p-2)*d for p,d in stages)
    raw=start(True)
    vals=set(raw)
    moments=moment_count()
    assert moments[0]==1
    for factor in (2,3,5,7):
        large=set()
        for v in vals:
            while v<cutoff:
                large.add(v);v*=factor
        vals=large
    vals=sorted(vals)
    index={n:i for i,n in enumerate(vals)}
    shifts=[[index[d*n] for n in vals if d*n<cutoff] for d in range(2,9)]
    up=M['upper']

    def ceil(q): return up(q.numerator,q.denominator)

    state=[ceil(U*raw.get(v,F(0))) for v in vals]
    mean=ceil(U*moments[1]);cube=ceil(U*moments[3]);loss=0
    for p,d in stages:
        x,y=d.as_integer_ratio()
        cut=y+(p-2)*x
        put=sum((cut-y*n)*m for n,m in zip(vals,state) if n*y<cut)
        loss+=up(y*mean-cut*U+put,(p-2)*(y-x))
        c=1/(1-d)
        law=M['cut_law'](p,c,8)
        law[-1]+=1-sum(law)
        den=lcm(*(q.denominator for q in law))
        q=[int(w*den) for w in law]
        nxt=[m*q[0] for m in state]
        for w,sh in zip(q[1:],shifts):
            for m,to in zip(state,sh): nxt[to]+=m*w
        state=[up(m,den) for m in nxt]
        mean=ceil(mean*(1+c/(p-2)))
        cube=ceil(cube*(1+c*M['moment_increment'](p)))
    b=len(primes)-1
    assert 68**9<b*25**9 and 14*(LIMIT+1)**2<15*(LIMIT-1)*LIMIT
    tail=F(32,27)*F(LIMIT,LIMIT-1)**3/(b*b*81*6)
    return F(2,9)+F(loss+ceil(tail*cube),U)


def joint(schedule):
    h,rewards=J['finite_discounts'](schedule,future=12000,end=3000)
    unit=J['UNIT']
    floor=J['down']
    init=start(False)
    state=[floor(unit*init.get(n,F(0))) for n in range(h+1)]
    gain=0
    for p in sorted(rewards):
        cuts,kernel,stay,q=rewards[p]
        gain+=sum(state[n]*v for n,v in cuts.items())//unit
        nxt=[floor(m*stay) for m in state]
        for n,k in kernel[1:]:
            if state[n]:
                for d,m in enumerate(q,2):
                    if n*d>h: break
                    nxt[n*d]+=floor(state[n]*k*m)
        state=nxt
    return F(gain,unit)


if __name__=='__main__':
    config=json.loads((ROOT/'seven-free-unbounded-five-inputs.json').read_text(encoding='utf-8'))
    sched={int(p):F(d) for p,d in config['early_overrides'].items()}
    bins=[(a,b,F(d)) for a,b,d in config['threshold_bins']]
    for p in M['primes_up_to'](LIMIT):
        if p>=11 and p not in sched:
            sched[p]=next((d for a,b,d in bins if a<p<=b),F(1,2))
    sched[11]=F(2,9)
    upper=scalar(sched)
    gain=joint(sched)
    assert upper-gain==F(446871036604836109752181,450000000000000000000000)
    assert upper-gain<1
    print('Moments:',moment_count())
    print('Scalar cap:',upper,float(upper),'Joint cap:',gain,float(gain))
    print('Upper:',upper-gain,float(upper-gain))
