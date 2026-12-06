"""Exact finite core comparison for the off-parent terminal question."""

from fractions import Fraction as F
from argparse import ArgumentParser
from math import prod
from pathlib import Path
from runpy import run_path
import json

AUX = frozenset((3, 5, 23, 29))
DONOR = frozenset((7, 11, 13, 17, 19))
ORDER = (3, 5, 7, 11, 13, 17, 29, 23, 19)
DELTAS = (F(0), F(0), F(1, 6), F(3, 10), F(5, 12), F(7, 16), F(7, 27), F(1, 3), F(11, 18))


def core():
    definitions = []
    H = max(int(1 + (p - (2 if p in AUX else 1))*delta) + 1
            for p,delta in zip(ORDER,DELTAS))
    for p,delta in zip(ORDER,DELTAS):
        if p in AUX:
            den = p-2
            first = F(p-1,p*den)
            masses = [first*F(p-1,p**(d-1)) for d in range(2,H+1)]
        else:
            den = p-1
            first = F(1,den)
            masses = [first]
        c = 1/(1-delta)
        assert c*first <= 1 and 0 <= delta < 1
        definitions.append((den, delta, c, first, masses))

    def push(state, stay, moved):
        new = [stay*m for m in state]
        for d, probability in enumerate(moved,2):
            for n in range(1,H//d+1):
                new[n*d] += state[n]*probability(n)
        return new

    state = [F(int(n==1)) for n in range(H+1)]
    mean = F(1)
    scalar = F(0)
    for den,delta,c,first,masses in definitions:
        cut=1+den*delta
        scalar += c/den*(mean-cut+sum(m*max(0,cut-n) for n,m in enumerate(state[1:],1)))
        state = push(state, 1-c*first, [(lambda n,w=w:c*w) for w in masses])
        mean *= 1+c/den

    future_put=[F(0)]*(H+1)
    future_slope=F(0)
    rewards=[]
    for den,delta,c,first,masses in reversed(definitions):
        cut=1+den*delta
        kap=[1/(1-min(delta,F(max(0,n-1),den))) for n in range(H+1)]
        B=[F(0)] + [future_slope*n/den - first*future_put[n] + sum(
            w*future_put[d*n] for d,w in enumerate(masses,2) if d*n<=H)
            for n in range(1,H+1)]
        assert min(B) >= 0
        rewards.append(([(c-k)*min(b,1/c) for k,b in zip(kap,B)], kap))
        future_put=[F(0)] + [c/den*max(0,cut-n)+(1-c*first)*future_put[n]+sum(
            c*w*future_put[d*n] for d,w in enumerate(masses,2) if d*n<=H)
            for n in range(1,H+1)]
        future_slope = (1+c/den)*future_slope+c/den

    state=[F(int(n==1)) for n in range(H+1)]
    saving=F(0)
    for (den,delta,c,first,masses),(loss,kap) in zip(definitions,reversed(rewards)):
        saving += sum(m*r for m,r in zip(state,loss))
        state = push(state, 1-c*first, [(lambda n,w=w:kap[n]*w) for w in masses])
    factors={p:F(p-1,p-2)/(1-d) for p,d in zip(ORDER,DELTAS) if p in AUX}
    assert factors=={3:F(2),5:F(4,3),23:F(11,7),29:F(7,5)}
    return scalar, saving, factors


def full_backward(order=ORDER, deltas=DELTAS):
    """Evaluate the recursive DLLY Lemma 3.2 envelope directly."""
    H = max(int(1+(p-(2 if p in AUX else 1))*delta)+1 for p,delta in zip(order,deltas))
    correction = [F(0)]*(H+1)
    slope = intercept = F(0)
    for p,delta in reversed(tuple(zip(order,deltas))):
        den = p-(2 if p in AUX else 1)
        first = F(p-1,p*den) if p in AUX else F(1,den)
        q = ([first*F(p-1,p**(d-1)) for d in range(2,H+1)] if p in AUX else [first])
        c = 1/(1-delta)
        cutoff = 1+den*delta
        new=[F(0)]
        for n in range(1,H+1):
            B = slope*n/den - first*correction[n] + sum(
                w*correction[d*n] for d,w in enumerate(q,2) if d*n<=H)
            assert B>=0
            k = 1/(1-min(delta,F(n-1,den)))
            next_correction = correction[n]+c*(B-slope*n/den)+c/den*max(0,cutoff-n)
            new.append(next_correction-(c-k)*min(B,1/c))
        correction = new
        slope = (1+c/den)*slope+c/den
        intercept -= c*cutoff/den
    return slope+intercept+correction[1]


def six_prime_block(factors):
    bound=20
    mass={1:F(1)}
    mean=F(1)
    for p,gamma in sorted(factors.items()):
        nxt={}
        for n,w in mass.items():
            for d in range(1,bound//n+1):
                atom=1-gamma/p if d==1 else gamma*F(p-1,p**d)
                nxt[n*d]=nxt.get(n*d,F(0))+w*atom
        mass=nxt
        mean*=1+gamma/(p-1)

    def stop(a):
        assert 0<=a<=bound
        return mean-a+sum((a-n)*w for n,w in mass.items() if n<a)

    primes=(31,37,41,43,47,53)
    anchors=(16,16,18,18,18,20)
    higher_anchor=12
    r=[F(1,p-1-a) for p,a in zip(primes,anchors)]
    multi=prod(1+t for t in r)-1-sum(r)
    gap=1-higher_anchor*multi
    assert gap>0
    return (sum(stop(a)*t for a,t in zip(anchors,r))+stop(higher_anchor)*multi)/gap


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('--fresh37',action='store_true',help='also certify the weighted fresh tail starting at prime 37')
    args=parser.parse_args()
    scalar,saving,factors=core()
    K=prod(factors.values())
    upper=scalar-saving
    gap=1-upper
    assert K==F(88,15)
    assert upper < F(939,1000) and gap / K > F(1045,100000)
    print('Core union upper:',upper,float(upper))
    print('Core gap:',gap,float(gap))
    print('Haar rescue required:',gap/K,float(gap/K))
    exact_direct=full_backward()
    assert exact_direct<=upper
    print('Direct recursive core upper:',exact_direct,float(exact_direct))
    if args.fresh37:
        here=Path(__file__).resolve().parent
        fresh=run_path(str(here/'check_agy_terminal_large_fresh.py'))
        schedule={int(p):F(d,100) for p,d in json.loads(
            (here/'agy-off-parent-fresh37-schedule.json').read_text(encoding='utf-8')).items()}
        finite,tail=fresh['replay'](37,500000,schedule,density=factors)
        gain=fresh['joint_discount'](37,schedule,12000,3000,density=factors)
        combined=upper+finite+tail-gain
        assert gain==F(31134965619511797333,2500000000000000000000)
        assert combined<1
        block=six_prime_block(factors)
        assert block < F(115073,10**7)
        assert combined+block<1
        print('Weighted fresh upper before correction:',finite+tail,float(finite+tail))
        print('Weighted fresh joint saving:',gain,float(gain))
        print('Combined core and weighted fresh bound:',combined,float(combined))
        print('Six-prime 31-component upper:',block,float(block))
        print('Core and fresh plus component upper:',combined+block,float(combined+block))
