"""Independent capped-product replay of the six-live-septenary-fibre bound."""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / 'check_seven_free_unbounded_five.py'))
U = 10**23
LIMIT = 60000


def compare():
    cfg = json.loads((HERE / 'seven-free-unbounded-five-inputs.json').read_text(encoding='utf-8'))
    exact = {int(q): F(d) for q, d in cfg['early_overrides'].items()}
    bins = [(a,b,F(d)) for a,b,d in cfg['threshold_bins']]
    primes = BASE['primes_up_to'](LIMIT)
    stages = [(p, exact.get(p,next((d for a,b,d in bins if a < p <= b),F(1,2))))
              for p in primes if p >= 17]
    maximum = max(1+(p-2)*delta for p,delta in stages)
    retained = {1}
    for a in (2,3,5,7):
        more = set()
        for n in retained:
            while n < maximum:
                more.add(n)
                n *= a
        retained = more
    values = sorted(retained)
    lookup = {n:i for i,n in enumerate(values)}
    targets = [[lookup[d*n] for n in values if d*n < maximum] for d in range(2,9)]
    up = BASE['upper']

    def push(state, law):
        law[-1] += 1-sum(law)
        denominator = lcm(*(q.denominator for q in law))
        weights = [int(q*denominator) for q in law]
        moved = [w*weights[0] for w in state]
        for multiplier, target in zip(weights[1:],targets):
            for w,k in zip(state,target):
                moved[k] += multiplier*w
        return [up(w,denominator) for w in moved]

    raw3 = (5,6,2,1)
    state = [0]*len(values)
    for n,v in enumerate(raw3,1):
        state[lookup[n]] = up(U*v,14)
    u5 = [F(1)] + [F(4,3*5**e) for e in range(1,9)]
    state = push(state,[a-b for a,b in zip(u5,u5[1:])])
    mean = up(18*U,7)
    c3 = sum(F(n**3*v,14) for n,v in enumerate(raw3,1))
    c5 = 1+BASE['moment_increment'](5)
    head_cube = c3*c5
    cube = up(U*head_cube.numerator,head_cube.denominator)
    loss = 0
    for p,delta in stages:
        a,b = delta.as_integer_ratio()
        nxt = b+(p-2)*a
        put1=put2=0
        for n,w in zip(values,state):
            if n*b >= nxt:
                break
            put1 += (nxt-n*b)*w
            put2 += max(0,nxt-2*n*b)*w
        loss += up(7*b*mean-6*nxt*U+5*put1+put2,6*(p-2)*(b-a))
        c = F(b,b-a)
        state = push(state,BASE['cut_law'](p,c,8))
        m1 = 1+c/(p-2)
        m3 = 1+c*BASE['moment_increment'](p)
        mean = up(mean*m1.numerator,m1.denominator)
        cube = up(cube*m3.numerator,m3.denominator)

    index = len(primes)-1
    ell = 8
    assert 11**ell < index*4**ell
    assert 14*(LIMIT+1)**2 < 15*(LIMIT-1)*LIMIT
    t = F(32,27)*F(13,6)*F(LIMIT,LIMIT-1)**3/(index*index*ell**2*(2*ell-12))
    return F(4,7)+F(loss+up(cube*t.numerator,t.denominator),U)


if __name__ == '__main__':
    result = compare()
    assert result < 1
    print('Independent six-fibre upper bound:',result,float(result))
