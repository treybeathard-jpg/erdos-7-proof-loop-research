"""Exact directed replay for the fixed-parent arbitrary-fresh terminal cutoff."""

from fractions import Fraction as F
from argparse import ArgumentParser
from math import lcm, prod
from pathlib import Path
from runpy import run_path
import json

HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / 'check_seven_free_unbounded_five.py'))
JOINT = run_path(str(HERE / 'check_seven_free_put_discount.py'))
PRIMES = BASE['primes_up_to']
CUT_LAW = BASE['cut_law']
CUBE = BASE['moment_increment']
UP = BASE['upper']
UNIT = 10**26
MAX_FACTOR = 8
HEAD_FACTOR = 16
P = (3, 5, 23, 29)


def replay(first, cutoff, schedule, density=None, charge_after=0):
    primes = PRIMES(cutoff)
    stages = [(p, schedule.get(p, F(1, 2))) for p in primes if p >= first]
    assert all(0 <= d < 1 and F(p-1,p*(p-2)) <= 1-d for p,d in stages)
    limit = max(1 + (p-2) * t for p, t in stages)
    smooth = {1}
    for p in (2, 3, 5, 7, 11, 13):
        bigger = set()
        for n in smooth:
            while n < limit:
                bigger.add(n)
                n *= p
        smooth = bigger
    values = sorted(smooth)
    index = {n:i for i,n in enumerate(values)}
    transfers = {d:[index[d*n] for n in values if d*n < limit] for d in range(2, HEAD_FACTOR+1)}

    def push(state, law):
        law[-1] += 1 - sum(law)
        denominator = lcm(*(m.denominator for m in law))
        coefficients = [m.numerator*(denominator // m.denominator) for m in law]
        next_state = [m * coefficients[0] for m in state]
        for mul in range(2, len(law)+1):
            for mass, dest in zip(state, transfers[mul]):
                next_state[dest] += mass * coefficients[mul-1]
        return [UP(n, denominator) for n in next_state]

    state = [UNIT] + [0] * (len(values)-1)
    density = density or {p:F(1) for p in P}
    for p in P:
        g = density[p]
        state = push(state, [1-g/p]+[g*F(p-1, p**d) for d in range(2, HEAD_FACTOR+1)])
    mean = prod(1+density[p]/(p-1) for p in P)
    cube = prod(1+density[p]*F(p-2,p-1)*CUBE(p) for p in P)
    mean = UP(UNIT*mean.numerator, mean.denominator)
    cube = UP(UNIT*cube.numerator, cube.denominator)
    loss = 0
    for p, delta in stages:
        x, y = delta.as_integer_ratio()
        numerator = y + (p-2)*x
        put = 0
        for n, m in zip(values, state):
            if n*y >= numerator:
                break
            put += (numerator-n*y)*m
        if p > charge_after:
            loss += UP(y*mean - UNIT*numerator + put, (y-x)*(p-2))
        infl = F(y, y-x)
        state = push(state, CUT_LAW(p, infl, MAX_FACTOR))
        rate = 1+infl/(p-2)
        mean = UP(mean*rate.numerator, rate.denominator)
        rate = 1+infl*CUBE(p)
        cube = UP(cube*rate.numerator, rate.denominator)

    b = len(primes)-1
    log_b = 8
    while 11**(log_b+1) < b*4**(log_b+1):
        log_b += 1
    assert 11**log_b < b*4**log_b
    assert 14*(cutoff+1)**2 < 15*(cutoff-1)*cutoff
    coef = F(32,27) * F(cutoff,cutoff-1)**3 / (b*b*log_b**2*(2*log_b-12))
    tail = UP(cube*coef.numerator, coef.denominator)
    return F(loss, UNIT), F(tail, UNIT)


def joint_discount(first, schedule, future, end, density=None):
    overrides = {p:schedule.get(p, F(1,2)) for p in PRIMES(future) if p >= first}
    h, table = JOINT['finite_discounts'](overrides, future=future, end=end)
    unit = JOINT['UNIT']
    down = JOINT['down']
    mass = [F(0)] * (h+1)
    mass[1] = F(1)
    density = density or {p:F(1) for p in P}
    for p in P:
        next_mass = [F(0)] * (h+1)
        g = density[p]
        law = [1-g/p]+[g*F(p-1,p**d) for d in range(2,HEAD_FACTOR+1)]
        for n, m in enumerate(mass):
            if m:
                for d, prob in enumerate(law,1):
                    if n*d > h:
                        break
                    next_mass[n*d] += m*prob
        mass = next_mass
    state = [down(unit*m) for m in mass]
    accumulated = 0
    for p in sorted(table):
        if p < first:
            continue
        drops, pref, stay, base = table[p]
        accumulated += sum(state[n]*f for n,f in drops.items())//unit
        nxt = [down(stay*m) for m in state]
        for n,k in pref[1:]:
            if state[n]:
                for d,w in enumerate(base,2):
                    if n*d > h:
                        break
                    nxt[n*d] += down(state[n]*k*w)
        state = nxt
    return F(accumulated, unit)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--least-prime', type=int, choices=(53,59), default=53)
    first = parser.parse_args().least_prime
    data = json.loads((HERE / f'agy-terminal-fresh{first}-schedule.json').read_text(encoding='utf-8'))
    schedule = {int(p):F(d,100) for p,d in data.items()}
    finite, tail = replay(first, 500000, schedule)
    saving = joint_discount(first, schedule, 12000, 3000)
    bound = finite + tail - saving
    expected = {
        53:(F(834114284094123803983093,10**26),F(326644535359500964233,10**23)),
        59:(F(248274322883310014738583,25000000000000000000000000),F(518975609724741751067,10**23)),
    }
    assert (finite + tail, saving) == expected[first]
    assert bound < F(490057,92446200)
    print('finite <=', finite, 'tail <=', tail)
    print('joint saving >=', saving)
    print('total full rescue <=', bound, float(bound))
