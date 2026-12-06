"""Exact stop-loss bounds for single-fresh-prime terminal axes in AGY Q1b."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod


P = (3, 5, 23, 29)
LIMIT = 256
UNIT = 10**15
DEFICIT = F(490057, 708754200)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ceil(x):
    return -(-x.numerator // x.denominator)


@lru_cache(maxsize=None)
def min_smooth(index, divisors):
    if divisors <= 1:
        return 1
    p = P[index]
    best = p**(divisors - 1)
    if index == len(P) - 1:
        return best
    power = 1
    for count in range(1, divisors + 1):
        if power >= best:
            break
        needed = (divisors + count - 1) // count
        best = min(best, power * min_smooth(index + 1, needed))
        power *= p
    return best


def low_product_law(limit):
    """Retain the exact mass of every product at most limit."""
    law = {1:F(1)}
    for p in P:
        masses = [F(0)] + [F(p-1, p**d) for d in range(1, limit+1)]
        next_law = {}
        for n, w in law.items():
            for d in range(1, limit//n+1):
                m = n*d
                next_law[m] = next_law.get(m,F(0)) + w*masses[d]
        law = next_law
    return law


def fourth_moment():
    coeff = (1,11,11,1)
    return prod(sum(F(c,p**i) for i,c in enumerate(coeff))/(1-F(1,p))**4 for p in P)


def main():
    fresh = tuple(q for q in range(31,LIMIT+1) if prime(q))
    assert len(fresh) == 44
    simple = sum(F(1,min_smooth(0,q)) for q in fresh)
    # n >= (5/24) tau(n)^3. For each p, maximize (a+1)^3 / p^a:
    # the maxima for P are 3, 8/5, 1, and 1, respectively.
    simple += F(12,5*LIMIT**2)
    assert simple < DEFICIT
    print('One row per digit, arbitrary distinct smooth parts: upper <',float(simple))
    print('Classical pure-base ladders: upper <=',F(1,2*3**29))

    law = low_product_law(LIMIT)
    mean = prod(F(p,p-1) for p in P)
    low_mass, low_moment = F(0), F(0)
    stop_loss = {}
    for a in range(1,LIMIT):
        stop_loss[a] = mean - a + a*low_mass - low_moment
        assert stop_loss[a] > 0
        atom = law.get(a,F(0))
        low_mass += atom
        low_moment += a*atom

    moment4 = fourth_moment()
    for power_scope in ('first power only','all positive powers of each fresh prime'):
        shifted = int(power_scope != 'first power only')
        prefix_scaled = 0
        for q in fresh:
            threshold = q - shifted
            upper = min(stop_loss[a]/(threshold-a) for a in range(1,threshold))
            prefix_scaled += ceil(UNIT*upper)
        prefix = F(prefix_scaled,UNIT)
        tail = moment4/(3*(LIMIT-shifted)**3)
        total = prefix+tail
        assert total < DEFICIT
        print(power_scope)
        print('  finite prime sum upper:',prefix,float(prefix))
        print('  all-integer infinite tail upper:',tail,float(tail))
        print('  total upper:',total,float(total))
    print('Required unconditional mass in one mod-15 cell:',DEFICIT,float(DEFICIT))


if __name__ == '__main__':
    main()
