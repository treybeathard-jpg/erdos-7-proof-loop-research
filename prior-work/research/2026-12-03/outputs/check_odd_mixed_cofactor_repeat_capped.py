"""Separate capped-factor replay of the averaged mixed-cofactor bound."""

from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path


PRIMARY = run_path(str(Path(__file__).with_name('check_odd_bare_prime_multiplicity.py')))
LIMIT = 60_000
SCALE = 10**24
FACTOR_CAP = 10


def ceil(x):
    return -(-x.numerator // x.denominator)


def caps(p):
    if p == 5:
        return 1, 1
    if p <= 11:
        return 2, 2
    if p <= 151:
        first = 3 + sum(p > edge for edge in (23, 61, 113))
        return first, 3
    return p.bit_length() - 2, 1


def main():
    primes = PRIMARY['sieve'](LIMIT)
    stages = []
    overflow = 0
    for p in primes[2:]:
        first, higher = caps(p)
        delta = F(0) if p <= 7 else PRIMARY['threshold'](p)
        survivor = 1 - F(first, p) - F(higher, p*(p-1))
        assert survivor > 0
        cylinder_at_first = F(1, p) / (survivor*(1-delta))
        overflow += ceil(SCALE*cylinder_at_first *
                         (F(3)**(1-first) + F(3)**(1-higher)/(p-1)))
        stages.append((p, (p-1)*survivor, delta, cylinder_at_first))

    largest_threshold = max(1+den*delta for _, den, delta, _ in stages)
    states = {1}
    for p in (2, 3, 5, 7):
        states = {n*p**e for n in states for e in range(largest_threshold.numerator.bit_length())
                  if n*p**e < largest_threshold}
    states = sorted(states)
    index = {n: i for i,n in enumerate(states)}
    moves = [[(j, index[k*n]) for j,n in enumerate(states) if k*n < largest_threshold]
             for k in range(1, FACTOR_CAP+1)]
    masses = [SCALE]+[0]*(len(states)-1)
    moment_one = moment_three = SCALE
    mixed = 0
    for p, den, delta, first in stages:
        z = 1 + den*delta
        a,b = z.as_integer_ratio()
        puts = sum((a-b*n)*w for n,w in zip(states,masses) if b*n < a)
        mixed += ceil(F(b*moment_one-a*SCALE+puts,b) / (den*(1-delta)))
        law = [1-first] + [first*F(p-1,p**(k-1)) for k in range(2,FACTOR_CAP)]
        law.append(first/p**(FACTOR_CAP-2))
        assert sum(law) == 1 and min(law) >= 0
        denominator = lcm(*(w.denominator for w in law))
        new_masses = [0]*len(states)
        for weight, transitions in zip(law, moves):
            coefficient = int(denominator*weight)
            for old,new in transitions:
                new_masses[new] += coefficient*masses[old]
        masses = [ceil(F(w, denominator)) for w in new_masses]
        moment_one = ceil(moment_one*(1+first*F(p,p-1)))
        moment_three = ceil(moment_three*(1+first*F(p*(7*p*p-2*p+1),(p-1)**3)))

    rank = len(primes)-1
    ell = 8
    assert F(11,4)**ell < rank
    assert 100*(LIMIT.bit_length()-1) <= 2**(LIMIT.bit_length()-1)
    assert 1400*(LIMIT+1)**2 < 1485*LIMIT**2
    tail = F(32,27)*F(100,99)**3/(rank**2*ell**2*(2*ell-12))
    mixed += ceil(moment_three*tail)
    # Group the bare overflow by binary bands, each with sum 1/p <= 1.
    overflow += ceil(SCALE*F(9,2*3**(LIMIT.bit_length()-3)))
    # Dominate the higher-power tail by the telescoping integer series.
    overflow += ceil(SCALE*F(3,LIMIT))
    upper = F(mixed+overflow,SCALE)
    assert upper < F(99,100)
    print('Mixed including tail:', F(mixed,SCALE))
    print('All averaged pure overflow:', F(overflow,SCALE))
    print('Total:', upper, '≈', float(upper))


if __name__ == '__main__':
    main()
