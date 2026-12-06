"""Exact averaged overflow and bounded-pair certificates."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
SOURCE = run_path(str(HERE / "check_odd_bare_prime_multiplicity.py"))
UNIT = 10**22
BASE_LIMIT = 60_000
PAIR_LIMIT = 600_000


def bare_cap(p):
    if p == 5:
        return 1
    for cutoff, cap in ((11, 2), (23, 3), (61, 4), (113, 5), (151, 6)):
        if p <= cutoff:
            return cap
    return p.bit_length() - 2


def higher_cap(p):
    if p == 5 or p > 151:
        return 1
    return 2 if p <= 11 else 3


def stage_parameters(primes):
    stages = []
    bare_overflow = higher_overflow = F(0)
    for p in primes:
        if p < 5:
            continue
        bare, higher = bare_cap(p), higher_cap(p)
        denominator = (p - 1) * (1 - F(bare, p) - F(higher, p * (p - 1)))
        if p <= 7:
            delta = F(0)
        else:
            delta = F(1, 2) if p > BASE_LIMIT else SOURCE["threshold"](p)
        density = F(p - 1) / (denominator * (1 - delta))
        assert 0 <= density / p <= 1
        bare_overflow += density * F(3)**(1 - bare) / p
        higher_overflow += density * F(3)**(1 - higher) / (p * (p - 1))
        stages.append((p, denominator, delta, density))
    return stages, bare_overflow, higher_overflow


def prefix_upper(stages):
    up, scale = SOURCE["up"], SOURCE["scale"]
    max_cut = max(1 + denominator*delta for _, denominator, delta, _ in stages)
    states = {1}
    for prime in (2, 3, 5, 7):
        extended = set()
        for value in states:
            while value < max_cut:
                extended.add(value)
                value *= prime
        states = extended
    states = sorted(states)
    index = {n: i for i, n in enumerate(states)}
    targets = [[index[d*n] for n in states if d*n < max_cut] for d in range(2, 9)]
    masses = [UNIT] + [0] * (len(states) - 1)
    omitted = total = 0
    mean = cubic = UNIT

    for p, denominator, delta, density in stages:
        delta_num, delta_den = delta.as_integer_ratio()
        den_num, den_den = denominator.as_integer_ratio()
        cut = den_den*delta_den + den_num*delta_num
        put = cut*omitted
        for n, mass in zip(states, masses):
            gap = cut - den_den*delta_den*n
            if gap <= 0:
                break
            put += gap*mass
        total += up(den_den*delta_den*mean - cut*UNIT + put,
                    den_num*(delta_den - delta_num))

        first = density / p
        large = first / p**7
        omitted += scale(large)
        law = [1 - first] + [first*F(p - 1, p**(d - 1)) for d in range(2, 9)]
        assert sum(law) + large == 1
        shared_denominator = lcm(*(weight.denominator for weight in law))
        weights = [int(shared_denominator*weight) for weight in law]
        next_masses = [weights[0]*mass for mass in masses]
        for weight, target in zip(weights[1:], targets):
            for mass, i in zip(masses, target):
                next_masses[i] += weight*mass
        masses = [up(mass, shared_denominator) for mass in next_masses]

        growth = 1 + density/(p - 1)
        mean = up(mean*growth.numerator, growth.denominator)
        growth = 1 + first*F(p*(7*p*p - 2*p + 1), (p - 1)**3)
        cubic = up(cubic*growth.numerator, growth.denominator)

    return F(total, UNIT), F(cubic, UNIT)


def cutoff_tails(limit, prime_count):
    bits = limit.bit_length()
    assert 100*(bits - 1) <= 2**(bits - 1)
    # Above the cutoff, the denominator is at least .99p.
    inflation = F(100, 99)
    assert 14*100*(limit + 1)**2 < 15*99*limit**2
    rank = prime_count - 1
    ell = 8
    while 11**(ell + 1) < rank*4**(ell + 1):
        ell += 1
    assert 11**ell < rank*4**ell
    scalar_factor = F(32, 27)*inflation**3/(rank**2*ell**2*(2*ell - 12))
    overflow = F(3, limit) + F(9, 2*3**(bits - 3))
    return scalar_factor, overflow


def mark_high_exponents(stages, ternary_limit=8, exterior_limit=5):
    # Directed Euler product for exterior cylinder caps.
    up = SOURCE["up"]
    bound = UNIT
    exterior_tail = 0
    for p, _, _, density in stages:
        factor = 1 + density/(p - 1)
        bound = up(bound*factor.numerator, factor.denominator)
        tail = density/(p**exterior_limit*(p - 1))
        exterior_tail += up(UNIT*tail.numerator, tail.denominator)
    product_bound = F(bound, UNIT)
    return product_bound/3**ternary_limit, 2*product_bound*F(exterior_tail, UNIT)


def verify(bounded_pair):
    limit = PAIR_LIMIT if bounded_pair else BASE_LIMIT
    primes = SOURCE["sieve"](limit)
    stages, bare, higher = stage_parameters(primes)
    finite, cubic = prefix_upper(stages)
    scalar_factor, overflow_tail = cutoff_tails(limit, len(primes))
    if bounded_pair:
        # D_3 has P(D_3 >= i+1) = 2/3^i for positive depth i.
        ternary_third_moment = 1 + F(2, 3)*F(3*(7*9 - 2*3 + 1), 2**3)
        assert ternary_third_moment == F(31, 2)
        scalar_factor *= ternary_third_moment
    scalar = finite + cubic*scalar_factor
    overflow = bare + higher + overflow_tail
    upper = scalar + overflow
    assert upper < 1
    print("Scalar including tail", float(scalar))
    print("Bare and higher overflow before cutoff", float(bare), float(higher))
    print("Overflow beyond cutoff", float(overflow_tail))
    print("Exact total upper rounded up", F(SOURCE["scale"](upper), UNIT), float(upper))

    if bounded_pair:
        ternary, exterior = mark_high_exponents(stages)
        bounded = upper + ternary + exterior
        assert bounded < 1
        print("High ternary and exterior exponent charges", float(ternary), float(exterior))
        print("Exact bounded-pair upper rounded up", F(SOURCE["scale"](bounded), UNIT), float(bounded))
    else:
        assert scalar < F(463847, 10**6)
        assert overflow < F(524429, 10**6)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bounded-pair", action="store_true",
                        help="allow unrestricted tail and certify bounded exponents")
    verify(parser.parse_args().bounded_pair)
