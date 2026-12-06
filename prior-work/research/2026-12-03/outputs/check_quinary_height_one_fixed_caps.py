"""Exact fixed-cap replay for seven-free systems of quinary height at most one."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("check_seven_free_height_3_2_independent.py")))
LIMIT = 100_000
UNIT = 10**24


def up(n, d):
    return -(-n // d)


def scaled(value):
    return up(UNIT * value.numerator, value.denominator)


def compare():
    primes = BASE["sieve"](LIMIT)
    stages = [p for p in primes if p >= 11]
    bound = F(3 * (stages[-1] - 1), 10)
    retain3 = 23
    values = set(range(1, retain3 + 1))
    for factor in (2, 3, 5, 7):
        expanded = set()
        for n in values:
            while n < bound:
                expanded.add(n)
                n *= factor
        values = expanded
    values = sorted(values)
    index = {n: i for i, n in enumerate(values)}
    targets = [[index[d * n] for n in values if d * n < bound] for d in range(2, 9)]

    raw = [F(0)] * len(values)
    for d in range(1, retain3 + 1):
        atom = F(1, 3) if d == 1 else F(4, 3**d)
        raw[index[d]] += F(2, 3) * atom
        raw[index[2*d]] += F(1, 3) * atom
    head_omitted = F(2, 3**retain3)
    assert sum(raw) + head_omitted == 1
    masses = [scaled(mass) for mass in raw]
    mean = scaled(F(8, 3))
    cubic = scaled(F(31, 2) * F(10, 3))
    discarded = scaled(head_omitted)
    finite = 0

    for p in stages:
        cut = 3 * (p - 1)
        put = cut * discarded
        for n, mass in zip(values, masses):
            if 10 * n >= cut:
                break
            put += (cut - 10 * n) * mass
        finite += up(10 * mean - cut * UNIT + put, 7 * (p - 1))

        first = F(10, 7*p)
        tail = first / p**7
        law = [1 - first] + [first * F(p - 1, p**(d - 1)) for d in range(2, 9)]
        assert sum(law) + tail == 1
        discarded += scaled(tail)
        denominator = lcm(*(x.denominator for x in law))
        weights = [int(w * denominator) for w in law]
        updated = [weights[0] * mass for mass in masses]
        for weight, indices in zip(weights[1:], targets):
            for mass, i in zip(masses, indices):
                updated[i] += weight * mass
        masses = [up(mass, denominator) for mass in updated]
        factor = 1 + F(10, 7 * (p - 1))
        mean = up(mean * factor.numerator, factor.denominator)
        factor = 1 + F(10 * (7*p*p - 2*p + 1), 7 * (p - 1)**3)
        cubic = up(cubic * factor.numerator, factor.denominator)

    b = len(primes) - 1
    ell = 9
    assert 11**ell < b * 4**ell
    assert 10 * (7*(LIMIT + 1)**2 - 2*(LIMIT + 1) + 1) < 77 * LIMIT**2
    factor = F(4000, 1701) / (b*b*ell**2*(2*ell - 11 + 3))
    tail = up(cubic * factor.numerator, factor.denominator)
    return F(1, 9) + F(finite + tail, UNIT), F(tail, UNIT)


def no225_checks(gap):
    def low_cofactor_cap(d):
        cap = F(1, 3)
        for p in range(3, isqrt(d)+1, 2):
            if p*p > d:
                break
            e = 0
            while d % p == 0:
                d //= p
                e += 1
            if e:
                cap *= (2 if p == 3 else F(10, 7)) / F(p**e)
        if d > 1:
            cap *= (2 if d == 3 else F(10, 7)) / F(d)
        return cap

    cutoff = 100_000
    caps = sorted((low_cofactor_cap(d) for d in range(5, cutoff+1, 2)
                   if gcd(d, 35) == 1 and d % 9 != 0), reverse=True)
    # w(d) <= (2/3)d^(-2/3). Unscanned labels lie behind all tested ranks.
    assert caps[69]**3 * cutoff**2 > F(2, 3)**3
    assert sum(caps[:69]) < 5*gap
    assert sum(caps[:35]) < 4*gap
    assert sum(caps[:18]) < 3*gap
    assert sum(caps[:34]) < 4*gap
    print("No 225, minimum conflicts by availability of 0, 1, 2 high cofactors: 70, 37, 21.")


if __name__ == "__main__":
    total, tail = compare()
    assert total == F(7934318052793254846484777, 9000000000000000000000000)
    print("Exact loss upper bound:", total, float(total))
    print("Exact exterior tail upper:", tail, float(tail))
    gap = 1 - total
    cylinder = F(20, 2079)
    low = [F(10, 21 * 11), F(10, 21 * 13), F(20, 63 * 11), F(10, 21 * 17),
           F(10, 21 * 19), F(2, 81), F(20, 63 * 13), F(10, 21 * 23)]
    assert low == sorted(low, reverse=True)
    assert gap > max(12 * cylinder, F(2, 27) + low[0], sum(low[:3]), F(80, 693))
    assert gap - 2 * cylinder > sum(low[:2])
    assert sum(low) < 2 * gap
    print("Validated minimums: 13 compatible cylinders, 15 pairs at quinary height two.")
    no225_checks(gap)
