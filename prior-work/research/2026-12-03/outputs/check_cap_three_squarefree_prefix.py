"""Exact squarefree-prefix restriction on the cap-three septenary seed."""
from bisect import bisect_right
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path
import sys


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "check_seven_free_height_3_2_independent.py"))
SEPTENARY = run_path(str(HERE / "check_cap_three_septenary_seed.py"))
CUTS = (17, 37, 73, 149, 293, 587, 1171, 2341, 4679, 9371, 18743, 37483, 74959)
UNIT = 10**22
LIMIT = 120_000


def up(numerator, denominator):
    return -(-numerator // denominator)


def ceil(value):
    return up(value.numerator, value.denominator)


def schedule(p, denominator):
    if p == 11:
        return F(0)
    raw_cut = 3 * ((1 << bisect_right(CUTS, p)) - 1)
    return min(F(raw_cut, denominator), F(1, 2))


def compare(live, front, limit, *, finite_only=False, fine=None, transition=151):
    primes = BASE["sieve"](limit)
    stages = []
    for p in primes:
        if p >= 11:
            squarefree = p <= front
            denominator = p - (3 if squarefree else 4)
            delta = F(7, 20) if not finite_only and p > transition else schedule(p, denominator)
            if fine is not None:
                delta = SEPTENARY["SIX_DIGIT_OVERRIDES"].get(p, delta)
            stages.append((p, denominator, delta, squarefree))
    cutoff = max(1 + denominator * delta / 3 for p, denominator, delta, _ in stages)
    values = {1}
    for factor in (2, 3, 5, 7):
        extended = set()
        for n in values:
            while n < cutoff:
                extended.add(n)
                n *= factor
        values = extended
    values = sorted(values)
    index = {n: i for i, n in enumerate(values)}
    targets = [[index[d * n] for n in values if d * n < cutoff] for d in range(2, 9)]
    masses = [UNIT] + [0] * (len(values) - 1)
    mean = cubic = UNIT
    discarded = loss = 0

    for p, denominator, delta, squarefree in stages:
        x, y = delta.as_integer_ratio()
        cut = 3 * y + denominator * x
        put1 = put2 = put3 = cut * discarded
        for n, mass in zip(values, masses):
            if 3 * y * n >= cut:
                break
            put1 += (cut - 3 * y * n) * mass
            if 6 * y * n < cut:
                put2 += (cut - 6 * y * n) * mass
            if fine is not None and 9 * y * n < cut:
                put3 += (cut - 9 * y * n) * mass
        single = 3 * y * mean - cut * UNIT + put1
        doubled = 6 * y * mean - cut * UNIT + put2
        if fine is None:
            loss += up((live - 1) * single + doubled, live * denominator * (y - x))
        else:
            tripled = 9 * y * mean - cut * UNIT + put3
            loss += up((live - 1) * fine * single + (fine - 1) * doubled + tripled,
                       live * fine * denominator * (y - x))

        if squarefree:
            first = F(y, (y-x) * denominator)
            law = [1-first, first]
            omitted_mass = F(0)
            first_factor = 1 + first
            third_factor = 1 + 7 * first
        else:
            first = F(y * (p - 1), (y - x) * p * denominator)
            omitted_mass = first / p**7
            law = [1 - first] + [first * F(p - 1, p**(d - 1)) for d in range(2, 9)]
            first_factor = 1 + F(y, (y-x) * denominator)
            third_factor = 1 + first * F(p * (7*p*p - 2*p + 1), (p-1)**3)
        discarded += ceil(UNIT * omitted_mass)
        assert sum(law) + omitted_mass == 1
        weight_denom = lcm(*(w.denominator for w in law))
        weights = [int(w * weight_denom) for w in law]
        moved = [weights[0] * mass for mass in masses]
        for weight, indices in zip(weights[1:], targets):
            for mass, i in zip(masses, indices):
                moved[i] += weight * mass
        masses = [up(mass, weight_denom) for mass in moved]
        mean = ceil(mean * first_factor)
        cubic = ceil(cubic * third_factor)

    if finite_only:
        return F(loss, UNIT), len(stages)

    b = len(primes) - 1
    ell = 8
    while 11**(ell + 1) < b * 4**(ell + 1):
        ell += 1
    while 11**(ell + 1) < b * 4**(ell + 1):
        ell += 1
    assert 11**ell < b * 4**ell
    assert 14 * (limit + 1)**2 < 15 * (limit - 3) * limit
    extra_cubic = F(7) if fine is None else 7 + F(19, fine)
    coefficient = 32 * (1 + extra_cubic/live) * F(limit, limit - 3)**3
    tail = coefficient / (b*b * ell**2 * (2*ell - 12))
    return F(loss + ceil(cubic * tail), UNIT)


if __name__ == "__main__":
    if sys.argv[1:] == ["--height-two"]:
        bound = compare(7, 0, LIMIT, fine=7)
        assert bound == F(4961109699805407665887, 5000000000000000000000) < 1
        print("No pure 7 or 49 class:", bound, float(bound))
        bound = compare(F(48, 7), 0, LIMIT, fine=7, transition=97)
        assert bound == F(1239711115849513477017, 1250000000000000000000) < 1
        print("No pure 7 and at most one pure 49 class:", bound, float(bound))
        bound, count = compare(4, 0, 73, fine=4, finite_only=True)
        assert count == 17 and bound == F(1973440516122443854187, 2000000000000000000000) < 1
        print("Four by four selected digits; 17 exterior primes:", bound, float(bound))
    elif sys.argv[1:] == ["--cardinality"]:
        for live, cutoff, expected_count in ((4,149,31), (5,397,74)):
            bound, count = compare(live, 0, cutoff, finite_only=True)
            assert count == expected_count and bound < 1
            print(live, "live digits;", count, "exterior primes:", bound, float(bound))
    else:
        assert not sys.argv[1:]
        bound = compare(4, 19, LIMIT)
        assert bound == F(9930194943277357397163, 10**22) < 1
        print("Squarefree at all of 11,13,17,19:", bound, float(bound), flush=True)
