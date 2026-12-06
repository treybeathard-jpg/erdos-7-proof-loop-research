"""Directed rational comparison for AGY's cap-three seed at septenary height one."""
from argparse import ArgumentParser
from bisect import bisect_right
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "check_seven_free_height_3_2_independent.py"))
CUTS = (17, 37, 73, 149, 293, 587, 1171, 2341, 4679, 9371, 18743, 37483, 74959)
UNIT = 10**22
LIMIT = 60_000


def up(numerator, denominator):
    return -(-numerator // denominator)


def ceil(value):
    return up(value.numerator, value.denominator)


def schedule(p):
    if p == 11:
        return F(0)
    raw_cut = 3 * ((1 << bisect_right(CUTS, p)) - 1)
    return min(F(raw_cut, p - 4), F(1, 2))


SIX_DIGIT_OVERRIDES = {
    11: F(0), 13: F(0), 17: F(3, 13), 19: F(1, 5), 23: F(3, 19),
    29: F(3, 25), 31: F(2, 9), 37: F(3, 11), 41: F(9, 37),
    43: F(3, 13), 47: F(9, 43), 53: F(9, 49), 59: F(3, 11),
    61: F(7, 19), 67: F(1, 3), 71: F(21, 67), 73: F(7, 23),
    79: F(7, 25), 83: F(21, 79), 89: F(21, 85), 97: F(7, 31),
}


def compare(live, omitted, overrides=None, limit=LIMIT, late=None, septenary_density=None):
    primes = BASE["sieve"](limit)
    overrides = overrides or {}
    stages = [(p, overrides.get(p, late if late is not None and p > 151 else schedule(p)))
              for p in primes if p >= 11 and p != omitted]
    cutoff = max(1 + (p - 4) * delta / 3 for p, delta in stages)
    retained_start = 20
    if septenary_density is None:
        values = {1}
    else:
        values = set(range(1, retained_start + 1))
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
    if septenary_density is None:
        masses = [UNIT] + [0] * (len(values) - 1)
        mean = cubic = UNIT
        discarded = 0
    else:
        starter = septenary_distribution(septenary_density, retained_start)
        masses = [ceil(UNIT * starter[n - 1]) if n <= retained_start else 0 for n in values]
        discarded = ceil(UNIT * (1 - sum(starter)))
        mean = ceil(UNIT * (1 + septenary_density / 6))
        cubic = ceil(UNIT * (1 + septenary_density * F(330, 216)))
    loss = 0

    for p, delta in stages:
        x, y = delta.as_integer_ratio()
        cut = 3 * y + (p - 4) * x
        put1 = put2 = cut * discarded
        for n, mass in zip(values, masses):
            if 3 * y * n >= cut:
                break
            put1 += (cut - 3 * y * n) * mass
            if 6 * y * n < cut:
                put2 += (cut - 6 * y * n) * mass
        single = 3 * y * mean - cut * UNIT + put1
        doubled = 6 * y * mean - cut * UNIT + put2
        if live is None:
            loss += up(single, (p - 4) * (y - x))
        else:
            loss += up((live - 1) * single + doubled, live * (p - 4) * (y - x))

        first = F(y * (p - 1), (y - x) * p * (p - 4))
        omitted_mass = first / p**7
        discarded += ceil(UNIT * omitted_mass)
        law = [1 - first] + [first * F(p - 1, p**(d - 1)) for d in range(2, 9)]
        assert sum(law) + omitted_mass == 1
        denominator = lcm(*(w.denominator for w in law))
        weights = [int(w * denominator) for w in law]
        moved = [weights[0] * mass for mass in masses]
        for weight, indices in zip(weights[1:], targets):
            for mass, i in zip(masses, indices):
                moved[i] += weight * mass
        masses = [up(mass, denominator) for mass in moved]
        mean = ceil(mean * (1 + F(y, (y - x) * (p - 4))))
        cubic = ceil(cubic * (1 + first * F(p * (7 * p*p - 2 * p + 1), (p - 1)**3)))

    b = len(primes) - 1
    ell = 8
    while 11**(ell + 1) < b * 4**(ell + 1):
        ell += 1
    assert 11**ell < b * 4**ell
    assert 14 * (limit + 1)**2 < 15 * (limit - 3) * limit
    averaging = 1 if live is None else 1 + F(7, live)
    coefficient = 32 * averaging * F(limit, limit - 3)**3
    tail = coefficient / (b*b * ell**2 * (2*ell - 12))
    return F(loss + ceil(cubic * tail), UNIT)


def septenary_distribution(density, retained=20):
    return [1 - density / 7] + [density * F(6, 7**d) for d in range(2, retained + 1)]


PURE_POWER_CASES = {
    "no-pure-power-of-seven": (
        F(1), 60_000, F(32149781408291220767, 31250000000000000000),
        F(333220633521271580953, 10000000000000000000000), 12_000, 3_000,
    ),
    "omit-7-and-49": (
        F(98, 97), 120_000, F(5125682796470429030277, 5000000000000000000000),
        F(66687562050757849849, 2000000000000000000000), 12_000, 3_000,
    ),
    "pure-power-density": (
        F(51, 50), 120_000, F(1288039456695705632527, 1250000000000000000000),
        F(166820978191177928709, 5000000000000000000000), 12_000, 3_000,
    ),
    "no-seven-one-forty-nine": (
        F(98, 95), 600_000, F(10336793010366561638937, 10000000000000000000000),
        F(337053090036662602471, 10000000000000000000000), 24_000, 4_500,
    ),
}


def compare_pure_power(name):
    density, limit, scalar_expected, credit_expected, future_end, discount_end = PURE_POWER_CASES[name]
    scalar = compare(None, None, SIX_DIGIT_OVERRIDES, limit, F(3, 10), density)
    assert scalar == scalar_expected
    joint = run_path(str(HERE / "check_seven_free_joint_discount.py"))

    def threshold(p):
        if p > 151:
            return F(3, 10)
        return SIX_DIGIT_OVERRIDES.get(p, schedule(p))

    future = joint["backward"](threshold, future_end, discount_end, multiplicity=3)
    starter = septenary_distribution(density)
    credit = joint["forward"](*future, (1,), None, quinary_probabilities=starter)
    assert credit == credit_expected
    total = scalar - credit
    assert total < 1
    print(name, total, float(total), flush=True)


EXPECTED = {
    "no-pure-seven": (7, None, F(2350609690038868285661, 2500000000000000000000)),
    "omit-11": (4, 11, F(6641240275687589374277, 10000000000000000000000)),
    "omit-13": (4, 13, F(7634597598703815360311, 10000000000000000000000)),
    "omit-17": (4, 17, F(2278878326332560746429, 2500000000000000000000)),
    "omit-19": (4, 19, F(9582825671217472664019, 10000000000000000000000)),
}

OPTIMIZED = {
    "six-live": (6, None, 60_000, None, F(499046421512890602897, 500000000000000000000)),
    "omit-23": (4, 23, 60_000, F(7, 20), F(9812344341563689103047, 10000000000000000000000)),
    "five-live-omit-29": (5, 29, 60_000, F(7, 20), F(2268959272313359178903, 2500000000000000000000)),
    "five-live-omit-31": (5, 31, 60_000, F(7, 20), F(9225521866423924397299, 10000000000000000000000)),
    "five-live-omit-37": (5, 37, 60_000, F(7, 20), F(9586385965999287110137, 10000000000000000000000)),
    "five-live-omit-41": (5, 41, 60_000, F(7, 20), F(1216657616918980326749, 1250000000000000000000)),
    "five-live-omit-43": (5, 43, 60_000, F(7, 20), F(2448389042212245436163, 2500000000000000000000)),
    "five-live-omit-47": (5, 47, 60_000, F(7, 20), F(9894833044080079538953, 10000000000000000000000)),
    "five-live-omit-53": (5, 53, 200_000, F(7, 20), F(1232436680548895502537, 1250000000000000000000)),
    "five-live-omit-59": (5, 59, 200_000, F(7, 20), F(1244787267337523065797, 1250000000000000000000)),
    "five-live-omit-61": (5, 61, 200_000, F(7, 20), F(1998195235323333847961, 2000000000000000000000)),
}


if __name__ == "__main__":
    parser = ArgumentParser()
    cases = EXPECTED | OPTIMIZED
    parser.add_argument("--case", choices=[*cases, *PURE_POWER_CASES])
    args = parser.parse_args()
    for name in (args.case,) if args.case else [*cases, *PURE_POWER_CASES]:
        if name in PURE_POWER_CASES:
            compare_pure_power(name)
            continue
        if name in OPTIMIZED:
            live, omitted, limit, late, expected = OPTIMIZED[name]
            bound = compare(live, omitted, SIX_DIGIT_OVERRIDES, limit, late)
        else:
            live, omitted, expected = EXPECTED[name]
            bound = compare(live, omitted)
        assert bound == expected and bound < 1, (name, bound)
        print(name, bound, float(bound), flush=True)
