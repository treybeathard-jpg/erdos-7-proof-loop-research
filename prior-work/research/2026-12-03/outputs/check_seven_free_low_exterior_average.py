"""Exact averaged comparison across live 7-fibres when 11 and 13 are absent."""
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "check_seven_free_height_3_2_independent.py"))
LIMIT = 60_000
UNIT = 10**22


def ceil(value):
    return -(-value.numerator // value.denominator)


def scaled(value):
    return ceil(UNIT * value)


def up_integer(numerator, denominator):
    return -(-numerator // denominator)


def compare():
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])
    primes = BASE["sieve"](LIMIT)
    stages = [(p, schedule(p)) for p in primes if p >= 17]
    cutoff = max(1 + (p - 2) * delta for p, delta in stages)
    head_cap = 20
    values = set(range(1, head_cap + 1))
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

    head3 = (5, 6, 2, 1)
    first5 = F(4, 15)
    head5 = [1 - first5] + [first5 * F(4, 5**(d - 1)) for d in range(2, head_cap + 1)]
    head_omitted = first5 / 5**(head_cap - 1)
    assert sum(head5) + head_omitted == 1
    head = [F(0)] * len(values)
    for i, a in enumerate(head3, 1):
        for j, b in enumerate(head5, 1):
            head[index[i*j]] += F(a, 14) * b
    masses = [scaled(x) for x in head]
    mean = scaled(F(27, 14) * (1 + first5 * F(5, 4)))
    moment3 = sum(F(i**3 * a, 14) for i, a in enumerate(head3, 1))
    cubic = scaled(moment3 * (1 + first5 * F(830, 64)))
    discarded = scaled(head_omitted)

    loss = 0
    for p, delta in stages:
        x, y = delta.as_integer_ratio()
        cut = y + (p - 2) * x
        put1 = put2 = cut * discarded
        for n, mass in zip(values, masses):
            if y * n >= cut:
                break
            put1 += (cut - y * n) * mass
            if 2 * y * n < cut:
                put2 += (cut - 2 * y * n) * mass
        single = y * mean - cut * UNIT + put1
        doubled = 2 * y * mean - cut * UNIT + put2
        loss += ceil(F(5 * single + doubled, 6 * (p - 2) * (y - x)))

        first = F(y * (p - 1), (y - x) * p * (p - 2))
        omitted = first / p**7
        discarded += scaled(omitted)
        law = [1 - first] + [first * F(p - 1, p**(d - 1)) for d in range(2, 9)]
        assert sum(law) + omitted == 1
        denominator = lcm(*(w.denominator for w in law))
        weights = [int(w * denominator) for w in law]
        moved = [weights[0] * mass for mass in masses]
        for weight, indices in zip(weights[1:], targets):
            for mass, i in zip(masses, indices):
                moved[i] += weight * mass
        masses = [up_integer(mass, denominator) for mass in moved]
        mean = ceil(mean * (1 + F(y, (y - x) * (p - 2))))
        cubic = ceil(cubic * (1 + first * F(p * (7 * p*p - 2 * p + 1), (p - 1)**3)))

    b = len(primes) - 1
    ell = 8
    assert 11**ell < b * 4**ell
    assert 14 * (LIMIT + 1)**2 < 15 * (LIMIT - 1) * LIMIT
    tail = F(32, 27) * F(13, 6) * F(LIMIT, LIMIT - 1)**3 / (b*b * ell**2 * (2*ell - 12))
    total = F(4, 7) + F(loss + ceil(cubic * tail), UNIT)
    assert total == F(17341004009942755451159, 17500000000000000000000)
    assert total < 1
    return total


if __name__ == "__main__":
    bound = compare()
    print("Exact loss upper bound for the averaged live 7-fibres:", bound, float(bound))
