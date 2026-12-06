"""Directed exact certificate for the mixed-component Q1b obstruction."""
from fractions import Fraction as F
from math import lcm, prod
from pathlib import Path
from runpy import run_path

folder = Path(__file__).resolve().parent
comparison = run_path(str(folder / "check_seven_free_unbounded_five.py"))
matching = run_path(str(folder / "check_agy_terminal_pair_matching.py"))
primes_up_to = comparison["primes_up_to"]
ceil = comparison["upper"]
P = (3, 5, 23, 29)
UNIT = 10**27
FIRST = 79
LIMIT = 120000


def initial_state(values):
    law = {1: F(1)}
    for p in P:
        next_law = {}
        cap = 12
        for product, mass in law.items():
            for d in range(1, cap + 1):
                probability = F(p - 1, p**d) if d < cap else F(1, p**(cap - 1))
                n = product * d
                next_law[n] = next_law.get(n, F(0)) + mass * probability
        law = next_law
    assert sum(law.values()) == 1
    return [ceil(m.numerator * UNIT, m.denominator)
            for n in values for m in (law.get(n, F(0)),)]


def high_components_bound():
    primes = primes_up_to(LIMIT)
    cutoff = LIMIT // 2 + 1
    possible = {1}
    # Capped initial factors are at most 12 and subsequent ones at most 8.
    for p in (2, 3, 5, 7, 11):
        expanded = set()
        for n in possible:
            while n < cutoff:
                expanded.add(n)
                n *= p
        possible = expanded
    values = sorted(possible)
    index = {n: i for i, n in enumerate(values)}
    maps = [[index[d*n] for n in values if d*n < cutoff] for d in range(2, 9)]
    state = initial_state(values)

    # Puts use a downward-capped law. Means and third moments use the full law.
    mean = prod(F(p, p-1) for p in P)
    cubic = prod((1 + F(4, p) + F(1, p**2)) / (1 - F(1, p))**3 for p in P)
    mean = ceil(mean.numerator * UNIT, mean.denominator)
    cubic = ceil(cubic.numerator * UNIT, cubic.denominator)
    loss = 0
    for p in primes:
        if p < FIRST:
            continue
        threshold = p-1
        put = 0
        for n, mass in zip(values, state, strict=True):
            if 2*n >= threshold:
                break
            put += (threshold-2*n) * mass
        loss += ceil(2*mean - threshold*UNIT + put, threshold)

        geom = [1 - F(2, p)] + [F(2*(p-1), p**d) for d in range(2, 9)]
        geom[-1] += 1 - sum(geom)
        den = lcm(*(prob.denominator for prob in geom))
        weights = [prob.numerator * (den // prob.denominator) for prob in geom]
        next_state = [mass * weights[0] for mass in state]
        for indices, weight in zip(maps, weights[1:], strict=True):
            for mass, target in zip(state, indices):
                next_state[target] += mass * weight
        state = [ceil(mass, den) for mass in next_state]

        factor = 1 + F(2, p-1)
        mean = ceil(mean * factor.numerator, factor.denominator)
        factor = 1 + F(2 * (7*p*p - 2*p + 1), (p-1)**3)
        cubic = ceil(cubic * factor.numerator, factor.denominator)

    # The indices still count every odd prime. Absent stages can only reduce the loss.
    b = len(primes) - 1
    log_floor = 8
    while 11**(log_floor+1) < b * 4**(log_floor+1):
        log_floor += 1
    assert 11**log_floor < b * 4**log_floor
    assert 14 * (LIMIT+1)**2 < 15 * (LIMIT-1) * LIMIT
    coefficient = F(32, 27) * F(LIMIT, LIMIT-1)**3 / (
        b*b * log_floor**2 * (2*log_floor-12)
    )
    tail = ceil(cubic * coefficient.numerator, coefficient.denominator)
    return F(loss, UNIT), F(tail, UNIT)


def main():
    prefix, tail = high_components_bound()
    assert prefix + tail == F(948900215791057879513027, 250000000000000000000000000)
    low = matching["low_components_bound"](matching["stoploss"](60))
    total = prefix + tail + low
    assert total < F(53, 10000) < F(490057, 92446200)
    for title, score in (("High finite sum", prefix), ("High tail", tail),
                         ("Low singleton/pair bound", low), ("Combined upper", total)):
        print(f"{title}: {score} ({float(score):.15g})")


if __name__ == "__main__":
    main()
