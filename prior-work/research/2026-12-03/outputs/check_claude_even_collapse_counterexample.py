"""Exact compressed replay of a full-inventory counterexample to two-row selection."""

from collections import defaultdict
from itertools import combinations, product
from math import gcd, lcm, prod


PRIMES = (5, 7, 11, 13, 17)
LEAVES = (1, 4, 2, 5, 8)
ODD_EXTERIOR = prod(PRIMES)
DEPTH = max(p - 3 for p in PRIMES)
DYADIC = 2**DEPTH
B = DYADIC * ODD_EXTERIOR
Q = 9 * B


def crt_pair(a, u, b, v):
    return a + u * ((b - a) * pow(u, -1, v) % v)


def main():
    dyadic = [(2**i, 2**(i - 1)) for i in range(1, DEPTH + 1)]
    outside_box = [(2**(digit - 2) * p, crt_pair(0, 2**(digit - 2), digit, p))
                   for p in PRIMES for digit in range(3, p)]
    ternary = [(3, 0), (9, 7)]
    for p, leaf in zip(PRIMES, LEAVES):
        ternary.extend(((p, 0), (3 * p, crt_pair(leaf % 3, 3, 1, p)),
                        (9 * p, crt_pair(leaf, 9, 2, p))))
    core = dyadic + outside_box + ternary
    rows = dict(core)
    assert len(rows) == len(core) == 69
    divisors = {3**i * 2**j * prod(p**a for p, a in zip(PRIMES, exponents))
                for i in range(3) for j in range(DEPTH + 1)
                for exponents in product(range(2), repeat=len(PRIMES))} - {1}
    assert set(rows) <= divisors
    for m in divisors - rows.keys():
        d = gcd(m, B)
        rows[m] = rows.get(d, 1 if d % 2 == 0 else 3)
    assert len(rows) == len(divisors) == 1439 and lcm(*rows) == Q
    assert all(0 <= r < m for m, r in rows.items())
    phase_counts = defaultdict(set)
    for m, r in rows.items():
        d = gcd(m, B)
        if d > 1:
            phase_counts[d].add(r % d)
    assert all(len(phases) == (3 if d in PRIMES else 1) for d, phases in phase_counts.items())

    # Outside the terminal class, a pure dyadic row covers the full fibre.
    assert all(sum(y % m == r for m, r in dyadic) == (y != 0)
               for y in range(DYADIC))
    box = [y for y in range(ODD_EXTERIOR) if all(y % p < 3 for p in PRIMES)]
    assert len(box) == 243
    terminal_points = {y: crt_pair(0, DYADIC, y, ODD_EXTERIOR)
                       for y in range(ODD_EXTERIOR)}
    outside_hits = {y for y, x in terminal_points.items()
                    if any(x % m == r for m, r in outside_box)}
    assert outside_hits == set(range(ODD_EXTERIOR)) - set(box)
    for y, t in product(box, range(9)):
        x = crt_pair(terminal_points[y], B, t, 9)
        assert any(x % m == r for m, r in ternary)

    # On the box in the terminal class, only the five rich groups can hit.
    projected = defaultdict(list)
    for m, r in rows.items():
        d = gcd(m, B)
        if d == 1:
            continue
        hits = frozenset(y for y in box if terminal_points[y] % d == r % d)
        if hits:
            projected[d].append(hits)
    assert projected.keys() == set(PRIMES)
    assert all(len(projected[d]) == 3 for d in PRIMES)
    choices = [tuple(a | b for a, b in combinations(projected[d], 2)) for d in PRIMES]
    for palette in product(*choices):
        assert len(set(box) - set().union(*palette)) == 1

    print('Exterior B, period Q, full inventory:', B, Q, len(rows))
    print('Core rows:', len(core), '| Exterior witnesses:', len(box))
    print('All ambient fibres covered; every two-row selection misses a terminal witness.')


if __name__ == '__main__':
    main()
