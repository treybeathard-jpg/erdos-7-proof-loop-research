"""Replay the two geometric counterexamples on one common ambient period."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm, prod


PERIOD = 10395
AXES = (27, 5, 7, 11)
MIXED = {d for d in range(2, PERIOD + 1)
         if PERIOD % d == 0 and sum(lcm(d, a) != d * a for a in AXES) >= 2}
CLAUDE = ((15, 1), (21, 2), (33, 5), (45, 4), (35, 7), (63, 8), (55, 10), (105, 13))
CODEX = ((15, 1), (21, 2), (33, 2), (35, 0), (45, 4), (55, 3), (63, 5), (77, 1))


def mixed_cap(sizes):
    constrained_sums = (13, 1, 1, 1)
    return sum(prod(constrained_sums[i] if i in active else sizes[i] for i in range(4))
               for n in (2, 3, 4) for active in combinations(range(4), n))


def counts(pure, mixed, period):
    all_rows = (*pure, *mixed)
    assert len({d for d, _ in all_rows}) == len(all_rows)
    assert all(d > 1 and d % 2 and period % d == 0 and 0 <= r < d for d, r in all_rows)
    survivors = [x for x in range(period) if all(x % d != r for d, r in pure)]
    newly_hit = sum(any(x % d == r for d, r in mixed) for x in survivors)
    holes = sum(all(x % d != r for d, r in all_rows) for x in range(period))
    assert holes == len(survivors) - newly_hit
    return len(survivors), newly_hit, holes


def crt(digits, moduli):
    period = prod(moduli)
    return sum(r * (period // d) * pow(period // d, -1, d)
               for r, d in zip(digits, moduli)) % period


def check_five_label_selection():
    primes = (5, 7, 11, 13, 17)
    leaves = (1, 4, 2, 5, 8)
    assert set(leaves) == {t for t in range(9) if t % 3 and t != 7}
    period = prod(primes)
    rows = [(3, 0), (9, 7)]
    for d, leaf in zip(primes, leaves):
        rows.extend(((d, 0), (3 * d, crt((leaf % 3, 1), (3, d))),
                     (9 * d, crt((leaf, 2), (9, d)))))
    assert len(rows) == len({d for d, _ in rows}) == 17
    assert lcm(*(d for d, _ in rows)) == 9 * period

    exterior = {crt(digits, primes) for digits in product(range(3), repeat=5)}
    assert len(exterior) == 243
    for y, t in product(exterior, range(9)):
        x = crt((y, t), (period, 9))
        assert any(x % d == r for d, r in rows)
    for palette in product(combinations(range(3), 2), repeat=5):
        misses = [y for y in exterior if all(y % d not in allowed
                                             for d, allowed in zip(primes, palette))]
        assert len(misses) == 1

    outside = crt((1, 3, 3, 3, 3, 3), (9, *primes))
    assert outside % period not in exterior
    assert all(outside % d != r for d, r in rows)
    print('All 2,187 ternary-fibre points covered on the restricted CRT set.')
    print('Each of its 243 two-row palettes misses exactly one exterior point.')


def main():
    assert len(MIXED) == 25
    assert set(d for d, _ in CLAUDE + CODEX) <= MIXED
    floor_box = (14, 4, 6, 10)
    actual_box = (18, 5, 7, 11)
    assert (prod(floor_box), mixed_cap(floor_box), prod(floor_box) - mixed_cap(floor_box)) == (3360, 2179, 1181)
    assert mixed_cap(actual_box) == 2915
    assert Fraction(mixed_cap(actual_box), prod(actual_box)) < Fraction(2179, 3360)

    pure_claude = ((3, 0),)
    pure_claude_padded = pure_claude + ((27, 0),)
    pure_codex = ((3, 0), (9, 0), (27, 0))
    assert lcm(*(d for d, _ in pure_claude + CLAUDE)) == 3465
    assert lcm(*(d for d, _ in pure_claude_padded + CLAUDE)) == PERIOD
    assert lcm(*(d for d, _ in pure_codex + CODEX)) == PERIOD
    assert counts(pure_claude, CLAUDE, 3465) == (2310, 747, 1563)
    assert counts(pure_claude, CLAUDE, PERIOD) == (6930, 2241, 4689)
    assert counts(pure_claude_padded, CLAUDE, PERIOD) == (6930, 2241, 4689)
    assert counts(pure_codex, CODEX, PERIOD) == (6930, 2220, 4710)

    remaining = {x for x in range(PERIOD) if x % 3}
    caps = sorted((max(Counter(x % d for x in remaining).values()) for d in MIXED), reverse=True)
    assert sum(caps[:8]) == 2328
    available = MIXED.copy()
    gains = []
    for d, r in CLAUDE:
        hit = {x for x in remaining if x % d == r}
        max_gain = max(max(Counter(x % e for x in remaining).values()) for e in available)
        assert len(hit) == max_gain
        gains.append(len(hit))
        available.remove(d)
        remaining -= hit
    assert gains == [693, 495, 270, 231, 189, 150, 114, 99]
    assert len(remaining) == 4689
    assert (23 % 3, 23 % 11, 79 % 11, 79 % 13) == (2, 1, 2, 1)
    assert Fraction(2, 9) > Fraction(1, 10)
    assert (Fraction(1, 10) / 12, Fraction(1, 9) / 12) == (Fraction(1, 120), Fraction(1, 108))
    print('Minimum box and universal holes on period 10395:', 3360, 2179, 1181)
    print('Claude greedy gains:', gains)
    print('Claude at ambient period (survivors, mixed hits, holes):', (6930, 2241, 4689))
    print('Claude at actual period 3465:', (2310, 747, 1563))
    print('Codex at actual period 10395:', (6930, 2220, 4710))
    print('Maximum with eight mixed rows on this survivor mask lies in [2241, 2328].')
    print('Different stage-11 thresholds change the later row mass from 1/120 to 1/108.')
    check_five_label_selection()


if __name__ == '__main__':
    main()
