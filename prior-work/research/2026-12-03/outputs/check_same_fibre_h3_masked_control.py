"""Exact fixed-head distortion and discarded phase charges for one CRT table."""

from fractions import Fraction as F
from itertools import product
from math import lcm, prod


PRIMES = (5, 7, 11)
DELTAS = (F(0), F(0), F(1, 9))
TERNARY_PURE = ((3, 0), (9, 1), (27, 4))
EXTERIOR_PURE = ((1, 0, ((5, 4),)), (1, 0, ((7, 6),)),
                 (3, 2, ((7, 5),)), (1, 0, ((11, 10),)),
                 (3, 1, ((11, 9),)))
TOWER_35 = tuple((3**i, prefix, ((5, 0), (7, i)))
                 for i, prefix in enumerate((0, 2, 5, 5)))
TOWER_55 = tuple((3**i, prefix, ((5, 1), (11, i)))
                 for i, prefix in enumerate((0, 1, 7, 7)))
SLACK = F(56591094303414705254388176283409, 903526123500000000000000000000000)


def crt(congruences):
    modulus = prod(p for p, _ in congruences)
    residue = sum(a * (modulus // p) * pow(modulus // p, -1, p)
                  for p, a in congruences if p > 1) % modulus
    assert all(residue % p == a for p, a in congruences)
    return modulus, residue


def active(leaf, rows):
    return tuple(phase for tmod, digit, phase in rows if leaf % tmod == digit)


def hits(point, phase):
    return all(point[PRIMES.index(p)] == a for p, a in phase)


def distorted_law(domains, retained):
    law = {(): F(1)}
    for index, (p, domain, delta) in enumerate(zip(PRIMES, domains, DELTAS)):
        stage = tuple(phase for phase in retained if phase[-1][0] == p)
        next_law = {}
        for prefix, prefix_weight in law.items():
            children = tuple(prefix + (a,) for a in domain)
            covered = {child for child in children if any(hits(child, r) for r in stage)}
            alpha = F(len(covered), len(domain))
            yes = max(F(0), alpha - delta) / (alpha * (1 - delta)) if covered else F(0)
            no = 1 / (1 - min(alpha, delta))
            for child in children:
                next_law[child] = prefix_weight * (yes if child in covered else no) / len(domain)
            assert sum(next_law[child] for child in children) == prefix_weight
        assert sum(next_law.values()) == 1
        assert all(len(point) == index + 1 for point in next_law)
        law = next_law
    return law


def main():
    rows = TERNARY_PURE + tuple(crt(((tmod, digit),) + phase)
                                for tmod, digit, phase in EXTERIOR_PURE + TOWER_35 + TOWER_55)
    period = lcm(*(p for p, _ in rows))
    assert period == 27 * prod(PRIMES) == 10395
    assert len(rows) == len(set(p for p, _ in rows)) == 16
    assert all(p > 1 and p % 2 and 0 <= a < p for p, a in rows)
    _, hole = crt(((27, 2), (5, 2), (7, 0), (11, 0)))
    assert all(hole % p != a for p, a in rows)
    print(f"Original (modulus, residue) rows: {rows}")
    print(f"Period: {period} (rank four); a hole: {hole}")

    live = tuple(t for t in range(27) if all(t % p != a for p, a in TERNARY_PURE))
    assert len(live) == 14
    repeat_leaves = ([], [])
    extra_totals = [0, 0]
    masked_mins, unmasked_mins = [], []
    choices = cells = 0
    for leaf in live:
        excluded = [set(a for phase in active(leaf, EXTERIOR_PURE) for q, a in phase if q == p)
                    for p in PRIMES]
        assert all(len(digits) <= cap for digits, cap in zip(excluded, (1, 2, 2)))
        domains = tuple(tuple(digit for digit in range(p) if digit not in forbidden)
                        for p, forbidden in zip(PRIMES, excluded))
        towers = (active(leaf, TOWER_35), active(leaf, TOWER_55))
        for i, phases in enumerate(towers):
            assert len(phases) == len(set(phases)) >= 1
            if len(phases) > 1:
                repeat_leaves[i].append(leaf)
            extra_totals[i] += len(phases) - 1

        masked, unmasked = [], []
        for retained in product(*towers):
            discarded = tuple(phase for tower, picked in zip(towers, retained)
                              for phase in tower if phase != picked)
            law = distorted_law(domains, retained)
            choices += 1
            cells += len(law)
            mass = masked_mass = F(0)
            for point, weight in law.items():
                if any(hits(point, row) for row in discarded):
                    mass += weight
                    if all(not hits(point, row) for row in retained):
                        masked_mass += weight
            unmasked.append(mass)
            masked.append(masked_mass)
        masked_mins.append(min(masked))
        unmasked_mins.append(min(unmasked))
        print(f"Leaf {leaf:2}; choices {len(unmasked)}; min mu(D)={min(unmasked)}; "
              f"min mu(D\\R)={min(masked)}")

    assert repeat_leaves[0] == [t for t in live if t % 3 == 2]
    assert repeat_leaves[1] == [t for t in live if t % 3 == 1]
    assert extra_totals == [13, 9]
    assert choices == 36 and cells <= 21560
    masked_mean = sum(masked_mins) / len(live)
    unmasked_mean = sum(unmasked_mins) / len(live)
    assert masked_mean == unmasked_mean == F(149, 2240) > SLACK
    print(f"Live leaves: {len(live)}; extra phases by cofactor: {extra_totals}")
    print(f"Retained choices: {choices}; surviving cell/choice pairs: {cells}")
    print(f"Mean independently minimized mu(D): {unmasked_mean}")
    print(f"Mean independently minimized mu(D\\R): {masked_mean}")
    print(f"Saved slack: {SLACK}")
    print(f"Exact excess over slack: {masked_mean - SLACK}")


if __name__ == "__main__":
    main()
