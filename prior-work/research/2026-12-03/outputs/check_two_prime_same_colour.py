"""Exact finite certificate for the same-colour obstruction at all heights."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm


CELLS = set(product(range(2), range(4)))
TAIL_BUDGETS = (Fraction(1, 2), Fraction(1, 4), Fraction(7, 8))


def capacity(demands, budgets=TAIL_BUDGETS):
    """Maximum pooled mass from fragment and repair tails, counted by footprint."""
    fragment = [Counter() for _ in TAIL_BUDGETS]
    repair = [Counter() for _ in TAIL_BUDGETS]
    for colour, row, col in demands:
        fragment[0][row] += 1
        fragment[1][col] += 1
        fragment[2][row, col] += 1
        repair[0][colour, row] += 1
        repair[1][colour, col] += 1
        repair[2][colour, row, col] += 1
    return sum(
        budget * (max(f.values(), default=0) + max(r.values(), default=0))
        for budget, f, r in zip(budgets, fragment, repair, strict=True)
    )


def find_certificate(demands):
    for size in range(1, len(demands) + 1):
        for chosen in combinations(sorted(demands), size):
            bound = capacity(chosen)
            if bound < size:
                return size, bound
    raise AssertionError("No capacity certificate for normalized geometry")


def main():
    # F3,F5 are present after padding. C1 contains both 3 and 5 after padding
    # if either is unused. If either C1 phase lands inside its F counterpart,
    # moving it into the surviving grid cannot lose any needed hits.
    # A 15 phase outside the grid is ineffective, equivalent here to None.
    fragment_15 = [None, *sorted(CELLS)]
    repair_15 = [None, *product((1, 2), sorted(CELLS))]
    modes = Counter()
    for r3, c5, f15, r15 in product(range(2), range(4), fragment_15, repair_15):
        strong = {cell for cell in CELLS if cell[0] != r3 and cell[1] != c5}
        weak = CELLS.copy()
        strong.discard(f15)
        weak.discard(f15)
        if r15 is not None:
            colour, cell = r15
            (strong if colour == 1 else weak).discard(cell)
        weak_demands = {(2, r, c) for r, c in weak}
        if capacity(weak_demands) < len(weak_demands):
            modes["weak colour alone"] += 1
            continue
        killed = sorted(CELLS - weak)
        assert len(killed) == 2 and killed[0][0] == killed[1][0]
        row_a = killed[0][0]
        killed_columns = {cell[1] for cell in killed}
        case = (r3 == row_a, c5 in killed_columns)
        size, bound = find_certificate(weak_demands | {(1, r, c) for r, c in strong})
        assert bound < size
        modes[case] += 1

    assert sum(modes.values()) == 1224
    assert modes["weak colour alone"] == 1032
    assert all(modes[case] == 48 for case in product((True, False), repeat=2))
    for mode, count in modes.items():
        print(mode, count)

    # Exact counterexample to a proposed bare-3 necessity for just one cover.
    witness = [(3, 0), (5, 0), (5, 3), (9, 4), (9, 7), (15, 11), (15, 14),
               (25, 12), (25, 17), (27, 11), (27, 19), (45, 1), (45, 19),
               (75, 2), (75, 32), (135, 37), (135, 82), (225, 122), (225, 197),
               (675, 47), (675, 272)]
    modulus_counts = Counter(m for m, _ in witness)
    period = lcm(*modulus_counts)
    assert period == 675 and modulus_counts[3] == 1 and max(modulus_counts.values()) == 2
    hits = Counter(sum(x % m == r for m, r in witness) for x in range(period))
    assert hits == {1: 445, 2: 230}
    print("Period-675 two-use cover verified; bare 3 occurs once")


if __name__ == "__main__":
    main()
