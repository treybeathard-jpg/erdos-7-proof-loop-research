"""Exact mod-15 relaxation for opposite repair colours on bare 3 and 5."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

common = run_path(str(Path(__file__).with_name("check_two_prime_same_colour.py")))
CELLS = common["CELLS"]
TAIL_BUDGETS = common["TAIL_BUDGETS"]
capacity = common["capacity"]


TYPE_ONE_WEIGHTS = Counter({(1, 1, 0): 1, (1, 1, 3): 1, (2, 0, 3): 1,
                            (2, 1, 1): 1, (2, 1, 2): 1})
TYPE_TWO_WEIGHTS = Counter({(1, 1, 2): 2, (1, 1, 3): 2, (2, 0, 1): 2, (2, 0, 2): 2,
                            (2, 0, 3): 2, (2, 1, 2): 1, (2, 1, 3): 1})
TYPE_THREE_WEIGHTS = Counter({(1, 1, 0): 2, (1, 1, 2): 1, (1, 1, 3): 1, (2, 0, 2): 2,
                              (2, 0, 3): 2, (2, 1, 2): 1, (2, 1, 3): 1})


def demands(fragment_15, repair_15):
    first = {cell for cell in CELLS if cell[0] == 1}
    second = {cell for cell in CELLS if cell[1] != 0}
    first.discard(fragment_15)
    second.discard(fragment_15)
    if repair_15:
        colour, cell = repair_15
        (first if colour == 1 else second).discard(cell)
    return {(1, *cell) for cell in first} | {(2, *cell) for cell in second}


def footprint(kind, row, column):
    return (row, column, (row, column))[kind]


def exact_primal_dual(fragment, repair, entries, divisor, value, weights):
    chosen = demands(fragment, repair)
    budget_usage = defaultdict(Fraction)
    masses = {}
    for kind, colour, coord, numerator in entries:
        mass = Fraction(numerator, divisor)
        assert (kind, colour, coord) not in masses
        masses[kind, colour, coord] = mass
        budget_usage[kind, colour != 0] += mass
    for (kind, _), mass in budget_usage.items():
        assert mass <= TAIL_BUDGETS[kind]
    exact_minimum = min(
        sum(masses.get((k, c, footprint(k, row, col)), 0)
            for k in range(3) for c in (0, colour))
        for colour, row, col in chosen
    )
    assert exact_minimum == value
    assert set(weights) <= chosen
    weighted = [item for item, copies in weights.items() for _ in range(copies)]
    assert capacity(weighted) / len(weighted) == value


def main():
    remaining = set()
    for f15, r15 in product([None, *sorted(CELLS)], [None, *product((1, 2), sorted(CELLS))]):
        chosen = sorted(demands(f15, r15))
        # Every infinite-series tail budget strictly exceeds its finite counterpart.
        # Thus equality of the relaxed bound with demand also excludes finite heights.
        if all(capacity(subset) > n for n in range(1, len(chosen) + 1)
               for subset in combinations(chosen, n)):
            remaining.add((f15, r15))
    assert remaining == (
        {((0, j), (2, (0, k))) for j, k in product(range(1, 4), repeat=2) if j != k}
        | {((1, j), (1, (1, 0))) for j in range(1, 4)}
        | {((1, j), (2, (0, j))) for j in range(1, 4)}
    )

    # 0, 1, 2 refer to pure 3 tails, pure 5 tails, and mixed tails.
    # Portfolio 0 is the fragment, portfolios 1 and 2 are the repair colours.
    exact_primal_dual(
        (0, 1), (2, (0, 2)),
        [(0, 0, 1, 20), (0, 1, 1, 10), (0, 2, 1, 10), (1, 0, 3, 10), (1, 1, 0, 10),
         (2, 0, (0, 3), 3), (2, 0, (1, 1), 14), (2, 0, (1, 2), 14),
         (2, 0, (1, 3), 4), (2, 1, (1, 0), 4), (2, 2, (0, 3), 31)],
        40, Fraction(11, 10), TYPE_ONE_WEIGHTS,
    )
    exact_primal_dual(
        (1, 1), (1, (1, 0)),
        [(0, 0, 0, 5), (0, 0, 1, 11), (0, 2, 0, 16), (1, 0, 2, 4), (1, 0, 3, 4),
         (1, 2, 3, 8), (2, 0, (1, 2), 18), (2, 0, (1, 3), 10), (2, 1, (1, 3), 8),
         (2, 2, (0, 1), 12), (2, 2, (0, 2), 8)],
        32, Fraction(33, 32), TYPE_TWO_WEIGHTS,
    )
    exact_primal_dual(
        (1, 1), (2, (0, 1)),
        [(0, 0, 1, 20), (0, 1, 1, 5), (0, 2, 0, 15), (1, 0, 3, 10), (1, 2, 2, 5),
         (1, 2, 3, 5), (2, 0, (0, 2), 13), (2, 0, (1, 2), 16), (2, 0, (1, 3), 6),
         (2, 1, (1, 0), 16), (2, 2, (0, 2), 8), (2, 2, (0, 3), 11)],
        40, Fraction(41, 40), TYPE_THREE_WEIGHTS,
    )
    print("153 configurations; 141 excluded; 3 remaining orbits with exact optima 11/10, 33/32, 41/40")

    budgets = (Fraction(13, 27), Fraction(1, 5), Fraction(7, 9))
    assert capacity(TYPE_TWO_WEIGHTS.elements(), budgets) / TYPE_TWO_WEIGHTS.total() == Fraction(169, 180) < 1
    assert capacity(TYPE_THREE_WEIGHTS.elements(), budgets) / TYPE_THREE_WEIGHTS.total() == Fraction(1259, 1350) < 1
    first = capacity(TYPE_ONE_WEIGHTS.elements(), budgets)
    assert first == Fraction(227, 45)
    assert first - 1 < 5 and first - Fraction(1, 5) < 5  # F9 and F25 are forced.
    assert first - Fraction(1, 3) * Fraction(1, 5) == Fraction(224, 45) < 5
    print("The forced overlap rules out the last case at period 3^4 * 5^2")

    budgets = (Fraction(40, 81), Fraction(1, 5), Fraction(107, 135))
    assert capacity(TYPE_TWO_WEIGHTS.elements(), budgets) / TYPE_TWO_WEIGHTS.total() == Fraction(517, 540) < 1
    assert capacity(TYPE_THREE_WEIGHTS.elements(), budgets) / TYPE_THREE_WEIGHTS.total() == Fraction(3851, 4050) < 1
    first = capacity(TYPE_ONE_WEIGHTS.elements(), budgets)
    assert first == Fraction(139, 27)
    slack = first - 5
    assert slack == Fraction(4, 27)
    assert min(1, Fraction(1, 3), Fraction(1, 5), Fraction(4, 9), Fraction(2, 9)) > slack
    star_overlap = (Fraction(1, 3) + Fraction(1, 9)) * Fraction(1, 5)
    assert star_overlap == Fraction(4, 45)
    slack -= star_overlap
    assert slack == Fraction(8, 135)
    assert min(Fraction(1, 15), Fraction(1, 9)) > slack
    print("Additional forced intersections rule out period 3^5 * 5^2")


if __name__ == "__main__":
    main()
