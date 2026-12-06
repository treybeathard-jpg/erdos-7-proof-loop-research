"""Independent rational replay of AGY's five-colour LP.

The optimizer proposes multipliers. The Fraction checks certify the bound.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod



def check_seed():
    primes = (7, 11, 13, 17, 19)
    period = prod(primes)
    classes = [(p, r) for p in primes for r in range(5)]
    remaining = [x for x in range(period) if all(x % p >= 5 for p in primes)]
    for d in range(2, period + 1):
        if period % d or d in primes:
            continue
        for _ in range(5):
            if not remaining:
                break
            counts = Counter(x % d for x in remaining)
            r = min(counts, key=lambda residue: (-counts[residue], residue))
            classes.append((d, r))
            remaining = [x for x in remaining if x % d != r]
    hits = bytearray(period)
    for d, r in classes:
        for x in range(r, period, d):
            hits[x] += 1
    assert not remaining and min(hits) == 1
    assert len(set(classes)) == len(classes) == 136 and hits.count(1) == 41364
    assert max(Counter(d for d, _ in classes).values()) == 5
    witness = {474: 113847, 961: 72344, 3704: 247246, 3868: 230614, 3925: 205477}
    assert set(witness) == {r for d, r in classes if d == 4199}
    assert all(x % 4199 == r and hits[x] == 1 for r, x in witness.items())
    print("Private parent witnesses:", witness)
    return period, tuple(classes)


def model(pure5, live9, live25, same_colour, phase3, phase5):
    columns = range(int(pure5), 5)
    cells = list(product((1, 2), columns))
    axes = (("R", range(3)), ("C", range(5)), ("X", cells), ("G", (None,)))
    extra = F(23, 22) * F(29, 28) - 1
    budgets = (F(1, 6) + extra / 2, F(1, 20) + extra / 4,
               (1 + extra) / 8, extra)
    fragment_debits = (F(1, 9), F(1, 25), F(0), F(1, 23) + F(1, 29))
    constraints = []
    positive_row = {}
    slack = ("slack",)

    def add_budget(variables, rhs):
        row = len(constraints)
        terms = {var: F(1) for var in variables}
        for var in terms:
            positive_row[var] = row
        constraints.append((terms, rhs))

    for cell in cells:
        add_budget([("hole", cell)], F(1, 15))
    for (axis, sites), budget, debit in zip(axes, budgets, fragment_debits):
        add_budget(
            [("fragment", axis, site) for site in sites],
            budget - pure5 * debit,
        )
        add_budget(
            [(colour, axis, site) for colour in range(4) for site in sites],
            budget,
        )

    def charges(owner, a, b):
        return {
            (owner, "R", a): F(-1, 5),
            (owner, "C", b): F(-1, 3),
            (owner, "X", (a, b)): F(-1),
            (owner, "G", None): F(-1, 15),
        }

    for a, b in cells:
        cell = (a, b)
        hole = ("hole", cell)
        survivor = F(1)
        if pure5:
            survivor = F(22, 23) * F(28, 29)
            if live9 and a == 1:
                survivor *= F(2, 3)
            if live25 and b == 1:
                survivor *= F(4, 5)
        constraints.append(({hole: F(-1), **charges("fragment", a, b)}, -survivor / 15))
        for colour in range(4):
            bare_hits = int(colour == 0 and a == phase3)
            bare_hits += int(colour == int(not same_colour) and b == phase5)
            constraints.append((
                {slack: F(1), hole: F(1), **charges(colour, a, b)},
                F(bare_hits, 15),
            ))
    return constraints, positive_row, slack


def certify(*case):
    from scipy.optimize import linprog

    constraints, positive_row, slack = model(*case)
    variables = [slack, *positive_row]
    data = [[float(terms.get(var, 0)) for var in variables]
            for terms, _ in constraints]
    result = linprog(
        [-1] + [0] * len(positive_row),
        A_ub=data,
        b_ub=[float(rhs) for _, rhs in constraints],
        bounds=[(None, None)] + [(0, None)] * len(positive_row),
        method="highs",
    )
    assert result.success
    multipliers = [
        max(F(0), F(-float(value)).limit_denominator(10**6))
        for value in result.ineqlin.marginals
    ]

    def combined(var):
        return sum(weight * terms.get(var, 0)
                   for weight, (terms, _) in zip(multipliers, constraints))

    scale = combined(slack)
    assert scale > 0
    multipliers = [weight / scale for weight in multipliers]
    coefficients = {var: combined(var) for var in positive_row}
    repairs = {}
    for var, coefficient in coefficients.items():
        row = positive_row[var]
        repairs[row] = max(repairs.get(row, F(0)), -coefficient)
    for row, repair in repairs.items():
        multipliers[row] += repair

    assert all(weight >= 0 for weight in multipliers)
    assert combined(slack) == 1
    assert all(combined(var) >= 0 for var in positive_row)
    bound = sum(weight * rhs for weight, (_, rhs) in zip(multipliers, constraints))
    assert bound < 0, (case, bound)
    return bound


def main():
    check_seed()
    cases = []
    for pure5 in (False, True):
        flags = list(product((False, True), repeat=2)) if pure5 else [(False, False)]
        cases.extend((pure5, live9, live25, same, a, b)
                     for (live9, live25), same, a, b
                     in product(flags, (False, True), range(3), range(5)))
    worst, configuration = max((certify(*case), case) for case in cases)
    assert len(cases) == 150
    assert worst <= F(-490057, 708754200), worst
    print(f"Certified {len(cases)} cases. Maximum upper bound on slack: {worst}, case {configuration}")


if __name__ == "__main__":
    main()
