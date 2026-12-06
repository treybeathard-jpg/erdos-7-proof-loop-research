"""Native exact comparison of the X81 strip bounds before and after the 77 debit."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path
import json


WORK = Path(__file__).resolve().parents[1]
P, Q = 163109640995930, 57529426333287
cases = [(9, 1, 513), (9, 1, 520), (21, 1, 240), (21, 1, 247)]
nine = run_path(str(WORK / "x81-uniform-critic" / "nine.py"))


def axis_patterns(prime, root):
    """Return exact retained digit sets indexed by the existing profile tuple."""
    catalogue = defaultdict(set)
    for shallow, deep, pair in product((1, 2, 3), repeat=3):
        for shallow_cell, deep_cell in product((1, 2), (2, 4, 5, 7, 8)):
            before = [
                set(range(1, prime))
                - ({shallow} if cell % 3 == shallow_cell else set())
                - ({deep} if cell == deep_cell else set())
                for cell in range(9)
            ]
            profile = (
                tuple(map(len, before)),
                tuple(int(pair in row) for row in before),
                tuple(prime - 1 - (cell % 3 == shallow_cell) for cell in range(9)),
            )
            # One additional nonzero symbol exhausts unnamed exterior labels.
            for strip in range(5):
                after = []
                for cell, row in enumerate(before):
                    fallback = pair if pair in row else min(row)
                    removed = strip if strip in row else fallback
                    after.append(tuple(sorted(row - {removed} if cell % 3 == root else row)))
                assert all(strip not in after[cell] for cell in range(root, 9, 3))
                catalogue[profile].add((pair, tuple(after)))
    assert sorted(catalogue) == [tuple(map(tuple, row.tolist())) for row in nine["axis"](prime)]
    return catalogue


def geometry(profile, root, left, right):
    pair7, rows7 = left
    pair11, rows11 = right
    width7, width11 = tuple(map(len, rows7)), tuple(map(len, rows11))
    q1 = tuple(len(s) * len(t) - (pair7 in s and pair11 in t) for s, t in zip(rows7, rows11))
    for cell, (s, t) in enumerate(zip(rows7, rows11)):
        assert q1[cell] == sum(
            x % 7 in s and x % 11 in t and (x % 7, x % 11) != (pair7, pair11)
            for x in range(77)
        )
    return width7, width11, q1


def model(profile, widths, relaxed_q1=None):
    width7, width11, q1 = widths
    leaf = tuple(map(int, profile[0]))
    cells = tuple(cell for cell, count in enumerate(leaf) if count)
    mass = tuple(q1[cell] * leaf[cell] for cell in cells)
    cap_terms = []
    for depth, leaf_cap in enumerate((leaf, leaf, *profile)):
        for width in (q1 if relaxed_q1 is None else relaxed_q1, width11, width7, (1,) * 9):
            coeff = tuple(int(width[cell] * leaf_cap[cell]) for cell in cells)
            if depth == 0:
                terms = (coeff,)
            elif depth == 1:
                terms = tuple(tuple(val if cell % 3 == root else 0 for val, cell in zip(coeff, cells))
                              for root in (1, 2))
            else:
                terms = tuple(tuple(val if i == j else 0 for j in range(len(cells)))
                              for i, val in enumerate(coeff))
            cap_terms.append(tuple(sorted(set(terms))))
    weighted = [(P if index in nine["free"] else Q, terms)
                for index, terms in enumerate(cap_terms) if index]
    return cells, mass, weighted


def optimum_plane(weights, weighted_caps):
    plane = [0] * len(weights)
    for factor, terms in weighted_caps:
        winner = max(terms, key=lambda row: sum(a * b for a, b in zip(row, weights)))
        for index, coeff in enumerate(winner):
            plane[index] += factor * coeff
    return tuple(plane)


def pack(planes, mass, offset):
    """Solve the positive zero-sum game on offset minus normalized costs."""
    cols, rows = len(planes), len(mass)
    normalized = [[offset - Fraction(plane[i], mass[i]) for plane in planes]
                  for i in range(rows)]
    assert all(value > 0 for row in normalized for value in row)
    tab = [
        row + [Fraction(i == j) for j in range(rows)] + [Fraction(1)]
        for i, row in enumerate(normalized)
    ]
    tab.append([Fraction(-1)] * cols + [Fraction(0)] * (rows + 1))
    basis = list(range(cols, cols + rows))
    while True:
        entering = next((j for j, reduced in enumerate(tab[-1][:-1]) if reduced < 0), None)
        if entering is None:
            break
        leaving = min((tab[i][-1] / tab[i][entering], basis[i], i)
                      for i in range(rows) if tab[i][entering] > 0)[2]
        pivot = tab[leaving][entering]
        tab[leaving] = [entry / pivot for entry in tab[leaving]]
        for i, row in enumerate(tab):
            if i != leaving and row[entering]:
                mult = row[entering]
                tab[i] = [a - mult * b for a, b in zip(row, tab[leaving])]
        basis[leaving] = entering
    primal = [Fraction(0)] * cols
    for i, j in enumerate(basis):
        if j < cols:
            primal[j] = tab[i][-1]
    dual = tab[-1][cols:cols + rows]
    assert all(value >= 0 for value in (*primal, *dual))
    assert sum(primal) == sum(dual) == tab[-1][-1] > 0
    assert all(sum(coeff * val for coeff, val in zip(row, primal)) <= 1 for row in normalized)
    assert all(sum(coeff * val for coeff, val in zip(col, dual)) >= 1 for col in zip(*normalized))
    return primal, dual


def optimize(cells, mass, weighted):
    weight = [Fraction(1, size * len(mass)) for size in mass]
    offset = 1 + max(Fraction(coeff, size) for coeff, size in zip(
        (sum(factor * max(row[i] for row in terms) for factor, terms in weighted)
         for i in range(len(mass))), mass))
    planes = []
    while True:
        plane = optimum_plane(weight, weighted)
        if plane in planes:
            break
        planes.append(plane)
        mixture, dual = pack(planes, mass, offset)
        weight = [val / (sum(dual) * size) for val, size in zip(dual, mass)]
    score = sum(a * b for a, b in zip(plane, weight))
    assert score == offset - 1 / sum(mixture)
    mixture = [value / sum(mixture) for value in mixture]
    assert sum(mixture) == 1
    assert all(sum(value * row[i] for value, row in zip(mixture, planes)) >= score * size
               for i, size in enumerate(mass))
    return {
        "clear": score < P - Q,
        "score_minus_threshold": str(score - (P - Q)),
        "cells": cells,
        "mass_coefficients": mass,
        "weights": list(map(str, weight)),
        "dual_witness": [(str(value), row) for value, row in zip(mixture, planes) if value],
    }


def main():
    profiles = nine["profiles"]()
    axis7, axis11 = axis_patterns(7, 1), axis_patterns(11, 1)
    keys7, keys11 = sorted(axis7), sorted(axis11)
    records = []
    for profile_id, root, axis_pair in cases:
        assert root == 1
        index7, index11 = divmod(axis_pair, len(keys11))
        key7, key11 = keys7[index7], keys11[index11]
        profile = profiles[profile_id]
        geometric_groups = defaultdict(int)
        for left, right in product(axis7[key7], axis11[key11]):
            geometric_groups[geometry(profile, root, left, right)] += 1
        widths7 = tuple(key7[0][i] - (i % 3 == root) for i in range(9))
        widths11 = tuple(key11[0][i] - (i % 3 == root) for i in range(9))
        all_pair = tuple(a * b for a, b in zip(key7[1], key11[1]))
        old_lower = tuple(a * b - loss for a, b, loss in zip(widths7, widths11, all_pair))
        old_upper = tuple(a * b - (loss if i % 3 != root else 0)
                          for i, (a, b, loss) in enumerate(zip(widths7, widths11, all_pair)))
        baseline = optimize(*model(profile, (widths7, widths11, old_lower), old_upper))
        assert not baseline["clear"]
        results = []
        for widths, count in sorted(geometric_groups.items()):
            assert widths[:2] == (widths7, widths11)
            assert all(a <= b <= c for a, b, c in zip(old_lower, widths[2], old_upper))
            results.append({"q1": widths[2], "pattern_count": count, **optimize(*model(profile, widths))})
        records.append({
            "case": (profile_id, root, axis_pair),
            "axis_patterns": (len(axis7[key7]), len(axis11[key11])),
            "baseline": baseline,
            "exact_cases": len(results),
            "cleared": sum(r["clear"] for r in results),
            "geometries": results,
        })
    print(json.dumps({"threshold": f"{P}/{Q}", "cases": records}, indent=2))


if __name__ == "__main__":
    main()
