"""Phase-free exact capacity exclusion with sixteen conflicting quinary pairs."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import lcm, prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name('check_quinary_sixteen_independent.py')))
GAP = base['GAP']
CYLINDER = base['CYLINDER']
SMALL = (1, 3, 9)
OUTSIDERS = base['outside']
CAP = base['cap']
RANK_CUTOFF = F(1, 768)
ROWS = 16


def anchor_weights(anchor):
    values = sorted((CAP(lcm(anchor, d)) for _, d in OUTSIDERS), reverse=True)
    assert values[ROWS-1] > RANK_CUTOFF
    return [sum(values[:n]) for n in range(ROWS+1)]


def anchored_survivors(shapes):
    weights = {a: anchor_weights(a) for a in SMALL}
    survivors = {}
    for shape in shapes:
        for where in base['named_allocations'](shape, GAP, True):
            anchor = lcm(*(d for d, site in zip(SMALL, where) if site >= 0 and shape[site] == 1))
            for subset in range(1, 32):
                sites = {site for site in range(5) if subset >> site & 1}
                small = [d for d, site in zip(SMALL, where) if site in sites]
                outsiders = sum(shape[i] for i in sites) - len(small)
                capacity = weights[anchor][outsiders] + sum(CAP(lcm(anchor, d)) for d in small)
                if capacity < len(sites) * GAP:
                    break
            else:
                survivors.setdefault(shape, set()).add(where)
    return survivors


def exclude_double_anchor(k):
    # The total over the two outsider groups inside the cofactor-3 cylinder
    # costs at most the best k intersected labels. Adding the other cylinder's
    # mass twice safely bounds the contribution outside the cofactor-3 row.
    threshold = GAP - anchor_weights(3)[k] / 2
    assert threshold > RANK_CUTOFF
    candidates = [d for w, d in OUTSIDERS if w >= threshold]
    maxima = []
    for d in candidates:
        scores = sorted((min(w, CAP(lcm(3, e)) + CAP(lcm(d, e)))
                         for w, e in OUTSIDERS if e != d), reverse=True)
        assert scores[k-1] > RANK_CUTOFF
        maxima.append(sum(scores[:k]))
    largest = max(maxima)
    assert largest < 2 * GAP
    return largest


def exclude_triple_anchor():
    threshold = GAP - anchor_weights(9)[9] / 2
    weights = dict((d, w) for w, d in OUTSIDERS)
    largest_outsider = OUTSIDERS[0][0]
    assert threshold - largest_outsider > RANK_CUTOFF
    eligible = [d for w, d in OUTSIDERS if w >= threshold - largest_outsider]
    pairs = {frozenset((d, e)) for d, e in combinations(eligible, 2)
             if weights[d] + weights[e] >= threshold}
    assert pairs == {frozenset((11, 13))}
    remaining = [w for w, d in OUTSIDERS if d not in (11, 13)]
    assert remaining[8] > RANK_CUTOFF
    total = sum(remaining[:9])
    assert total < 2 * GAP
    return threshold, total


def exclude_two_parents(shapes):
    remaining = set()
    for left, right in combinations_with_replacement(sorted(shapes, key=lambda a: (sum(a), a)), 2):
        if sum(left) + sum(right) > ROWS:
            continue
        left_count, right_count = prod(left), prod(right)
        if (left_count + right_count) * CYLINDER < GAP:
            continue
        if not base['allocation_feasible'](left, GAP - right_count * CYLINDER, False):
            continue
        if not base['allocation_feasible'](right, GAP - left_count * CYLINDER, False):
            continue
        remaining.add((left, right))
    singletons2 = (1, 1, 2, 2, 2)
    singletons3 = (1, 1, 1, 2, 3)
    assert remaining == {(singletons3, singletons2), (singletons2, singletons2)}
    hole_threshold = GAP - 8 * CYLINDER
    assert hole_threshold > RANK_CUTOFF
    eligible = SMALL + tuple(d for w, d in OUTSIDERS if w >= hole_threshold)
    assert eligible == (1, 3, 9, 11)
    # Five singleton labels cannot be distinct. With four, the 11 singleton
    # must share a parent with 1 because its lcm with 3 or 9 cannot hold the gap.
    assert max(CAP(lcm(11, a)) for a in (3, 9)) < hole_threshold
    assert CAP(11) + CAP(9) < GAP
    return hole_threshold


def main():
    shapes = list(base['profiles'](1, ROWS, 5))
    assert len(shapes) == len(set(shapes))
    one_parent = anchored_survivors(shapes)
    expected = {
        (1, 2, 3, 4, 5): {(0, 1, 2)},
        (1, 2, 3, 4, 6): {(0, 1, 2)},
        (1, 2, 3, 5, 5): {(0, 1, 2)},
        (1, 2, 4, 4, 5): {(0, 1, 2), (0, 1, 3)},
        (1, 3, 3, 4, 5): {(0, 1, 2), (0, 2, 1)},
        (2, 2, 3, 4, 5): {(0, 1, 2), (1, 0, 2)},
    }
    assert one_parent == expected
    for shape, assignments in one_parent.items():
        if shape == (1, 3, 3, 4, 5):
            assert all(shape[where[2]] == 3 and where[0] == 0 for where in assignments)
            continue
        for where in assignments:
            assert shape[where[1]] == 2
            outsider_children = [shape[i] for i in range(5) if i not in where]
            assert len(outsider_children) == 2 and sum(outsider_children) in (9, 10)
    max9, max10 = map(exclude_double_anchor, (9, 10))
    triple_threshold, triple_upper = exclude_triple_anchor()
    min_two_parent = exclude_two_parents(shapes)
    # Three full parents have totals 5,5,5 or 5,5,6, hence at most four witnesses.
    assert ROWS == 3*5+1 and 4*CYLINDER < GAP
    print('One-parent profiles considered:', len(shapes))
    print('Double-anchor intersection bounds (9 and 10 labels):', max9, max10)
    print('Triple-anchor outsider-pair threshold and final upper:', triple_threshold, triple_upper)
    print('Two-parent per-parent hole lower bound:', min_two_parent)
    print('Excluded all one-, two-, and three-parent profiles with at most sixteen pairs.')


if __name__ == '__main__':
    main()
