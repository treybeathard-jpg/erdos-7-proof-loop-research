"""Exact finite audit of the masked head when exactly three 289 rows are effective."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import platform
from random import Random
import sys


INPUT_SHA = "8a80007ad2f6e9540f57c8b9e6ec2e36abc1d2839cbe1ecd88cce2d68042d875"
X, Y, Z = range(7), range(9), range(13)
PLANE = set(product(X, Y))


def sliced(rows):
    b, a, c, d = rows
    return [
        ({(x, y) for x, j in a if j == r for y in Y}
         | {(x, y) for y, j in c if j == r for x in X}
         | {(x, y) for x, y, j in d if j == r}) - b
        for r in Z
    ]


def literal(rows):
    b, a, c, d = rows
    return [
        {(x, y) for x, y in PLANE if (x, y) not in b
         and ((x, r) in a or (y, r) in c or (x, y, r) in d)}
        for r in Z
    ]


def loss_terms(rows, classes289):
    cells = sliced(rows)
    assert cells == literal(rows)
    native_counts = Counter(a % 17 for a in classes289)
    assert len(set(classes289)) == 3 and set(native_counts).issubset(Z)
    squarefree_cells = sum(map(len, cells))
    weighted_cells = sum(native_counts[r]*len(cells[r]) for r in Z)
    nominal = 9*len(rows[1]) + 7*len(rows[2]) + len(rows[3])
    assert squarefree_cells <= nominal <= 68
    return 4-len(rows[0]), 68-squarefree_cells, weighted_cells


def check_physical_roster(rows, classes289, pure17):
    period = max(m for m, _ in pure17)
    assert pure17 >= {(17, r) for r in range(13, 17)}
    assert {a for m, a in pure17 if m == 289 and a % 17 in Z} == set(classes289)
    alive_by_root = Counter(n % 17 for n in range(period) if not any(n % m == a for m, a in pure17))
    total = sum(alive_by_root.values())
    assert total > 0 and set(alive_by_root) == set(Z)
    weights = [F(alive_by_root[r], total) for r in Z]
    t = Counter(a % 17 for a in classes289)
    assert all(z <= F(68, 871)*(1-F(t[r], 17)) for r, z in enumerate(weights))
    observed = sum(F(len(q), 63)*z for q, z in zip(literal(rows), weights))
    _, cell_loss, weighted_cells = loss_terms(rows, classes289)
    bounded = F(68, 871*63)*(68-cell_loss-F(weighted_cells, 17))
    assert observed <= bounded
    return str(observed), str(bounded)


def main():
    source, destination = map(Path, sys.argv[1:])
    raw = source.read_bytes()
    assert sha256(raw).hexdigest() == INPUT_SHA
    receipt = json.loads(raw)
    data = next(row for row in receipt["results"] if row["effective_289_cap"] == 3)
    assert data["balanced_axes"] == [11, 13] and data["bare17"] == 4
    assert F(data["pure_17_union_cap"]) == F(285, 1156)
    base = F(data["upper"])
    beta13 = F(data["early_betas"]["13"])
    beta17 = F(data["early_betas"]["17"])
    w13, w17 = beta13/63, beta17*F(68, 871*63)
    assert base-w13 < 1 and base-w17 < 1
    assert base-F(14, 17)*w17 < 1 <= base-F(13, 17)*w17

    b = {(0, y) for y in range(4)}
    a = {(1, r) for r in (0, 3, 4, 5)}
    c = {(4, r) for r in (6, 7, 8, 9)}
    d = {(2, y, 0) for y in range(5, 9)}
    squares = (0, 1, 2)
    weight13 = b, a, c, d
    assert loss_terms(weight13, squares) == (0, 0, 13)
    weight14 = b, {(1, r) for r in (3, 4, 5, 10)}, {(y, r) for y, r in ((4, 0), (5, 0), (4, 8), (4, 9))}, {(2, y, 11) for y in range(5, 9)}
    assert loss_terms(weight14, squares) == (0, 0, 14)
    one_overlap = b, a, c, (d-{(2, 5, 0)}) | {(1, 5, 0)}
    assert loss_terms(one_overlap, squares)[1] == 1
    masked_by_143 = b, a, c, (d-{(2, 5, 0)}) | {(0, 0, 0)}
    assert loss_terms(masked_by_143, squares)[1] == 1

    roster = {(17, r) for r in range(13, 17)}
    roster |= {(289, a) for a in squares} | {(289, 13)}
    roster |= {(4913, 17+289*j) for j in range(4)}
    roster |= {(83521, 1+4913*j) for j in range(4)}
    header = [check_physical_roster(q, squares, roster) for q in (weight13, weight14, one_overlap, masked_by_143)]

    random = Random(1713289)
    families = [list(product(X, Y)), list(product(X, Z)), list(product(Y, Z)), list(product(X, Y, Z))]
    classes = [r+17*j for r in Z for j in range(17)]
    profiles = 1200
    for i in range(profiles):
        rows = [set(random.sample(space, 4 if i % 2 else random.randrange(5))) for space in families]
        b_loss, cell_loss, weighted = loss_terms(rows, random.sample(classes, 3))
        total = base-w13*b_loss-w17*(cell_loss+F(weighted, 17))
        assert (total >= 1) == (b_loss == 0 and cell_loss == 0 and weighted <= 13)

    out = {
        "system": platform.system(), "python": platform.python_version(),
        "checker_sha256": sha256(Path(__file__).read_bytes()).hexdigest(), "input_sha256": INPUT_SHA,
        "base": str(base), "one_143_slot_weight": str(w13), "one_17_cell_weight": str(w17),
        "missing_143_upper": str(base-w13), "single_cell_loss_upper": str(base-w17),
        "last_retained_weighted_cells": 13, "last_retained_upper": str(base-F(13, 17)*w17),
        "first_excluded_weighted_cells": 14, "first_excluded_upper": str(base-F(14, 17)*w17),
        "physical_weight_controls": header, "independent_plane_checks": profiles+4,
    }
    destination.write_text(json.dumps(out, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
