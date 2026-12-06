"""Replace the remaining decomposed caps by exact physical old-fibre caps."""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path
import json
import numpy as np


base = run_path(str(Path(__file__).with_name("replay.py")))
nine, P, Q = (base[key] for key in ("nine", "P", "Q"))
cases = [(9, 1, 520), (21, 1, 240)]


def ternary_representatives(profile):
    """One representative per 27-child count partition inside each mod-9 cell."""
    representatives = {}
    for row27, row81 in product(range(27), range(81)):
        if (row27 % 3 == 0 or row27 % 9 == 1 or row81 % 3 == 0
                or row81 % 9 == 1 or row81 % 27 == row27):
            continue
        live = [x for x in range(81)
                if x % 3 and x % 9 != 1 and x % 27 != row27 and x != row81]
        counters = [Counter(x % d for x in live) for d in (9, 27, 81)]
        actual = tuple(tuple(max(counters[k][r] for r in range(z, d, 9))
                             for z in range(9)) for k, d in enumerate((9, 27, 81)))
        if actual == profile:
            # Rooted permutations may reorder the 27-children within any cell,
            # and then independently reorder leaves within each 27-child.
            shape = tuple(tuple(sorted(counters[1][y] for y in range(z, 27, 9)))
                          for z in range(9))
            representatives.setdefault(shape, (row27, row81, live))
    return list(representatives.values())


def maximal_rows(rows):
    unique = [row for row in {tuple(map(int, v)) for v in rows} if any(row)]
    terms = [row for row in unique
             if not any(all(a <= b for a, b in zip(row, other))
                        for other in unique if other != row)]
    assert terms
    return tuple(sorted(terms))


def physical_model(live, left, right):
    pair7, rows7 = left
    pair11, rows11 = right
    active = tuple(sorted({t % 9 for t in live}))
    residues = np.array([
        t + 81 * ((a - t) * pow(81, -1, 7) % 7)
        + 567 * ((b - (t + 81 * ((a - t) * pow(81, -1, 7) % 7))) * pow(567, -1, 11) % 11)
        for t in live for a in rows7[t % 9] for b in rows11[t % 9] if (a, b) != (pair7, pair11)
    ])
    assert len(np.unique(residues)) == len(residues)
    position = np.array([active.index(x % 9) for x in residues])
    mass = tuple(map(int, np.bincount(position, minlength=len(active))))
    weighted = []
    for index, d in enumerate(nine["ds"]):
        if d == 1:
            continue
        coefficients = np.bincount((residues % d) * len(active) + position,
                                    minlength=d * len(active)).reshape(d, len(active))
        weighted.append((P if index in nine["free"] else Q, maximal_rows(coefficients)))
    return active, mass, tuple(weighted)


def main():
    relaxed = json.loads(Path(__file__).with_name("result.json").read_text(encoding="utf-8-sig"))
    axis7, axis11 = base["axis_patterns"](7, 1), base["axis_patterns"](11, 1)
    keys7, keys11 = sorted(axis7), sorted(axis11)
    output = []
    for profile_id, root, index in cases:
        bad = [g for case in relaxed["cases"] if case["case"] == [profile_id, root, index]
               for g in case["geometries"] if not g["clear"]]
        assert len(bad) == 1
        target_q1 = tuple(bad[0]["q1"])
        i7, i11 = divmod(index, len(keys11))
        profile = nine["profiles"]()[profile_id]
        ternary = ternary_representatives(profile)
        assert ternary
        signatures = Counter()
        physical_count = 0
        for left, right in product(axis7[keys7[i7]], axis11[keys11[i11]]):
            width = base["geometry"](profile, root, left, right)
            if width[2] != target_q1:
                continue
            physical_count += 1
            for _, _, live in ternary:
                model = physical_model(live, left, right)
                assert model[1] == base["model"](profile, width)[1]
                signatures[model] += 1
        assert physical_count == bad[0]["pattern_count"]
        records = [{"count": count, **base["optimize"](*key)}
                   for key, count in sorted(signatures.items())]
        output.append({
            "case": (profile_id, root, index),
            "ternary_representatives": [(r27, r81) for r27, r81, _ in ternary],
            "axis_patterns": physical_count,
            "signatures": len(records),
            "cleared": sum(r["clear"] for r in records),
            "records": records,
        })
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
