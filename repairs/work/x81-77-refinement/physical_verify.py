"""Independent integer-period replay of the proposed mod-27 weight certificates."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
from runpy import run_path

import numpy as np


HERE = Path(__file__).resolve().parent
WORK = HERE.parent
OWNER = WORK / "x81-weight-lp"
P, Q = 163109640995930, 57529426333287
M = 6237
DS = tuple(d for d in range(2, M + 1) if M % d == 0)
ANCHORS = (3, 7, 9, 11, 21, 27, 33, 63, 77, 81, 99)
FREE = tuple(d for d in DS if d not in ANCHORS)
SITES = np.arange(M, dtype=np.int64)


def axis_before(prime):
    """Enumerate literal numeric row labels with no equality-pattern shortcut."""
    for first, second in product((1, 2), (2, 4, 5, 7, 8)):
        for shallow, deep, pair in product(range(1, prime), repeat=3):
            before = tuple(frozenset(d for d in range(1, prime)
                                     if (z % 3 != first or d != shallow)
                                     and (z != second or d != deep))
                           for z in range(9))
            signature = (
                tuple(map(len, before)),
                tuple(int(pair in row) for row in before),
                tuple(prime - 1 - (z % 3 == first) for z in range(9)),
            )
            yield signature, pair, before


def axis_orbits(prime, target_indices, root):
    all_before = defaultdict(list)
    for signature, pair, before in axis_before(prime):
        all_before[signature].append((pair, before))
    keys = sorted(all_before)
    assert len(keys) == 39
    result = {}
    for index in target_indices:
        hist = Counter()
        representatives = {}
        for pair, before in all_before[keys[index]]:
            for actual_strip in range(prime):
                after = []
                for z, row in enumerate(before):
                    if z % 3 == root:
                        chosen = actual_strip if actual_strip in row else pair if pair in row else min(row)
                        after.append(row - {chosen})
                    else:
                        after.append(row)
                assert all(actual_strip not in after[z] for z in range(root, 9, 3))
                # For the literal CRT group, digits are freely permutable.
                # Preserve each digit's cell incidence and mark the 77 digit.
                footprints = [tuple(int(digit in row) for row in after) for digit in range(prime)]
                orbit = (footprints[pair], tuple(sorted(footprints[:pair] + footprints[pair + 1:])))
                hist[orbit] += 1
                representatives.setdefault(orbit, (pair, tuple(after)))
        result[index] = [(count, representatives[key]) for key, count in sorted(hist.items())]
        assert sum(count for count, _ in result[index]) == len(all_before[keys[index]]) * prime
    return result


def all_ternary_phases():
    profiles = defaultdict(list)
    for r27, r81 in product(range(27), range(81)):
        if any((r27 % 3 == 0, r27 % 9 == 1, r81 % 3 == 0, r81 % 9 == 1, r81 % 27 == r27)):
            continue
        live = {r for r in range(81) if r % 3 and r % 9 != 1 and r % 27 != r27 and r != r81}
        counter = [Counter(x % d for x in live) for d in (9, 27, 81)]
        profile = tuple(tuple(max(c[k] for k in range(z, d, 9)) for z in range(9))
                        for c, d in zip(counter, (9, 27, 81)))
        # Child order for pulling back the producer's canonical mod-27 law.
        # Leaves within a child all have the same weight.
        mapping = {}
        shape = []
        for z in range(9):
            children = sorted(range(z, 27, 9), key=lambda child: (counter[1][child], child))
            for index, child in enumerate(children):
                mapping[child] = z + 9 * index
            shape.append(tuple(counter[1][child] for child in children))
        profiles[profile].append((r27, r81, live, mapping, tuple(shape)))
    return [profiles[key] for key in sorted(profiles)]


def q1_counts(left, right):
    pair7, rows7 = left
    pair11, rows11 = right
    return tuple(sum(x % 7 in a and x % 11 in b and (x % 7, x % 11) != (pair7, pair11)
                     for x in range(77))
                 for a, b in zip(rows7, rows11))


def physical_score(left, right, live, mapping, weight):
    pair7, rows7 = left
    pair11, rows11 = right
    present = np.array([
        int(x % 81) in live
        and int(x % 7) in rows7[x % 9]
        and int(x % 11) in rows11[x % 9]
        and (x % 7 != pair7 or x % 11 != pair11)
        for x in SITES.tolist()
    ])
    residues = SITES[present]
    weighted = np.array([weight[mapping[x % 27]] for x in residues.tolist()], dtype=np.int64)
    assert max(weight.values()) * M < np.iinfo(np.int64).max
    caps = {}
    for d in DS:
        counts = np.zeros(d, dtype=np.int64)
        np.add.at(counts, residues % d, weighted)
        caps[d] = int(counts.max())
    mass = int(weighted.sum())
    holes = mass - sum(caps[d] for d in FREE)
    return holes, holes + sum(caps.values())


def main():
    patterns = json.loads((HERE / "result.json").read_bytes())["cases"]
    manifest = json.loads((OWNER / "manifest.json").read_bytes())
    weights = json.loads((OWNER / "native.json").read_bytes())["cases"]
    ternary = all_ternary_phases()
    assert len(ternary) == 25
    indices = [item["case"][2] for item in patterns]
    axis7 = axis_orbits(7, {ix // 39 for ix in indices}, 1)
    axis11 = axis_orbits(11, {ix % 39 for ix in indices}, 1)
    reports = []
    worst_ratio = Fraction(0)
    for pattern in patterns:
        profile, root, axis = pattern["case"]
        assert root == 1
        profile_shapes = sorted({phase[-1] for phase in ternary[profile]})
        by_debit = {tuple(case["q1"]): i for i, case in enumerate(pattern["geometries"])}
        certs = {(meta["family"], meta["geometry"]): weights[key]
                 for key, meta in manifest.items() if "geometry" in meta
                 and (meta["profile"], meta["root"], meta["axis_pair"]) == (profile, root, axis)}
        assert set(certs) == set(product(range(len(profile_shapes)), by_debit.values()))
        assert all(cert["status"] == "strict" for cert in certs.values())
        i7, i11 = divmod(axis, 39)
        count, represented = 0, 0
        seen = Counter()
        min_margin = None
        for (mult7, left), (mult11, right) in product(axis7[i7], axis11[i11]):
            geom = by_debit[q1_counts(left, right)]
            seen[geom] += mult7 * mult11
            for _, _, live, mapping, shape in ternary[profile]:
                family = profile_shapes.index(shape)
                cert = certs[family, geom]
                canonical_labels = sorted({mapping[x % 27] for x in live})
                assert len(canonical_labels) == len(cert["weights"])
                weight = dict(zip(canonical_labels, cert["weights"]))
                h, n = physical_score(left, right, live, mapping, weight)
                margin = P * h - Q * n
                assert h >= cert["h"] > 0
                assert margin >= cert["margin"] > 0
                assert n * cert["h"] <= cert["n"] * h
                worst_ratio = max(worst_ratio, Fraction(n, h), Fraction(cert["n"], cert["h"]))
                min_margin = margin if min_margin is None else min(min_margin, margin)
                count += 1
                represented += mult7 * mult11
        assert set(seen) == set(by_debit.values())
        reports.append({
            "case": pattern["case"],
            "checked_periods": count,
            "represented_label_assignments": represented,
            "physical_axis_assignments_by_geometry": list(sorted(seen.items())),
            "min_margin": min_margin,
        })
    supports = run_path(str(WORK / "x27" / "supports.py"))
    record = supports["record"](worst_ratio, [13, 17, 19, 23, 29, 31, 37, 41, 43, 47])
    assert record["all_positive"]
    print(json.dumps({"cases": reports, "worst_ratio": str(worst_ratio), "fresh": record}, indent=2))


if __name__ == "__main__":
    main()
