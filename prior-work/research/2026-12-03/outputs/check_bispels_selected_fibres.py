"""Replay the terminal-31 Bispels donor layout and saturated chain graph.

Run with Python 3.10+ and bispels-donor-31-templates.json in the same folder.
Uses only the standard library.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import json
from itertools import combinations, product
from math import prod
from pathlib import Path


BASELINE = dict(zip((5, 7, 11, 13, 17, 19, 23, 29, 31), (3, 5, 3, 7, 13, 11, 11, 25, 30)))
CROSS_WITNESS = dict(zip(BASELINE, (4, 6, 3, 12, 7, 4, 4, 14, 30)))
AXIS_WITNESSES = {
    5: (3, 6, 7, 12, 7, 5, 22, 12, 30),
    7: (3, 5, 7, 11, 12, 18, 13, 26, 30),
    11: (2, 5, 3, 12, 4, 9, 20, 4, 30),
    19: (4, 6, 10, 12, 9, 11, 4, 13, 30),
}
AXIS_MILLI_UPPER = {5: 987, 7: 973, 11: 945, 13: 917, 17: 966,
                    19: 862, 23: 915, 29: 832, 31: 827}
MULTI_AXIS_WITNESSES = {
    (7, 31): (3, 5, 7, 8, 9, 18, 21, 24, 30),
    (11, 29): (2, 5, 3, 11, 12, 4, 7, 25, 30),
    (11, 31): AXIS_WITNESSES[11],
    (13, 17): (2, 5, 10, 7, 13, 6, 18, 9, 30),
    (13, 19): (2, 4, 8, 7, 16, 11, 17, 12, 30),
    (13, 23): (2, 5, 5, 7, 5, 18, 11, 4, 30),
    (13, 29): tuple(BASELINE.values()),
    (13, 31): AXIS_WITNESSES[7],
    (17, 19): tuple(CROSS_WITNESS.values()),
    (17, 23): tuple(CROSS_WITNESS.values()),
    (17, 29): (2, 6, 6, 12, 13, 4, 8, 25, 30),
    (17, 31): tuple(CROSS_WITNESS.values()),
    (19, 23): tuple(CROSS_WITNESS.values()),
    (19, 29): (3, 4, 10, 10, 13, 11, 18, 25, 30),
    (19, 31): tuple(CROSS_WITNESS.values()),
    (23, 29): tuple(BASELINE.values()),
    (23, 31): tuple(CROSS_WITNESS.values()),
    (29, 31): tuple(BASELINE.values()),
    (17, 23, 29): (2, 5, 5, 3, 13, 4, 11, 25, 30),
    (17, 23, 31): tuple(CROSS_WITNESS.values()),
    (17, 29, 31): (2, 5, 4, 5, 13, 4, 16, 25, 30),
    (19, 23, 31): tuple(CROSS_WITNESS.values()),
    (19, 29, 31): (2, 4, 9, 7, 4, 11, 17, 25, 30),
    (23, 29, 31): (2, 5, 5, 10, 16, 17, 11, 25, 30),
}


def active(templates, site):
    rows = set()
    for template in templates:
        ternary = [(1, 0)]
        exterior = []
        for p, low, high, prefix, digit in template:
            labels = [(p**e, prefix + digit * p**(e - 1)) for e in range(low, high + 1)]
            if p == 3:
                ternary = labels
            else:
                exterior.append([(d, r) for d, r in labels if site[p] % d == r])
        for factors in product(*exterior):
            rows.update((factors, d, r) for d, r in ternary)
    return frozenset(rows)


def verify_numeric_duplicates(templates):
    # Numerical labels collide only on overlapping rectangular exponent ranges
    # for the same prime support. Each coordinate difference has the form
    # A + B*p**(e-1), determined by its endpoint values.
    by_support = defaultdict(list)
    for template in templates:
        ordered = sorted(template)
        by_support[tuple(row[0] for row in ordered)].append(ordered)
    different_phases = []
    for records in by_support.values():
        for left, right in combinations(records, 2):
            ranges = [(max(a[1], b[1]), min(a[2], b[2])) for a, b in zip(left, right)]
            if any(low > high for low, high in ranges):
                continue
            conflict = any(
                a[3] + a[4] * a[0]**(e - 1) != b[3] + b[4] * b[0]**(e - 1)
                for a, b, (low, high) in zip(left, right, ranges)
                for e in {low, high}
            )
            assert conflict
            assert len(left) == 1 and left[0][0] == 3 and ranges == [(2, 2)]
            different_phases.append(frozenset((left[0][3], right[0][3])))
    assert set(different_phases) == {frozenset(pair) for pair in combinations((0, 3, 6), 2)}
    assert len(different_phases) == 3


def verify_full_lift(templates, chains, edges):
    grid = tuple(p for p in BASELINE if p != 31)
    caps = []
    for template in templates:
        outside = [tuple(row) for row in template if row[0] != 3]
        terminal_axis = [row for row in outside if row[0] == 31]
        if not terminal_axis:
            assert all(p in grid and (low, high, prefix) == (1, 30, 0) and 0 < b < p
                       for p, low, high, prefix, b in outside)
            continue
        assert len(terminal_axis) == 1
        q_row = terminal_axis[0]
        s = q_row[3]
        assert q_row == (31, 1, 1, s, 0) and 0 <= s <= 30
        if s == 0:
            assert template == [list(q_row)]
        elif len(outside) == 2:
            p_row = next(row for row in outside if row[0] != 31)
            assert len(template) == 2 and p_row[0] in grid and p_row[1:] == (s, s, 0, 0)
            caps.append((p_row[0], s))
        else:
            assert template == [[3, s, s, 2, 0], list(q_row)]
    assert Counter(caps) == Counter(product(grid, range(1, 31)))

    supports = {d: {p for p, _ in footprint}
                for family in chains.values() for d, footprint in family.items()}
    assert not set.intersection(*supports.values())
    lifted_vertices = sum(30**len(support) for support in supports.values())
    lifted_edges = sum(30**len(supports[left] | supports[right]) for left, right in edges)
    print("Lifted vertices:", lifted_vertices, "lifted edges:", lifted_edges)
    return supports, lifted_vertices, lifted_edges


def verify_tree_swaps(templates):
    """A swap at depth e moves precisely the depth-e chain siblings."""
    for template in templates:
        descriptor = next((tuple(row) for row in template if row[0] == 3), None)
        if descriptor is None:
            continue
        _, low, high, prefix, digit = descriptor
        is_chain = descriptor in ((3, 2, 30, 2, 1), (3, 2, 30, 2, 2))
        for depth in range(low, high + 1):
            phase = prefix + digit * 3**(depth - 1)
            for swap_depth in range(2, 31):
                parent = 3**(swap_depth - 1)
                if depth >= swap_depth and phase % parent == 2:
                    child = (phase // parent) % 3
                    image = phase + (3 - 2 * child) * parent if child else phase
                else:
                    image = phase
                expected = 2 + (3 - digit) * parent if is_chain and depth == swap_depth else phase
                assert image == expected


def number(row):
    exterior, ternary_modulus, _ = row
    return ternary_modulus * prod(modulus for modulus, _ in exterior)


def disjoint(rows):
    return all((a - b) % min(j, k) != 0 for (_, j, a), (_, k, b) in combinations(rows, 2))


def spine_accepts(common, height):
    if not disjoint(common):
        return False
    remaining = {
        phase for phase in range(9)
        if all(phase % modulus != residue
               for _, modulus, residue in common if modulus <= 9)
    }
    assert len(remaining) == 2
    for depth in range(2, height):
        modulus = 3**depth
        occupied = {r % modulus for _, j, r in common if j > modulus}
        if len(occupied) != 1 or not occupied <= remaining:
            return False
        parent = occupied.pop()
        remaining = {
            parent + child * modulus for child in range(3)
            if all(r != parent + child * modulus
                   for _, j, r in common if j == 3 * modulus)
        }
    return len(remaining) == 1


def audit_graph(templates):
    """Normalize each active template to its first-digit footprint."""
    pure = Counter()
    categories = Counter()
    exterior_only = set()
    direct_ternary = {}
    chains = {1: {}, 2: {}}
    terminals = {}
    grid = (5, 7, 11, 13, 17, 19, 23, 29)
    for template in templates:
        ternary = next((tuple(term) for term in template if term[0] == 3), None)
        exterior = [term for term in template if term[0] != 3]
        eligible = [
            [(e, (prefix + digit * p**(e - 1)) % p)
             for e in range(low, high + 1)
             if (prefix + digit * p**(e - 1)) % p]
            for p, low, high, prefix, digit in exterior
        ]
        if not all(eligible):
            continue
        assert all(len(factor) == 1 and factor[0][0] == 1 for factor in eligible)
        footprint = tuple(sorted(
            (term[0], options[0][1]) for term, options in zip(exterior, eligible)
        ))
        if not footprint:
            pure[ternary] += 1
        elif footprint[0][0] == 31:
            assert len(footprint) == 1
            digit = footprint[0][1]
            assert ternary == (3, digit, digit, 2, 0) and digit not in terminals
            terminals[digit] = ternary
        elif ternary is None or ternary == (3, 1, 1, 2, 0):
            assert all(p in grid for p, _ in footprint)
            categories[ternary] += 1
            if ternary is None:
                exterior_only.add(footprint)
            else:
                cofactor = prod(p for p, _ in footprint)
                assert cofactor not in direct_ternary
                direct_ternary[cofactor] = footprint
        else:
            assert all(p in grid for p, _ in footprint)
            assert ternary in ((3, 2, 30, 2, 1), (3, 2, 30, 2, 2))
            cofactor = prod(p for p, _ in footprint)
            assert all(cofactor not in group for group in chains.values())
            chains[ternary[4]][cofactor] = footprint

    assert pure == Counter(((3, 1, 1, 1, 0), (3, 2, 2, 0, 0),
                            (3, 2, 2, 3, 0), (3, 2, 2, 6, 0)))
    assert sorted(terminals) == list(range(1, 31))
    assert categories == {None: 55, (3, 1, 1, 2, 0): 53}, categories
    assert [len(chains[i]) for i in (1, 2)] == [6, 47]
    direct = exterior_only | set(direct_ternary.values())

    @cache
    def escape(patterns):
        """Find an assignment avoiding each exact partial digit pattern."""
        if () in patterns:
            return None
        if not patterns:
            return ()
        occurrences = Counter(p for pattern in patterns for p, _ in pattern)
        p = max(occurrences, key=lambda q: (occurrences[q], -q))
        for digit in range(1, p):
            remaining = {
                tuple((q, value) for q, value in pattern if q != p)
                for pattern in patterns
                if all(q != p or value == digit for q, value in pattern)
            }
            completion = escape(tuple(sorted(remaining)))
            if completion is not None:
                return ((p, digit),) + completion
        return None

    def avoid(patterns, fixed_items):
        fixed = dict(fixed_items)
        if len(fixed) < len(set(fixed_items)):
            return None
        patterns = {
            tuple((p, digit) for p, digit in pattern if p not in fixed)
            for pattern in patterns
            if all(p not in fixed or fixed[p] == digit for p, digit in pattern)
        }
        extra = escape(tuple(sorted(patterns)))
        if extra is None:
            return None
        return {p: dict(extra).get(p, fixed.get(p, 1)) for p in grid}

    # At a site where no direct footprint is active, there must be at least
    # one chain of both types. Prove this directly from the finite templates.
    for chain_family in chains.values():
        assert avoid(direct | set(chain_family.values()), ()) is None

    edges = {}
    adjacent = defaultdict(set)
    compatible = 0
    chain_footprints = set(chains[1].values()) | set(chains[2].values())
    for (left, left_footprint), (right, right_footprint) in product(
        chains[1].items(), chains[2].items()
    ):
        fixed = left_footprint + right_footprint
        if len(dict(fixed)) < len(set(fixed)):
            continue
        compatible += 1
        forbidden = direct | (chain_footprints - {left_footprint, right_footprint})
        witness = avoid(forbidden, fixed)
        if witness is None:
            continue
        assert all(witness[p] == digit for p, digit in fixed)
        assert all(not all(witness[p] == digit for p, digit in condition)
                   for condition in forbidden)
        edges[left, right] = {**witness, 31: 30}
        adjacent[left].add(right)
        adjacent[right].add(left)

    components = []
    unused = set(adjacent)
    while unused:
        vertices = {min(unused)}
        expanding = set(vertices)
        while expanding:
            expanding = set.union(*(adjacent[v] for v in expanding)) - vertices
            vertices |= expanding
        unused -= vertices
        components.append(vertices)
    print("Compatible footprint pairs:", compatible)
    print("Exact coactivation edges:", len(edges))
    print("Participating chains and components:", len(adjacent), sorted(map(len, components)))
    print("Participating type 1 and type 2:", len(adjacent.keys() & chains[1].keys()),
          len(adjacent.keys() & chains[2].keys()))
    forced = {}
    for cofactor, footprint in direct_ternary.items():
        other_direct = exterior_only | (set(direct_ternary.values()) - {footprint})
        for missing_kind in (1, 2):
            forbidden = other_direct | set(chains[missing_kind].values())
            point = avoid(forbidden, footprint)
            if point is not None:
                forced[cofactor] = {**point, 31: 30}
                break
    assert set(forced) == set(direct_ternary)
    return chains, edges, components, forced


def direct_profile(rows):
    exterior_only = any(d == 1 for _, d, _ in rows)
    direct = {number(row) for row in rows if row[0] and row[1] == 3}
    chain_kinds = {
        (phase - 2) // 3**29 for exterior, d, phase in rows
        if exterior and d == 3**30 and phase != 2
    }
    return exterior_only, direct, chain_kinds


def verify_free_common(templates, forced):
    # Two non-tight fibres witness the two missing depth-two chain slots.
    assert direct_profile(active(templates, BASELINE | {5: 2})) == (False, {15}, {2})
    assert direct_profile(active(templates, BASELINE | {11: 2})) == (False, {33}, {1})

    # Every chain and pure row keeps its activity when only this digit changes.
    # Thus all 30 terminal rows must cover fine address 2 in their own fibre.
    base = active(templates, BASELINE)
    assert len(base) == 63 and disjoint(base)
    assert (((31, 30),), 3**30, 2) in base
    without_terminal = base - {(((31, 30),), 3**30, 2)}
    assert all(2 % j != phase for _, j, phase in without_terminal)
    for s in range(1, 31):
        assert active(templates, BASELINE | {31: s}) == (
            without_terminal | {(((31, s),), 3**s, 2)}
        )

    # Replay a forcing fibre for each direct footprint with both low and
    # mixed higher indices. There are no active caps at terminal digit 30.
    q_primes = [p for p in BASELINE if p != 31]
    levels = {p: 30 if i % 2 else i + 2 for i, p in enumerate(q_primes)}
    for cofactor, point in forced.items():
        exterior_only, direct, kinds = direct_profile(active(templates, point))
        assert not exterior_only and direct == {3 * cofactor} and len(kinds) < 2
        lifted = {p: digit * p**(levels[p] - 1) if p != 31 else digit
                  for p, digit in point.items()}
        lifted_d = prod(p**levels[p] for p in levels if cofactor % p == 0)
        exterior_only, direct, lifted_kinds = direct_profile(active(templates, lifted))
        assert not exterior_only and direct == {3 * lifted_d} and lifted_kinds == kinds
    print("Both chain slots forced into terminal's root; 30 terminals and 53 direct footprints forced.")


def reciprocal(p, low, high):
    return sum(Fraction(1, p**e) for e in range(low, high + 1))


def marginal(templates, axes, point):
    return -Fraction(2, 9) + sum(
        prod(
            reciprocal(p, low, high) if p == 3 or p in axes else
            sum(point[p] % p**e == prefix + digit * p**(e - 1)
                for e in range(low, high + 1))
            for p, low, high, prefix, digit in template
        )
        for template in templates
    )


def verify_post_deletion_edits(templates):
    """Check strict capacity barriers without imposing pre-delete coverage."""
    global_sum = sum(
        prod(reciprocal(p, low, high) for p, low, high, _, _ in template)
        for template in templates
    ) - Fraction(2, 9)
    assert Fraction(211, 100) < global_sum < Fraction(212, 100)

    print("Post-deletion global reciprocal sum in (2.11, 2.12).")
    for axis, milli_bound in AXIS_MILLI_UPPER.items():
        point = dict(zip(BASELINE, AXIS_WITNESSES.get(axis, tuple(BASELINE.values()))))
        total = marginal(templates, (axis,), point)
        assert total < Fraction(milli_bound, 1000) < 1
        if axis == 31:
            assert total == Fraction(461, 558) - Fraction(63, 62 * 3**30)
        else:
            # The same original tight fibre lifts to a different residue
            # modulo this prime by changing the first-nonzero level from 1 to 2.
            raised = BASELINE | {axis: BASELINE[axis] * axis}
            rows = active(templates, raised)
            assert len(rows) == 63 and disjoint(rows)
            assert sum(Fraction(1, j) for _, j, _ in rows) == 1
    print("Verified strict averaged-deficit witnesses for all nine exterior axes.")
    for axes, digits in MULTI_AXIS_WITNESSES.items():
        assert marginal(templates, axes, dict(zip(BASELINE, digits))) < Fraction(999, 1000)
    assert Counter(map(len, MULTI_AXIS_WITNESSES)) == {2: 18, 3: 6}
    print("Verified strict witnesses for 18 two-axis sets and six three-axis sets.")


def main():
    fixture = Path(__file__).with_name("bispels-donor-31-templates.json")
    data = json.loads(fixture.read_text(encoding="utf-8-sig"))
    templates = data["templates"]
    verify_numeric_duplicates(templates)
    head = int(data["head"])
    sites = {tuple(BASELINE.items())}
    for p in BASELINE:
        for digit in range(p):
            sites.add(tuple((q, digit if q == p else value) for q, value in BASELINE.items()))
    tight_rows = [active(templates, dict(site)) for site in sorted(sites)]
    tight_rows = [rows for rows in tight_rows if sum(head // row[1] for row in rows) == head]
    assert len(sites) == 147 and len(tight_rows) == 65
    tight_scopes = Counter(tight_rows)
    assert sorted(tight_scopes.values()) == [1, 1, 63]
    scopes = list(tight_scopes)
    common = frozenset.intersection(*scopes)
    private = [scope - common for scope in scopes]
    assert len(common) == 34
    assert all(not left & right for left, right in combinations(private, 2))
    assert all(sorted(j for _, j, _ in block) == [3**d for d in range(2, 31)]
               for block in private)

    instances = frozenset.union(*scopes)
    labels = defaultdict(list)
    for row in instances:
        labels[number(row)].append(row)
    assert len(instances) == 121 and len(labels) == 119
    assert {n: sorted(row[2] for row in same_number)
            for n, same_number in labels.items() if len(same_number) > 1} == {9: [0, 3, 6]}
    assert all(len(scope) == 63 and disjoint(scope) for scope in scopes)
    assert all(sum(Fraction(1, j) for _, j, _ in scope) == 1 for scope in scopes)

    selected_rows = tight_rows
    signatures = defaultdict(list)
    for row in instances:
        if number(row) != 9:
            incidence = tuple(i for i, rows in enumerate(selected_rows) if row in rows)
            signatures[(row[1], incidence)].append(row)
    assert Counter(map(len, signatures.values())) == {1: 116, 2: 1}
    assert sum(len(incidence) == 65 for _, incidence in signatures) == 30

    assert spine_accepts(common, 30)
    empty_at_two = next(
        r for r in range(9)
        if all(r % j != a for _, j, a in common if j <= 9)
        and all(a % 9 != r for _, j, a in common if j > 9)
    )
    deep = min(row for row in common if row[1] == 3**30)
    altered_core = common - {deep} | {(deep[0], deep[1], empty_at_two)}
    assert disjoint(altered_core) and not spine_accepts(altered_core, 30)
    assert all(sum(Fraction(1, row[1]) for row in scope
                   if number(row) != 9 or row[2] == 0) == Fraction(7, 9)
               for scope in scopes)

    print("65 tight donor sites: common 34 row instances plus three private depth profiles.")
    print("The archived spine passes; disjoint-core perturbation fails; distinct load is 7/9.")


    chains, edges, components, forced = audit_graph(templates)
    assert len(edges) == 77
    assert list(map(len, components)) == [53]
    assert components[0] == set().union(*(set(family) for family in chains.values()))
    supports, lifted_vertices, lifted_edges = verify_full_lift(templates, chains, edges)
    assert (lifted_vertices, lifted_edges) == (29690340, 217038600)
    verify_tree_swaps(templates)
    for (left, right), point in edges.items():
        rows = active(templates, point)
        assert len(rows) == 63 and disjoint(rows)
        assert sum(Fraction(1, j) for _, j, _ in rows) == 1
        levels = {p: 30 if i % 2 else i + 2 for i, p in enumerate(BASELINE) if p != 31}
        lifted = {p: digit * p**(levels[p] - 1) if p != 31 else digit
                  for p, digit in point.items()}
        rows = active(templates, lifted)
        assert len(rows) == 63 and disjoint(rows)
        assert sum(Fraction(1, j) for _, j, _ in rows) == 1
        lifted_cofactors = {prod(p**levels[p] for p in supports[d]) for d in (left, right)}
        assert Counter(number(row) // row[1] for row in rows) == {
            1: 4, 31: 1, **dict.fromkeys(lifted_cofactors, 29)
        }

    new_scope = active(templates, CROSS_WITNESS)
    old_scope = max(tight_scopes, key=tight_scopes.get)
    assert disjoint(new_scope) and sum(Fraction(1, j) for _, j, _ in new_scope) == 1
    assert new_scope not in tight_scopes
    assert (new_scope & old_scope) - common == old_scope - common
    old_private = old_scope - common
    new_only = new_scope - old_scope
    assert {number(row) // row[1] for row in old_private} == {11}
    assert {number(row) // row[1] for row in new_only} == {455}
    assert len(new_scope & common) == 5
    print("Verified cross-scope reuse of cofactor 11 with new partner 455.")
    verify_free_common(templates, forced)
    verify_post_deletion_edits(templates)


if __name__ == "__main__":
    main()
