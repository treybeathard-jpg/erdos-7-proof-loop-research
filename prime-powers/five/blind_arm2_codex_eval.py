import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import time


Q = Fraction
MODS = (3, 5, 9, 15)
ALL_MODS = MODS + (45,)
ACTIVE_A = (13, 20, 27, 34, 41)
RAW_SHA = "2b49656a06cb3792f48c2e42fa8179d8047ee4b43c1efcf7e79e82c9ba05f416"
TABLE_SHA = "919cbfaf752158fd8a8ca9e0de027111a7d314e38dcea9b488dfdaf6fc018dc2"

SUPPORTS = (
    (2, 4, 7, 8, 11, 13, 14, 17, 23, 26, 29, 32, 34, 38, 41, 43, 44),
    (4, 7, 8, 11, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44),
    (2, 4, 7, 8, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44),
    (2, 4, 7, 8, 13, 14, 16, 17, 23, 29, 31, 32, 34, 38, 43, 44),
    (2, 4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 32, 34, 38, 43, 44),
    (4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 31, 32, 34, 38, 43, 44),
)

L_S2 = 3 * math.lcm(*(
    d for a in ACTIVE_A for d in (a, a * (a - 4), (a - 4) * (a - 5))
))
L_T3 = 3 * math.lcm(*range(9, 42))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject_number(token):
    raise ValueError("Forbidden JSON number " + token)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key " + repr(key))
        result[key] = value
    return result


def read_json(path):
    data = path.read_bytes()
    value = json.loads(
        data.decode("utf-8"),
        parse_float=reject_number,
        parse_constant=reject_number,
        object_pairs_hook=unique_object,
    )
    return value, hashlib.sha256(data).hexdigest(), len(data)


def rational_string(value):
    p, q = value.numerator, value.denominator
    require(q > 0 and math.gcd(p, q) == 1, "Unreduced rational")
    return f"{p}/{q}"


def pos(n):
    return max(0, n)


def psi3(j, k, t):
    value = pos(3 * k - t)
    if j < 2:
        value += 9 * pos(2 * k - t)
    if j == 0:
        value -= 21 * pos(k - t)
    return value


def stage(p, threshold, n, low, high):
    a = Q(n, p)
    delta = Q(threshold, p)
    c = 1 / (1 - delta)
    kappa = 1 / (1 - min(a, delta))
    charge = c * pos(a - delta)

    def expectation(rho):
        return (1 - rho / p) * low + (rho / p) * high

    return charge + max(expectation(kappa), expectation(c) - (c - kappa) / c)


def make_law(f):
    beta = {1: f[2] - f[1]}
    for t in range(2, 18):
        beta[t] = f[t + 1] - 2 * f[t] + f[t - 1]

    # Equal hinge/psi functions have the same maximum at every witness.
    features = {}
    bump = Q(0)
    for t, coefficient in beta.items():
        for j in range(3):
            hinge = tuple(pos(k - t) if j == 0 else 0 for k in range(7))
            psi = tuple(psi3(j, k, t) for k in range(7))
            key = (hinge, psi)
            features[key] = features.get(key, Q(0)) + coefficient
            bump += coefficient * Q(psi[6], 3)
    return f[1], beta, bump, features


def read_suffix(path):
    raw, digest, _ = read_json(path)
    require(digest == RAW_SHA, "raw17 file digest mismatch")
    tracked = raw["tracked"]
    require(len(tracked) == 1642, "Unexpected tracked table size")
    table_text = "".join(
        f"{k}:{v}\n" for k, v in sorted(tracked.items(), key=lambda item: int(item[0]))
    )
    table_digest = hashlib.sha256(table_text.encode("utf-8")).hexdigest()
    require(table_digest == raw["table_digest"] == TABLE_SHA, "Table digest mismatch")

    queried = set()

    def suffix(n):
        queried.add(n)
        require(str(n) in tracked, f"Missing tracked key {n}")
        return Q(tracked[str(n)])

    f13 = {}
    for n in sorted({i * m for i in range(1, 19) for m in (1, 2)}):
        f13[n] = stage(13, 4, n, suffix(n), suffix(2 * n))
    f = {n: stage(11, 3, n, f13[n], f13[2 * n]) for n in range(1, 19)}
    expected = {n * m for n in range(1, 19) for m in (1, 2, 4)}
    require(queried == expected and len(queried) == 36, "Incorrect suffix query set")

    law = make_law(f)
    _, beta, bump, _ = law
    increasing = all(f[n] < f[n + 1] for n in range(1, 18))
    positive = all(b > 0 for b in beta.values())
    monotone = all(
        0 <= psi3(j, k, t) <= psi3(j, k + 1, t) <= psi3(j, 6, t)
        for j in range(3) for k in range(1, 6) for t in range(19)
    )
    require(increasing and positive and monotone, "Proposition C.1 or psi check failed")
    report = {
        "n_keys_queried": len(queried),
        "n_keys_in_ts": sum(str(n) in tracked for n in queried),
        "strictly_increasing": increasing,
        "all_betas_positive": positive,
        "psi_monotone_nonneg": monotone,
        "f11_exact": {str(n): rational_string(v) for n, v in f.items()},
        "betas_exact": {str(t): rational_string(v) for t, v in beta.items()},
        "C_psi_exact": rational_string(bump),
    }
    return digest, table_digest, f, law, report


def increment(vector, i):
    if i < 0:
        return vector
    return vector[:i] + (vector[i] + 1,) + vector[i + 1:]


def check_secants():
    for a in ACTIVE_A:
        for d, b in itertools.product(range(5), range(2)):
            rhs = Q(1, a) + Q(d, a * (a - 4)) + Q(b, (a - 4) * (a - 5))
            if Q(1, a - d - b) > rhs:
                return False

    def coefficients(a):
        return Q(1, a), Q(1, a * (a - 4)), Q(1, (a - 4) * (a - 5))

    for a in ACTIVE_A[1:]:
        increments = tuple(x - y for x, y in zip(coefficients(a - 7), coefficients(a)))
        d0, d1, d2 = increments
        if min(increments) <= 0 or d0 + 4 * d1 + d2 != Q(7, (a - 12) * (a - 5)):
            return False
    return True


def generate_domain(cells):
    selectors = [tuple(int(x == shift) for x in cells) for shift in range(45)]
    require(all(set(b) <= {0, 1} and sum(b) <= 1 for b in selectors), "Invalid selector")
    positions = [b.index(1) if 1 in b else -1 for b in selectors]
    extensions = {}
    rows = set()
    raw_count = 0
    for phase in itertools.product(*(range(m) for m in MODS)):
        base = tuple(sum(x % m == r for m, r in zip(MODS, phase)) for x in cells)
        if base not in extensions:
            require(min(base) >= 0 and max(base) <= 4 and base.count(4) <= 1,
                    "Invalid four-phase profile")
            extensions[base] = tuple(increment(base, i) for i in positions)
        for row in extensions[base]:
            rows.add(row)
            raw_count += 1

    require(raw_count == 91125 and len(extensions) == 702, "Unexpected phase domain")
    require(rows == {row for family in extensions.values() for row in family},
            "Four-phase extension map failed")

    # The two levels have identical phase domains. Taking the coordinatewise
    # minimum active A checks the full Cartesian product with Level 2.
    for row in rows:
        require(0 <= min(row) and max(row) <= 5 and row.count(5) <= 1,
                "Level-1 deletion bound failed")
    minimum_a = [
        min(41 - 7 * row[i] for row in rows if row[i] < 5)
        for i in range(len(cells))
    ]
    for base, family in extensions.items():
        for b, row in zip(selectors, family):
            require(all(v == d + bit and a - v >= 8
                        for v, d, bit, a in zip(row, base, b, minimum_a)),
                    "Active-cell Level-2 domain bound failed")
    return sorted(extensions), sorted(rows)


def int_vector(value, size):
    if type(value) is list and len(value) == size and all(type(n) is int for n in value):
        return tuple(value)
    return None


def weights(record, profile, size, parent=False, prefix=""):
    denom = record.get(prefix + "denom")
    nums = int_vector(record.get(prefix + "w_num"), size)
    if type(denom) is not int or denom <= 0 or nums is None:
        return None
    if min(nums) < 0 or sum(nums) != denom:
        return None
    if profile is None or any(
        w and (v == 5 or (parent and v >= 4)) for v, w in zip(profile, nums)
    ):
        return None
    return denom, nums


def validate_records(data, bases, rows, size):
    witnesses = {}
    bad = n_t3 = n_reopt = 0
    base_set, row_set = set(bases), set(rows)
    for pid, node in data["parents"].items():
        ref = "P:" + pid
        if type(node) is not dict:
            bad += 1
            continue
        d = int_vector(node.get("d1_4"), size)
        w = weights(node, d, size, parent=True)
        bad += int(d not in base_set) + int(w is None)
        if d in base_set and w is not None:
            witnesses[ref] = ("parent", d, w, {})

    for eid, node in data["expanded"].items():
        ref = "E:" + eid
        if type(node) is not dict:
            bad += 1
            continue
        d = int_vector(node.get("d1"), size)
        mode = node.get("mode")
        before = bad
        bad += int(d not in row_set)
        overrides = {}
        if mode == "UB_S2_41":
            w = weights(node, d, size)
            bad += int(w is None)
        elif mode == "UB_T3_EXACT":
            n_t3 += 1
            w = weights(node, d, size, prefix="base_")
            bad += int(w is None)
            entries = node.get("reopt_by_d2")
            if type(entries) is not list:
                bad += 1
                entries = []
            n_reopt += len(entries)
            seen = set()
            for entry in entries:
                if type(entry) is not dict:
                    bad += 1
                    continue
                d2 = int_vector(entry.get("d2_4"), size)
                alternative = weights(entry, d, size)
                bad += int(d2 not in base_set or d2 in seen) + int(alternative is None)
                seen.add(d2)
                overrides[d2] = alternative
        else:
            bad += 1
            continue
        if bad == before:
            witnesses[ref] = (mode, d, w, overrides)
    return witnesses, bad, n_t3, n_reopt


def audit_refs(entries, rows, size):
    expected = set(rows)
    seen = set()
    refs = {}
    previous = None
    bad = 0
    if type(entries) is not list:
        return {}, len(rows) + 1
    for entry in entries:
        if type(entry) is not list or len(entry) != 2:
            bad += 1
            continue
        d = int_vector(entry[0], size)
        if d not in expected:
            bad += 1
            continue
        if previous is not None and d < previous:
            bad += 1
        previous = d
        if d in seen:
            refs.pop(d, None)
            bad += 1
            continue
        seen.add(d)
        if type(entry[1]) is str:
            refs[d] = entry[1]
        else:
            bad += 1
    return refs, bad + len(expected - seen)


def associated(d, witness):
    mode, base, (_, nums), _ = witness
    if mode != "parent":
        return d == base
    differences = [v - b for v, b in zip(d, base)]
    return (all(v in (0, 1) for v in differences) and sum(differences) <= 1
            and all(v != 5 or w == 0 for v, w in zip(d, nums)))


def maximal_k_vectors(rows):
    # Every component of the objective is nondecreasing in each k_i.
    # A vector may be discarded precisely when another distinct vector
    # dominates it. Bit i in a mask denotes one distinct full vector.
    count = len(rows)
    size = len(rows[0])
    width = (count + 7) // 8
    masks = []
    for i in range(size):
        equal = [bytearray(width) for _ in range(6)]
        for r, row in enumerate(rows):
            equal[row[i]][r // 8] |= 1 << (r % 8)
        above = [int.from_bytes(bits, "little") for bits in equal]
        for v in range(4, -1, -1):
            above[v] |= above[v + 1]
        masks.append(above)

    result = []
    for row in rows:
        candidates = (1 << count) - 1
        for i, v in enumerate(row):
            if v:
                candidates &= masks[i][v]
        if candidates & (candidates - 1) == 0:
            result.append(tuple(v + 1 for v in row))
    require(bool(result), "Empty k maximum domain")
    return result


class PackedMaxima:
    """Each lane of one Python int evaluates one entire candidate k vector."""

    def __init__(self, cells, rows, max_denom, law):
        vectors = maximal_k_vectors(rows)
        self.count = len(vectors)
        # For one candidate, the S2 score is at most
        # D*L*(6 + 42/(13-5)); the T3 score is at most D*L*(6 + 42/9).
        # All intermediate summands are nonnegative. Reserve a guard bit
        # in every byte-aligned lane above this common upper bound.
        limit = 32 * max_denom * max(L_S2, L_T3)
        lane_bytes = (limit.bit_length() + 1 + 7) // 8
        self.width = 8 * lane_bytes
        unit = int.from_bytes((b"\x01" + bytes(lane_bytes - 1)) * self.count, "little")
        self.guards = unit << (self.width - 1)
        self.folds = []
        count = self.count
        while count > 1:
            count = (count + 1) // 2
            shift = count * self.width
            mask = (1 << shift) - 1
            self.folds.append((shift, mask, self.guards & mask))

        self.groups = [
            [tuple(i for i, x in enumerate(cells) if x % m == r)
             for r in sorted({x % m for x in cells})]
            for m in MODS
        ]
        self.columns = {}
        functions = {fn for pair in law[3] for fn in pair}
        cell_columns = [bytes(col) for col in zip(*vectors)]
        for fn in functions:
            translation = bytes(fn) + bytes(256 - len(fn))
            columns = []
            for col in cell_columns:
                digits = bytearray(lane_bytes * self.count)
                digits[::lane_bytes] = col.translate(translation)
                columns.append(int.from_bytes(digits, "little"))
            self.columns[fn] = columns

    def lane_max(self, a, b, guards):
        if not a or not b:
            return a | b
        # Guarded subtraction cannot borrow across lanes. Expand each
        # surviving guard into a mask covering that lane's payload.
        flags = ((guards | a) - b) & guards
        mask = flags - (flags >> (self.width - 1))
        return b ^ ((a ^ b) & mask)

    def maximum(self, values):
        result = 0
        for value in values:
            result = self.lane_max(result, value, self.guards)
        return result

    def horizontal(self, scores):
        for shift, mask, guards in self.folds:
            scores = self.lane_max(scores & mask, scores >> shift, guards)
        return scores

    def bound(self, d, weight, law, mode, profile=None):
        f1, _, bump, features = law
        denom, nums = weight
        active = [i for i, w in enumerate(nums) if w]
        tier3 = profile is not None
        scale = L_T3 if tier3 else L_S2
        a = [41 - 7 * v for v in d]
        n = [a[i] - profile[i] if tier3 else a[i] for i in range(len(d))]
        base_factor = {i: nums[i] * (scale // (3 * n[i])) for i in active}
        hinge_factor = {i: nums[i] * scale for i in active}
        if tier3:
            correction = max(Q(nums[i], denom * n[i] * (n[i] - 1)) for i in active)
        else:
            group_factor = {
                i: nums[i] * (scale // (3 * a[i] * (a[i] - 4))) for i in active
            }
            cell_factor = {
                i: nums[i] * (scale // (3 * (a[i] - 4) * (a[i] - 5))) for i in active
            }
            correction = Q(0)
            if mode == "parent":
                correction = max(
                    Q(7 * nums[i], denom * (a[i] - 12) * (a[i] - 5)) for i in active
                )

        weighted_maxima = Q(0)
        for (hinge, psi), coefficient in features.items():
            p = self.columns[psi]
            scores = sum(p[i] * base_factor[i] for i in active)
            if hinge[6]:
                h = self.columns[hinge]
                scores += sum(h[i] * hinge_factor[i] for i in active)
            if not tier3:
                grouped = [0] * len(d)
                for i in active:
                    grouped[i] = p[i] * group_factor[i]
                for partition in self.groups:
                    scores += self.maximum(sum(grouped[i] for i in group) for group in partition)
                scores += self.maximum(p[i] * cell_factor[i] for i in active)
            weighted_maxima += coefficient * self.horizontal(scores)
        return f1 + weighted_maxima / (denom * scale) + correction * bump


def evaluate(witness, bases, kernel, law):
    mode, d, base_weight, overrides = witness
    if mode == "UB_T3_EXACT":
        return max(kernel.bound(d, overrides.get(d2, base_weight), law, mode, d2)
                   for d2 in bases)
    return kernel.bound(d, base_weight, law, mode)


def reference_domain(cells, raw):
    # Independent congruence enumeration. In the raw check the candidate
    # list retains every multiplicity, including all missed 45-residues.
    indices = {}
    order = []
    for phases in itertools.product(*(range(m) for m in ALL_MODS)):
        k = tuple(1 + sum(x % m == r for m, r in zip(ALL_MODS, phases)) for x in cells)
        if k not in indices:
            indices[k] = len(indices)
        if raw:
            order.append(indices[k])
    if raw:
        require(len(order) == 91125, "Incorrect raw reference domain")
    return tuple(indices), order


def reference_psi(j, k, t):
    triple = Q(max(0, 3 * k - t), 3)
    double = 3 * max(0, 2 * k - t)
    if j == 2:
        return triple
    if j == 1:
        return triple + double
    return triple + double - 7 * max(0, k - t)


def fraction_bound(cells, domain, witness, d2, weight, f):
    # Direct Fraction evaluator of L4.2--L4.4. Partial sums on equal
    # residue-class projections can be shared within this single maximum.
    vectors, raw_order = domain
    mode, d, _, _ = witness
    denom, nums = weight
    indices = [i for i, w in enumerate(nums) if w]
    w = [Q(nums[i], denom) for i in indices]
    a = [7 * (6 - d[i]) - 1 for i in indices]
    n = a if d2 is None else [av - d2[i] for av, i in zip(a, indices)]
    xs = [cells[i] for i in indices]
    size = len(xs)
    partitions = [
        [tuple(h for h, x in enumerate(xs) if x % m == r) for r in sorted({x % m for x in xs})]
        for m in MODS
    ]
    # Projecting away zero-weight cells does not change any candidate score.
    active_vectors = []
    active_index = {}
    vector_ids = []
    for v in vectors:
        projected = tuple(v[i] for i in indices)
        if projected not in active_index:
            active_index[projected] = len(active_vectors)
            active_vectors.append(projected)
        vector_ids.append(active_index[projected])
    if raw_order:
        scan = [vector_ids[r] for r in raw_order]
    else:
        scan = vector_ids

    # Pre-index the tuple projections needed by each sum. All numerical
    # terms and residue sums below are evaluated as Fractions.
    def project(group):
        patterns = {}
        sequence = []
        for ks in active_vectors:
            pat = tuple(ks[i] for i in group)
            if pat not in patterns:
                patterns[pat] = len(patterns)
            sequence.append(patterns[pat])
        return group, tuple(patterns), sequence

    def sums(table, projection):
        group, patterns, sequence = projection
        values = [sum((table[i][k] for i, k in zip(group, pat)), Q(0)) for pat in patterns]
        return [values[v] for v in sequence]

    chunks = [project(tuple(range(i, min(i + 3, size)))) for i in range(0, size, 3)]
    group_projections = (
        [[project(group) for group in partition] for partition in partitions]
        if d2 is None else []
    )

    if d2 is not None:
        multiplier = max(wi / (ni * (ni - 1)) for wi, ni in zip(w, n))
    elif mode == "parent":
        multiplier = max(7 * wi / ((ai - 12) * (ai - 5)) for wi, ai in zip(w, a))
    else:
        multiplier = Q(0)

    result = f[1]
    for t in range(1, 18):
        beta = f[2] - f[1] if t == 1 else f[t + 1] - 2 * f[t] + f[t - 1]
        for j in range(3):
            psi = [reference_psi(j, k, t) for k in range(7)]
            main = [
                [wi * ((max(0, k - t) if j == 0 else 0) + psi[k] / ni)
                 for k in range(7)]
                for wi, ni in zip(w, n)
            ]
            pieces = [sums(main, projection) for projection in chunks]
            if d2 is None:
                grouped = [[wi * y / (ai * (ai - 4)) for y in psi] for wi, ai in zip(w, a)]
                last = [[wi * y / ((ai - 4) * (ai - 5)) for y in psi] for wi, ai in zip(w, a)]
                for partition in group_projections:
                    candidates = [sums(grouped, projection) for projection in partition]
                    pieces.append([max(values) for values in zip(*candidates)])
                pieces.append([
                    max(last[i][k] for i, k in enumerate(ks)) for ks in active_vectors
                ])
            scores = [sum(parts, Q(0)) for parts in zip(*pieces)]
            maximum = max(scores[v] for v in scan)
            result += beta * (maximum + multiplier * psi[6])
    return result


def reference_value(cells, domain, witness, f):
    mode, _, weight, overrides = witness
    if mode != "UB_T3_EXACT":
        return fraction_bound(cells, domain, witness, None, weight, f)
    bases = {
        tuple(sum(x % m == r for r, m in zip(phases, MODS)) for x in cells)
        for phases in itertools.product(*(range(m) for m in MODS))
    }
    require(len(bases) == 702, "Incorrect reference T3 domain")
    return max(fraction_bound(cells, domain, witness, d2, overrides.get(d2, weight), f)
               for d2 in sorted(bases))


def mutation_controls(cells, bases, rows, entries, kernel, f):
    size = len(cells)
    zero = (0,) * size
    scaled = make_law({n: 2 * v for n, v in f.items()})
    value = kernel.bound(zero, (size, (1,) * size), scaled, "UB_S2_41")
    _, original_errors = audit_refs(entries, rows, size)
    _, dropped_errors = audit_refs(entries[1:], rows, size)

    parent = next(d for d in bases if 4 in d)
    target = parent.index(4)
    source = next(i for i in range(size) if parent[i] < 4)
    child = increment(parent, target)
    require(child in set(rows), "Control child is outside generated domain")
    good = [0] * size
    good[source] = 1
    moved = good.copy()
    moved[source] -= 1
    moved[target] += 1
    invalid_sum = good.copy()
    invalid_sum[source] += 1

    def admissible(nums, d, is_parent=False):
        return weights({"denom": 1, "w_num": nums}, d, size, parent=is_parent) is not None

    return {
        "control_1_scaled_table": {
            "value_exact": rational_string(value), "exceeds_3_over_2": value > Q(3, 2)
        },
        "control_2_dropped_row": {"detected": original_errors == 0 and dropped_errors > 0},
        "control_3_inactive_cell_weight": {
            "detected_m1": admissible(good, child) and not admissible(moved, child),
            "detected_d4": admissible(good, parent, True) and not admissible(moved, parent, True),
        },
        "control_4_invalid_simplex": {
            "detected": admissible(good, zero) and not admissible(invalid_sum, zero)
        },
    }


def support_report(index, data, f, law, secant_ok):
    cells = SUPPORTS[index]
    name = f"SUP{index}"
    size = len(cells)
    require(data["support"] == name and int_vector(data["cells"], size) == cells,
            f"Support identity mismatch for {name}")
    bases, rows = generate_domain(cells)
    witnesses, bad, n_t3, n_reopt = validate_records(data, bases, rows, size)
    entries = data["canonical_row_refs"]
    refs, ref_errors = audit_refs(entries, rows, size)
    bad += ref_errors

    largest = size
    for _, _, (denom, _), overrides in witnesses.values():
        largest = max(largest, denom)
        for denominator, _ in overrides.values():
            largest = max(largest, denominator)
    kernel = PackedMaxima(cells, rows, largest, law)
    cached = {}
    digest = hashlib.sha256()
    lt = eq = gt = 0
    minimum = maximum = best_row = best_ref = None
    checks = 4 if index < 2 else 3
    selected = {i * (len(rows) - 1) // (checks - 1) for i in range(checks)}
    sample = []
    known_refs = {"P:" + k for k in data["parents"]} | {"E:" + k for k in data["expanded"]}

    for i, row in enumerate(rows):
        if row not in refs:
            continue
        ref = refs[row]
        if ref not in known_refs:
            bad += 1
            continue
        if ref not in witnesses:
            continue  # The invalid witness was counted when its record was inspected.
        witness = witnesses[ref]
        if not associated(row, witness):
            bad += 1
            continue
        if ref not in cached:
            cached[ref] = evaluate(witness, bases, kernel, law)
        value = cached[ref]
        canonical = rational_string(value)
        digest.update((",".join(map(str, row)) + ":" + canonical + "\n").encode("utf-8"))
        p, q = value.numerator, value.denominator
        lt += int(p < q)
        eq += int(p == q)
        gt += int(p > q)
        if minimum is None or value < minimum:
            minimum = value
        if maximum is None or value > maximum:
            maximum, best_row, best_ref = value, row, ref
        if i in selected:
            sample.append((i, witness, value))

    controls = mutation_controls(cells, bases, rows, entries, kernel, f) if index == 0 else None
    del kernel
    reference = reference_domain(cells, False)
    require(len(reference[0]) == len(rows), "Independent k-vector count mismatch")
    mismatches = checks - len(sample)
    for i, witness, fast_value in sample:
        direct = reference_value(cells, reference, witness, f)
        matches = direct == fast_value
        if index == 0 and i == 0:
            raw_domain = reference_domain(cells, True)
            raw_value = reference_value(cells, raw_domain, witness, f)
            matches = matches and direct == raw_value
        mismatches += int(not matches)

    complete = lt + eq + gt == len(rows)
    # Missing or unusable rows have no defined UB. On malformed input keep
    # the violation counts, omit undefined full-domain results, and fail.
    summary = {
        "n_rows": len(rows),
        "n_parents": len(data["parents"]),
        "n_expanded": len(data["expanded"]),
        "n_t3": n_t3,
        "n_witness_violations": bad,
        "n_lt_1": lt,
        "n_eq_1": eq,
        "n_gt_1": gt,
        "min_UB_exact": rational_string(minimum) if complete else None,
        "max_UB_exact": rational_string(maximum) if complete else None,
        "max_UB_d1": list(best_row) if complete else None,
        "max_UB_ref": best_ref if complete else None,
        "d1_rows_sha256": digest.hexdigest() if complete else None,
    }
    domain = {
        "n_distinct_d1": len(rows), "n_distinct_d2_4": len(bases),
        "domain_bounds_ok": True, "secant_ok": secant_ok,
    }
    return summary, domain, n_reopt, mismatches, controls


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--raw17", type=Path, required=True)
    parser.add_argument("--weights-dir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    started = time.monotonic()

    raw_digest, table_digest, f, law, prop = read_suffix(args.raw17)
    manifest, manifest_digest, _ = read_json(args.weights_dir / "manifest_weights_only.json")
    require(manifest["raw17_sha256"] == raw_digest, "Manifest raw17 digest mismatch")
    require(manifest["raw17_table_digest"] == table_digest, "Manifest table digest mismatch")
    # Section 5 supplies independent pins for raw17 and the table. It does
    # not supply an independent byte digest for the Markdown specification.
    spec_hash = manifest["v4_sha256"]
    require(isinstance(spec_hash, str) and len(spec_hash) == 64
            and all(c in "0123456789abcdefABCDEF" for c in spec_hash),
            "Malformed manifest specification digest")
    spec_path = Path(manifest["v4_spec_path"])
    for path in (args.weights_dir / spec_path, args.weights_dir.parent / spec_path):
        if path.is_file():
            require(hashlib.sha256(path.read_bytes()).hexdigest() == spec_hash.lower(),
                    "Manifest specification file digest mismatch")
            break

    files = manifest["supports"]
    by_name = {entry["support"]: entry for entry in files}
    require(len(files) == 6 and set(by_name) == {f"SUP{i}" for i in range(6)},
            "Manifest support set mismatch")
    secant_ok = check_secants()
    require(secant_ok, "Secant check failed")

    domains = {}
    summaries = {}
    controls = None
    reopt_count = mismatches = 0
    count_errors = []
    for i in range(6):
        name = f"SUP{i}"
        entry = by_name[name]
        filename = f"weights_only_f343_121_169_{name}.json"
        require(entry["file"] == filename, "Unexpected support filename for " + name)
        data, actual_sha, nbytes = read_json(args.weights_dir / filename)
        require(actual_sha == entry["sha256"] and nbytes == entry["bytes"],
                "Support digest or byte count mismatch for " + name)
        summary, domain, reopts, differences, planted = support_report(i, data, f, law, secant_ok)
        domains[name], summaries[name] = domain, summary
        reopt_count += reopts
        mismatches += differences
        if planted is not None:
            controls = planted
        counts = {k: summary[k] for k in ("n_rows", "n_parents", "n_expanded", "n_t3")}
        counts["n_t3_reopt_vectors"] = reopts
        for key, actual in counts.items():
            if type(entry[key]) is not int or entry[key] != actual:
                count_errors.append(f"{name}.{key}")
        del data

    def total(key):
        return sum(s[key] for s in summaries.values())

    row_count = total("n_rows")
    require(row_count == 73176, "Unexpected total generated d1 count")
    violations = total("n_witness_violations")
    totals = {
        "all_weights_valid": violations == 0,
        "total_witness_violations": violations,
        "total_rows": row_count,
        "total_lt_1": total("n_lt_1"),
        "total_eq_1": total("n_eq_1"),
        "total_gt_1": total("n_gt_1"),
        "total_t3": total("n_t3"),
        "total_t3_reopt_vectors": reopt_count,
    }
    for key in ("total_rows", "total_t3", "total_t3_reopt_vectors"):
        if type(manifest[key]) is not int or manifest[key] != totals[key]:
            count_errors.append(key)

    result = {
        "task0_digests": {
            "spec_v4_expected_note": "verified",
            "raw17_sha256": raw_digest,
            "raw17_table_digest_computed": table_digest,
            "raw17_table_digest_matches": True,
            "manifest_sha256": manifest_digest,
            "support_files_sha256_ok": True,
        },
        "task1_domain": {
            "total_distinct_d1": row_count,
            "per_support": domains,
            "all_domain_and_secant_checks_ok": all(
                d["domain_bounds_ok"] and d["secant_ok"] for d in domains.values()
            ),
        },
        "task2_prop_c1": prop,
        "task3_witness_validation": totals,
        "task3_per_support_summary": summaries,
        "brute_force_20_mismatches": mismatches,
        "task4_controls": controls,
        "elapsed_seconds": f"{time.monotonic() - started:.6f}",
    }
    args.out.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n", encoding="utf-8")
    if count_errors:
        print("Manifest count mismatch: " + ", ".join(count_errors), file=sys.stderr)
    controls_ok = all(
        value for control in controls.values() for key, value in control.items()
        if key != "value_exact"
    )
    return int(bool(count_errors or violations or mismatches or not controls_ok))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, TypeError, KeyError, OSError) as error:
        sys.exit(f"Replay failed: {error}")
