import argparse
from fractions import Fraction
import hashlib
from itertools import permutations, product
import json
from math import gcd, isqrt
from pathlib import Path
import time


W = 10**24
H = 24576
MID = 10**7
WEIGHT_DEN = 10**9
SCHEDULE_HASH = "0c9bbfdea725baea6981e5ef8af67d2750510077facef59347de4f93b3ad95dd"
WEIGHTS_HASH = "e7a9c390c002435f62fb1719d3c3b865073751362beb8be2d0225ecf9d89536b"

CELLS = {
    "SUP0": [2, 4, 7, 8, 11, 13, 14, 17, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP1": [4, 7, 8, 11, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP2": [2, 4, 7, 8, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP3": [2, 4, 7, 8, 13, 14, 16, 17, 23, 29, 31, 32, 34, 38, 43, 44],
    "SUP4": [2, 4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 32, 34, 38, 43, 44],
    "SUP5": [4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 31, 32, 34, 38, 43, 44],
}
HEAD = (3, 5, 9, 15, 45)
DIVISORS = (1,) + HEAD
CAPPED = ((11, 3), (13, 4), (17, 6), (19, 6), (23, 8), (29, 8), (31, 10))
FORBIDDEN = (27, 25) + tuple(p * p for p, _ in CAPPED)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(value):
    return f"{value.numerator}/{value.denominator}"


def ceil_div(num, den):
    return -((-num) // den)


def reject_number(token):
    raise ValueError("Forbidden JSON number " + token)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key " + key)
        result[key] = value
    return result


def frozen_input(path, expected):
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    require(digest == expected, "Frozen input digest mismatch for " + str(path))
    data = json.loads(raw.decode("utf-8"), parse_float=reject_number,
                      parse_constant=reject_number, object_pairs_hook=unique_object)
    return data, digest


def exact_keys(obj, keys):
    require(type(obj) is dict and set(obj) == set(keys), "Unexpected object keys")


def check_weights(data):
    exact_keys(data, ("schema", "mod", "supports"))
    require(data["schema"] == "weights_only_zero7k_v1", "Weights schema mismatch")
    require(type(data["mod"]) is int and data["mod"] == 45, "Weights modulus mismatch")
    exact_keys(data["supports"], CELLS)
    checks = {}
    for name, cells in CELLS.items():
        support = data["supports"][name]
        exact_keys(support, ("cells", "w_den", "w_num"))
        given, nums, den = support["cells"], support["w_num"], support["w_den"]
        cells_ok = (type(given) is list and all(type(x) is int for x in given)
                    and given == cells)
        require(cells_ok, "Invalid cells in " + name)
        require(type(nums) is list and len(nums) == len(cells), "Invalid weight array")
        positive = all(type(w) is int and w > 0 for w in nums)
        require(positive, "Invalid cell weight")
        sum_ok = type(den) is int and sum(nums) == den == WEIGHT_DEN
        require(sum_ok, "Invalid weight sum or denominator")
        checks[name] = dict(cells_ok=cells_ok, weights_strictly_positive=positive,
                            sum_ok=sum_ok)
    return checks


def sieve(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes((limit - start) // p + 1)
    return [n for n, flag in enumerate(flags) if flag]


def check_schedule(data, small, suffix):
    require(type(data) is dict and "a" in data, "Missing prime schedule")
    entries = data["a"]
    exact_keys(entries, (str(p) for p in small if p >= 7))
    result = {}
    for p in small:
        if p >= 7:
            a = entries[str(p)]
            require(type(a) is int and 0 < 2 * a < p - 1, "Invalid schedule entry")
            result[p] = a
    require(max(result[p] for p in suffix) == H, "Suffix schedule maximum mismatch")
    return result


def rejects(function, *args):
    try:
        function(*args)
    except ValueError:
        return True
    return False


def tracked_grid():
    # Multiplying each seed by the six smooth primes generates exactly its
    # smooth multiples. Increasing traversal visits all reachable children.
    present = bytearray(H + 1)
    present[1:289] = b"\x01" * 288
    for n in range(1, H + 1):
        if present[n]:
            for p in (2, 3, 5, 7, 11, 13):
                child = n * p
                if child > H:
                    break
                present[child] = 1
    grid = [n for n in range(1, H + 1) if present[n]]
    require(len(grid) == 7120, "Tracked grid size mismatch")
    require(all(present[n * v] for n in grid
                for v in range(2, min(9, H // n) + 1)), "Missing tracked child")
    return grid


def middle_recursion(primes, seed):
    k_next = seed
    for q in reversed(primes):
        m = q - 1
        cube = m**3
        moment = cube + 14 * m * m + 24 * m + 12
        k_next = ceil_div(32 * W + 27 * moment * k_next, 27 * cube)
    return k_next


def kernel_length(p):
    power, j = p, 1
    while power < 10**12:
        power *= p
        j += 1
    return min(15, max(2, j))


def suffix_recursion(primes, schedule, grid, k_next):
    a_next = 0
    old = [0] * (H + 1)
    new = old.copy()
    for n in grid:
        old[n] = k_next * n**3

    # Rows in one group use the same four prime-dependent coefficients.
    grouped = {}
    for p in reversed(primes):
        a = schedule[p]
        m = p - 1
        d = m - a
        m2 = m * m
        m3 = m2 * m
        m4 = m2 * m2
        a_now = ceil_div(W + a_next * (p - a), d)
        k_now = ceil_div(k_next * (m2 * d + 7 * p * p - 2 * p + 1), m2 * d)

        j = kernel_length(p)
        require(3 <= j <= 8, "Suffix kernel length outside grid closure")
        if j not in grouped:
            groups = [[] for _ in range(j + 1)]
            for n in grid:
                k = min(j, H // n - 1)
                children = tuple(n * v for v in range(2, k + 2))
                groups[k].append((n, n**3, children))
            grouped[j] = groups

        b = j + 2
        s1 = b * m + 1
        s3 = b**3 * m3 + 3 * b*b * m2 + 3 * b * (p + 1) * m + p*p + 4*p + 1
        zero_scale = m3 * p**j
        common = m2 * p**(j + 1)
        scale_common = W * common
        den_a = common * d
        threshold = W * den_a
        tail1 = tail3 = 0
        for k in range(j, -1, -1):
            if k < j:
                multiplier = p**(j - k - 1)
                tail1 += (k + 2) * multiplier
                tail3 += (k + 2)**3 * multiplier
            inside = m4 * p**(j - k)
            linear = a_next * (m4 * tail1 + m2 * s1)
            cubic = k_next * (m4 * tail3 + s3)
            for n, cube, children in grouped[j][k]:
                h0 = old[n]
                wi = 0
                for child in children:
                    wi = wi * p + old[child]
                tv = inside * wi - zero_scale * h0 + linear * n + cubic * cube
                if n >= a:
                    den = den_a
                    num = h0 * den + tv + (n - a) * scale_common
                elif tv > threshold:
                    bden = m - n
                    den = den_a * bden
                    num = h0 * den + tv * bden - (a - n) * threshold
                else:
                    den = common * (m - n)
                    num = h0 * den + tv
                new[n] = min(ceil_div(num, den), a_now * n + k_now * cube)
        old, new = new, old
        a_next, k_next = a_now, k_now
    return {n: old[n] for n in grid}, Fraction(a_next, W), Fraction(k_next, W)


def geometry():
    live = tuple(x for x in range(45) if gcd(x, 45) == 1)
    crt = {(x % 9, x % 5): x for x in live}
    fibres = ((1, 4, 7), (2, 5, 8))
    rows = fibres[0] + fibres[1]
    blocks = {
        e: {frozenset(x for x in live if x % e == r) for r in range(e)}
        for e in HEAD
    }
    for parts in blocks.values():
        parts.discard(frozenset())

    maps = set()
    images = set()
    preserving = 0
    for first, second in (fibres, fibres[::-1]):
        for left, right in product(permutations(first), permutations(second)):
            row_map = dict(zip(rows, left + right))
            for cols in permutations((1, 2, 3, 4)):
                dest = tuple(crt[row_map[x % 9], cols[x % 5 - 1]] for x in live)
                require(set(dest) == set(live), "Invalid group action")
                maps.add(dest)
                mapping = dict(zip(live, dest))
                if all(frozenset(mapping[x] for x in part) in parts
                       for parts in blocks.values() for part in parts):
                    preserving += 1
                for support in CELLS.values():
                    images.add(sum(1 << mapping[x] for x in support))

    covered = total = 0
    for row, block, point in product(range(9), range(15), range(45)):
        remaining = sum(1 << x for x in live
                        if x % 9 != row and x % 15 != block and x != point)
        covered += any(mask & remaining == mask for mask in images)
        total += 1
    require(len(maps) == preserving == 1728, "Group partition check failed")
    require(total == covered == 6075, "Uncovered normalized placement")
    return dict(G_size=len(maps), coset_preserving_maps=preserving,
                placements_total=total, placements_covered=covered)


def scalar_stage(a, delta, base, slope):
    # V(rho) = base + rho*slope. Both expectation branches retain their
    # positive point-mass coefficients before taking the maximum.
    c = Fraction(1) / (1 - delta)
    kappa = Fraction(1) / (1 - min(a, delta))
    vc = base + c * slope
    charge = c * max(0, a - delta)
    if kappa == c:
        return charge + vc
    return charge + max(base + kappa * slope, vc - (c - kappa) / c)


def stage_values(table, a37, k37, table_factor=1):
    envelopes = [(a37, k37)]
    for p, numerator in reversed(CAPPED):
        a_next, k_next = envelopes[-1]
        rate = Fraction(1, p - numerator)
        envelopes.append((rate + a_next * (1 + rate), k_next * (1 + 7 * rate)))
    envelopes.reverse()
    queries = set()
    memo = {}

    def value(i, n):
        key = (i, n)
        if key in memo:
            return memo[key]
        linear, cubic = envelopes[i]
        envelope = linear * n + cubic * n**3
        if i == len(CAPPED):
            queries.add(n)
            answer = Fraction(table_factor * table[n], W) if n in table else envelope
        else:
            p, numerator = CAPPED[i]
            base = value(i + 1, n)
            slope = (value(i + 1, 2 * n) - base) / p
            answer = min(envelope, scalar_stage(Fraction(n, p), Fraction(numerator, p),
                                                 base, slope))
        memo[key] = answer
        return answer

    a11, k11 = envelopes[0]
    s = Fraction(1, 6)
    e2, e3 = 2*s*s + s, 6*s**3 + 6*s*s + s
    b = 18
    c7 = Fraction(3, 2)
    a7 = c7 / 6 + a11 * (1 + c7 / 6)
    k7 = k11 * (1 + c7 * (7 * 7**2 - 2 * 7 + 1) / 6**3)
    values = {}
    for k in range(1, 7):
        base = value(0, k)
        tail = (a11 * k * (b + s)
                + k11 * k**3 * (b**3 + 3*b*b*s + 3*b*e2 + e3)) / 7**17
        slope = tail - base / 7
        for t in range(1, 17):
            slope += Fraction(6, 7**(t + 1)) * value(0, k * (1 + t))
        values[k] = min(scalar_stage(Fraction(k, 6), Fraction(1, 3), base, slope),
                        a7 * k + k7 * k**3)
    expected = {k * (1 + t) * 2**j for k in range(1, 7)
                for t in range(17) for j in range(8)}
    require(queries == expected, "Unexpected stage 37 query set")
    all_tracked = queries.issubset(table)
    require(all_tracked and max(queries) == 13056, "Stage 37 query coverage failed")
    betas = {1: values[2] - values[1]}
    for t in range(2, 6):
        betas[t] = values[t + 1] - 2 * values[t] + values[t - 1]
    return values, betas, all_tracked, max(queries)


def deduplicated_maxima(cells, weights):
    base_vectors = set()
    for residues in product(*(range(e) for e in HEAD[:-1])):
        base_vectors.add(tuple(1 + sum(x % e == r for e, r in zip(HEAD, residues))
                               for x in cells))
    maxima = [0] * 5
    for vector in base_vectors:
        for t in range(1, 6):
            total = gain = 0
            for k, w in zip(vector, weights):
                if k >= t:
                    total += w * (k - t)
                    gain = max(gain, w)
            maxima[t - 1] = max(maxima[t - 1], total + gain)
    return maxima


def literal_maxima(cells, weights):
    # Each tuple gets its own weighted histogram. Summing the upper tails
    # twice gives all five literal hinge sums in integer numerator units.
    maxima = [0] * 5
    count = 0
    residues = [(x, x % 3, x % 5, x % 9, x % 15, w)
                for x, w in zip(cells, weights)]
    for a3, a5, a9, a15, a45 in product(*(range(e) for e in HEAD)):
        hist = [0] * 7
        for x, r3, r5, r9, r15, w in residues:
            k = 1 + (r3 == a3) + (r5 == a5) + (r9 == a9) + (r15 == a15) + (x == a45)
            hist[k] += w
        tail_mass = hinge = 0
        for t in range(5, 0, -1):
            tail_mass += hist[t + 1]
            hinge += tail_mass
            if hinge > maxima[t - 1]:
                maxima[t - 1] = hinge
        count += 1
    require(count == 91125, "Incomplete literal tuple enumeration")
    return maxima


def upper_bound(values, betas, maxima):
    return values[1] + sum(betas[t] * Fraction(maxima[t - 1], WEIGHT_DEN)
                           for t in range(1, 6))


def combine(a, m, b, n):
    require(gcd(m, n) == 1, "CRT factors must be coprime")
    return a + m * (((b - a) * pow(m, -1, n)) % n)


def valid_moduli(family, odd=True):
    mods = [m for _, m in family]
    return (len(set(mods)) == len(mods)
            and all(m > 1 and (not odd or m % 2 == 1)
                    and all(m % q for q in FORBIDDEN) for m in mods))


def factor_at(m, p):
    # A.5 counts individual labels. Split off the head and every processed
    # prime before grouping the residual words, including exponent-zero labels.
    e = gcd(m, 45)
    u = m // e
    prefix = 1
    for r in range(7, p):
        while u % r == 0:
            prefix *= r
            u //= r
    return e, prefix, u


def stacked_family(weights, maxima):
    pure = [(0, 3), (0, 5), (1, 9), (1, 15), (22, 45)]
    cells = CELLS["SUP0"]
    require(all(x % m != r for x in cells for r, m in pure), "Pure head hits SUP0")
    family = pure.copy()
    words = (343, 2401, 539, 26411)
    for i, u in enumerate(words):
        x0 = (2, 4)[i % 2]
        for e in DIVISORS:
            family.append((combine(x0 % e, e, 0, u), e * u))
    require(valid_moduli(family), "Invalid stacked family")
    # All padded counts are at least one, so S(0) = S(1) + 1.
    stop = [maxima[0] + WEIGHT_DEN] + maxima + [0]
    for i, u in enumerate(words):
        counts = []
        for x in cells:
            z = 0
            for r, m in family:
                e, _, residual = factor_at(m, 7)
                if residual == u and x % e == r % e:
                    z += 1
            counts.append(z)
        require(counts[cells.index((2, 4)[i % 2])] == 6, "Missing stacked labels")
        for t in range(7):
            actual = sum(w * max(0, z - t) for w, z in zip(weights, counts))
            require(actual <= stop[t], "Stacked stop-loss inequality failed")
    return family


def physical_box(family, weights):
    # Enumerate B1 on every CRT cell. A label with a later prime contributes
    # at that later stage even when it also contains a high power of seven.
    size = 2401
    rows = [bytearray(size) for _ in range(45)]
    for r, modulus in family:
        e, _, u = factor_at(modulus, 7)
        if u in (7, 49, 343, size):
            mark = b"\x01" * (size // u)
            for x in range(r % e, 45, e):
                rows[x][r % u::u] = mark

    mu = dict(zip(CELLS["SUP0"], weights))
    measured_charge = expected_charge = Fraction(0)
    total_mass = Fraction(0)
    for x, row in enumerate(rows):
        covered = row.count(1)
        alpha = Fraction(covered, size)
        delta = Fraction(1, 3)
        c = Fraction(3, 2)
        kappa = 1 / (1 - min(alpha, delta))
        # Exact conditional point masses on and off B1 with a common
        # denominator. Empty branches are never used to divide by zero.
        if 3 * covered <= size:
            on, off, den = 0, 1, size - covered
        else:
            on, off, den = 3 * covered - size, 3 * covered, 2 * covered * size
        prefix_mass = Fraction(mu.get(x, 0), WEIGHT_DEN)
        masses = [(off, on)[bit] for bit in row]
        row_mass = prefix_mass * Fraction(sum(masses), den)
        require(row_mass == prefix_mass, "A.1 marginal mismatch")
        total_mass += row_mass
        charge = prefix_mass * Fraction(on * covered, den)
        expected = prefix_mass * c * max(0, alpha - delta)
        require(charge == expected, "A.1 fibre charge mismatch")
        measured_charge += charge
        expected_charge += expected
        if prefix_mass:
            for modulus in (7, 49, 343, size):
                if modulus == size:
                    largest = max(masses)
                else:
                    largest = max(sum(masses[r::modulus]) for r in range(modulus))
                require(Fraction(largest * modulus, den) <= kappa <= c,
                        "A.1 prime-power coset bound failed")
    require(total_mass == 1 and measured_charge == expected_charge, "A.1 box mismatch")


def sample_families():
    # Reproducible pseudorandom selection without external entropy or floats.
    # One candidate for each distinct head times tail modulus.
    counter = 0

    def draw(limit):
        nonlocal counter
        counter += 1
        digest = hashlib.sha256(b"zero7k-physical-box/" + counter.to_bytes(8, "big")).digest()
        return int.from_bytes(digest, "big") % limit

    candidates = [e * u for e in DIVISORS for u in (7, 49, 343, 2401, 77, 539, 3773, 26411)]
    seen = set()
    while len(seen) < 250:
        family = tuple((draw(m), m) for m in candidates if draw(3) != 0)
        if family and family not in seen:
            seen.add(family)
            yield family


def controls(weights, maxima):
    cells = CELLS["SUP0"]
    stacked = stacked_family(weights, maxima)
    physical_box(stacked, weights)
    # At head 2 the six classes have different mod-7 residues. This also
    # exercises the positive-charge branch at a positive-mass prefix.
    mixed = [(combine(2 % e, e, i, 7), e * 7) for i, e in enumerate(DIVISORS)]
    mixed += [(0, 2401), (0, 539), (0, 26411)]
    require(valid_moduli(mixed), "Invalid deterministic mixed family")
    physical_box(mixed, weights)
    for family in sample_families():
        require(valid_moduli(family), "Invalid sampled family")
        physical_box(family, weights)

    repeated = [(r, 11) for r in range(7)]
    counts = []
    for x in cells:
        z = 0
        for r, m in repeated:
            e, _, u = factor_at(m, 7)
            z += u == 11 and x % e == r % e
        counts.append(z)
    repeated_loss = sum(w * max(0, z - 6) for w, z in zip(weights, counts))
    require(set(counts) == {7} and repeated_loss == WEIGHT_DEN, "Repeated modulus control")
    require(1 + len(HEAD) == 6, "Padded count endpoint mismatch")

    even = [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]
    uncovered = sum(all(x % m != r for r, m in even) for x in range(12))
    require(valid_moduli(even, odd=False) and uncovered == 0, "Even covering control")

    regression = [(combine(0, 7**i, i, 11), 7**i * 11) for i in range(1, 5)]
    require(valid_moduli(regression), "Invalid mixed-prime regression family")
    # A single residue modulo 2401*11 represents each (0 mod 2401, y mod 11).
    hits = [y for y in range(11) if any(combine(0, 2401, y, 11) % m == r
                                          for r, m in regression)]
    active = broken = 0
    for r, m in regression:
        e, previous, residual = factor_at(m, 11)
        active += e == 1 and residual == 11 and r % previous == 0
        broken += m // e == 11
    alpha = Fraction(len(hits), 11)
    delta = Fraction(3, 11)
    charge = max(0, alpha - delta) / (1 - delta)
    ok = (hits == [1, 2, 3, 4] and alpha == Fraction(4, 11)
          and active == 4 and broken == 0 and charge == Fraction(1, 8)
          and Fraction(active, 11) == alpha)
    require(ok, "Stage 11 residual-word regression")
    return dict(task4_1_stacked_ok=True, task4_1_box_ok=True,
                task4_2_repeated11_z11=counts[0], task4_3_even12_uncovered=uncovered,
                task4_4_7pow_11_regression_ok=ok)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--schedule", required=True, type=Path)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    require(args.out.resolve() not in (args.schedule.resolve(), args.weights.resolve()),
            "Output must be distinct from frozen inputs")
    start = time.monotonic()
    schedule_data, schedule_digest = frozen_input(args.schedule, SCHEDULE_HASH)
    weights_data, weights_digest = frozen_input(args.weights, WEIGHTS_HASH)
    support_results = check_weights(weights_data)
    primes = sieve(MID)
    small = [p for p in primes if p <= 10**5]
    middle = primes[len(small):]
    suffix = [p for p in small if p >= 37]
    require(len(small) == 9592 and len(primes) == 664579, "Prime counts mismatch")
    require(len(middle) == 654987 and (middle[0], middle[-1]) == (100003, 9999991),
            "Middle prime interval mismatch")
    require(len(small) - len(suffix) == 11 and len(suffix) == 9581
            and (suffix[0], suffix[-1]) == (37, 99991), "Suffix prime interval mismatch")
    schedule = check_schedule(schedule_data, small, suffix)

    # Exercise semantic validators even when the input digest gate is bypassed.
    bad_schedule = dict(schedule_data)
    bad_schedule["a"] = dict(schedule_data["a"])
    bad_schedule["a"]["37"] = 18
    corrupted = rejects(check_schedule, bad_schedule, small, suffix)
    supports = weights_data["supports"]
    perturbed_nums = supports["SUP0"]["w_num"].copy()
    perturbed_nums[0] += 1
    bad_supports = dict(supports)
    bad_supports["SUP0"] = dict(supports["SUP0"], w_num=perturbed_nums)
    perturbed = rejects(check_weights, dict(weights_data, supports=bad_supports))
    require(corrupted and perturbed, "Input mutation control failed")

    # B.1 expands ordered triples of individual labels before grouping by
    # word. Each earlier prime contributes at most its maximal-exponent tail.
    # B.2 restarts the product strictly above MID. B.3 restores each omitted
    # middle prime once, including its own cubic charge.
    seed = ceil_div(1792 * W, 621 * MID**2)
    require(seed == 28856682770, "Far-tail seed mismatch")
    k_top = middle_recursion(middle, seed)
    require(k_top == 13875070128289, "Middle Horner endpoint mismatch")
    grid = tracked_grid()
    table, a37, k37 = suffix_recursion(suffix, schedule, grid, k_top)
    digest = hashlib.sha256()
    for n in grid:
        digest.update(f"{n}:{rational(Fraction(table[n], W))}\n".encode("utf-8"))
    task0 = dict(pi_1e5=len(small), pi_1e7=len(primes), middle_count=len(middle),
                 suffix_count=len(suffix), schedule_all_valid=True, g_after_int=str(seed),
                 k_top_int=str(k_top), ts288_len=len(grid), A37_exact=rational(a37),
                 K37_exact=rational(k37), u37_table_digest=digest.hexdigest())

    # A.1 preserves the old marginal, hence A.2 uses the union bound only on
    # covered support. A.3 retains exponent zero in the deterministic base.
    # A.4 uses positive expectation weights since c7 = 3/2 < 7, with the
    # clipped slope at most 1/c7. A.5 conditions on the processed prime
    # powers before it counts next-stage labels. Lemma 1 provides the support
    # disjoint from the pure head, so coverage there must come from the tail.
    geom = geometry()
    values, betas, all_tracked, max_query = stage_values(table, a37, k37)
    task2 = dict(all_queries_in_ts288=all_tracked, max_query=max_query,
                 f7_exact={str(k): rational(v) for k, v in values.items()},
                 betas_exact={str(t): rational(v) for t, v in betas.items()},
                 strictly_increasing=all(values[k] < values[k + 1] for k in range(1, 6)),
                 all_betas_positive=all(v > 0 for v in betas.values()))

    for name, cells in CELLS.items():
        nums = supports[name]["w_num"]
        maxima = deduplicated_maxima(cells, nums)
        require(maxima == literal_maxima(cells, nums), "Independent tuple sweeps disagree")
        ub = upper_bound(values, betas, maxima)
        support_results[name].update(max_num=maxima, ub_exact=rational(ub),
                                     margin_exact=rational(1 - ub), under_1=ub < 1)

    sup0_max = support_results["SUP0"]["max_num"]
    physical = controls(supports["SUP0"]["w_num"], sup0_max)
    # The mutation scales the tracked U37 values alone. Every subsequent
    # minimum, scalar branch and beta is recomputed using the original envelopes.
    doubled, doubled_betas, _, _ = stage_values(table, a37, k37, table_factor=2)
    scaled = upper_bound(doubled, doubled_betas, sup0_max)
    report = dict(schema="zero7k_blind_eval_v1", arm="blind_arm1_openai",
                  input_digests=dict(schedule_sha256=schedule_digest, weights_sha256=weights_digest),
                  task0=task0, task1_geometry=geom, task2=task2, task3_supports=support_results,
                  task4_controls=physical,
                  mutation_controls=dict(scaled_u37_2x_sup0_ub_exact=rational(scaled),
                                         scaled_u37_2x_exceeds_1=scaled > 1,
                                         perturbed_w_sum_rejected=perturbed,
                                         corrupted_schedule_rejected=corrupted),
                  elapsed_seconds=int(time.monotonic() - start))
    args.out.write_bytes((json.dumps(report, indent=2, allow_nan=False) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
