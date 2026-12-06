import argparse
import json
import sys
from array import array
from bisect import bisect_left
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod


S = 10**30
B_HEAD = 60000
N_CUT = 1 << 24
MAX_K = 400
K5 = 12
KT = 14
R_LIM = 9
FIVE = "allstage_secant_5prime_cell45"
TRANS = "allstage_secant_transversal"

FIVE_HEADS = {
    "V10_" + "_".join(map(str, triple)): (3, 5) + triple
    for triple in (
        (19, 23, 29), (19, 23, 31), (19, 23, 37), (19, 23, 41),
        (19, 23, 43), (19, 29, 31), (23, 29, 31),
    )
}

# The last tuple gives the primes in the coverage inequality.
TRANS_HEADS = {
    "V10_tail_19_23_p47": ((3, 5, 19, 23), 47, Fr(23, 1000), (47,)),
    "V10_tail_19_29_p37": ((3, 5, 19, 29), 37, Fr(3, 100), (37,)),
    "V10_tail_19_31_p37": ((3, 5, 19, 31), 37, Fr(3, 100), (37,)),
    "V10_tail_19_p37": ((3, 5, 19), 37, Fr(11, 200), (37, 41)),
    "V10_tail_23_29_p37": ((3, 5, 23, 29), 37, Fr(3, 100), (37,)),
    "V10_tail_23_p31": ((3, 5, 23), 31, Fr(16, 250), (31, 37)),
    "V10_tail_29_p31": ((3, 5, 29), 31, Fr(16, 250), (31, 37)),
    "V10_tail_35_p31": ((3, 5), 31, Fr(9, 100), (31, 37, 41)),
    "V10_recip_35_p11": ((3, 5), 11, Fr(93, 1000), ()),
    "V10_recip_357_p11": ((3, 5, 7), 11, Fr(1, 20), ()),
}

GRID_SPEC = {
    "exact_up_to": 256, "max_val": 2000000,
    "ratio_num": 101, "ratio_den": 100,
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return -((-n) // d)


def scaled(x):
    return ceil_div(S * x.numerator, x.denominator)


def ratio_string(x):
    return f"{x.numerator}/{x.denominator}"


def lcm(a, b):
    return a // gcd(a, b) * b


def common_den(values):
    d = 1
    for x in values:
        d = lcm(d, x.denominator)
    return d


def integer_at(x, d):
    return x.numerator * (d // x.denominator)


def reject_number(token):
    raise ValueError(f"forbidden JSON number {token!r}")


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        check(key not in obj, f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def keys_exact(obj, keys, location):
    check(type(obj) is dict and set(obj) == set(keys),
          f"unexpected or missing keys in {location}")


def int_list(value, location, length=None):
    check(type(value) is list and all(type(x) is int for x in value),
          f"expected an integer array in {location}")
    if length is not None:
        check(len(value) == length, f"wrong array length in {location}")
    return value


def validate(data):
    constants = {
        "scale_S": S, "B_head": B_HEAD, "N_cut": N_CUT, "N_cut_exp": 24,
        "max_k": MAX_K, "K_sec_5p": K5, "K_sec_t": KT, "r_lim": R_LIM,
    }
    keys_exact(data, set(constants) | {"schema", "theta", "grid_spec",
                                       "certificates"}, "schedules")
    check(data["schema"] == "erdos7_v10_tau4_p19_schedules", "wrong schema")
    for key, value in constants.items():
        check(type(data[key]) is int and data[key] == value, f"invalid {key}")
    theta = int_list(data["theta"], "theta", 2)
    check(theta == [1, 20] and 0 < theta[0] < theta[1], "invalid theta")
    check(N_CUT == 1 << data["N_cut_exp"], "invalid cutoff")
    check(MAX_K < 1 << R_LIM and 1 <= K5 <= MAX_K and 1 <= KT <= MAX_K,
          "invalid truncation parameters")
    check(10 * 3520**64 <= 37 * 3449**64, "terminal power inequality")
    check(20 * (7*N_CUT**2 - 2*N_CUT + 1) * N_CUT <= 142 * (N_CUT-1)**3,
          "terminal cutoff inequality")
    grid = data["grid_spec"]
    keys_exact(grid, GRID_SPEC, "grid_spec")
    for k, v in GRID_SPEC.items():
        check(type(grid[k]) is int and grid[k] == v, f"invalid grid_spec.{k}")

    certs = data["certificates"]
    keys_exact(certs, set(FIVE_HEADS) | set(TRANS_HEADS), "certificates")
    schedules = {}
    for tag, entry in certs.items():
        if tag in FIVE_HEADS:
            keys_exact(entry, ("type", "head_primes", "head_schedule"), tag)
            head = tuple(int_list(entry["head_primes"], tag))
            check(entry["type"] == FIVE and head == FIVE_HEADS[tag],
                  f"invalid explicit head in {tag}")
            check(head[:2] == (3, 5) and 5 < head[2] < head[3] < head[4],
                  f"invalid prime ordering in {tag}")
        else:
            keys_exact(entry, ("type", "base_primes", "p0", "sigma",
                               "head_schedule"), tag)
            expected, p0, target, cover = TRANS_HEADS[tag]
            head = tuple(int_list(entry["base_primes"], tag))
            check(entry["type"] == TRANS and head == expected, f"invalid {tag}")
            check(type(entry["p0"]) is int and entry["p0"] == p0,
                  f"invalid p0 in {tag}")
            sn, sd = int_list(entry["sigma"], tag, 2)
            check(sd > 0 and Fr(sn, sd) == target, f"invalid sigma in {tag}")
            if cover:
                primes = (entry["p0"],) + cover[1:]
                check(sum(Fr(1, p-2) for p in primes) < Fr(sn, sd),
                      f"coverage inequality in {tag}")
        rows = entry["head_schedule"]
        check(type(rows) is list, f"invalid schedule in {tag}")
        sched = {}
        for row in rows:
            p, gn, gd = int_list(row, tag, 3)
            check(p not in sched, f"duplicate schedule prime {p} in {tag}")
            check(0 < gd < gn < p * gd, f"invalid gamma at {p} in {tag}")
            sched[p] = Fr(gn, gd)
        schedules[tag] = sched
    return schedules


def sieve():
    count = (N_CUT + 1) // 2
    odd = bytearray(b"\x01") * count
    odd[0] = 0
    for p in range(3, isqrt(N_CUT) + 1, 2):
        if odd[p // 2]:
            start = p*p // 2
            odd[start::p] = bytes((count - 1 - start) // p + 1)
    return array("I", (2*i + 1 for i in range(1, count) if odd[i]))


def make_grid(spec):
    exact = spec["exact_up_to"]
    grid = list(range(1, exact + 1))
    while grid[-1] < spec["max_val"]:
        cur = grid[-1]
        nxt = ceil_div(cur * spec["ratio_num"], spec["ratio_den"])
        grid.append(nxt if nxt != cur else cur + 1)
    check(grid[-1] > B_HEAD, "grid too short")
    last = len(grid) - 1
    moves = []
    for a in range(20):
        row = []
        for g in grid:
            x = (1 + a) * g
            row.append(x-1 if x <= exact else min(last, bisect_left(grid, x)))
        moves.append(row)
    return grid, moves


def taylor(x, n):
    total = term = Fr(1)
    for k in range(1, n + 1):
        term = term * x / k
        total += term
    return total, term


def exp_upper(x, n):
    check(0 <= x < n + 1, "positive exponential argument")
    total, term = taylor(x, n)
    return total + term * x / (n + 1 - x)


def convolve(pmf, items, limit):
    out = {}
    for v, pr in pmf.items():
        if not pr:
            continue
        bound = limit // v
        for mu, mp in items:
            if mu > bound:
                break
            dest = v * mu
            out[dest] = out.get(dest, 0) + pr * mp
    return out


def build_T(p0, sigma):
    check(p0 >= 5 and 0 <= sigma <= Fr(1, 2), "invalid transversal")
    lam = sigma * Fr(p0-1, p0)
    check(0 <= lam <= 1, "negative exponential argument")
    upper, last = taylor(-lam, 14)
    lower = upper - last * lam / 15
    check(0 < lower <= upper, "alternating Taylor bounds")
    e1 = exp_upper(sigma, 14)
    e3 = exp_upper(sigma * Fr(7*p0*p0 - 2*p0 + 1, (p0-1)**2), 16)
    jumps = [(a+1, Fr(p0-1, p0**a)) for a in range(1, MAX_K)]
    w = upper
    pmf = {1: upper}
    cur = {1: Fr(1)}
    for r in range(1, R_LIM):
        w = w * lam / r
        cur = convolve(cur, jumps, MAX_K)
        for v, pr in cur.items():
            pmf[v] = pmf.get(v, 0) + w * pr
    return pmf, e1, e3, upper, lower


def unshrunk(head, cap, initial):
    pmf, e1, e3 = initial
    for p in head:
        cp = cap if p == 3 else Fr(p-1, p-2)
        e1 *= 1 + cp / (p-1)
        e3 *= 1 + cp * Fr(7*p*p - 2*p + 1, (p-1)**3)
        pp = []
        rem, tn = Fr(1), cp / p
        for mu in range(1, MAX_K + 1):
            t2 = min(Fr(1), tn)
            if rem > t2:
                pp.append((mu, rem - t2))
            rem, tn = t2, tn / p
        pmf = convolve(pmf, pp, MAX_K)

    den = lcm(common_den(pmf.values()), e1.denominator)
    weights = {v: integer_at(pr, den) for v, pr in pmf.items()}
    moment = integer_at(e1, den)
    bm = bw = 0
    exc = []
    for k in range(MAX_K + 2):
        pr = weights.get(k-1, 0)
        bm += pr
        bw += (k-1) * pr
        exc.append(Fr(max(0, moment + k * (bm-den) - bw), den))
    return exc, e3


def make_axis(length, p, cp, depth, qmax):
    if length <= 0:
        return ()
    if p == 0:
        return ((length, 0),)
    if qmax is not None:
        check(p == 3 and depth >= 3, "invalid prime-3 axis")
        rs = [length, min(length, qmax)]
        rs.extend(min(length, qmax, cp / 3**a) for a in range(3, depth+1))
    else:
        check(p >= 5 and depth >= 1, "invalid ordinary axis")
        rs = [min(length, cp / p**e) for e in range(1, depth+1)]
    pts = sorted({Fr(0), length, *rs})
    return tuple((hi-lo, sum(lo + hi <= 2*r for r in rs))
                 for lo, hi in zip(pts, pts[1:]))


def vertex(name, low):
    if low is None:
        return name, Fr(5, 9), (Fr(1, 5),) * 5
    return name, Fr(1, 2), tuple(Fr(1 if i == low else 2, 9)
                                 for i in range(5))


VB = vertex("v_B", 4)
VN = vertex("v_none", None)
VERT3 = (VB, vertex("v_R", 2), VN)
VERT4 = (VB, vertex("v_R_other", 2), vertex("v_R_0", 0), VN)
PAIRS = tuple(combinations(range(4), 2))


def residual_choices(den, sn, red, blue):
    fixed = [den - integer_at(red if i < 3 else blue, den) for i in range(5)]
    rows = [tuple(x - (sn if y == i else 0) for i, x in enumerate(fixed))
            for y in range(5)]
    check(all(min(row) > 0 for row in rows), "nonpositive cell residual")
    return rows


def loss5(m3, q, red, blue, mode, atom, s, pair_sum, hi):
    den = (15,) + tuple(x.denominator for x in s[1:])
    sn = tuple(integer_at(x, d) for x, d in zip(s, den))
    qd = common_den(q)
    qi = tuple(integer_at(x, qd) for x in q)
    fixed = [15 - integer_at(red[0] if i < 3 else blue[0], 15)
             for i in range(5)]
    medium = (3, 4) if mode == "B" else (0,)
    wm = 4 if mode == "B" else integer_at(atom, 15)
    first = [tuple(x - wm*(i == ym) - (i == yh) for i, x in enumerate(fixed))
             for ym in medium for yh in range(5)]
    check(all(min(row) > 0 for row in first), "nonpositive prime-5 residual")
    choices = [first] + [residual_choices(den[j], sn[j], red[j], blue[j])
                         for j in range(1, 4)]

    # Each pair contribution depends only on its two residual columns.
    disc = {}
    for j, k in PAIRS:
        coeff = prod(sn[h] for h in range(4) if h != j and h != k)
        matrix = []
        for r in choices[j]:
            line = []
            for t in choices[k]:
                w = tuple(u*x*y for u, x, y in zip(qi, r, t))
                a = w[0] + w[1] + w[2]
                b = w[3] + w[4]
                line.append(coeff * (a + b + max(a, b) + max(w)))
            matrix.append(line)
        disc[j, k] = matrix

    d01, d02, d03 = disc[0, 1], disc[0, 2], disc[0, 3]
    d12, d13, d23 = disc[1, 2], disc[1, 3], disc[2, 3]
    best = None
    for i, r0 in enumerate(first):
        for j, r1 in enumerate(choices[1]):
            w = tuple(u*x*y for u, x, y in zip(qi, r0, r1))
            for k, r2 in enumerate(choices[2]):
                a, b, c, d, e = (x*y for x, y in zip(w, r2))
                fixed_disc = d01[i][j] + d02[i][k] + d12[j][k]
                for h, (f, g, u, v, z) in enumerate(choices[3]):
                    value = (fixed_disc + d03[i][h] + d13[j][h] + d23[k][h]
                             - (a*f + b*g + c*u + d*v + e*z))
                    if best is None or value > best:
                        best = value
    c3 = Fr(1, 18) / m3
    mult = 1 + max(sum(q[:3]), sum(q[3:])) + max(q) + c3
    return 1 + Fr(best, qd * prod(den)) + c3 * (sum(s) + pair_sum) + hi * mult


def loss_trans(m3, q, red, blue, s, sigma, sum_s, rem_non3):
    qd = common_den(q)
    qi = tuple(integer_at(x, qd) for x in q)
    choices = [residual_choices(x.denominator, x.numerator, r, b)
               for x, r, b in zip(s, red, blue)]
    rt = []
    for xb in (0, 1):
        rt.extend(residual_choices(
            sigma.denominator, sigma.numerator,
            sigma if xb == 0 else Fr(0), sigma if xb == 1 else Fr(0)))
    best = None
    for rows in product(*choices):
        a, b, c, d, e = (prod(col) for col in zip(qi, *rows))
        value = min(a*f + b*g + c*h + d*i + e*j for f, g, h, i, j in rt)
        if best is None or value < best:
            best = value
    den = qd * sigma.denominator * prod(x.denominator for x in s)
    c3 = Fr(1, 18) / m3
    mult = 1 + max(sum(q[:3]), sum(q[3:])) + max(q) + c3
    return 1 - Fr(best, den) + c3 * sum_s + rem_non3 * mult


@lru_cache(maxsize=12)
def suffix_plan(shape, width):
    # One unsigned little-endian lane per cell. Masks exclude every shift
    # that would cross a boundary of the dimension being summed.
    count = prod(shape)
    bits = 8 * width
    radix = 1 << bits
    ones = int.from_bytes((b"\x01" + bytes(width-1)) * count, "little")
    guard = ones << (bits-1)
    steps = []
    stride = 1
    for size in reversed(shape):
        copies = count // (size * stride)
        step = 1
        while step < size:
            keep = width * stride * (size-step)
            skip = width * stride * step
            mask = int.from_bytes((b"\xff"*keep + bytes(skip)) * copies, "little")
            steps.append((step * stride * bits, mask))
            step *= 2
        stride *= size
    return bits, radix-1, guard, steps


class BoxBank:
    def __init__(self, head, depths):
        self.head = head
        self.depths = depths
        self.shape = (depths[0],) + tuple(e+1 for e in depths[1:])
        self.caps = tuple(Fr(p-1, p-2) for p in head[1:])
        self.tail = Fr(2, 3**depths[0]) * prod(self.caps)
        for j, p in enumerate(head[1:]):
            self.tail += (Fr(8, 3) * prod(self.caps) / self.caps[j]
                          / ((p-2) * p**depths[j+1]))
        self.axis_ids = {}
        self.axes = []
        self.box_ids = {}
        self.boxes = []
        self.combo_ids = {}
        self.combos = []
        self.cache = {}

    def axis(self, length, p, cp, depth, qmax=None):
        key = length, p, cp, depth, qmax
        if key not in self.axis_ids:
            self.axis_ids[key] = len(self.axes)
            self.axes.append(make_axis(*key))
        return self.axis_ids[key]

    def box(self, length, qmax, c3, removed, subtract=0, atom=None):
        ids = [self.axis(length, 3, c3, self.depths[0], qmax)]
        for j, (p, cp, rem) in enumerate(zip(self.head[1:], self.caps, removed)):
            if j == 0 and atom is not None:
                axis = self.axis(atom, 0, Fr(0), 0)
            else:
                size = 1 - rem - (subtract if j == 0 else 0)
                axis = self.axis(size, p, cp, self.depths[j+1])
            ids.append(axis)
        key = tuple(ids)
        if key not in self.box_ids:
            self.box_ids[key] = len(self.boxes)
            self.boxes.append(key)
        return self.box_ids[key]

    def endpoint(self, m3, q, red, blue, atom):
        qmax = max(q)
        c3 = 1 / m3
        r = self.box(sum(q[:3]), qmax, c3, red, subtract=atom)
        b = self.box(sum(q[3:]), qmax, c3, blue)
        extra = self.box(sum(q[1:3]), qmax, c3, red, atom=atom) if atom else -1
        key = r, b, extra
        if key not in self.combo_ids:
            self.combo_ids[key] = len(self.combos)
            self.combos.append(key)
        return self.combo_ids[key]

    def prepare(self):
        dens = [1] * len(self.shape)
        for box in self.boxes:
            for j, axis in enumerate(box):
                for w, _ in self.axes[axis]:
                    dens[j] = lcm(dens[j], w.denominator)
        self.weight_den = prod(dens)
        self.cell_meta = []
        slope_den = 1
        for idx in product(*(range(d) for d in self.shape)):
            a0 = prod(1+b for b in idx[1:])
            m = (1+idx[0]) * a0
            self.cell_meta.append((a0, m))
            slope_den = lcm(slope_den, m)
        self.slope_den = slope_den
        self.cell_meta = [(a0, m, slope_den // m) for a0, m in self.cell_meta]
        self.hist = []
        volumes = []
        for box in self.boxes:
            partial = [(0, 1)]
            for j, axis in enumerate(box):
                entries = [(lv - (j == 0), integer_at(w, dens[j]))
                           for w, lv in self.axes[axis]]
                check(all(0 <= lv < self.shape[j] for lv, _ in entries),
                      "box level outside truncation")
                partial = [(idx*self.shape[j] + lv, wt*v)
                           for idx, wt in partial for lv, v in entries]
            weights = [0] * len(self.cell_meta)
            by_a0 = {}
            for idx, wt in partial:
                weights[idx] += wt
                a0 = self.cell_meta[idx][0]
                by_a0[a0] = by_a0.get(a0, 0) + wt
            total = sum(by_a0.values())
            check(0 <= total <= self.weight_den, "invalid box volume")
            volumes.append(total)
            self.hist.append((weights, tuple(by_a0.items())))
        self.volumes = [
            Fr(volumes[r] + volumes[b] + (volumes[e] if e >= 0 else 0),
               self.weight_den) for r, b, e in self.combos
        ]

    def values(self, t):
        if t in self.cache:
            return self.cache[t]
        if 0 < t <= 1:
            # A0 >= 1, so every slope is constant over this interval.
            return [v - t*w for v, w in zip(self.values(Fr(0)), self.volumes)]
        check(t >= 0, "negative secant argument")
        tn, td = t.numerator, t.denominator
        unit = self.weight_den * self.slope_den * td
        count = len(self.cell_meta)
        # Even the sum over all lanes fits below the reserved high bit.
        width = ((3 * count * unit).bit_length() + 1 + 7) // 8
        bits, low_mask, guard, steps = suffix_plan(self.shape, width)
        slopes = [factor * (max(0, (a0+m)*td - tn) - max(0, a0*td - tn))
                  for a0, m, factor in self.cell_meta]
        packed = []
        bases = []
        for weights, by_a0 in self.hist:
            bases.append(self.slope_den * sum(
                w * max(0, a0*td - tn) for a0, w in by_a0))
            lanes = int.from_bytes(b"".join(
                (w*h).to_bytes(width, "little") for w, h in zip(weights, slopes)
            ), "little")
            for shift, mask in steps:
                lanes += (lanes >> shift) & mask
            packed.append(lanes)
        values = []
        for r, b, e in self.combos:
            red = packed[r]
            base = bases[r] + bases[b]
            if e >= 0:
                red += packed[e]
                base += bases[e]
            blue = packed[b]
            # Guarded subtraction identifies red >= blue independently in
            # each lane. Retain its positive differences and add them to blue.
            diff = (red | guard) - blue
            flags = diff & guard
            positive = diff & (flags - (flags >> (bits-1)))
            suffix_total = (blue + positive) % low_mask
            values.append(self.tail + Fr(base + suffix_total, unit))
        self.cache[t] = values
        return values


def loss_cases(sum_s, non3):
    return (Fr(9, 11)*sum_s + Fr(20, 11)*non3,
            Fr(3, 5)*sum_s + Fr(8, 5)*non3)


def endpoints(head, sigma, bank):
    s = tuple(Fr(1, p-2) for p in head[1:])
    records = []
    if sigma is None:
        for subset in combinations(s, 3):
            rhs = sum(x*y for x, y in combinations(subset, 2))
            check(prod(1-2*x for x in subset) >= 3 * rhs, "disc_4 monotonicity")
        pair_sum = sum(x*y for x, y in combinations(s, 2))
        hi = sum(prod(xs) for xs in combinations(s, 3)) + prod(s)
        case_losses = loss_cases(sum(s), pair_sum + hi)
        for ch in product(range(3), repeat=4):
            red = tuple(x if c == 0 else Fr(0) for x, c in zip(s, ch))
            blue = tuple(x if c == 1 else Fr(0) for x, c in zip(s, ch))
            for label, verts, mode, atom in (
                ("SubA", VERT3, "B", Fr(0)),
                ("SubB45", VERT4, "R0", Fr(4, 15)),
                ("SubB0", VERT4, "R0", Fr(0)),
            ):
                for name, m3, q in verts:
                    loss = loss5(m3, q, red, blue, mode, atom, s, pair_sum, hi)
                    combo = bank.endpoint(m3, q, red, blue, atom)
                    records.append((f"{label}:{name}:{ch}", loss, combo))
        check(len(records) + 2 == 893, "explicit endpoint count")
    else:
        prod_b = prod(1+x for x in s)
        ex1 = exp_upper(sigma, 14) - 1
        rem = prod_b - 1 - sum(s) + prod_b * ex1 - sigma
        sum_s = sum(s) + sigma
        case_losses = loss_cases(sum_s, rem)
        for name, m3, q in VERT3:
            for ch in product(range(3), repeat=len(s)):
                red = tuple(x if c == 0 else Fr(0) for x, c in zip(s, ch))
                blue = tuple(x if c == 1 else Fr(0) for x, c in zip(s, ch))
                loss = loss_trans(m3, q, red, blue, s, sigma, sum_s, rem)
                combo = bank.endpoint(m3, q, red, blue, Fr(0))
                records.append((f"{name}:{ch}", loss, combo))
        check(len(records) + 2 == 3 * 3**len(s) + 2, "transversal endpoint count")
    for i, loss in enumerate(case_losses):
        records.append((("Case1", "Case0")[i], loss, -1-i))
    check(all(0 <= loss < 1 for _, loss, _ in records), "endpoint loss range")
    return records


def validate_table(row):
    check(all(a >= b >= 0 for a, b in zip(row, row[1:])),
          "excess table monotonicity")


def interpolated(row, t, e3_int):
    n, d = t.numerator, t.denominator
    if n > MAX_K*d:
        return ceil_div(4*e3_int*d*d, 27*n*n)
    k, rem = divmod(n, d)
    if not rem:
        return row[k]
    return ceil_div((d-rem)*row[k] + rem*row[k+1], d)


def transversal_values(bank, t, items, e1):
    zero = bank.values(Fr(0))
    # For m >= t the exact decrement from sec_base(0) is (t/m)*volume.
    # Combining the remaining zero-argument coefficients gives e1.
    mass = sum(pr for m, pr in items if m >= t)
    values = [e1*z - t*mass*w for z, w in zip(zero, bank.volumes)]
    for m, pr in items:
        if m >= t:
            break
        coeff = m*pr
        other = bank.values(t / m)
        for i, (x, z) in enumerate(zip(other, zero)):
            values[i] += coeff * (x-z)
    return values


def prepare_certificate(head, p0, sigma, first_t, ablate):
    if sigma is None:
        depth = (10, 6, 3, 3, 3)
        initial = ({1: Fr(1)}, Fr(1), Fr(1))
        cut = K5
    else:
        depth = (14,) + tuple(8 if p == 5 else 4 for p in head[1:])
        pmf, e1, e3, upper, lower = build_T(p0, sigma)
        initial = pmf, e1, e3
        items = [(m, pr*lower/upper) for m, pr in sorted(pmf.items())
                 if m <= 60 and pr > 0]
        check(sum(pr for _, pr in items) <= 1, "lower PMF mass")
        check(e1 - sum(m*pr for m, pr in items) >= 0, "remaining first moment")
        cut = KT

    exact = []
    for cap in (Fr(2), Fr(18, 11), Fr(6, 5)):
        row, moment = unshrunk(head, cap, initial)
        if not exact:
            e3_0 = moment
        validate_table(row)
        exact.append(row)
    full = [tuple(map(scaled, row)) for row in exact]
    e3_int = scaled(e3_0)
    bank = BoxBank(head, depth)
    records = endpoints(head, sigma, bank)
    bank.prepare()
    values = {}
    for t in dict.fromkeys([Fr(k) for k in range(cut+1)] + [first_t]):
        if sigma is None:
            values[t] = bank.values(t)
        else:
            values[t] = transversal_values(bank, t, items, e1)
    prefixes = []
    for combo in range(len(bank.combos)):
        row = [values[k][combo] for k in range(cut+1)]
        row[-1] = max(row[-1], exact[0][cut])
        # The common suffix was checked in full above.
        validate_table(row + [exact[0][cut+1]])
        prefixes.append(tuple(map(scaled, row)))

    tables = []
    table_ids = {}
    def table_id(family, prefix):
        key = family, prefix
        if key not in table_ids:
            table_ids[key] = len(tables)
            tables.append(key)
        return table_ids[key]

    fallback = [interpolated(row, first_t, e3_int) for row in full]
    main, ablation = [], []
    for name, loss, combo in records:
        family = 0 if combo >= 0 else -combo
        plain = full[family][:cut+1]
        if combo >= 0:
            tid = table_id(family, prefixes[combo])
            first = scaled(values[first_t][combo])
        else:
            tid = table_id(family, plain)
            first = fallback[family]
        main.append((name, loss, tid, first))
        if ablate:
            ablation.append((name, loss, table_id(family, plain), fallback[family]))
    return e3_0, full, tables, cut, main, ablation


def stage_factors(p, gam):
    threshold = (p-1) * (1 - 1/gam)
    check(threshold >= 0, "negative stage threshold")
    return threshold, gam / (p-1)


def transition(p, gam, active, moves, size):
    ac = 20 if p <= 100 else (10 if p <= 2000 else 6)
    rem, tn = Fr(1), gam / p
    check(rem > tn, "nonpositive zero-jump weight")
    new = [0] * size
    for a in range(ac):
        weight = rem - tn
        if weight > 0:
            n, d = weight.numerator, weight.denominator
            dest = moves[a]
            for j, pj in active:
                new[dest[j]] += (pj*n + d-1) // d
        rem, tn = tn, tn/p
    if rem > 0:
        new[-1] += ceil_div(sum(pj for _, pj in active) * rem.numerator,
                            rem.denominator)
    return new


def head_dp(primes, sched, grid, moves, e3_int, full, tables, cut, main, ablation):
    size = len(grid)
    prob = [S] + [0] * (size-1)
    m3 = S
    head_j = common_loss = 0
    table_loss = [0] * len(tables)
    loss_ids = {loss: i for i, loss in enumerate(dict.fromkeys(
        row[1] for row in main))}
    loss_factors = [(v.denominator-v.numerator, v.denominator) for v in loss_ids]
    linear_loss = [0] * len(loss_ids)
    overflow_den = (grid[-1]+1)**2

    for idx, p in enumerate(primes):
        gam = sched[p]
        threshold, fac = stage_factors(p, gam)
        kn, kd = threshold.numerator, threshold.denominator
        fn, fd = fac.numerator, fac.denominator
        active = [(j, pj) for j, pj in enumerate(prob) if pj]
        if idx == 0:
            first_fac = fn, fd
        else:
            bins = [0] * (MAX_K+2)
            neg_mass = neg_u = hi = 0
            hi_num = 4 * e3_int * kd*kd
            for j, pj in active:
                tn = kn + kd - grid[j]*kd
                if tn <= 0:
                    neg_mass += pj
                    neg_u -= pj*tn
                elif tn <= MAX_K*kd:
                    k, rem = divmod(tn, kd)
                    bins[k] += pj*(kd-rem)
                    bins[k+1] += pj*rem
                else:
                    hi += pj * ceil_div(hi_num, 27*tn*tn)
            low_bins = [(k, w) for k, w in enumerate(bins[:cut+1]) if w]
            upper_bins = [(k, bins[k]) for k in range(cut+1, MAX_K+2) if bins[k]]
            upper_mid = [sum(w*row[k] for k, w in upper_bins) for row in full]
            ov = ceil_div(m3, overflow_den)
            fd_kd = fd*kd
            fd_s = fd*S
            mid_den = fd_s*kd
            neg_num = fn*neg_u
            head_j += ceil_div(neg_num, fd_kd) + ceil_div(fn*ov, fd)
            common_loss += ceil_div(fn*hi, fd_s)
            if neg_num:
                for i, (n, d) in enumerate(loss_factors):
                    linear_loss[i] += ceil_div(neg_num*n, fd_kd*d)

            # All endpoints with this table have identical rounded table
            # terms. The independently rounded L-dependent term is above.
            neg_coeff = fn*neg_mass
            ov_coeff = fn*ov
            for i, (family, prefix) in enumerate(tables):
                mid = upper_mid[family] + sum(w*prefix[k] for k, w in low_bins)
                table_loss[i] += (
                    ceil_div(fn*mid, mid_den)
                    + ceil_div(neg_coeff*prefix[0], fd_s)
                    + ceil_div(ov_coeff*(S+prefix[0]), fd_s)
                )

        factor = 1 + gam * Fr(7*p*p - 2*p + 1, (p-1)**3)
        m3 = ceil_div(m3 * factor.numerator, factor.denominator)
        prob = transition(p, gam, active, moves, size)

    fn, fd = first_fac
    def scores(records):
        return [(scaled(loss) + ceil_div(fn*first, fd) + table_loss[tid]
                 + common_loss + linear_loss[loss_ids[loss]], name, loss)
                for name, loss, tid, first in records]

    return m3, head_j, scores(main), scores(ablation)


def tail_dp(primes, m3, e3_0, theta):
    th_n, th_d = theta
    om = th_d - th_n
    a = jb = x = 0
    x_num = 32 * scaled(e3_0) * th_d**2
    a_den = 27 * om**2
    x_den = 27 * th_n**2
    for p in primes:
        cube = (p-1)**3
        num = 32*m3
        a += ceil_div(num * th_d**2, a_den*cube)
        jb += ceil_div(num, 27*cube)
        x += ceil_div(x_num, x_den*cube)
        m3 += ceil_div(m3 * 2 * (7*p*p - 2*p + 1), cube)

    num = 32*m3*37*2*40
    den = 27*10*24*3*N_CUT**2
    term_a = ceil_div(num * th_d**2, den * om**2)
    term_jb = ceil_div(num, den)
    term_x = scaled(Fr(16, 27) * e3_0 /
                    (Fr(th_n, th_d)**2 * (N_CUT-1) * N_CUT))
    return m3, a, jb, x, term_a, term_jb, term_x


def verify(data):
    schedules = validate(data)
    grid, moves = make_grid(data["grid_spec"])
    primes = sieve()
    pivot = bisect_left(primes, B_HEAD+1)
    small, tail = primes[:pivot], primes[pivot:]
    small_set = set(small)
    head_lists = {}
    for tag, sched in schedules.items():
        entry = data["certificates"][tag]
        head = set(entry.get("head_primes", entry.get("base_primes")))
        check(head <= small_set, f"nonprime head in {tag}")
        p_head = [p for p in small if p not in head]
        check(sorted(sched) == p_head, f"schedule prime coverage in {tag}")
        head_lists[tag] = p_head
    return grid, moves, tail, head_lists, schedules


def evaluate(data, with_ablation):
    grid, moves, tail, head_lists, schedules = verify(data)
    results = {}
    output = {"certificates": results}
    for tag, entry in data["certificates"].items():
        explicit = entry["type"] == FIVE
        key = "head_primes" if explicit else "base_primes"
        head = tuple(entry[key])
        sigma = None if explicit else Fr(*entry["sigma"])
        p_head, sched = head_lists[tag], schedules[tag]
        first_t, _ = stage_factors(p_head[0], sched[p_head[0]])
        ablate = with_ablation and tag == "V10_19_23_29"
        e3, full, tables, cut, main, ablation = prepare_certificate(
            head, entry.get("p0"), sigma, first_t, ablate)
        m3, head_j, scores, ab_scores = head_dp(
            p_head, sched, grid, moves, scaled(e3), full, tables, cut,
            main, ablation)
        m3, a, jb, x, ta, tj, tx = tail_dp(tail, m3, e3, data["theta"])
        tail_tot = a + x + ta + tx
        j_base = head_j + jb + tj
        best, name, loss = max(scores, key=lambda row: row[0])
        result = {
            "type": entry["type"],
            "n_endpoints_checked": len(scores),
            "OBJ_int": str(best + tail_tot),
            "worst_vertex": name,
            "worst_L_H": ratio_string(loss),
            "J_base_int": str(j_base),
            "head_J_base": str(head_j),
            "tail_jb": str(jb),
            "term_jb": str(tj),
            "tail_tot": str(tail_tot),
            "tail_a": str(a),
            "tail_x": str(x),
            "term_a": str(ta),
            "term_x": str(tx),
            "M3_final": str(m3),
            "R_grid": len(grid),
            "g_max": grid[-1],
            key: list(head),
        }
        if not explicit:
            result.update(p0=entry["p0"], sigma=ratio_string(sigma))
        results[tag] = result
        if ablate:
            best, name, loss = max(ab_scores, key=lambda row: row[0])
            output["ablation_no_secant_19_23_29"] = {
                "n_endpoints_checked": len(ab_scores),
                "max_OBJ_int": str(best + tail_tot),
                "worst_vertex": name,
                "worst_L_H": ratio_string(loss),
                "J_base_int": str(j_base),
                "M3_final": str(m3),
            }
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--schedules", required=True)
    parser.add_argument("--out")
    parser.add_argument("--with-ablation", action="store_true")
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        with open(args.schedules, encoding="utf-8") as src:
            data = json.load(src, parse_float=reject_number,
                             parse_constant=reject_number,
                             object_pairs_hook=unique_object)
        output = evaluate(data, args.with_ablation)
        if args.out is None:
            json.dump(output, sys.stdout, indent=2)
            sys.stdout.write("\n")
        else:
            with open(args.out, "w", encoding="utf-8") as dest:
                json.dump(output, dest, indent=2)
                dest.write("\n")
    except (ValueError, OSError) as exc:
        parser.exit(1, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    main()
