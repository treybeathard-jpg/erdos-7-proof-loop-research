import argparse
import json
from bisect import bisect_left
from fractions import Fraction as F
from itertools import product
from math import isqrt


S = 10**30
HEAD = (3, 5, 11, 13)
REST = HEAD[1:]
BUD = (F(1, 3), F(1, 9), F(1, 11))
CERT = "V7_TAU3_35_11_13"
KIND = "secant7_cell45_livebox"
CUTS = (16, 10, 6, 6)
ZERO = F(0)
ONE = F(1)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return -((-n) // d)


def scaled_ceil(x):
    return ceil_div(S * x.numerator, x.denominator)


def ratio_string(x):
    return f"{x.numerator}/{x.denominator}"


def lcm(a, b):
    x, y = a, b
    while y:
        x, y = y, x % y
    return (a // x) * b


def common_den(values):
    d = 1
    for x in values:
        d = lcm(d, x.denominator)
    return d


def units(x, d):
    factor, rem = divmod(d, x.denominator)
    check(rem == 0, "incompatible exact denominator")
    return x.numerator * factor


def reject_number(token):
    raise ValueError(f"forbidden JSON number {token}")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        check(key not in result, f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def require_literal(actual, expected):
    check(type(actual) is type(expected), "incorrect schedule field type")
    if type(expected) is dict:
        check(actual.keys() == expected.keys(), "incorrect object keys")
        for key in expected:
            require_literal(actual[key], expected[key])
    elif type(expected) is list:
        check(len(actual) == len(expected), "incorrect array length")
        for a, b in zip(actual, expected):
            require_literal(a, b)
    else:
        check(actual == expected, f"expected {expected!r}")


def read_schedule(path):
    with open(path, "r", encoding="utf-8") as source:
        data = json.load(source, parse_float=reject_number,
                         parse_constant=reject_number,
                         object_pairs_hook=unique_object)
    expected = {
        "schema": "erdos7_v7_tau3_schedules",
        "scale_S": S,
        "B_head": 60000,
        "N_cut": 1 << 24,
        "N_cut_exp": 24,
        "theta": [1, 20],
        "max_k": 400,
        "secant_cutoffs": list(CUTS),
        "grid_spec": {"exact_up_to": 256, "max_val": 2000000,
                      "ratio_num": 101, "ratio_den": 100},
    }
    check(type(data) is dict and data.keys() == set(expected) | {"certificates"},
          "incorrect schedule keys")
    for key, value in expected.items():
        require_literal(data[key], value)
    certs = data["certificates"]
    check(type(certs) is dict and set(certs) == {CERT}, "incorrect certificates")
    cert = certs[CERT]
    check(type(cert) is dict and set(cert) == {"type", "head_primes", "head_schedule"},
          "incorrect certificate fields")
    require_literal(cert["type"], KIND)
    require_literal(cert["head_primes"], list(HEAD))
    rows = cert["head_schedule"]
    check(type(rows) is list, "head_schedule must be an array")
    schedule = {}
    for row in rows:
        check(type(row) is list and len(row) == 3 and all(type(x) is int for x in row),
              "invalid head_schedule row")
        p, gn, gd = row
        check(p not in schedule and 0 < gd < gn < p * gd, "invalid head multiplier")
        schedule[p] = F(gn, gd)
    return data, schedule


def make_grid(spec):
    grid = list(range(1, spec["exact_up_to"] + 1))
    while grid[-1] < spec["max_val"]:
        cur = grid[-1]
        nxt = ceil_div(cur * spec["ratio_num"], spec["ratio_den"])
        grid.append(nxt if nxt != cur else cur + 1)
    return grid


def structural_checks(data, grid):
    n = data["N_cut"]
    tn, td = data["theta"]
    check(n == 1 << data["N_cut_exp"] and data["N_cut_exp"] == 24 and 0 < tn < td,
          "invalid cutoff or theta")
    check(grid[-1] > data["B_head"], "grid too short")
    check(10 * 3520**64 <= 37 * 3449**64, "first RS inequality failed")
    check(20 * (7*n*n - 2*n + 1) * n <= 142 * (n - 1)**3,
          "second RS inequality failed")
    for i in range(3):
        x, y = [BUD[j] for j in range(3) if j != i]
        check((1 - 2*x) * (1 - 2*y) > 3*x*y, "budget inequality failed")


def external_primes(n):
    # Index i represents 2*i + 1.
    size = (n + 1) // 2
    flags = bytearray(b"\x01") * size
    for p in range(3, isqrt(n) + 1, 2):
        if flags[p // 2]:
            start = p*p // 2
            flags[start::p] = bytes((size - 1 - start) // p + 1)
    return [2*i + 1 for i in range(1, size) if flags[i] and 2*i + 1 not in HEAD]


def convolution(a, b, kmax):
    out = [0] * (kmax + 1)
    for i in range(1, kmax + 1):
        if a[i]:
            ai = a[i]
            for j in range(1, kmax // i + 1):
                out[i*j] += ai * b[j]
    return out


def excess_table(mass, first, pmf, pmf_den):
    # The recurrence carries a common integer denominator through every k.
    den = lcm(pmf_den, lcm(mass.denominator, first.denominator))
    mass_n, first_n = units(mass, den), units(first, den)
    mul = den // pmf_den
    below_mass = below_weight = 0
    table = []
    for k in range(len(pmf) + 1):
        if k:
            w = pmf[k - 1] * mul
            below_mass += w
            below_weight += (k - 1) * w
        exc_n = first_n - k * mass_n + k * below_mass - below_weight
        check(exc_n >= 0, "negative exact excess")
        table.append(ceil_div(S * exc_n, den))
    return table


def cubic_ratio(p):
    return F(7*p*p - 2*p + 1, (p - 1)**3)


def exact_exc_fixed(kmax, c3_cap):
    pmf = [0] * (kmax + 1)
    pmf[1] = den = 1
    first = third = ONE
    for p in HEAD:
        cp = c3_cap if p == 3 else F(p - 1, p - 2)
        check(0 < cp <= p, "invalid moment cap")
        first *= 1 + cp / (p - 1)
        third *= 1 + cp * cubic_ratio(p)
        weights = [ZERO]
        rem, power = ONE, p
        for _ in range(kmax):
            tn = min(ONE, cp / power)
            weights.append(rem - tn)
            rem, power = tn, power*p
        d = common_den(weights)
        pmf = convolution(pmf, [units(x, d) for x in weights], kmax)
        den *= d
    return excess_table(ONE, first, pmf, den), first, third


def max_L_subcase_exact(m3s, q, vr, vb, mode, w0):
    c3 = F(1, 18) / m3s
    pair = (BUD[1]*BUD[2], BUD[0]*BUD[2], BUD[0]*BUD[1])
    trip = BUD[0]*BUD[1]*BUD[2]
    qr, qb = sum(q[:3]), sum(q[3:])
    base = c3 * (sum(BUD) + sum(pair)) + trip * (1 + max(qr, qb) + max(q) + c3)
    if mode == "B":
        check(w0 == 0, "invalid B width")
        configs = [(i, j, F(4, 15), F(1, 15)) for i in (3, 4) for j in range(5)]
    elif mode == "R0":
        check(0 <= w0 <= F(4, 15), "invalid R0 width")
        configs = [(0, j, w0, F(1, 15)) for j in range(5)]
    else:
        check(mode == "UNSPLIT" and w0 == 0, "invalid unsplit configuration")
        configs = [(i, None, BUD[0], ZERO) for i in range(5)]

    d = common_den((*BUD, F(1, 15), w0, *vr, *vb))
    qd = common_den(q)
    qi = [units(x, qd) for x in q]
    den = qd * d**3
    max_cov = 0

    def column(j, additions):
        nonlocal max_cov
        cov = [units(vr[j], d)]*3 + [units(vb[j], d)]*2
        for i, w in additions:
            cov[i] += units(w, d)
        highest = max(cov)
        check(highest < d, "coverage reaches one")
        max_cov = max(max_cov, highest)
        gaps = [d - x for x in cov]
        weighted = [a*b for a, b in zip(qi, gaps)]
        disc = units(pair[j], d*d) * (
            sum(weighted) + max(sum(weighted[:3]), sum(weighted[3:])) + max(weighted)
        )
        return gaps, disc

    c5 = []
    for i, j, wm, wh in configs:
        additions = [(i, wm)]
        if j is not None:
            additions.append((j, wh))
        c5.append(column(0, additions))
    c11, c13 = [[column(j, [(i, BUD[j])]) for i in range(5)] for j in (1, 2)]
    best = None
    for (a, da), (b, db), (c, dc) in product(c5, c11, c13):
        missed = sum(w*x*y*z for w, x, y, z in zip(qi, a, b, c))
        score = den - missed + da + db + dc
        if best is None or score > best:
            best = score
    return base + F(best, den), F(max_cov, d)


class LiveBoxes:
    def __init__(self, kmax, e3_reference):
        self.kmax = kmax
        self.reference = e3_reference
        self.cache = {}
        atoms = {}
        for j, p in enumerate(REST):
            cp = F(p - 1, p - 2)
            rem = cp / p
            weights = [ZERO, ONE - rem]
            for _ in range(2, kmax + 1):
                tn = rem / p
                weights.append(rem - tn)
                rem = tn
            d = common_den([*weights, BUD[j]])
            atoms[p] = ([units(x, d) for x in weights], d)
        self.atoms5, self.d5 = atoms[5]

        def axis(p, cut):
            w, d = atoms[p]
            result = w.copy()
            result[1] -= units(cut, d)
            check(result[1] > 0, "nonpositive zero atom")
            return result

        self.d12_den = atoms[11][1] * atoms[13][1]
        singles = {}
        for i, j in product(range(2), repeat=2):
            singles[i, j] = convolution(axis(11, i*BUD[1]), axis(13, j*BUD[2]), kmax)
        self.d12 = {}
        for i, j in product(range(3), repeat=2):
            ri, rj = int(i == 0), int(j == 0)
            bi, bj = int(i == 1), int(j == 1)
            self.d12[i, j] = (singles[ri, rj], singles[bi, bj],
                              singles[max(ri, bi), max(rj, bj)])

    def evaluate(self, m3s, q, ch, vr, vb, w0, limit):
        key = (m3s, q, ch, w0)
        if key not in self.cache:
            self.cache[key] = self.compute(m3s, q, ch, vr, vb, w0)
        exc, mass = self.cache[key]
        gap = mass - (1 - limit)
        check(gap >= 0, "live mass below required lower bound")
        return exc, gap

    def compute(self, m3s, q, ch, vr, vb, w0):
        qr, qc, qb = sum(q[:3]), sum(q[1:3]), sum(q[3:])
        qm, cap = max(q), ONE / m3s
        p_hi = F(4, 15)
        check(sum(q) == 1 and qr > qc > qm > cap/27 and qb > qm
              and 0 <= w0 <= p_hi, "invalid live-box endpoint")
        rt, bt = 1 - vr[0], 1 - vb[0]
        rc = rt - w0
        check(rc > p_hi and bt > p_hi, "invalid live-box top")
        a = min(rc, bt)
        b = max(ZERO, min(rt, bt) - rc)
        c = max(ZERO, rc - bt)
        d = max(ZERO, rt - max(bt, rc))
        e = max(ZERO, bt - rt)
        check(a >= p_hi and a+c == rc and b+d == w0 and a+b+e == bt,
              "invalid zone partition")
        mass = ((qr*rt - q[0]*w0) * (1-vr[1]) * (1-vr[2])
                + qb*bt * (1-vb[1]) * (1-vb[2]))

        def moment(jump, phi):
            def e12(v1, v2):
                return (1 - v1 + jump[1]) * (1 - v2 + jump[2])

            r, blue = e12(*vr[1:]), e12(*vb[1:])
            both = e12(max(vr[1], vb[1]), max(vr[2], vb[2]))

            def mixed(qa):
                return (both * (phi(max(qa, qb)) + min(qa, qb))
                        + (r - both)*phi(qa) + (blue - both)*phi(qb))

            return ((a + jump[0])*mixed(qr) + b*mixed(qc)
                    + c*r*phi(qr) + d*r*phi(qc) + e*blue*phi(qb))

        first = moment(BUD, lambda x: 2*x + min(x, qm) + cap/18)
        jumps = [F(p - 1, p - 2) * cubic_ratio(p) for p in REST]
        third = moment(jumps, lambda x: 8*x + 19*min(x, qm) + cap*F(101, 36))
        check(third <= self.reference, "live cubic moment exceeds reference")

        kmax = self.kmax
        # All phi distributions have identical atoms at multipliers >= 3.
        # Accumulate their coefficients before convolving with that common tail.
        levels = [ZERO] * (kmax + 1)
        hi = qm
        power = 27
        for mult in range(3, kmax + 1):
            lo = cap / power
            check(hi > lo, "invalid 3-axis atom")
            levels[mult] = hi - lo
            hi, power = lo, power*3
        qden = common_den([*levels, qr, qc, qb, qm])
        level_n = [units(x, qden) for x in levels]
        rn, cn, bn, max_n = [units(x, qden) for x in (qr, qc, qb, qm)]
        zden = lcm(self.d5, common_den((a-p_hi, b, c, d, e)))
        five = [x * (zden // self.d5) for x in self.atoms5]
        five[1] = units(a-p_hi, zden)
        zn_b, zn_c, zn_d, zn_e = [units(x, zden) for x in (b, c, d, e)]
        wr, wb, wrb = self.d12[ch[1:]]
        pmf = [0] * (kmax + 1)
        high = [0] * (kmax + 1)

        for m in range(1, kmax + 1):
            overlap = wrb[m]
            ro, bo = wr[m] - overlap, wb[m] - overlap
            check(ro >= 0 and bo >= 0, "negative branch difference")
            union = overlap + ro + bo

            def coefficients(qa):
                small = overlap * min(qa, bn)
                double = (overlap * (max(qa, bn) - max_n)
                          + ro * (qa - max_n) + bo * (bn - max_n))
                return small, double

            a1, a2 = coefficients(rn)
            b1, b2 = coefficients(cn)
            for mult in range(1, kmax // m + 1):
                n = m * mult
                weight = five[mult]
                pmf[n] += weight * a1
                if 2*n <= kmax:
                    pmf[2*n] += weight * a2
                high[n] += weight * union

            pmf[m] += zn_b * b1
            if 2*m <= kmax:
                pmf[2*m] += (zn_b*b2 + zn_c*wr[m]*(rn-max_n)
                             + zn_d*wr[m]*(cn-max_n) + zn_e*wb[m]*(bn-max_n))
            high[m] += zn_b*union + (zn_c+zn_d)*wr[m] + zn_e*wb[m]

        for m in range(1, kmax // 3 + 1):
            for mult in range(3, kmax // m + 1):
                pmf[m*mult] += high[m] * level_n[mult]
        den = zden * self.d12_den * qden
        return excess_table(mass, first, pmf, den), mass


def grid_q(tlen, p, cp, count, qmax=None):
    if qmax is None:
        rs = [min(tlen, cp / p**e) for e in range(1, count + 1)]
    else:
        rs = [tlen, min(tlen, qmax)]
        rs.extend(min(qmax, cp / 3**a) for a in range(3, count + 1))
    pts = sorted({ZERO, tlen} | {r for r in rs if 0 < r < tlen})
    result = []
    for lo, hi in zip(pts, pts[1:]):
        mid = (lo + hi) / 2
        result.append((hi - lo, sum(mid <= r for r in rs)))
    return result


class Secant7:
    def __init__(self, t):
        self.t = t
        self.cache = {}
        a, b, c, d = CUTS
        self.dims = (a, b+1, c+1, d+1)
        self.tail = (F(2, 3**a)*F(4, 3)*F(10, 9)*F(12, 11)
                     + F(8, 3)*F(1, 3*5**b)*F(10, 9)*F(12, 11)
                     + F(8, 3)*F(1, 9*11**c)*F(4, 3)*F(12, 11)
                     + F(8, 3)*F(1, 11*13**d)*F(4, 3)*F(10, 9))
        self.slope_den = 1
        for dim in self.dims:
            part = 1
            for i in range(1, dim + 1):
                part = lcm(part, i)
            self.slope_den *= part

    def bslQ(self, t3, qm, cap, t5, t11, t13, strip=False):
        key = (t3, qm, cap, t5, t11, t13, self.t, strip)
        if key in self.cache:
            return self.cache[key]
        a, b, c, d = CUTS
        grids = (grid_q(t3, 3, cap, a, qm),
                 [(t5, 0)] if strip else grid_q(t5, 5, F(4, 3), b),
                 grid_q(t11, 11, F(10, 9), c),
                 grid_q(t13, 13, F(12, 11), d))
        tn, td = self.t.numerator, self.t.denominator
        slope_den = self.slope_den
        den = td * slope_den
        axes = []
        for grid in grids:
            wd = common_den(w for w, _ in grid)
            axes.append([(units(w, wd), lv) for w, lv in grid])
            den *= wd
        na, n5, n11, n13 = self.dims
        size = na*n5*n11*n13
        h = [0] * size
        base = 0
        for (w3, l3), (w5, l5), (w11, l11), (w13, l13) in product(*axes):
            wt = w3*w5*w11*w13
            a0 = (1+l5)*(1+l11)*(1+l13)
            m = l3*a0
            check(m >= 1, "invalid secant slope interval")
            b0 = max(0, a0*td - tn)
            bm = max(0, (a0+m)*td - tn)
            base += wt*b0
            idx = (((l3-1)*n5 + l5)*n11 + l11)*n13 + l13
            h[idx] += wt*(bm-b0)*(slope_den // m)
        stride = 1
        for dim in reversed(self.dims):
            block = stride * dim
            for start in range(0, size, block):
                for i in range(start + block - stride - 1, start - 1, -1):
                    h[i] += h[i + stride]
            stride = block
        result = (base*slope_den, h, den)
        self.cache[key] = result
        return result

    def evaluate(self, m3s, q, vr, vb, w0):
        qm, cap = max(q), ONE / m3s
        r, sr, dr = self.bslQ(sum(q[:3]), qm, cap, 1-vr[0]-w0, 1-vr[1], 1-vr[2])
        b, sb, db = self.bslQ(sum(q[3:]), qm, cap, 1-vb[0], 1-vb[1], 1-vb[2])
        den = lcm(dr, db)
        if w0:
            c, sc, dc = self.bslQ(sum(q[1:3]), qm, cap, w0, 1-vr[1], 1-vr[2], True)
            den = lcm(den, dc)
            fr, fb, fc = den // dr, den // db, den // dc
            slopes = sum(max(x*fr + z*fc, y*fb) for x, z, y in zip(sr, sc, sb))
            base = r*fr + c*fc + b*fb
        else:
            fr, fb = den // dr, den // db
            slopes = sum(max(x*fr, y*fb) for x, y in zip(sr, sb))
            base = r*fr + b*fb
        return self.tail + F(base + slopes, den)


def interpolate(table, kn, kd, kmax, e3_int):
    if kn > kmax*kd:
        return ceil_div(4*e3_int*kd*kd, 27*kn*kn)
    k, rem = divmod(kn, kd)
    if not rem:
        return table[k]
    return ceil_div((kd-rem)*table[k] + rem*table[k+1], kd)


def register(kmax, e3_ref, gamma7, cases, with_ablations):
    k7 = 6 * (1 - ONE/gamma7)
    check(k7 >= 0, "negative stage-7 threshold")
    fac = gamma7 / 6
    live = LiveBoxes(kmax, e3_ref)
    secant = Secant7(k7)
    sec_loss = {}
    plain_loss = {}
    tables = []
    indices = {}
    endpoints = []

    def table_index(key, exc):
        if key not in indices:
            indices[key] = len(tables)
            tables.append(exc)
        return indices[key]

    def plain(i):
        if i not in plain_loss:
            ex = interpolate(tables[i], k7.numerator, k7.denominator,
                             kmax, scaled_ceil(e3_ref))
            plain_loss[i] = ceil_div(fac.numerator*ex, fac.denominator)
        return plain_loss[i]

    def vertex(name, weights):
        return (name, F(5, 9) if sum(weights) == 5 else F(1, 2),
                tuple(F(w, sum(weights)) for w in weights))

    v_b = vertex("v_B", (2, 2, 2, 2, 1))
    v_r = vertex("v_R", (2, 2, 1, 2, 2))
    v_none = vertex("v_none", (1, 1, 1, 1, 1))
    three = (v_b, v_r, v_none)
    four = (v_b, ("v_R_other", *v_r[1:]), vertex("v_R_0", (1, 2, 2, 2, 2)), v_none)
    groups = [("SubA", three, "B", ZERO), ("SubB_w4_15", four, "R0", F(4, 15)),
              ("SubB_w0", four, "R0", ZERO)]
    if with_ablations:
        groups.append(("Unsplit", three, "UNSPLIT", ZERO))
    max_cov = ZERO
    min_gap = None
    for group, vertices, mode, w0 in groups:
        for vname, m3s, q in vertices:
            for ch in product(range(3), repeat=3):
                vr = tuple(s if i == 0 else ZERO for i, s in zip(ch, BUD))
                vb = tuple(s if i == 1 else ZERO for i, s in zip(ch, BUD))
                limit, cov = max_L_subcase_exact(m3s, q, vr, vb, mode, w0)
                exc, gap = live.evaluate(m3s, q, ch, vr, vb, w0, limit)
                if group != "Unsplit":
                    max_cov = max(max_cov, cov)
                    min_gap = gap if min_gap is None else min(min_gap, gap)
                i = table_index((m3s, q, ch, w0), exc)
                if i not in sec_loss:
                    sec = scaled_ceil(secant.evaluate(m3s, q, vr, vb, w0))
                    sec_loss[i] = ceil_div(fac.numerator*sec, fac.denominator)
                label = f"{group}/{vname}/ch={ch[0]}{ch[1]}{ch[2]}"
                endpoints.append((group, label, limit, i, sec_loss[i],
                                  plain(i) if with_ablations else None))
    for group, limit, exc in cases:
        i = table_index(group, exc)
        endpoints.append((group, group, limit, i, plain(i), plain(i)))
    return endpoints, tables, max_cov, min_gap


class PackedExcess:
    """Transposed excess tables with independent unsigned integer lanes."""

    def __init__(self, tables, max_kd, mass_bound):
        self.n = len(tables)
        self.ebits = max(max(row).bit_length() for row in tables)
        # A lane holds either a reciprocal product or a probability-weighted sum.
        self.shift = self.ebits + 2*max_kd.bit_length() + 2
        bits = self.ebits + max(self.shift, mass_bound.bit_length()) + 3
        self.width = (bits + 7) // 8
        self.ones = self.pack([1]*self.n)
        self.mask = self.ones * ((1 << self.ebits) - 1)
        self.rows = [self.pack(col) for col in zip(*tables)]

    def pack(self, values):
        return int.from_bytes(b"".join(x.to_bytes(self.width, "little") for x in values),
                              "little")

    def unpack(self, value):
        w = self.width
        buf = value.to_bytes(w*self.n, "little")
        return [int.from_bytes(buf[i:i+w], "little") for i in range(0, len(buf), w)]

    def interpolator(self, kd, rem):
        rows = self.rows
        if not rem:
            return rows.__getitem__
        shift = self.ebits + 2*kd.bit_length() + 2
        reciprocal = ceil_div(1 << shift, kd)
        bias = (kd-1)*self.ones
        mask = self.mask

        def at(k):
            # For each biased numerator x, x*kd < 2**shift. Thus taking
            # the high bits of x*reciprocal gives floor(x/kd) exactly.
            x = (kd-rem)*rows[k] + rem*rows[k+1] + bias
            return ((x*reciprocal) >> shift) & mask

        return at


def transitions(grid, exact_up_to):
    last = len(grid) - 1
    result = []
    for mult in range(1, 21):
        indices = []
        for g in grid:
            v = mult*g
            idx = v-1 if v <= exact_up_to else min(last, bisect_left(grid, v))
            indices.append(idx)
        result.append(indices)
    return result


def advance_prob(prob, active, gam, p, dest):
    ac = 20 if p <= 100 else (10 if p <= 2000 else 6)
    new = [0] * len(prob)
    rem, tn = ONE, gam / p
    for a in range(ac):
        kp = rem - tn
        check(kp >= 0, "negative transition probability")
        kn, kd = kp.numerator, kp.denominator
        indices = dest[a]
        for j, pj in active:
            new[indices[j]] += -((-pj*kn) // kd)
        rem, tn = tn, tn / p
    rn, rd = rem.numerator, rem.denominator
    new[-1] += sum(-((-pj*rn) // rd) for _, pj in active)
    return new


def head_loop(primes, schedule, grid, exact_up_to, kmax, e3_int, endpoints, tables):
    stages = []
    for p in primes:
        gam = schedule[p]
        k = (p-1)*(1-ONE/gam)
        stages.append((p, gam, k, gam/(p-1)))
    # Each transition increases total rounded mass by at most 21 per source bin.
    mass_bound = S + 21*len(grid)*len(primes)
    packed = PackedExcess(tables, max(k.denominator for _, _, k, _ in stages), mass_bound)
    dest = transitions(grid, exact_up_to)
    gsq = (grid[-1]+1)**2
    prob = [0]*len(grid)
    prob[0] = m3 = S
    jb = 0
    table_loss = [0]*len(tables)
    limits = list(dict.fromkeys(ep[2] for ep in endpoints))
    limit_loss = {x: 0 for x in limits}
    e0 = [row[0] for row in tables]
    for p, gam, k, fac in stages:
        active = [(j, pj) for j, pj in enumerate(prob) if pj]
        if p != 7:
            kn, kd = k.numerator, k.denominator
            fn, fd = fac.numerator, fac.denominator
            plus = kn + kd
            at = packed.interpolator(kd, kn % kd)
            lo = hi = neg = jb_num = 0
            cubic_n = 4*e3_int*kd*kd
            threshold = kmax*kd
            for j, pj in active:
                t = plus - grid[j]*kd
                if t < 0:
                    neg += pj
                    jb_num -= pj*t
                elif t <= threshold:
                    lo += pj*at(t // kd)
                else:
                    hi += pj*ceil_div(cubic_n, 27*t*t)
            jb += ceil_div(fn*jb_num, fd*kd) + ceil_div(fn*m3, fd*gsq)
            den = fd*S
            for i, low in enumerate(packed.unpack(lo)):
                table_loss[i] += (ceil_div(fn*(low+hi), den)
                                  + ceil_div(fn*neg*e0[i], den))
            for limit in limits:
                ld = limit.denominator
                n = fn*(ld-limit.numerator)
                limit_loss[limit] += (ceil_div(n*jb_num, fd*ld*kd)
                                      + ceil_div(n*m3, fd*ld*gsq))
        factor = 1 + gam*cubic_ratio(p)
        m3 = ceil_div(m3*factor.numerator, factor.denominator)
        prob = advance_prob(prob, active, gam, p, dest)
    return m3, jb, table_loss, limit_loss


def tail_loop(primes, start, n, theta, m3, e3_ref, e3_int):
    tn, td = theta
    yden, xden = 27*(td-tn)**2, 27*tn**2
    yn, xn = 32*td*td, 32*e3_int*td*td
    y = x = jb = 0
    for i in range(start, len(primes)):
        p = primes[i]
        cube = (p-1)**3
        y += ceil_div(yn*m3, yden*cube)
        x += ceil_div(xn, xden*cube)
        jb += ceil_div(32*m3, 27*cube)
        m3 = ceil_div(m3*(cube + 2*(7*p*p-2*p+1)), cube)
    terminal_n = 32*m3*37*2*40
    terminal_d = 27*10*24*3*n*n
    ty = ceil_div(terminal_n*td*td, terminal_d*(td-tn)**2)
    tj = ceil_div(terminal_n, terminal_d)
    tx = scaled_ceil(F(16, 27)*e3_ref / (F(tn, td)**2 * (n-1)*n))
    return m3, y, x, jb, ty, tx, tj


def verify(path, with_ablations):
    data, schedule = read_schedule(path)
    grid = make_grid(data["grid_spec"])
    structural_checks(data, grid)
    n, kmax = data["N_cut"], data["max_k"]
    primes = external_primes(n)
    split = bisect_left(primes, data["B_head"] + 1)
    head = primes[:split]
    check(head and head[0] == 7 and sorted(schedule) == head, "incorrect scheduled primes")
    _, _, e3_ref = exact_exc_fixed(kmax, F(2))
    e3_int = scaled_ceil(e3_ref)
    exc1, _, e31 = exact_exc_fixed(kmax, F(18, 11))
    exc0, _, e30 = exact_exc_fixed(kmax, F(6, 5))
    check(max(e31, e30) <= e3_ref, "unshrunk cubic moment exceeds reference")
    a, b, c = BUD
    non3 = a*b + a*c + b*c + a*b*c
    l1 = F(9, 11)*sum(BUD) + F(20, 11)*non3
    l0 = F(3, 5)*sum(BUD) + F(8, 5)*non3
    check(l1 == F(637, 1089) and l0 == F(223, 495), "incorrect unshrunk limits")
    cases = (("Case1", l1, exc1), ("Case0", l0, exc0))
    endpoints, tables, max_cov, min_gap = register(
        kmax, e3_ref, schedule[7], cases, with_ablations)
    m3, head_jb, table_loss, limit_loss = head_loop(
        head, schedule, grid, data["grid_spec"]["exact_up_to"], kmax,
        e3_int, endpoints, tables)
    m3, y, x, tail_jb, ty, tx, term_jb = tail_loop(
        primes, split, n, data["theta"], m3, e3_ref, e3_int)
    total_tail = y+x+ty+tx
    j_base = head_jb+tail_jb+term_jb

    def scores(selected, plain=False):
        rows = []
        for group, label, limit, i, seven, unshrunk_seven in selected:
            obj = (scaled_ceil(limit) + table_loss[i] + limit_loss[limit]
                   + (unshrunk_seven if plain else seven) + total_tail)
            rows.append((obj, group, label, limit))
        return rows

    def maximum(rows):
        obj, _, label, limit = max(rows, key=lambda row: row[0])
        return {"max_OBJ_int": str(obj), "worst_vertex": label,
                "worst_L_H": ratio_string(limit)}

    primary = [ep for ep in endpoints if ep[0] != "Unsplit"]
    rows = scores(primary)
    check(len(rows) == 299, "incorrect primary endpoint count")
    overall = maximum(rows)
    groups = {}
    for group, count in (("SubA", 81), ("SubB_w4_15", 108), ("SubB_w0", 108),
                         ("Case1", 1), ("Case0", 1)):
        subset = [row for row in rows if row[1] == group]
        check(len(subset) == count, "incorrect group count")
        record = maximum(subset)
        if group in ("Case1", "Case0"):
            del record["worst_vertex"]
        groups[group] = {"count": count, **record}
    cert = {
        "type": KIND, "head_primes": list(HEAD), "n_endpoints_checked": len(rows),
        "OBJ_int": overall["max_OBJ_int"], "worst_vertex": overall["worst_vertex"],
        "worst_L_H": overall["worst_L_H"], "J_base_int": str(j_base),
        "head_J_base": str(head_jb), "tail_J_base": str(tail_jb),
        "term_J_base": str(term_jb), "tail_Y": str(y), "tail_X": str(x),
        "term_Y": str(ty), "term_X": str(tx), "M3_final": str(m3),
        "max_cov_exact": ratio_string(max_cov),
        "min_M_minus_1mL_exact": ratio_string(min_gap), "groups": groups,
    }
    output = {"certificates": {CERT: cert}}
    if with_ablations:
        no45 = [ep for ep in endpoints if ep[0] in ("Unsplit", "Case1", "Case0")]
        for name, result, count in (("ablation_no45", scores(no45), 83),
                                    ("ablation_no_secant7", scores(primary, True), 299)):
            check(len(result) == count, "incorrect ablation endpoint count")
            output[name] = {"n_endpoints_checked": count, **maximum(result),
                            "J_base_int": str(j_base), "M3_final": str(m3)}
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--schedules", required=True)
    parser.add_argument("--out")
    parser.add_argument("--with-ablations", action="store_true")
    args = parser.parse_args()
    result = verify(args.schedules, args.with_ablations)
    text = json.dumps(result, indent=2, allow_nan=False)
    if args.out is None:
        print(text)
    else:
        with open(args.out, "w", encoding="utf-8", newline="\n") as target:
            target.write(text + "\n")


if __name__ == "__main__":
    main()
