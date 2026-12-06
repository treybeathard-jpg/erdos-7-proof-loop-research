import argparse
import json
import sys
from bisect import bisect_left, bisect_right
from collections import defaultdict, namedtuple
from fractions import Fraction as Fr
from functools import lru_cache
from math import isqrt


S = 10**30
B_HEAD = 400000
N_CUT_EXP = 24
N_CUT = 1 << N_CUT_EXP
MAX_K = 400
K_SEC = 12
K_MAX_SF = 24
A_MAX_EXT = 14
A_M = 18
B5_M = 12
R_LIM = 9
YSF_MAX = 1 << (K_MAX_SF - 1)
SPLIT = [16, 79, 5]
GRID_SPEC = {
    "exact_from": 4,
    "exact_to": 40,
    "max_val": 2000000,
    "ratio_num": 105,
    "ratio_den": 100,
}
CERT_NAME = "V11_sqfree_recip_p7_003"
CERT_TYPE = "squarefree_transversal_allstage_secant_j1"
P0 = 7
SIGMA = Fr(3, 1000)
ZERO = Fr(0)
ONE = Fr(1)

Endpoint = namedtuple("Endpoint", "name loss branch table secant")
HeadSums = namedtuple(
    "HeadSums",
    "weights high_moment j1_w j1_j old_w old_j extra_zero extra_one",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return -((-n) // d)


def scaled(x):
    return ceil_div(S * x.numerator, x.denominator)


def ratio_string(x):
    return f"{x.numerator}/{x.denominator}"


def reject_number(token):
    raise ValueError(f"non-integer JSON number {token!r}")


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def matches(value, expected):
    if type(value) is not type(expected):
        return False
    if isinstance(expected, dict):
        return value.keys() == expected.keys() and all(
            matches(value[k], v) for k, v in expected.items()
        )
    if isinstance(expected, list):
        return len(value) == len(expected) and all(
            matches(a, b) for a, b in zip(value, expected)
        )
    return value == expected


def load_schedule(path):
    with open(path, encoding="utf-8") as src:
        obj = json.load(
            src,
            parse_float=reject_number,
            parse_constant=reject_number,
            object_pairs_hook=unique_object,
        )

    fields = {
        "schema": "erdos7_v11_sqfree_recip_schedules",
        "scale_S": S,
        "B_head": B_HEAD,
        "N_cut": N_CUT,
        "N_cut_exp": N_CUT_EXP,
        "max_k": MAX_K,
        "K_sec": K_SEC,
        "K_max_sf": K_MAX_SF,
        "A_max_ext": A_MAX_EXT,
        "A_M": A_M,
        "B5_M": B5_M,
        "r_lim": R_LIM,
        "tail_split_pct": SPLIT,
        "four_r_grid_spec": GRID_SPEC,
    }
    require(type(obj) is dict, "expected a schedules object")
    require(obj.keys() == set(fields) | {"certificates"}, "invalid schedules keys")
    for key, expected in fields.items():
        require(matches(obj[key], expected), f"invalid {key}")

    certificates = obj["certificates"]
    require(type(certificates) is dict, "invalid certificates")
    cert = certificates.get(CERT_NAME)
    expected_cert = {
        "type": CERT_TYPE,
        "base_primes": [3, 5],
        "p0": P0,
        "sigma": [3, 1000],
    }
    require(type(cert) is dict, f"missing or invalid {CERT_NAME}")
    require(cert.keys() == set(expected_cert) | {"head_schedule"}, "invalid certificate keys")
    for key, expected in expected_cert.items():
        require(matches(cert[key], expected), f"invalid certificate field {key}")

    rows = cert["head_schedule"]
    require(type(rows) is list, "head_schedule must be an array")
    schedule = {}
    for i, row in enumerate(rows):
        require(
            type(row) is list and len(row) == 3 and all(type(x) is int for x in row),
            f"invalid head_schedule row {i}",
        )
        p, gn, gd = row
        require(p not in schedule, f"duplicate head_schedule prime {p}")
        require(P0 <= p <= B_HEAD and 0 < gd < gn < p * gd, f"invalid schedule at {p}")
        schedule[p] = Fr(gn, gd)
    return schedule


def build_grid():
    spec = GRID_SPEC
    grid = list(range(spec["exact_from"], spec["exact_to"] + 1))
    while grid[-1] < spec["max_val"]:
        cur = grid[-1]
        nxt = ceil_div(cur * spec["ratio_num"], spec["ratio_den"])
        grid.append(nxt + 1 if nxt == cur else nxt)

    nr = len(grid)
    r_mult = []
    for a in range(A_MAX_EXT):
        if a <= 1:
            r_mult.append(list(range(nr)))
        else:
            r_mult.append([
                min(nr - 1, bisect_left(grid, ceil_div(f * (1 + a), 2)))
                for f in grid
            ])
    return grid, r_mult


def structural_checks(grid):
    require(N_CUT == 1 << N_CUT_EXP and N_CUT_EXP == 24, "invalid cutoff")
    require(MAX_K < 1 << R_LIM, "invalid convolution depth")
    require(YSF_MAX > B_HEAD and grid[-1] > 4 * B_HEAD, "insufficient grid extent")
    require(1 <= K_SEC <= MAX_K and A_M >= 3 and B5_M >= 1 and A_MAX_EXT >= 10,
            "invalid truncation parameters")
    require(min(SPLIT) > 0 and sum(SPLIT) == 100, "invalid tail split")
    require(10 * 3520**64 <= 37 * 3449**64, "terminal power inequality failed")
    require(
        20 * (7 * N_CUT**2 - 2 * N_CUT + 1) * N_CUT <= 142 * (N_CUT - 1)**3,
        "terminal moment inequality failed",
    )
    require(ZERO < SIGMA <= Fr(1, 2) and Fr(1, 337 - 2) < SIGMA, "invalid sigma")


def external_primes():
    # Index i represents the odd integer 2*i + 1.
    size = (N_CUT + 1) // 2
    sieve = bytearray(b"\x01") * size
    sieve[0] = 0
    for p in range(3, isqrt(N_CUT) + 1, 2):
        if sieve[p // 2]:
            start = p * p // 2
            count = (size - 1 - start) // p + 1
            sieve[start::p] = b"\x00" * count
    return [2 * i + 1 for i in range(P0 // 2, size) if sieve[i]]


def exp_series(x, degree):
    total = term = ONE
    for k in range(1, degree + 1):
        term = term * x / k
        total += term
    return total, term


def exp_upper_rational(x, degree):
    require(ZERO <= x < degree + 1, "invalid positive exponential argument")
    total, term = exp_series(x, degree)
    return total + term * x / (degree + 1 - x)


def exp_neg_upper_rational(lam, m=7):
    require(ZERO <= lam <= ONE, "invalid negative exponential argument")
    return exp_series(-lam, 2 * m)[0]


def exp_neg_lower_rational(lam, m=7):
    require(ZERO <= lam <= ONE, "invalid negative exponential argument")
    lower = exp_series(-lam, 2 * m + 1)[0]
    require(lower > ZERO, "nonpositive exponential lower bound")
    return lower


def convolve(left, right):
    items = sorted((m, pr) for m, pr in right.items() if pr > 0)
    result = defaultdict(Fr)
    for v, pv in left.items():
        limit = MAX_K // v
        for m, pr in items:
            if m > limit:
                break
            result[v * m] += pv * pr
    return dict(result)


def transversal():
    lam = SIGMA * Fr(P0 - 1, P0)
    e1 = exp_upper_rational(SIGMA, 14)
    e3 = exp_upper_rational(SIGMA * Fr(7 * P0**2 - 2 * P0 + 1, (P0 - 1)**2), 16)
    upper = exp_neg_upper_rational(lam)
    lower = exp_neg_lower_rational(lam)
    require(ZERO < lower <= upper, "inconsistent exponential bounds")

    pz = {1 + a: Fr(P0 - 1, P0**a) for a in range(1, MAX_K)}
    pmf = {1: upper}
    cur = {1: ONE}
    w = upper
    for r in range(1, R_LIM):
        w = w * lam / r
        cur = convolve(cur, pz)
        for m, pr in cur.items():
            pmf[m] = pmf.get(m, ZERO) + w * pr

    factor = lower / upper
    items = [(m, pr * factor) for m, pr in sorted(pmf.items()) if m <= 60 and pr > 0]
    require(sum(pr for _, pr in items) <= ONE, "invalid transversal mass")
    remainder = e1 - sum(m * pr for m, pr in items)
    require(remainder >= ZERO, "negative transversal remainder")
    return pmf, e1, e3, items, remainder


def build_unsh_Q(pmf_t, e1, e3, c3_cap):
    pmf = dict(pmf_t)
    for p, cp in ((3, c3_cap), (5, Fr(4, 3))):
        e1 *= ONE + cp / (p - 1)
        e3 *= ONE + cp * Fr(7 * p * p - 2 * p + 1, (p - 1)**3)
        pp = {}
        rem = ONE
        tn = cp / p
        for a in range(MAX_K):
            t2 = min(ONE, tn)
            pp[1 + a] = rem - t2
            rem = t2
            tn /= p
        pmf = convolve(pmf, pp)

    bm = bw = ZERO
    exc = []
    for k in range(MAX_K + 2):
        if k:
            pr = pmf.get(k - 1, ZERO)
            bm += pr
            bw += (k - 1) * pr
        exc.append(max(ZERO, e1 - k + k * bm - bw))
    return exc, e3


def gridQ(tlen, p, cp, n_exps, qmax=None):
    if tlen <= ZERO:
        return []
    if qmax is None:
        rs = [min(tlen, cp / p**e) for e in range(1, n_exps + 1)]
    else:
        rs = [tlen, min(tlen, qmax)]
        rs.extend(min(tlen, qmax, cp / 3**a) for a in range(3, n_exps + 1))
    pts = sorted({ZERO, tlen, *(r for r in rs if ZERO < r < tlen)})
    cells = []
    for left, right in zip(pts, pts[1:]):
        mid = (left + right) / 2
        cells.append((sum(mid <= r for r in rs), right - left))
    return cells


def branch_histogram(g3, g5):
    hist = defaultdict(Fr)
    for a, w3 in g3:
        for b, w5 in g5:
            hist[a, b] += w3 * w5
    cells = []
    for (a, b), wt in hist.items():
        a0 = 1 + b
        m = a * a0
        require(m > 0, "zero secant span in positive-weight cell")
        cells.append((a, b, a0, m, wt))
    return cells


def bsl2Q(cells, t):
    suffix = [[ZERO] * (B5_M + 2) for _ in range(A_M + 2)]
    base = ZERO
    for a, b, a0, m, wt in cells:
        b0 = max(ZERO, a0 - t)
        bm = max(ZERO, a0 + m - t)
        base += wt * b0
        suffix[a][b] = wt * (bm - b0) / m
    for a in range(A_M, 0, -1):
        row = suffix[a]
        below = suffix[a + 1]
        row_sum = ZERO
        for b in range(B5_M, -1, -1):
            row_sum += row[b]
            row[b] = row_sum + below[b]
    return base, suffix


def make_secant(m3_s, q, v5r, v5b, items, remainder):
    qr, qb = sum(q[:3]), sum(q[3:])
    branch = qr * (ONE - v5r) + qb * (ONE - v5b)
    histograms = [
        branch_histogram(
            gridQ(length, 3, ONE / m3_s, A_M, max(q)),
            gridQ(ONE - v5, 5, Fr(4, 3), B5_M),
        )
        for length, v5 in ((qr, v5r), (qb, v5b))
    ]
    tail = Fr(2, 3**A_M) * Fr(4, 3) + Fr(8, 3) * Fr(1, 3 * 5**B5_M)

    def evaluate(t):
        br, sr = bsl2Q(histograms[0], t)
        bb, sb = bsl2Q(histograms[1], t)
        return br + bb + tail + sum(
            max(sr[a][b], sb[a][b])
            for a in range(1, A_M + 1)
            for b in range(B5_M + 1)
        )

    at_zero = evaluate(ZERO)

    @lru_cache(maxsize=None)
    def secant_35_Q(t):
        # On [0, 1], both positive parts are affine with the same slope.
        # Only the two base terms vary, with combined slope -branch.
        if t <= ONE:
            return at_zero - branch * t
        return evaluate(t)

    @lru_cache(maxsize=None)
    def secant_35_U_T_Q(t):
        return remainder * at_zero + sum(
            pr * m * secant_35_Q(t / m) for m, pr in items
        )

    return branch, secant_35_U_T_Q


def case2_loss(m3_s, q, v5r, v5b, sum_s, rem_non3):
    c3 = Fr(1, 18) / m3_s
    base = c3 * sum_s + rem_non3 * (ONE + max(sum(q[:3]), sum(q[3:])) + max(q) + c3)
    best = ZERO
    for xb in range(2):
        for yt in range(5):
            for y5 in range(5):
                value = base
                for i, qi in enumerate(q):
                    side = int(i >= 3)
                    t = (SIGMA if xb == side else ZERO) + (SIGMA if yt == i else ZERO)
                    v5 = v5b if side else v5r
                    if i == y5:
                        v5 += Fr(1, 3)
                    value += qi * (ONE - (ONE - t) * (ONE - v5))
                best = max(best, value)
    return best


def checked_endpoint(name, loss, branch, table, secant=None):
    require(ZERO <= loss < ONE and branch >= ONE - loss, f"invalid branch bound at {name}")
    require(table[0] - table[1] <= branch, f"incompatible slope at {name}")
    require(all(a >= b >= ZERO for a, b in zip(table, table[1:])),
            f"invalid excess table at {name}")
    return Endpoint(name, loss, branch, tuple(map(scaled, table)), secant)


def build_endpoints(with_ablation):
    pmf, e1, e3, items, remainder = transversal()
    exc_u, e3_0 = build_unsh_Q(pmf, e1, e3, Fr(2))
    exc_c1, _ = build_unsh_Q(pmf, e1, e3, Fr(18, 11))
    exc_c0, _ = build_unsh_Q(pmf, e1, e3, Fr(6, 5))
    ex1 = e1 - ONE
    rem_non3 = ex1 / 3 + (ex1 - SIGMA)
    sum_s = Fr(1, 3) + SIGMA
    vertices = (
        ("v_B", Fr(1, 2), [Fr(x, 9) for x in (2, 2, 2, 2, 1)]),
        ("v_R", Fr(1, 2), [Fr(x, 9) for x in (2, 2, 1, 2, 2)]),
        ("v_none", Fr(5, 9), [Fr(1, 5)] * 5),
    )
    corners = (("R", Fr(1, 3), ZERO), ("B", ZERO, Fr(1, 3)), ("0", ZERO, ZERO))
    primary = []
    no_secant = []
    for snm, m3_s, q in vertices:
        for ch, v5r, v5b in corners:
            name = f"Case2:{snm}:{ch}"
            loss = case2_loss(m3_s, q, v5r, v5b, sum_s, rem_non3)
            branch, secant = make_secant(m3_s, q, v5r, v5b, items, remainder)
            tab = exc_u.copy()
            for k in range(K_SEC):
                tab[k] = secant(Fr(k))
            tab[K_SEC] = max(secant(Fr(K_SEC)), exc_u[K_SEC])
            primary.append(checked_endpoint(name, loss, branch, tab, secant))
            if with_ablation:
                no_secant.append(checked_endpoint(name, loss, ONE, exc_u))

    for name, loss, table in (
        ("Case1", Fr(9, 11) * sum_s + Fr(20, 11) * rem_non3, exc_c1),
        ("Case0", Fr(3, 5) * sum_s + Fr(8, 5) * rem_non3, exc_c0),
    ):
        ep = checked_endpoint(name, loss, ONE, table)
        primary.append(ep)
        if with_ablation:
            no_secant.append(ep)
    require(len(primary) == 11, "invalid endpoint count")
    return primary, no_secant, e3_0


class Run:
    def __init__(self, endpoints, use_j1):
        self.endpoints = endpoints
        self.use_j1 = use_j1
        self.head_j = 0
        self.losses = [0] * len(endpoints)

    def first_prime(self, kp, fac, e3_int):
        kn, kd = kp.numerator, kp.denominator
        fn, fd = fac.numerator, fac.denominator
        shrink = self.use_j1 and kn < kd
        if shrink:
            self.head_j += ceil_div(fn * (kd - kn) * S, fd * kd)
        for i, ep in enumerate(self.endpoints):
            ln, ld = ep.loss.numerator, ep.loss.denominator
            tab = ep.table
            if shrink:
                self.losses[i] += ceil_div(fn * tab[1], fd)
                self.losses[i] += ceil_div(fn * (ld - ln) * (kd - kn) * S, fd * ld * kd)
            else:
                if ep.secant is not None:
                    excess = scaled(ep.secant(kp))
                elif kn <= MAX_K * kd:
                    k, r = divmod(kn, kd)
                    excess = ceil_div((kd - r) * tab[k] + r * tab[k + 1], kd)
                else:
                    excess = ceil_div(4 * e3_int * kd**2, 27 * kn**2)
                self.losses[i] += ceil_div(fn * excess, fd)

    def head_prime(self, p, kd, fac, sums, m3, overflow):
        fn, fd = fac.numerator, fac.denominator
        if self.use_j1:
            jb, w, jden, knot = sums.j1_j, sums.j1_w, 4 * kd, 1
            self.head_j += ceil_div(fn * overflow, fd)
        else:
            jb, w, jden, knot = sums.old_j, sums.old_w, p * kd, 0
            self.head_j += ceil_div(fn * m3, fd * (YSF_MAX + 1)**2)
        self.head_j += ceil_div(fn * jb, fd * jden)
        common_hi = ceil_div(fn * sums.high_moment, fd * S)
        lo_den = fd * 4 * p * kd * S
        w_den = fd * 4 * p * S
        for i, ep in enumerate(self.endpoints):
            tab = ep.table
            lo = sum(weight * tab[k] for k, weight in sums.weights.items())
            if not self.use_j1:
                lo += sums.extra_zero * tab[0] + sums.extra_one * tab[1]
            ln, ld = ep.loss.numerator, ep.loss.denominator
            self.losses[i] += (
                ceil_div(fn * lo, lo_den)
                + common_hi
                + ceil_div(fn * w * tab[knot], w_den)
                + ceil_div(fn * (ld - ln) * jb, fd * ld * jden)
                + ceil_div(fn * (S + tab[knot]) * overflow, fd * S)
            )


def head_sums(p, kp, prob, active, grid, e3_int, with_ablation):
    kn, kd = kp.numerator, kp.denominator
    kn_p = kn * p
    max_four_y = 4 * kn // kd
    weights = defaultdict(int)
    high_moment = j1_w = j1_j = old_w = old_j = extra_zero = extra_one = 0

    for k, indices in enumerate(active):
        if not indices:
            continue
        row = prob[k]
        ysf = 1 << k
        an = (p - 1) * (ysf - 1)
        tn = 4 * (kn_p - an * kd)
        max_f = max_four_y // ysf
        py = p * ysf
        four_an = 4 * an
        require(py * grid[indices[0]] - four_an >= 4 * p, "invalid minimum Wn")

        mass = weighted_f = 0
        for j in indices:
            pj = row[j]
            f = grid[j]
            if f > max_f:
                mass += pj
                weighted_f += pj * f
                continue
            wn = py * f - four_an
            td = kd * wn
            require(tn >= td, "invalid low-branch threshold")
            if tn <= MAX_K * td:
                i, rem = divmod(tn, td)
                weights[i] += pj * (td - rem)
                if rem:
                    weights[i + 1] += pj * rem
            else:
                high_moment += pj * ceil_div(e3_int * wn * td**2, 27 * p * tn**2)

        if mass:
            # Both high-branch numerators are affine in FOUR_R within a row.
            row_w = py * weighted_f - four_an * mass
            j1_w += row_w
            j1_j += kd * ysf * weighted_f - 4 * kn * mass
            if with_ablation:
                if tn < 0:
                    old_w += row_w
                    old_j += mass * (an * kd - kn_p)
                else:
                    # Here A <= Kp < Y, so interpolation uses knots 0 and 1.
                    extra_one += tn * mass
                    extra_zero += kd * row_w - tn * mass

    return HeadSums(weights, high_moment, j1_w, j1_j, old_w, old_j, extra_zero, extra_one)


class TransitionLayout:
    def __init__(self, active, limit, r_mult, nr):
        self.active = active
        self.limit = limit
        self.routes = [tuple(r_mult[a][j] for a in range(2, limit)) for j in range(nr)]
        self.baseline = [[0] * nr for _ in range(K_MAX_SF)]

        # Every positive source contributes at least one to every positive
        # outgoing event after upward rounding. Count these units separately
        # for each event, including collisions at the same destination.
        for k, indices in enumerate(active):
            dest = self.baseline[min(k + 1, K_MAX_SF - 1)]
            for j in indices:
                dest[j] += 1
                for target in self.routes[j]:
                    dest[target] += 1
                dest[-1] += 1

        successor = tuple(
            tuple(sorted(set(indices).union(j for j, count in enumerate(base) if count)))
            for indices, base in zip(active, self.baseline)
        )
        self.successor = active if successor == active else successor

    def advance(self, p, gam, prob):
        gn, gd = gam.numerator, gam.denominator
        d0 = gd * p
        d1 = d0 * p
        drem = gd * p**self.limit
        pm1 = p - 1
        result = [row.copy() for row in self.baseline]
        routes = self.routes
        for k, indices in enumerate(self.active):
            src = prob[k]
            stay = result[k]
            move = result[min(k + 1, K_MAX_SF - 1)]
            for j in indices:
                pj = src[j]
                z = pj * gn
                lost = z // d0
                stay[j] += pj - lost
                if not lost:
                    continue
                # For a >= 1, ceil(pj * pa) - 1 is the floor of
                # (z*(p-1)-1)/(gd*p**(a+1)). Successive floors divide by p.
                extra = (z * pm1 - 1) // d1
                if extra:
                    move[j] += extra
                    for target in routes[j]:
                        extra //= p
                        if not extra:
                            break
                        move[target] += extra
                if z > drem:
                    move[-1] += (z - 1) // drem
        return result


def head_loop(primes, head_count, schedule, grid, r_mult, runs, e3_int):
    nr = len(grid)
    prob = [[0] * nr for _ in range(K_MAX_SF)]
    prob[0][0] = S
    active = ((0,),) + ((),) * (K_MAX_SF - 1)
    layout = None
    m3 = m3_sf = S
    ysf_sq = (YSF_MAX + 1)**2
    max_r_sq = grid[-1]**2
    with_ablation = any(not run.use_j1 for run in runs)

    for i in range(head_count):
        p = primes[i]
        gam = schedule[p]
        gn, gd = gam.numerator, gam.denominator
        pm1 = p - 1
        kp = Fr(pm1 * (gn - gd), gn)
        fac = Fr(gn, gd * pm1)
        if p == 7:
            require(kp >= 0, "negative K7")
            for run in runs:
                run.first_prime(kp, fac, e3_int)
        else:
            sums = head_sums(p, kp, prob, active, grid, e3_int, with_ablation)
            overflow = ceil_div(m3, ysf_sq) + ceil_div(16 * m3, max_r_sq)
            for run in runs:
                run.head_prime(p, kp.denominator, fac, sums, m3, overflow)

        m3 += ceil_div(m3 * gn * (7 * p * p - 2 * p + 1), gd * pm1**3)
        m3_sf += ceil_div(7 * m3_sf * gn, gd * p)
        require(gn < gd * p, "nonpositive stay probability")
        limit = A_MAX_EXT if p <= 20 else 10 if p <= 200 else 7 if p <= 2000 else 5
        if layout is None or layout.active is not active or layout.limit != limit:
            layout = TransitionLayout(active, limit, r_mult, nr)
        prob = layout.advance(p, gam, prob)
        active = layout.successor
    return m3, m3_sf


def tail_loop(primes, head_count, m3, m3_sf, e3_0, e3_int):
    a1, a2, a3 = SPLIT
    d_sf = 27 * a1**2
    d_nsf = 27 * a2**2 * S
    d_c = 27 * a3**2
    n_sf = 32 * 10000
    n_nsf = n_sf * e3_int
    n_c = 128 * 10000 * e3_int
    tail_sf = tail_nsf = tail_c = tail_m3 = tail_j = 0
    for i in range(head_count, len(primes)):
        p = primes[i]
        pm1_3 = (p - 1)**3
        tail_sf += ceil_div(n_sf * m3_sf, d_sf * pm1_3)
        tail_nsf += ceil_div(n_nsf * m3, d_nsf * pm1_3)
        tail_c += ceil_div(n_c, d_c * pm1_3)
        tail_m3 += ceil_div(n_c * m3, d_c * p**3 * pm1_3 * S)
        tail_j += ceil_div(32 * m3, 27 * pm1_3)
        m3 += ceil_div(m3 * 2 * (7 * p * p - 2 * p + 1), pm1_3)
        m3_sf += ceil_div(14 * m3_sf, p)

    require(m3_sf <= m3, "final moment order failed")
    factor = 37 * 2 * 40
    den = 27 * 10 * 24 * 3 * N_CUT**2
    term_sf = ceil_div(n_sf * m3 * factor, den * a1**2)
    term_nsf = ceil_div(n_nsf * m3 * factor, den * a2**2 * S)
    term_m3 = ceil_div(n_c * m3 * factor, den * a3**2 * N_CUT**3 * S)
    term_c = scaled(Fr(16, 27) * 4 * e3_0 / (Fr(a3, 100)**2 * (N_CUT - 1) * N_CUT))
    term_j = ceil_div(32 * m3 * factor, den)
    return {
        "tail_J_base": tail_j,
        "term_J_base": term_j,
        "tail_tot": tail_sf + tail_nsf + tail_c + tail_m3 + term_sf + term_nsf + term_c + term_m3,
        "tail_sf": tail_sf,
        "tail_nsf": tail_nsf,
        "tail_hi_c": tail_c,
        "tail_hi_m3": tail_m3,
        "term_sf": term_sf,
        "term_nsf": term_nsf,
        "term_hi_c": term_c,
        "term_hi_m3": term_m3,
        "M3_final": m3,
        "M3_sf_final": m3_sf,
    }


def report(run, tail, grid, primary):
    objs = [
        scaled(ep.loss) + loss + tail["tail_tot"]
        for ep, loss in zip(run.endpoints, run.losses)
    ]
    worst = max(range(len(objs)), key=objs.__getitem__)
    vertex = run.endpoints[worst]
    result = {
        "n_endpoints_checked": len(objs),
        "OBJ_int" if primary else "max_OBJ_int": str(objs[worst]),
        "worst_vertex": vertex.name,
        "worst_L_H": ratio_string(vertex.loss),
        "J_base_int": str(run.head_j + tail["tail_J_base"] + tail["term_J_base"]),
        "M3_final": str(tail["M3_final"]),
        "M3_sf_final": str(tail["M3_sf_final"]),
    }
    if primary:
        result.update({
            "type": CERT_TYPE,
            "base_primes": [3, 5],
            "p0": P0,
            "sigma": ratio_string(SIGMA),
            "head_J_base": str(run.head_j),
            "min_M_minus_1mL_exact": ratio_string(min(
                ep.branch - (ONE - ep.loss) for ep in run.endpoints
            )),
            "NR": len(grid),
            "FOUR_R_MAX": grid[-1],
            "endpoints": {
                ep.name: {"OBJ_int": str(obj), "L_H": ratio_string(ep.loss)}
                for ep, obj in zip(run.endpoints, objs)
            },
        })
        result.update((key, str(value)) for key, value in tail.items())
    return result


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--schedules", required=True)
    parser.add_argument("--out")
    parser.add_argument("--with-ablation", action="store_true")
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)

    try:
        schedule = load_schedule(args.schedules)
        grid, r_mult = build_grid()
        structural_checks(grid)
        primes = external_primes()
        head_count = bisect_right(primes, B_HEAD)
        require(head_count > 0 and primes[0] == 7, "invalid first head prime")
        require(sorted(schedule) == primes[:head_count], "head_schedule prime set mismatch")

        primary, no_secant, e3_0 = build_endpoints(args.with_ablation)
        runs = [Run(primary, True)]
        if args.with_ablation:
            runs.extend((Run(no_secant, True), Run(primary, False)))

        e3_int = scaled(e3_0)
        m3, m3_sf = head_loop(primes, head_count, schedule, grid, r_mult, runs, e3_int)
        tail = tail_loop(primes, head_count, m3, m3_sf, e3_0, e3_int)
        output = {"certificates": {CERT_NAME: report(runs[0], tail, grid, True)}}
        if args.with_ablation:
            output["ablation_no_secant"] = report(runs[1], tail, grid, False)
            output["ablation_no_j1"] = report(runs[2], tail, grid, False)

        rendered = json.dumps(output, indent=2, allow_nan=False) + "\n"
        if args.out is None:
            sys.stdout.write(rendered)
        else:
            with open(args.out, "w", encoding="utf-8") as dst:
                dst.write(rendered)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    main()
