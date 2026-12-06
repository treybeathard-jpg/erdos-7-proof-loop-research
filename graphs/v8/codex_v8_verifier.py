import argparse
import json
import sys
from bisect import bisect_left
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, islice, product
from math import isqrt, lcm, prod


S = 10**30
B_HEAD = 60000
N_CUT = 1 << 24
MAX_K = 400
R_LIM = 9
TH_N, TH_D = 1, 20
GRID_SPEC = {
    "exact_up_to": 256,
    "max_val": 2000000,
    "ratio_num": 101,
    "ratio_den": 100,
}

FIXED = {
    (3, 5, 7, p) for p in (11, 13, 17, 19, 23)
} | {
    (3, 5, 11, 23), (3, 5, 11, 29), (3, 5, 11, 31),
    (3, 5, 13, 19), (3, 5, 13, 23),
    (3, 5, 17, 19), (3, 5, 17, 23),
}
BRANCH = {(3, 5, 11, 19), (3, 5, 13, 17)}
CELL = (3, 5, 11, 17)
CELL_TAG = "V8_35_11_17"
TRANSVERSALS = {
    (3, 5, 7): (29, (21, 500)),
    (3, 5, 11): (37, (29, 1000)),
    (3, 5, 13): (29, (19, 500)),
    (3, 5, 17): (29, (19, 500)),
    (3, 5, 19): (23, (6, 125)),
    (3, 5, 23): (29, (19, 500)),
    (3, 5): (29, (2, 25)),
}


def ninths(*weights):
    return tuple(Fr(w, 9) for w in weights)


V_B = (Fr(1, 2), ninths(2, 2, 2, 2, 1))
V_R = (Fr(1, 2), ninths(2, 2, 1, 2, 2))
V_R0 = (Fr(1, 2), ninths(1, 2, 2, 2, 2))
V_NONE = (Fr(5, 9), (Fr(1, 5),) * 5)
VERTS3 = (V_B, V_R, V_NONE)
VERTS4 = (V_B, V_R, V_R0, V_NONE)
ZERO = Fr(0)
ONE = Fr(1)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return -((-n) // d)


def scaled(x):
    return ceil_div(S * x.numerator, x.denominator)


def fraction_string(x):
    return f"{x.numerator}/{x.denominator}"


def reject_number(token):
    raise ValueError("Forbidden JSON number: " + token)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        check(key not in obj, "Duplicate JSON key: " + key)
        obj[key] = value
    return obj


def int_list(value):
    return type(value) is list and all(type(x) is int for x in value)


def load_schedules(path):
    with open(path, encoding="utf-8") as stream:
        data = json.load(
            stream, parse_float=reject_number, parse_constant=reject_number,
            object_pairs_hook=unique_object,
        )

    constants = {
        "scale_S": S, "B_head": B_HEAD, "N_cut": N_CUT,
        "N_cut_exp": 24, "max_k": MAX_K, "r_lim": R_LIM,
    }
    check(type(data) is dict, "Expected a schedules object")
    check(set(data) == set(constants) | {
        "schema", "theta", "grid_spec", "certificates",
    }, "Invalid top-level fields")
    check(data["schema"] == "erdos7_v8_all22_schedules", "Invalid schema")
    for key, expected in constants.items():
        check(type(data[key]) is int and data[key] == expected, "Invalid " + key)
    check(int_list(data["theta"]) and data["theta"] == [TH_N, TH_D],
          "Invalid theta")
    grid_spec = data["grid_spec"]
    check(type(grid_spec) is dict and grid_spec == GRID_SPEC
          and all(type(x) is int for x in grid_spec.values()), "Invalid grid_spec")

    certs = data["certificates"]
    check(type(certs) is dict and len(certs) == 22, "Expected 22 certificates")
    seen = set()
    for tag, cfg in certs.items():
        check(tag.startswith("V8_") and type(cfg) is dict, "Invalid certificate")
        kind = cfg.get("type")
        if kind == "transversal_sigma":
            check(set(cfg) == {
                "type", "base_primes", "p0", "sigma", "head_schedule",
            }, "Invalid transversal fields in " + tag)
            check(int_list(cfg["base_primes"]) and int_list(cfg["sigma"])
                  and type(cfg["p0"]) is int, "Invalid transversal data in " + tag)
            head = tuple(cfg["base_primes"])
            check(TRANSVERSALS.get(head) == (cfg["p0"], tuple(cfg["sigma"])),
                  "Unexpected transversal in " + tag)
        else:
            check(set(cfg) == {"type", "head_primes", "head_schedule"}
                  and int_list(cfg["head_primes"]), "Invalid head fields in " + tag)
            head = tuple(cfg["head_primes"])
            check((kind == "fixed_head" and head in FIXED)
                  or (kind == "branch_livebox" and head in BRANCH)
                  or (kind == "cell45_livebox" and head == CELL and tag == CELL_TAG),
                  "Unexpected head in " + tag)
        check((kind, head) not in seen, "Duplicate head in " + tag)
        seen.add((kind, head))
        rows = cfg["head_schedule"]
        check(type(rows) is list, "Invalid head_schedule in " + tag)
        for row in rows:
            check(int_list(row) and len(row) == 3, "Invalid schedule row in " + tag)
            p, gn, gd = row
            check(0 < gd < gn < p * gd, "Invalid gamma in " + tag)
    return certs


def make_grid():
    cur = GRID_SPEC["exact_up_to"]
    grid = list(range(1, cur + 1))
    while cur < GRID_SPEC["max_val"]:
        nxt = ceil_div(cur * GRID_SPEC["ratio_num"], GRID_SPEC["ratio_den"])
        if nxt == cur:
            nxt += 1
        grid.append(nxt)
        cur = nxt
    return grid


def global_checks(grid):
    check(N_CUT == 1 << 24 and 0 < TH_N < TH_D, "Cutoff or theta failed")
    check(MAX_K < 1 << R_LIM and grid[-1] > B_HEAD, "Grid or r_lim failed")
    check(10 * 3520**64 <= 37 * 3449**64, "Terminal power bound failed")
    check(20 * (7*N_CUT**2 - 2*N_CUT + 1) * N_CUT <= 142 * (N_CUT - 1)**3,
          "Terminal moment bound failed")
    for p, sig in ((29, Fr(21, 500)), (37, Fr(29, 1000)),
                   (29, Fr(19, 500)), (23, Fr(6, 125))):
        check(Fr(1, p - 2) < sig, "Transversal coverage failed")
    check(Fr(1, 27) + Fr(1, 29) < Fr(2, 25), "Two-prime coverage failed")


def sieve(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes((n - start) // p + 1)
    return [p for p in range(2, n + 1) if flags[p]]


def exp_upper_rational(x, n):
    check(0 <= x < n + 1, "Upper exponential domain")
    term = total = ONE
    for k in range(1, n + 1):
        term = term * x / k
        total += term
    return total + term * x / (n + 1 - x)


def exp_neg_upper_rational(lam, m=7):
    check(0 <= lam <= 1, "Alternating exponential domain")
    term = total = ONE
    for k in range(1, 2*m + 1):
        term = term * (-lam) / k
        total += term
    return total


def case01(sum_s, non3):
    return (Fr(3, 5)*sum_s + Fr(8, 5)*non3,
            Fr(9, 11)*sum_s + Fr(20, 11)*non3)


def pair_sum(s):
    return sum(a*b for a, b in combinations(s, 2))


def check_monotonicity(s):
    for a, b in combinations(s, 2):
        check((1 - 2*a)*(1 - 2*b) >= 3*a*b, "Disc monotonicity failed")


def column(red, blue, deposits):
    values = [red]*3 + [blue]*2
    for cell, mass in deposits:
        values[cell] += mass
    return tuple(values)


def unrestricted_columns(s):
    return [
        [column(a if branch == 0 else ZERO, a if branch == 1 else ZERO,
                [(cell, a)])
         for branch in range(2) for cell in range(5)]
        for a in s
    ]


def max_configuration(s, vertex, columns, transversal_rem=None):
    m3, q = vertex
    qden = lcm(*(x.denominator for x in q))
    weights = tuple(int(x*qden) for x in q)
    c3 = Fr(1, 18) / m3
    triple_factor = 1 + max(sum(q[:3]), sum(q[3:])) + max(q) + c3
    use_disc = transversal_rem is None
    if use_disc:
        base = c3*(sum(s) + pair_sum(s)) + prod(s)*triple_factor
    else:
        base = c3*sum(s) + transversal_rem*triple_factor

    # Clear each column's denominator once. Every configuration then has
    # the same denominator, including all three disc summands.
    den = [lcm(a.denominator, *(x.denominator for col in opts for x in col))
           for a, opts in zip(s, columns)]
    budgets = [int(a*d) for a, d in zip(s, den)]
    common = qden * prod(den)
    max_cov = ZERO
    choices = []
    for j, opts in enumerate(columns):
        compiled = []
        for col in opts:
            peak = max(col)
            check(peak < 1, "Coverage reached one")
            max_cov = max(max_cov, peak)
            residual = tuple(den[j] - int(x*den[j]) for x in col)
            bonus = 0
            if use_disc:
                weighted = [w*r for w, r in zip(weights, residual)]
                factor = prod(b for i, b in enumerate(budgets) if i != j)
                bonus = factor * (sum(weighted) + max(sum(weighted[:3]),
                                  sum(weighted[3:])) + max(weighted))
            compiled.append((residual, bonus))
        choices.append(compiled)

    best = None
    for picks in product(*choices):
        residuals, bonuses = zip(*picks)
        missed = sum(w * prod(rs) for w, rs in zip(weights, zip(*residuals)))
        score = sum(bonuses) - missed
        if best is None or score > best:
            best = score
    return ONE + base + Fr(best, common), max_cov


def exact_L_H_fixed(head_primes):
    s = tuple(Fr(1, p - 2) for p in head_primes[1:])
    check_monotonicity(s)
    c0, c1 = case01(sum(s), pair_sum(s) + prod(s))
    columns = unrestricted_columns(s)
    bound = max(c0, c1, *(max_configuration(s, v, columns)[0] for v in VERTS3))
    check(0 <= bound < 1, "Fixed head bound failed")
    return bound


def exact_L_H_transversal(base_primes, sigma):
    check(0 <= sigma <= Fr(1, 2), "Invalid sigma")
    s0 = Fr(1, 3)
    ex1 = exp_upper_rational(sigma, 14) - 1
    if len(base_primes) == 2:
        s = (s0, sigma)
        rem = s0*ex1 + ex1 - sigma
    else:
        s1 = Fr(1, base_primes[2] - 2)
        s = (s0, s1, sigma)
        rem = s0*s1 + (1 + s0)*(1 + s1)*ex1 - sigma
    c0, c1 = case01(sum(s), rem)
    columns = unrestricted_columns(s)
    bound = max(c0, c1, *(max_configuration(s, v, columns, rem)[0]
                           for v in VERTS3))
    check(0 <= bound < 1, "Transversal head bound failed")
    return bound


def max_L_subcase_exact(p1, p2, m3, q, vr, vb, mode, w0):
    s = (Fr(1, 3), Fr(1, p1 - 2), Fr(1, p2 - 2))
    check_monotonicity(s)
    if mode == "UNSPLIT":
        check(w0 == 0, "Unsplit w0")
        deposits = [[(i, s[0])] for i in range(5)]
    elif mode == "B":
        check(w0 == 0, "SubA w0")
        deposits = [[(i, Fr(4, 15)), (h, Fr(1, 15))]
                    for i in (3, 4) for h in range(5)]
    else:
        check(mode == "R0" and 0 <= w0 <= Fr(4, 15), "SubB mode or w0")
        deposits = [[(0, w0), (h, Fr(1, 15))] for h in range(5)]
    columns = [[column(vr[0], vb[0], dep) for dep in deposits]]
    for j in (1, 2):
        columns.append([column(vr[j], vb[j], [(i, s[j])]) for i in range(5)])
    bound, peak = max_configuration(s, (m3, q), columns)
    check(0 <= bound < 1, "Live-box head bound failed")
    return bound, peak


def convolve(left, right, limit):
    out = {}
    ordered = sorted(right.items())
    for v, pv in left.items():
        if not pv:
            continue
        for mu, pm in ordered:
            nv = v*mu
            if nv > limit:
                break
            if pm:
                out[nv] = out.get(nv, 0) + pv*pm
    return out


def cubic_ratio(p):
    return Fr(7*p*p - 2*p + 1, (p - 1)**3)


@lru_cache(maxsize=None)
def prime_kernel(p, cp, limit):
    check(0 < cp <= p, "Invalid prime cap")
    rem, p_pow = ONE, p
    pp = {}
    for a in range(limit):
        tn = min(ONE, cp / p_pow)
        pp[1 + a] = rem - tn
        rem = tn
        p_pow *= p
    return pp


def excess(pmf, e1, mass, limit):
    # Increasing k by one adds the cumulative probability through k.
    result = [e1]
    cumulative = ZERO
    for k in range(limit + 1):
        cumulative += pmf.get(k, 0)
        result.append(result[-1] - mass + cumulative)
    check(min(result) >= 0, "Negative excess")
    return result


def extend_primes(prime_caps, pmf, e1, e3, limit):
    for p, cp in prime_caps:
        e1 *= 1 + cp / (p - 1)
        e3 *= 1 + cp*cubic_ratio(p)
        pmf = convolve(pmf, prime_kernel(p, cp, limit), limit)
    return excess(pmf, e1, ONE, limit), e1, e3


def exact_exc_fixed(head_primes, max_k, c3_cap):
    caps = [(p, c3_cap if p == 3 else Fr(p - 1, p - 2)) for p in head_primes]
    return extend_primes(caps, {1: ONE}, ONE, ONE, max_k)


def exact_exc_transversal(base_primes, p0, sigma, max_k, r_lim):
    check(max_k < 1 << r_lim, "Transversal truncation failed")
    lam = sigma*Fr(p0 - 1, p0)
    e1 = exp_upper_rational(sigma, 14)
    e3 = exp_upper_rational(sigma*Fr(7*p0*p0 - 2*p0 + 1, (p0 - 1)**2), 16)
    w = exp_neg_upper_rational(lam)
    pz = {1 + a: Fr(p0 - 1, p0**a) for a in range(1, max_k)}
    pmf, cur = {1: w}, {1: ONE}
    for r in range(1, r_lim):
        w = w*lam / r
        cur = convolve(cur, pz, max_k)
        for v, pr in cur.items():
            pmf[v] = pmf.get(v, 0) + w*pr
    caps = [(p, Fr(p - 1, p - 2)) for p in base_primes]
    return extend_primes(caps, pmf, e1, e3, max_k)


@lru_cache(maxsize=32)
def cut_distribution(p1, p2, cut1, cut2, limit):
    def single(p, cut):
        cp = Fr(p - 1, p - 2)
        out = prime_kernel(p, cp, limit).copy()
        out[1] -= cut
        check(out[1] > 0, "Nonpositive cut atom")
        return out

    return convolve(single(p1, cut1), single(p2, cut2), limit)


def exact_exc_cell45_livebox(rest, m3, q, vr, vb, w0, max_k, e3_ref, bound):
    _, p1, p2 = rest
    qr, qc, qb = sum(q[:3]), sum(q[1:3]), sum(q[3:])
    qm, cap, p_hi = max(q), ONE / m3, Fr(4, 15)
    check(sum(q) == 1 and qr > qc > qm > cap/27 and qb > qm
          and 0 <= w0 <= p_hi, "Invalid live-box vertex")
    rt, bt = 1 - vr[0], 1 - vb[0]
    rc = rt - w0
    check(rc > p_hi and bt > p_hi, "Invalid live-box cuts")
    a = min(rc, bt)
    b = max(ZERO, min(rt, bt) - rc)
    c = max(ZERO, rc - bt)
    d = max(ZERO, rt - max(bt, rc))
    e = max(ZERO, bt - rt)
    check(a >= p_hi and a + c == rc and b + d == w0 and a + b + e == bt,
          "Zone length identities failed")
    mass = ((qr*rt - q[0]*w0)*(1 - vr[1])*(1 - vr[2])
            + qb*bt*(1 - vb[1])*(1 - vb[2]))
    check(mass >= 1 - bound, "Insufficient live-box mass")
    cuts = tuple(max(x, y) for x, y in zip(vr, vb))

    def moment(f1, f2, jump5, phi):
        red, blue, both = ((f1 - v[1])*(f2 - v[2]) for v in (vr, vb, cuts))

        def shared(red_q):
            pair = phi(max(red_q, qb)) + min(red_q, qb)
            return both*pair + (red - both)*phi(red_q) + (blue - both)*phi(qb)

        return ((a + jump5)*shared(qr) + b*shared(qc) + c*red*phi(qr)
                + d*red*phi(qc) + e*blue*phi(qb))

    def jump(p):
        return Fr(p - 1, p - 2)*cubic_ratio(p)

    e1 = moment(Fr(p1 - 1, p1 - 2), Fr(p2 - 1, p2 - 2), Fr(1, 3),
                lambda x: 2*x + min(x, qm) + cap/18)
    e3 = moment(1 + jump(p1), 1 + jump(p2), jump(5),
                lambda x: 8*x + 19*min(x, qm) + cap*Fr(101, 36))
    check(e3 <= e3_ref, "Live-box third moment exceeds reference")

    red, blue, both = (cut_distribution(p1, p2, v[1], v[2], max_k)
                       for v in (vr, vb, cuts))
    d5 = prime_kernel(5, Fr(4, 3), max_k).copy()
    d5[1] = a - p_hi
    atoms5 = sorted(d5.items())
    pmf, high = {}, {}

    def add_phi(m, wt, zone_q):
        if wt <= 0:
            return
        if 2*m <= max_k and zone_q > qm:
            pmf[2*m] = pmf.get(2*m, 0) + wt*(zone_q - qm)
        if 3*m <= max_k:
            high[m] = high.get(m, 0) + wt

    def add_pair(m, wt, qa, qblue):
        if wt > 0:
            add_phi(m, wt, max(qa, qblue))
            pmf[m] = pmf.get(m, 0) + wt*min(qa, qblue)

    for m12 in red.keys() | blue.keys() | both.keys():
        wr, wb, wrb = red.get(m12, 0), blue.get(m12, 0), both.get(m12, 0)
        ro, bo = wr - wrb, wb - wrb
        check(ro >= 0 and bo >= 0, "Negative exclusive atom")
        for m5, p5 in atoms5:
            m = m12*m5
            if m > max_k:
                break
            add_pair(m, p5*wrb, qr, qb)
            add_phi(m, p5*ro, qr)
            add_phi(m, p5*bo, qb)
        if b:
            add_pair(m12, b*wrb, qc, qb)
            add_phi(m12, b*ro, qc)
            add_phi(m12, b*bo, qb)
        if c:
            add_phi(m12, c*wr, qr)
        if d:
            add_phi(m12, d*wr, qc)
        if e:
            add_phi(m12, e*wb, qb)

    # The high atoms have identical coefficients for every zone q.
    for m, wt in high.items():
        hi, p3 = qm, 27
        for mult in range(3, max_k // m + 1):
            lo = cap / p3
            if hi > lo:
                val = mult*m
                pmf[val] = pmf.get(val, 0) + wt*(hi - lo)
                hi = lo
            p3 *= 3
    return excess(pmf, e1, mass, max_k), mass, e3


class Endpoints:
    def __init__(self):
        self.rows = []
        self.row_ids = {}
        self.items = []

    def row_id(self, exc):
        row = tuple(map(scaled, exc))
        i = self.row_ids.get(row)
        if i is None:
            i = len(self.rows)
            self.rows.append(row)
            self.row_ids[row] = i
        return i

    def add(self, group, bound, row_id, peak=None, margin=None):
        self.items.append((group, bound, row_id, peak, margin))
        return len(self.items) - 1


def build_endpoints(cfg, primes, primary, ablation):
    ep = Endpoints()
    kind = cfg["type"]
    if kind == "transversal_sigma":
        head = cfg["base_primes"]
        p0 = cfg["p0"]
        sig = Fr(*cfg["sigma"])
        required = Fr(1, p0 - 2)
        if len(head) == 2:
            next_p = primes[bisect_left(primes, p0 + 1)]
            required += Fr(1, next_p - 2)
        check(required < sig, "Certificate transversal coverage failed")
        bound = exact_L_H_transversal(head, sig)
        exc, _, e3 = exact_exc_transversal(head, p0, sig, MAX_K, R_LIM)
        idx = ep.add(None, bound, ep.row_id(exc))
        return ep, e3, [idx], []

    head = cfg["head_primes"]
    exc, _, e3 = exact_exc_fixed(head, MAX_K, Fr(2))
    if kind == "fixed_head":
        idx = ep.add(None, exact_L_H_fixed(head), ep.row_id(exc))
        return ep, e3, [idx], []

    p1, p2 = head[2:]
    s = tuple(Fr(1, p - 2) for p in head[1:])
    c0, c1 = case01(sum(s), pair_sum(s) + prod(s))
    check(c0 < 1 and c1 < 1, "Case 0 or 1 head bound failed")
    cache = {}

    def group(name, verts, mode, w0):
        indices = []
        for m3, q in verts:
            for corner in product(range(3), repeat=3):
                vr = tuple(a if ch == 0 else ZERO for a, ch in zip(s, corner))
                vb = tuple(a if ch == 1 else ZERO for a, ch in zip(s, corner))
                bound, peak = max_L_subcase_exact(p1, p2, m3, q, vr, vb, mode, w0)
                key = (m3, q, vr, vb, w0)
                if key not in cache:
                    values, mass, _ = exact_exc_cell45_livebox(
                        head[1:], m3, q, vr, vb, w0, MAX_K, e3, bound)
                    cache[key] = (ep.row_id(values), mass)
                row_id, mass = cache[key]
                margin = mass - (1 - bound)
                check(margin >= 0, "Live-box endpoint mass inequality failed")
                indices.append(ep.add(name, bound, row_id, peak, margin))
        return indices

    main_ids, abl_ids = [], []
    if kind == "branch_livebox":
        main_ids.extend(group("Case2_unsplit", VERTS3, "UNSPLIT", ZERO))
    else:
        if primary:
            main_ids.extend(group("SubA", VERTS3, "B", ZERO))
            main_ids.extend(group("SubB_w4_15", VERTS4, "R0", Fr(4, 15)))
            main_ids.extend(group("SubB_w0", VERTS4, "R0", ZERO))
        if ablation:
            abl_ids.extend(group("Case2_unsplit", VERTS3, "UNSPLIT", ZERO))
    for name, bound, cap in (("Case1", c1, Fr(18, 11)), ("Case0", c0, Fr(6, 5))):
        values, _, moment = exact_exc_fixed(head, MAX_K, cap)
        check(moment <= e3, "Case third moment exceeds reference")
        idx = ep.add(name, bound, ep.row_id(values))
        if primary:
            main_ids.append(idx)
        if ablation:
            abl_ids.append(idx)
    if primary:
        check(len(main_ids) == (83 if kind == "branch_livebox" else 299),
              "Unexpected live-box endpoint count")
    if ablation:
        check(len(abl_ids) == 83, "Unexpected ablation endpoint count")
    return ep, e3, main_ids, abl_ids


def transition_indices(grid):
    last = len(grid) - 1
    exact = GRID_SPEC["exact_up_to"]
    return {
        mult: [v - 1 if v <= exact else min(last, bisect_left(grid, v))
               for v in (g*mult for g in grid)]
        for mult in range(1, 21)
    }


def transition(p, gam, active, jumps, size):
    ac = 20 if p <= 100 else (10 if p <= 2000 else 6)
    rem, p_pow = ONE, p
    new_prob = [0]*size
    for mult in range(1, ac + 1):
        tn = gam / p_pow
        kp = rem - tn
        check(kp >= 0, "Negative grid kernel atom")
        kn, kd = kp.numerator, kp.denominator
        dest = jumps[mult]
        for j, pj in active:
            new_prob[dest[j]] += (pj*kn + kd - 1) // kd
        rem = tn
        p_pow *= p
    rn, rd = rem.numerator, rem.denominator
    new_prob[-1] += sum((pj*rn + rd - 1) // rd for _, pj in active)
    return new_prob


def head_process(head_primes, sched, grid, jumps, ep, e3_int):
    size = len(grid)
    prob = [S] + [0]*(size - 1)
    m3, head_j = S, 0
    loss = [0]*len(ep.items)
    by_k = list(zip(*ep.rows))
    row_count = len(ep.rows)
    plus_sq = (grid[-1] + 1)**2
    endpoints = [(row, bound.denominator - bound.numerator, bound.denominator)
                 for _, bound, row, _, _ in ep.items]

    for p in head_primes:
        gam = sched[p]
        kp = (p - 1)*(1 - ONE/gam)
        kd = kp.denominator
        threshold = kp.numerator + kd
        fac = gam / (p - 1)
        fn, fd = fac.numerator, fac.denominator
        active = [(j, pj) for j, pj in enumerate(prob) if pj]
        lo = [0]*row_count
        hi = neg = jb = 0
        for j, pj in active:
            t = threshold - grid[j]*kd
            if t < 0:
                neg += pj
                jb -= pj*t
            elif t > MAX_K*kd:
                hi += pj*ceil_div(4*e3_int*kd*kd, 27*t*t)
            else:
                k, r = divmod(t, kd)
                if r:
                    left = kd - r
                    for v, (x, y) in enumerate(zip(by_k[k], by_k[k + 1])):
                        lo[v] += pj*((left*x + r*y + kd - 1) // kd)
                else:
                    for v, x in enumerate(by_k[k]):
                        lo[v] += pj*x

        head_j += ceil_div(fn*jb, fd*kd) + ceil_div(fn*m3, fd*plus_sq)
        row_loss = [ceil_div(fn*(value + hi), fd*S)
                    + ceil_div(fn*neg*x0, fd*S)
                    for value, x0 in zip(lo, by_k[0])]
        for v, (row, complement, den) in enumerate(endpoints):
            loss[v] += (row_loss[row] + ceil_div(fn*complement*jb, fd*den*kd)
                        + ceil_div(fn*complement*m3, fd*den*plus_sq))
        factor = 1 + gam*cubic_ratio(p)
        m3 = ceil_div(m3*factor.numerator, factor.denominator)
        prob = transition(p, gam, active, jumps, size)
    return loss, head_j, m3


def evaluate(cfg, primes, tail_start, grid, jumps, primary, ablation):
    excluded = set(cfg.get("head_primes", cfg.get("base_primes")))
    head_primes = [p for p in primes[1:tail_start] if p not in excluded]
    sched = {}
    for p, gn, gd in cfg["head_schedule"]:
        check(p not in sched, "Duplicate schedule prime")
        sched[p] = Fr(gn, gd)
    check(sorted(sched) == head_primes, "Schedule prime set mismatch")

    ep, e3, main_ids, abl_ids = build_endpoints(cfg, primes, primary, ablation)
    e3_int = scaled(e3)
    loss, head_j, m3 = head_process(head_primes, sched, grid, jumps, ep, e3_int)
    tail_y = tail_x = tail_j = 0
    y_den = 27*(TH_D - TH_N)**2
    x_den = 27*TH_N**2
    x_num = 32*e3_int*TH_D**2
    for p in islice(primes, tail_start, None):
        cube = (p - 1)**3
        tail_y += ceil_div(32*m3*TH_D**2, y_den*cube)
        tail_x += ceil_div(x_num, x_den*cube)
        tail_j += ceil_div(32*m3, 27*cube)
        m3 = ceil_div(m3*(cube + 2*(7*p*p - 2*p + 1)), cube)

    term_num = 32*m3*37*2*40
    term_den = 27*10*24*3*N_CUT**2
    term_y = ceil_div(term_num*TH_D**2, term_den*(TH_D - TH_N)**2)
    term_j = ceil_div(term_num, term_den)
    term_x = scaled(Fr(16, 27)*e3 / (Fr(TH_N, TH_D)**2*(N_CUT - 1)*N_CUT))
    total_j = head_j + tail_j + term_j
    tail_total = tail_y + tail_x + term_y + term_x
    obj = [scaled(item[1]) + lv + tail_total for item, lv in zip(ep.items, loss)]

    def worst(ids):
        idx = max(ids, key=obj.__getitem__)
        return str(obj[idx]), fraction_string(ep.items[idx][1])

    report = abl_report = None
    if primary:
        maximum, worst_l = worst(main_ids)
        report = {
            "type": cfg["type"],
            "n_endpoints_checked": len(main_ids),
            "OBJ_int": maximum,
            "worst_L_H": worst_l,
            "J_base_int": str(total_j),
            "head_J_base": str(head_j),
            "tail_J_base": str(tail_j),
            "term_J_base": str(term_j),
            "tail_Y": str(tail_y),
            "tail_X": str(tail_x),
            "term_Y": str(term_y),
            "term_X": str(term_x),
            "M3_final": str(m3),
        }
        if cfg["type"] in ("branch_livebox", "cell45_livebox"):
            groups = {}
            peaks, margins = [], []
            for idx in main_ids:
                name, _, _, peak, margin = ep.items[idx]
                groups.setdefault(name, []).append(idx)
                if peak is not None:
                    peaks.append(peak)
                    margins.append(margin)
            report["max_cov_exact"] = fraction_string(max(peaks))
            report["min_M_minus_1mL_exact"] = fraction_string(min(margins))
            report["groups"] = {}
            for name, ids in groups.items():
                maximum, worst_l = worst(ids)
                report["groups"][name] = {
                    "count": len(ids), "max_OBJ_int": maximum, "worst_L_H": worst_l,
                }
    if ablation:
        maximum, worst_l = worst(abl_ids)
        abl_report = {
            "n_endpoints_checked": len(abl_ids),
            "max_OBJ_int": maximum,
            "worst_L_H": worst_l,
            "J_base_int": str(total_j),
            "M3_final": str(m3),
        }
    return report, abl_report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--schedules", required=True)
    parser.add_argument("--out")
    parser.add_argument("--with-ablation", action="store_true")
    parser.add_argument("--only")
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    certs = load_schedules(args.schedules)
    if args.only is not None and args.only not in certs:
        parser.error("Unknown certificate tag: " + args.only)
    grid = make_grid()
    global_checks(grid)
    primes = sieve(N_CUT)
    tail_start = bisect_left(primes, B_HEAD + 1)
    jumps = transition_indices(grid)
    result = {"certificates": {}}
    for tag, cfg in certs.items():
        primary = args.only is None or args.only == tag
        ablation = args.with_ablation and tag == CELL_TAG
        if primary or ablation:
            report, abl_report = evaluate(
                cfg, primes, tail_start, grid, jumps, primary, ablation)
            if primary:
                result["certificates"][tag] = report
            if ablation:
                result["ablation_no45_V8_35_11_17"] = abl_report
    if args.out is None:
        json.dump(result, sys.stdout, indent=2, allow_nan=False)
        sys.stdout.write("\n")
    else:
        with open(args.out, "w", encoding="utf-8", newline="\n") as stream:
            json.dump(result, stream, indent=2, allow_nan=False)
            stream.write("\n")


if __name__ == "__main__":
    main()
