import argparse
from bisect import bisect_left
from collections import namedtuple
from fractions import Fraction as Fr
import json
from math import isqrt
import sys


S = 10**30
CERT_ID = "V9_THM15_SQFREE_35"
CERT_TYPE = "squarefree_k2_unsplit_allstage_sec35"
Endpoint = namedtuple("Endpoint", "name loss table secant_at_7")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceil_div(n, d):
    return -((-n) // d)


def scale_up(value):
    return ceil_div(S * value.numerator, value.denominator)


def mul_up(n, value):
    return ceil_div(n * value.numerator, value.denominator)


def ratio_string(value):
    return f"{value.numerator}/{value.denominator}"


def reject_number(token):
    raise ValueError(f"expected an integer, got {token}")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def check_keys(obj, keys, label):
    require(type(obj) is dict and set(obj) == set(keys),
            f"invalid keys in {label}")


def int_list(value, size):
    return (type(value) is list and len(value) == size
            and all(type(item) is int for item in value))


def load_schedule(path):
    with open(path, encoding="utf-8") as source:
        cfg = json.load(source, parse_float=reject_number,
                        parse_constant=reject_number, object_pairs_hook=unique_object)

    constants = {
        "scale_S": S, "N_cut": 1 << 24, "N_cut_exp": 24, "max_k": 400,
        "K_sec": 12, "K_max_sf": 24, "A_max_ext": 14,
    }
    check_keys(cfg, set(constants) | {
        "schema", "B_head", "secant_cutoffs", "tail_split_pct", "R_grid_spec",
        "certificates",
    }, "schedule")
    require(cfg["schema"] == "erdos7_v9_squarefree_k2_schedule", "invalid schema")
    for key, value in constants.items():
        require(type(cfg[key]) is int and cfg[key] == value, f"invalid {key}")
    require(type(cfg["B_head"]) is int and cfg["B_head"] > 0, "invalid B_head")
    require(int_list(cfg["secant_cutoffs"], 2) and cfg["secant_cutoffs"] == [18, 12],
            "invalid secant_cutoffs")
    split = cfg["tail_split_pct"]
    require(int_list(split, 3) and min(split) > 0 and sum(split) == 100,
            "invalid tail_split_pct")
    grid_spec = {
        "exact_four_r_up_to": 40, "r_max_target": 500000,
        "ratio_num": 105, "ratio_den": 100,
    }
    check_keys(cfg["R_grid_spec"], grid_spec, "R_grid_spec")
    for key, value in grid_spec.items():
        actual = cfg["R_grid_spec"][key]
        require(type(actual) is int and actual == value, f"invalid {key}")

    check_keys(cfg["certificates"], [CERT_ID], "certificates")
    cert = cfg["certificates"][CERT_ID]
    check_keys(cert, ["type", "head_primes", "head_schedule"], CERT_ID)
    require(cert["type"] == CERT_TYPE, "invalid certificate type")
    require(int_list(cert["head_primes"], 2) and cert["head_primes"] == [3, 5],
            "invalid head_primes")
    require(type(cert["head_schedule"]) is list, "invalid head_schedule")
    schedule = {}
    for row in cert["head_schedule"]:
        require(int_list(row, 3), "expected a three-integer schedule row")
        p, gn, gd = row
        require(p not in schedule and 0 < gd < gn < p * gd,
                f"invalid schedule row for {p}")
        schedule[p] = Fr(gn, gd)
    return cfg, schedule


def make_grid(cfg):
    spec = cfg["R_grid_spec"]
    grid = list(range(4, spec["exact_four_r_up_to"] + 1))
    while grid[-1] < 4 * spec["r_max_target"]:
        nxt = ceil_div(grid[-1] * spec["ratio_num"], spec["ratio_den"])
        grid.append(nxt + 1 if nxt == grid[-1] else nxt)

    last = len(grid) - 1
    transitions = []
    for a in range(cfg["A_max_ext"]):
        if a <= 1:
            transitions.append(list(range(len(grid))))
        else:
            transitions.append([
                min(last, bisect_left(grid, ceil_div(r * (1 + a), 2)))
                for r in grid
            ])
    return grid, transitions


def check_structure(cfg, grid):
    n = cfg["N_cut"]
    bound = cfg["B_head"]
    a_max, b_max = cfg["secant_cutoffs"]
    require(cfg["N_cut_exp"] == 24 and n == 1 << cfg["N_cut_exp"], "invalid cutoff")
    require(0 < cfg["K_sec"] < cfg["max_k"], "invalid K_sec")
    require(grid[-1] >= 4 * cfg["R_grid_spec"]["r_max_target"], "short R grid")
    require(bound < n and (1 << (cfg["K_max_sf"] - 1)) > bound
            and grid[-1] > 4 * bound, "head bound exceeds grid or cutoff")
    require(a_max >= 3 and b_max >= 1 and cfg["A_max_ext"] >= 10,
            "invalid exponent limits")
    require(10 * 3520**64 <= 37 * 3449**64, "dyadic factor check failed")
    require(10 * 2 * (7*n*n - 2*n + 1) * n <= 142 * (n - 1)**3,
            "terminal moment factor check failed")


def prime_sieve(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            start = p*p
            flags[start::p] = bytes((n - start) // p + 1)
    return flags


def excess_table(pmf, mass, first_moment, max_k):
    # The first difference at k uses the prefix mass through k, inclusive.
    exc = [first_moment]
    prefix = Fr(0)
    for k in range(max_k + 1):
        prefix += pmf.get(k, 0)
        exc.append(exc[-1] - mass + prefix)
    require(min(exc) >= 0, "negative exact excess")
    return exc


def exact_exc_unshrunk_35(max_k, c3_cap):
    pmf = {1: Fr(1)}
    e1_tot = Fr(1)
    e3_tot = Fr(1)
    for p, cp in [(3, c3_cap), (5, Fr(4, 3))]:
        require(0 < cp <= p, "invalid prime cap")
        e1_tot *= 1 + cp / (p - 1)
        e3_tot *= 1 + cp * Fr(7*p*p - 2*p + 1, (p - 1)**3)
        pp = {}
        rem = Fr(1)
        p_pow = p
        for a in range(max_k):
            tn = min(Fr(1), cp / p_pow)
            pp[1 + a] = rem - tn
            rem = tn
            p_pow *= p

        convolved = {}
        for v, weight in pmf.items():
            for mu in range(1, max_k // v + 1):
                nv = v * mu
                convolved[nv] = convolved.get(nv, 0) + weight * pp[mu]
        pmf = convolved
    return excess_table(pmf, Fr(1), e1_tot, max_k), e1_tot, e3_tot


def exact_exc_box35_unsplit(M3_s, q, v5R, v5B, max_k, e3_0_ref, L_v):
    qR, qB, qmax = sum(q[:3]), sum(q[3:]), max(q)
    c3_cap = Fr(1) / M3_s
    phi5 = Fr(4, 15)
    require(sum(q) == 1 and min(qR, qB) > qmax > c3_cap / 27,
            "invalid branch masses")
    tR, tB = 1 - v5R, 1 - v5B
    require(min(tR, tB) > phi5, "invalid branch lengths")
    len_A = min(tR, tB)
    len_C = max(Fr(0), tR - tB)
    len_E = max(Fr(0), tB - tR)
    M_br = qR*tR + qB*tB
    require(M_br >= 1 - L_v, "branch mass below bound")

    def phi1(qb):
        return 2*qb + min(qb, qmax) + c3_cap / 18

    def phi3(qb):
        return 8*qb + 19*min(qb, qmax) + c3_cap * Fr(101, 36)

    larger, smaller = max(qR, qB), min(qR, qB)
    E1_br = ((len_A + Fr(1, 3)) * (phi1(larger) + smaller)
             + len_C * phi1(qR) + len_E * phi1(qB))
    e3_jump_5 = Fr(4, 3) * Fr(7*25 - 10 + 1, 64)
    E3_br = ((len_A + e3_jump_5) * (phi3(larger) + smaller)
             + len_C * phi3(qR) + len_E * phi3(qB))
    require(E3_br <= e3_0_ref, "branch third moment exceeds reference")

    pmf = {}

    def add(value, weight):
        pmf[value] = pmf.get(value, 0) + weight

    def add_phi(m, wt, qb):
        if wt <= 0:
            return
        if 2*m <= max_k and qb > qmax:
            add(2*m, wt * (qb - qmax))
        hi, a, p3 = qmax, 2, 27
        while (1 + a)*m <= max_k:
            lo = c3_cap / p3
            if hi > lo:
                add((1 + a)*m, wt * (hi - lo))
                hi = lo
            a += 1
            p3 *= 3

    def add_pair(m, wt, qa, qb):
        if wt <= 0:
            return
        add_phi(m, wt, max(qa, qb))
        if m <= max_k and min(qa, qb) > 0:
            add(m, wt * min(qa, qb))

    add_pair(1, len_A - phi5, qR, qB)
    hi5 = phi5
    for b in range(1, max_k):
        lo5 = hi5 / 5
        add_pair(1 + b, hi5 - lo5, qR, qB)
        hi5 = lo5
    add_phi(1, len_C, qR)
    add_phi(1, len_E, qB)
    return excess_table(pmf, M_br, E1_br, max_k), M_br, E1_br, E3_br


def gridQ(tlen, p, cp, n_exps, qmax=None):
    if qmax is None:
        rs = [min(tlen, cp / p**e) for e in range(1, n_exps + 1)]
    else:
        rs = [tlen, min(tlen, qmax)]
        rs.extend(min(qmax, cp / p**a) for a in range(3, n_exps + 1))
    pts = sorted({Fr(0), tlen} | {r for r in rs if 0 < r < tlen})
    cells = []
    for left, right in zip(pts, pts[1:]):
        mid = (left + right) / 2
        cells.append((right - left, sum(mid <= r for r in rs)))
    return cells


def bsl2Q(grid3, grid5, t_fr, cutoffs):
    a_max, b_max = cutoffs
    # The extra row and column give the suffix recurrence zero boundaries.
    H = [[Fr(0)] * (b_max + 2) for _ in range(a_max + 2)]
    base = Fr(0)
    for w3, lv3 in grid3:
        for w5, lv5 in grid5:
            wt = w3 * w5
            A0 = 1 + lv5
            M = lv3 * A0
            require(M >= 1, "invalid box slope denominator")
            b0 = max(Fr(0), A0 - t_fr)
            bM = max(Fr(0), A0 + M - t_fr)
            base += wt * b0
            H[lv3][lv5] += wt * (bM - b0) / M
    for a in range(a_max, 0, -1):
        for b in range(b_max, -1, -1):
            H[a][b] += H[a + 1][b] + H[a][b + 1] - H[a + 1][b + 1]
    return base, H


def secant_35_Q(M3_s, q, v5R, v5B, t_fr, cutoffs):
    a_max, b_max = cutoffs
    tail = Fr(2, 3**a_max) * Fr(4, 3) + Fr(8, 3) * Fr(1, 3 * 5**b_max)
    c3_cap = Fr(1) / M3_s
    qmax = max(q)

    def branch(qb, v5):
        return bsl2Q(gridQ(qb, 3, c3_cap, a_max, qmax),
                     gridQ(1 - v5, 5, Fr(4, 3), b_max), t_fr, cutoffs)

    bR, SR = branch(sum(q[:3]), v5R)
    bB, SB = branch(sum(q[3:]), v5B)
    return bR + bB + tail + sum(
        max(SR[a][b], SB[a][b])
        for a in range(1, a_max + 1) for b in range(b_max + 1)
    )


def scaled_table(values, max_k):
    require(len(values) == max_k + 2, "invalid excess table length")
    require(all(x >= y >= 0 for x, y in zip(values, values[1:])),
            "endpoint table failed monotonicity check")
    return [scale_up(x) for x in values]


def make_endpoints(cfg, K7, with_ablation):
    max_k, K_sec = cfg["max_k"], cfg["K_sec"]
    cutoffs = cfg["secant_cutoffs"]
    _, _, e3_0 = exact_exc_unshrunk_35(max_k, Fr(2))
    require(e3_0 == Fr(3317, 48), "invalid reference third moment")

    verts = [
        ("v_B", Fr(1, 2), [Fr(n, 9) for n in (2, 2, 2, 2, 1)]),
        ("v_R", Fr(1, 2), [Fr(n, 9) for n in (2, 2, 1, 2, 2)]),
        ("v_none", Fr(5, 9), [Fr(1, 5)] * 5),
    ]
    corners = [("R", Fr(1, 3), Fr(0)), ("B", Fr(0), Fr(1, 3)),
               ("0", Fr(0), Fr(0))]
    primary, ablation, margins = [], [], []
    for vertex, M3_s, q in verts:
        for corner, v5R, v5B in corners:
            name = f"Case2:{vertex}:{corner}"
            L_v = (sum(q[:3])*v5R + sum(q[3:])*v5B
                   + (max(q) + Fr(1, 18) / M3_s) / 3)
            require(0 <= L_v < 1, "invalid endpoint loss")
            box, M_br, _, _ = exact_exc_box35_unsplit(
                M3_s, q, v5R, v5B, max_k, e3_0, L_v)
            margins.append(M_br - (1 - L_v))
            if with_ablation:
                ablation.append(Endpoint(name, L_v, scaled_table(box, max_k), None))
            table = box.copy()
            for k in range(K_sec + 1):
                value = secant_35_Q(M3_s, q, v5R, v5B, Fr(k), cutoffs)
                table[k] = max(value, box[k]) if k == K_sec else value
            at_7 = scale_up(secant_35_Q(M3_s, q, v5R, v5B, K7, cutoffs))
            primary.append(Endpoint(name, L_v, scaled_table(table, max_k), at_7))

    for name, cap, loss in [("Case1", Fr(18, 11), Fr(3, 11)),
                            ("Case0", Fr(6, 5), Fr(1, 5))]:
        exc, _, e3 = exact_exc_unshrunk_35(max_k, cap)
        require(e3 <= e3_0, "unshrunk third moment exceeds reference")
        endpoint = Endpoint(name, loss, scaled_table(exc, max_k), None)
        primary.append(endpoint)
        if with_ablation:
            ablation.append(endpoint)

    require(len(primary) == 11 and (not with_ablation or len(ablation) == 11),
            "invalid endpoint count")
    return primary + ablation, e3_0, min(margins)


def transition(prob, p, gam, r_mult):
    levels, nr = len(prob), len(prob[0])
    a_lim = len(r_mult) if p <= 20 else 10 if p <= 200 else 7 if p <= 2000 else 5
    p0 = 1 - gam / p
    require(p0 > 0, "invalid zero-exponent probability")
    p1 = gam / p - gam / (p*p)
    moves = []
    for a in range(2, a_lim):
        pa = gam / p**a - gam / p**(a + 1)
        moves.append((r_mult[a], pa.numerator, pa.denominator))
    rem = gam / p**a_lim
    new_prob = [[0] * nr for _ in range(levels)]
    for k, row in enumerate(prob):
        same = new_prob[k]
        advanced = new_prob[min(k + 1, levels - 1)]
        for j, pj in enumerate(row):
            if pj:
                same[j] += mul_up(pj, p0)
                advanced[j] += mul_up(pj, p1)
                for mapping, num, den in moves:
                    advanced[mapping[j]] += ceil_div(pj * num, den)
                advanced[-1] += mul_up(pj, rem)
    return new_prob


def stage_seven(endpoints, K7, fac, max_k, e3_int):
    kn, kd = K7.numerator, K7.denominator
    losses = []
    for ep in endpoints:
        if ep.secant_at_7 is not None:
            ex = ep.secant_at_7
        elif kn <= max_k * kd:
            k, rem = divmod(kn, kd)
            ex = ceil_div((kd - rem)*ep.table[k] + rem*ep.table[k + 1], kd)
        else:
            ex = ceil_div(4 * e3_int * kd*kd, 27 * kn*kn)
        losses.append(mul_up(ex, fac))
    return losses


def head_stage(p, Kp, fac, endpoints, losses, prob, grid, max_k,
               e3_int, M3, ysf_p1_sq):
    kn, kd = Kp.numerator, Kp.denominator
    fn, fd = fac.numerator, fac.denominator
    kn_p = kn * p
    jb_num_sum = w_pos_sum = sum_px_hi = 0
    # Group the unrounded interpolation numerators by table index.
    weights = [0] * (max_k + 2)
    for k, row in enumerate(prob):
        ysf = 1 << k
        an = (p - 1) * (ysf - 1)
        gap = kn_p - an * kd
        for j, pj in enumerate(row):
            if not pj:
                continue
            wn = p * ysf * grid[j] - 4 * an
            require(wn >= 4*p, "invalid head weight")
            if gap < 0:
                jb_num_sum += pj * (-gap)
                w_pos_sum += pj * wn
            else:
                tn, td = 4 * gap, kd * wn
                if tn <= max_k * td:
                    idx, rem = divmod(tn, td)
                    weights[idx] += pj * (td - rem)
                    weights[idx + 1] += pj * rem
                else:
                    ex_hi = ceil_div(e3_int * wn * td*td, 27 * p * tn*tn)
                    sum_px_hi += pj * ex_hi

    ov = ceil_div(M3, ysf_p1_sq) + ceil_div(16 * M3, grid[-1]**2)
    active = [(i, w) for i, w in enumerate(weights) if w]
    hi = ceil_div(fn * sum_px_hi, fd * S)
    for i, ep in enumerate(endpoints):
        lo = sum(w * ep.table[idx] for idx, w in active)
        ln, ld = ep.loss.numerator, ep.loss.denominator
        losses[i] += (
            ceil_div(fn * lo, fd * 4 * p * kd * S)
            + hi
            + ceil_div(fn * w_pos_sum * ep.table[0], fd * 4 * p * S)
            + ceil_div(fn * (ld - ln) * jb_num_sum, fd * ld * p * kd)
            + ceil_div(fn * (S + ep.table[0]) * ov, fd * S)
        )
    return (ceil_div(fn * jb_num_sum, fd * p * kd)
            + ceil_div(fn * M3, fd * ysf_p1_sq))


def compute(cfg, schedule, with_ablation):
    grid, r_mult = make_grid(cfg)
    check_structure(cfg, grid)
    n, bound = cfg["N_cut"], cfg["B_head"]
    sieve = prime_sieve(n)
    head = [p for p in range(7, bound + 1, 2) if sieve[p]]
    require(head and head[0] == 7 and sorted(schedule) == head,
            "head_schedule must cover exactly the head primes starting at 7")
    K7 = 6 * (1 - Fr(1) / schedule[7])
    require(K7 >= 0, "negative stage-seven threshold")
    endpoints, e3_0, margin = make_endpoints(cfg, K7, with_ablation)
    e3_int = scale_up(e3_0)
    max_k, levels = cfg["max_k"], cfg["K_max_sf"]
    ysf_p1_sq = ((1 << (levels - 1)) + 1)**2
    prob = [[0] * len(grid) for _ in range(levels)]
    prob[0][0] = S
    M3 = M3_sf = S
    head_J_base = 0
    losses = stage_seven(endpoints, K7, schedule[7] / 6, max_k, e3_int)
    for p in head:
        gam = schedule[p]
        if p != 7:
            Kp = (p - 1) * (1 - Fr(1) / gam)
            head_J_base += head_stage(
                p, Kp, gam / (p - 1), endpoints, losses, prob, grid,
                max_k, e3_int, M3, ysf_p1_sq)
        M3 = mul_up(M3, 1 + gam * Fr(7*p*p - 2*p + 1, (p - 1)**3))
        M3_sf = mul_up(M3_sf, 1 + 7 * gam / p)
        prob = transition(prob, p, gam, r_mult)

    a1, a2, a3 = cfg["tail_split_pct"]
    d1, d2, d3 = 27*a1*a1, 27*a2*a2, 27*a3*a3
    tail_sf = tail_nsf = tail_hi_c = tail_hi_m3 = tail_J_base = 0
    nsf_num = 32 * e3_int * 10000
    hi_num = 128 * e3_int * 10000
    for p in range((bound + 1) | 1, n + 1, 2):
        if not sieve[p]:
            continue
        pm1_3 = (p - 1)**3
        tail_sf += ceil_div(32 * M3_sf * 10000, d1 * pm1_3)
        tail_nsf += ceil_div(nsf_num * M3, d2 * pm1_3 * S)
        tail_hi_c += ceil_div(hi_num, d3 * pm1_3)
        tail_hi_m3 += ceil_div(hi_num * M3, d3 * p**3 * pm1_3 * S)
        tail_J_base += ceil_div(32 * M3_sf, 27 * pm1_3)
        M3 = ceil_div(M3 * (pm1_3 + 2 * (7*p*p - 2*p + 1)), pm1_3)
        M3_sf = ceil_div(M3_sf * (p + 14), p)

    require(M3_sf <= M3, "squarefree final moment exceeds full moment")
    num = 32 * M3 * 37 * 2 * 40
    den = 27 * 10 * 24 * 3 * n**2
    term_sf = ceil_div(num * 10000, den * a1**2)
    term_nsf = ceil_div(num * e3_int * 10000, den * a2**2 * S)
    term_hi_m3 = ceil_div(4 * num * e3_int * 10000, den * n**3 * a3**2 * S)
    term_hi_c = scale_up(Fr(16, 27) * 4 * e3_0 / (Fr(a3, 100)**2 * (n - 1) * n))
    term_J_base = ceil_div(num, den)
    J_base_int = head_J_base + tail_J_base + term_J_base
    tail_tot = (tail_sf + tail_nsf + tail_hi_c + tail_hi_m3
                + term_sf + term_nsf + term_hi_c + term_hi_m3)
    objectives = [scale_up(ep.loss) + loss + tail_tot
                  for ep, loss in zip(endpoints, losses)]

    worst = max(range(11), key=objectives.__getitem__)
    cert = {
        "type": CERT_TYPE,
        "head_primes": [3, 5],
        "n_endpoints_checked": 11,
        "OBJ_int": str(objectives[worst]),
        "worst_vertex": endpoints[worst].name,
        "worst_L_H": ratio_string(endpoints[worst].loss),
        "J_base_int": str(J_base_int),
        "head_J_base": str(head_J_base),
        "tail_J_base": str(tail_J_base),
        "term_J_base": str(term_J_base),
        "tail_tot": str(tail_tot),
        "tail_sf": str(tail_sf),
        "tail_nsf": str(tail_nsf),
        "tail_hi_c": str(tail_hi_c),
        "tail_hi_m3": str(tail_hi_m3),
        "term_sf": str(term_sf),
        "term_nsf": str(term_nsf),
        "term_hi_c": str(term_hi_c),
        "term_hi_m3": str(term_hi_m3),
        "M3_final": str(M3),
        "M3_sf_final": str(M3_sf),
        "min_M_minus_1mL_exact": ratio_string(margin),
        "NR": len(grid),
        "FOUR_R_MAX": grid[-1],
        "endpoints": {
            ep.name: {"OBJ_int": str(objectives[i]), "L_H": ratio_string(ep.loss)}
            for i, ep in enumerate(endpoints[:11])
        },
    }
    report = {"certificates": {CERT_ID: cert}}
    if with_ablation:
        worst = max(range(11, 22), key=objectives.__getitem__)
        report["ablation_no_secant"] = {
            "n_endpoints_checked": 11,
            "max_OBJ_int": str(objectives[worst]),
            "worst_vertex": endpoints[worst].name,
            "worst_L_H": ratio_string(endpoints[worst].loss),
            "J_base_int": str(J_base_int),
            "M3_final": str(M3),
            "M3_sf_final": str(M3_sf),
        }
    return report


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--schedules", required=True)
    parser.add_argument("--out")
    parser.add_argument("--with-ablation", action="store_true")
    args = parser.parse_args()
    try:
        cfg, schedule = load_schedule(args.schedules)
        report = compute(cfg, schedule, args.with_ablation)
        output = json.dumps(report, indent=2, allow_nan=False) + "\n"
        if args.out is None:
            sys.stdout.write(output)
        else:
            with open(args.out, "w", encoding="utf-8", newline="\n") as target:
                target.write(output)
    except (ValueError, OSError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    main()
