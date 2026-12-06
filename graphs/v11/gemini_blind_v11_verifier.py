#!/usr/bin/env python3
"""Independent blind exact-arithmetic verifier for V11 (cert_v11_sqfree_recip).

Strictly Python stdlib only, zero floating-point arithmetic (pure Python int
and fractions.Fraction), strict JSON input parsing (rejecting float literals,
NaN/Infinity, and duplicate keys).
"""

from __future__ import annotations

import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction as Fr
import json
import sys


def _reject_float(token: str) -> None:
    raise ValueError(f"Float literal rejected in strict JSON: {token!r}")


def _reject_constant(token: str) -> None:
    raise ValueError(f"Non-standard JSON constant rejected in strict JSON: {token!r}")


def _no_dup_object_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj: dict[str, object] = {}
    for key, val in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key rejected: {key!r}")
        obj[key] = val
    return obj


def load_json_strict(path: str) -> dict[str, object]:
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(
            fh,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_dup_object_pairs,
        )
    if not isinstance(data, dict):
        raise ValueError("Top-level JSON value must be an object")
    return data


def require_int(val: object, name: str) -> int:
    if type(val) is not int:
        raise ValueError(f"Expected strict int for {name}, got {type(val).__name__}")
    return val


def require_str(val: object, name: str) -> str:
    if type(val) is not str:
        raise ValueError(f"Expected str for {name}, got {type(val).__name__}")
    return val


def ceil_div(n: int, d: int) -> int:
    if d <= 0:
        raise ValueError(f"ceil_div requires d > 0, got {d}")
    return -((-n) // d)


def fmt_frac(x: Fr) -> str:
    return f"{x.numerator}/{x.denominator}"


def sieve_primes_ge7(limit: int) -> list[int]:
    if limit < 7:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    p = 2
    while p * p <= limit:
        if is_prime[p]:
            start = p * p
            count = (limit - start) // p + 1
            is_prime[start::p] = bytes(count)
        p += 1
    return [n for n in range(7, limit + 1, 2) if is_prime[n]]


def exp_upper_rational(x: Fr, n_terms: int) -> Fr:
    assert isinstance(x, Fr) and type(n_terms) is int and n_terms >= 0
    assert Fr(0) <= x < Fr(n_terms + 1)
    s = Fr(1)
    term = Fr(1)
    for k in range(1, n_terms + 1):
        term = term * x / Fr(k)
        s += term
    np1 = Fr(n_terms + 1)
    return s + term * (x / np1) * (np1 / (np1 - x))


def exp_neg_upper_rational(lam: Fr, m_pairs: int = 7) -> Fr:
    assert isinstance(lam, Fr) and Fr(0) <= lam <= Fr(1)
    s = Fr(1)
    term = Fr(1)
    for n in range(1, 2 * m_pairs + 1):
        term = -term * lam / Fr(n)
        s += term
    return s


def exp_neg_lower_rational(lam: Fr, m_pairs: int = 7) -> Fr:
    assert isinstance(lam, Fr) and Fr(0) <= lam <= Fr(1)
    s = Fr(1)
    term = Fr(1)
    for n in range(1, 2 * m_pairs + 2):
        term = -term * lam / Fr(n)
        s += term
    assert s > Fr(0)
    return s


def grid_q(
    tlen: Fr,
    p_val: int,
    cp: Fr,
    n_exps: int,
    qmax: Fr | None = None,
) -> tuple[list[Fr], list[int]]:
    if tlen <= Fr(0):
        return [], []
    if qmax is not None:
        rs = [tlen, min(tlen, qmax)] + [
            min(tlen, min(qmax, cp / Fr(3 ** a))) for a in range(3, n_exps + 1)
        ]
    else:
        rs = [min(tlen, cp / Fr(p_val ** e)) for e in range(1, n_exps + 1)]
    pts = sorted({Fr(0), tlen} | {r for r in rs if Fr(0) < r < tlen})
    ws: list[Fr] = []
    lvs: list[int] = []
    half = Fr(1, 2)
    for k in range(len(pts) - 1):
        w = pts[k + 1] - pts[k]
        if w > Fr(0):
            mid = (pts[k] + pts[k + 1]) * half
            lv = sum(1 for r in rs if mid <= r)
            ws.append(w)
            lvs.append(lv)
    return ws, lvs


def build_hw_2d(
    g3: tuple[list[Fr], list[int]],
    g5: tuple[list[Fr], list[int]],
    a_m: int,
    b5_m: int,
) -> list[tuple[int, int, Fr]]:
    w3s, l3s = g3
    w5s, l5s = g5
    hw = [[Fr(0)] * (b5_m + 1) for _ in range(a_m + 1)]
    for w3, l3 in zip(w3s, l3s):
        assert 1 <= l3 <= a_m
        row = hw[l3]
        for w5, l5 in zip(w5s, l5s):
            assert 0 <= l5 <= b5_m
            row[l5] += w3 * w5
    entries: list[tuple[int, int, Fr]] = []
    for a in range(a_m + 1):
        for b5 in range(b5_m + 1):
            wt = hw[a][b5]
            if wt > Fr(0):
                entries.append((a, b5, wt))
    return entries


def bsl2_q_from_hw(
    hw_entries: list[tuple[int, int, Fr]],
    t_fr: Fr,
    a_m: int,
    b5_m: int,
) -> tuple[Fr, list[list[Fr]]]:
    zero = Fr(0)
    base = zero
    h_grid = [[zero] * (b5_m + 1) for _ in range(a_m + 1)]
    for a, b5, wt in hw_entries:
        a0 = 1 + b5
        m_val = a * a0
        b0 = Fr(a0) - t_fr
        if b0 < zero:
            b0 = zero
        bm = Fr(a0 + m_val) - t_fr
        if bm < zero:
            bm = zero
        base += wt * b0
        if m_val > 0:
            h_grid[a][b5] = wt * (bm - b0) / Fr(m_val)
    s_suf = [[zero] * (b5_m + 1) for _ in range(a_m + 1)]
    for a in range(a_m, -1, -1):
        row_acc = zero
        row_h = h_grid[a]
        row_s = s_suf[a]
        next_s = s_suf[a + 1] if a + 1 <= a_m else None
        for b5 in range(b5_m, -1, -1):
            row_acc += row_h[b5]
            row_s[b5] = row_acc + (next_s[b5] if next_s is not None else zero)
    return base, s_suf


class SecantModel35UT:
    """Exact rational evaluator for secant_35_Q and secant_35_U_T_Q."""

    def __init__(
        self,
        m3_s: Fr,
        q: list[Fr],
        v5_r: Fr,
        v5_b: Fr,
        a_m: int,
        b5_m: int,
        tail_unif_q: Fr,
        e1_t_rem: Fr,
        t_items: list[tuple[int, Fr]],
    ) -> None:
        self.a_m = a_m
        self.b5_m = b5_m
        self.tail_unif_q = tail_unif_q
        self.e1_t_rem = e1_t_rem
        self.t_items = t_items

        q_r = q[0] + q[1] + q[2]
        q_b = q[3] + q[4]
        qmax = max(q)
        c3_cap = Fr(1) / m3_s
        g3_r = grid_q(q_r, 3, c3_cap, a_m, qmax)
        g5_r = grid_q(Fr(1) - v5_r, 5, Fr(4, 3), b5_m)
        g3_b = grid_q(q_b, 3, c3_cap, a_m, qmax)
        g5_b = grid_q(Fr(1) - v5_b, 5, Fr(4, 3), b5_m)
        self.hw_r = build_hw_2d(g3_r, g5_r, a_m, b5_m)
        self.hw_b = build_hw_2d(g3_b, g5_b, a_m, b5_m)
        self.sec0 = self.secant_35_q(Fr(0))

    def secant_35_q(self, t_fr: Fr) -> Fr:
        b_r, s_r = bsl2_q_from_hw(self.hw_r, t_fr, self.a_m, self.b5_m)
        b_b, s_b = bsl2_q_from_hw(self.hw_b, t_fr, self.a_m, self.b5_m)
        tot = b_r + b_b + self.tail_unif_q
        for a in range(1, self.a_m + 1):
            row_r = s_r[a]
            row_b = s_b[a]
            for b5 in range(self.b5_m + 1):
                vr = row_r[b5]
                vb = row_b[b5]
                tot += vr if vr >= vb else vb
        return tot

    def secant_35_u_t_q(self, t_fr: Fr) -> Fr:
        res = self.e1_t_rem * self.sec0
        for m_val, pr in self.t_items:
            res += pr * Fr(m_val) * self.secant_35_q(t_fr / Fr(m_val))
        return res


def build_unsh_q(
    c3_cap: Fr,
    pmf_t: dict[int, Fr],
    e1_t: Fr,
    e3_t: Fr,
    max_k: int,
) -> tuple[list[Fr], Fr]:
    pmf = dict(pmf_t)
    e1 = e1_t
    e3 = e3_t
    zero = Fr(0)
    one = Fr(1)
    for p_val, cp in ((3, c3_cap), (5, Fr(4, 3))):
        e1 = e1 * (one + cp / Fr(p_val - 1))
        e3 = e3 * (one + cp * Fr(7 * p_val * p_val - 2 * p_val + 1, (p_val - 1) ** 3))
        pp: dict[int, Fr] = {}
        rem = one
        tn = cp / Fr(p_val)
        fp = Fr(p_val)
        for a in range(max_k):
            t2 = tn if tn < one else one
            val = rem - t2
            assert val >= zero
            if val > zero:
                pp[1 + a] = val
            rem = t2
            tn = tn / fp
        new_pmf: dict[int, Fr] = {}
        for v_val, pv in pmf.items():
            if pv <= zero:
                continue
            for mu, pmu in pp.items():
                prod = v_val * mu
                if prod <= max_k:
                    mp = pv * pmu
                    if mp > zero:
                        new_pmf[prod] = new_pmf.get(prod, zero) + mp
        pmf = new_pmf

    exc = [zero] * (max_k + 2)
    bm = zero
    bw = zero
    for k in range(max_k + 2):
        if k > 0:
            pr = pmf.get(k - 1, zero)
            bm += pr
            bw += Fr(k - 1) * pr
        val = e1 - Fr(k) + Fr(k) * bm - bw
        exc[k] = val if val > zero else zero
    return exc, e3


def build_endpoints(
    sigma: Fr,
    e1_t: Fr,
    e1_t_rem: Fr,
    t_items: list[tuple[int, Fr]],
    exc_u: list[Fr],
    exc_c1: list[Fr],
    exc_c0: list[Fr],
    max_k: int,
    k_sec: int,
    a_m: int,
    b5_m: int,
    scale_s: int,
    use_secant: bool,
) -> tuple[
    list[str],
    list[Fr],
    list[Fr],
    list[list[int]],
    list[bool],
    list[SecantModel35UT | None],
    Fr,
]:
    zero = Fr(0)
    one = Fr(1)
    ex1 = e1_t - one
    rem_non3 = Fr(1, 3) * ex1 + (ex1 - sigma)
    sum_s = Fr(1, 3) + sigma
    l_c1 = Fr(9, 11) * sum_s + Fr(20, 11) * rem_non3
    l_c0 = Fr(3, 5) * sum_s + Fr(8, 5) * rem_non3

    tail_unif_q = Fr(2, 3 ** a_m) * Fr(4, 3) + Fr(8, 3) * Fr(1, 3 * (5 ** b5_m))

    verts_s_3 = [
        ("v_B", Fr(1, 2), [Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9)]),
        ("v_R", Fr(1, 2), [Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9)]),
        ("v_none", Fr(5, 9), [Fr(1, 5)] * 5),
    ]
    v5_corners = [
        ("R", Fr(1, 3), Fr(0)),
        ("B", Fr(0), Fr(1, 3)),
        ("0", Fr(0), Fr(0)),
    ]

    names: list[str] = []
    l_vals: list[Fr] = []
    m_brs: list[Fr] = []
    tab_frs: list[list[Fr]] = []
    use_secant_p7: list[bool] = []
    sec_models: list[SecantModel35UT | None] = []

    one_third = Fr(1, 3)
    for snm, m3_s, q in verts_s_3:
        c3 = Fr(1, 18) / m3_s
        q_r = q[0] + q[1] + q[2]
        q_b = q[3] + q[4]
        qmax = max(q)
        base_l = c3 * sum_s + rem_non3 * (one + max(q_r, q_b) + qmax + c3)
        for ch, v5_r, v5_b in v5_corners:
            ep_name = f"Case2:{snm}:{ch}"
            best_l = None
            for xb_t in (0, 1):
                for y_t in range(5):
                    for y5 in range(5):
                        acc = base_l
                        for i in range(5):
                            br_i = 0 if i < 3 else 1
                            t_part = (sigma if xb_t == br_i else zero) + (
                                sigma if y_t == i else zero
                            )
                            f5_part = (v5_r if i < 3 else v5_b) + (
                                one_third if i == y5 else zero
                            )
                            acc += q[i] * (one - (one - t_part) * (one - f5_part))
                        if best_l is None or acc > best_l:
                            best_l = acc
            assert best_l is not None

            if use_secant:
                m_br = q_r * (one - v5_r) + q_b * (one - v5_b)
                model = SecantModel35UT(
                    m3_s=m3_s,
                    q=q,
                    v5_r=v5_r,
                    v5_b=v5_b,
                    a_m=a_m,
                    b5_m=b5_m,
                    tail_unif_q=tail_unif_q,
                    e1_t_rem=e1_t_rem,
                    t_items=t_items,
                )
                tab = [zero] * (max_k + 2)
                for k in range(k_sec):
                    tab[k] = model.secant_35_u_t_q(Fr(k))
                s_ksec = model.secant_35_u_t_q(Fr(k_sec))
                tab[k_sec] = s_ksec if s_ksec >= exc_u[k_sec] else exc_u[k_sec]
                for k in range(k_sec + 1, max_k + 2):
                    tab[k] = exc_u[k]
                names.append(ep_name)
                l_vals.append(best_l)
                m_brs.append(m_br)
                tab_frs.append(tab)
                use_secant_p7.append(True)
                sec_models.append(model)
            else:
                names.append(ep_name)
                l_vals.append(best_l)
                m_brs.append(one)
                tab_frs.append(list(exc_u))
                use_secant_p7.append(False)
                sec_models.append(None)

    # Case1
    names.append("Case1")
    l_vals.append(l_c1)
    m_brs.append(one)
    tab_frs.append(list(exc_c1))
    use_secant_p7.append(False)
    sec_models.append(None)

    # Case0
    names.append("Case0")
    l_vals.append(l_c0)
    m_brs.append(one)
    tab_frs.append(list(exc_c0))
    use_secant_p7.append(False)
    sec_models.append(None)

    assert len(names) == 11

    tab_ints: list[list[int]] = []
    min_margin: Fr | None = None
    for v in range(11):
        lv = l_vals[v]
        mb = m_brs[v]
        tf = tab_frs[v]
        assert zero <= lv < one
        assert mb >= one - lv
        assert tf[0] - tf[1] <= mb
        for k in range(max_k + 1):
            assert tf[k] >= tf[k + 1] >= zero
        margin = mb - (one - lv)
        if min_margin is None or margin < min_margin:
            min_margin = margin
        tab_ints.append(
            [ceil_div(scale_s * tf[k].numerator, tf[k].denominator) for k in range(max_k + 2)]
        )
    assert min_margin is not None

    return names, l_vals, m_brs, tab_ints, use_secant_p7, sec_models, min_margin


def score_p7_mode(
    gam: Fr,
    l_vals: list[Fr],
    tab_ints: list[list[int]],
    use_secant_p7: list[bool],
    sec_models: list[SecantModel35UT | None],
    max_k: int,
    e3_0_int: int,
    scale_s: int,
    use_j1: bool,
) -> tuple[list[int], int]:
    k7 = Fr(6) * (Fr(1) - Fr(1) / gam)
    assert k7 >= Fr(0)
    kn, kd = k7.numerator, k7.denominator
    fac7 = gam / Fr(6)
    fn, fd = fac7.numerator, fac7.denominator

    head_loss_v = [0] * 11
    head_j_base = 0
    if use_j1 and kn < kd:
        head_j_base += ceil_div(fn * (kd - kn) * scale_s, fd * kd)
        for v in range(11):
            ln_v, ld_v = l_vals[v].numerator, l_vals[v].denominator
            head_loss_v[v] += ceil_div(fn * tab_ints[v][1], fd) + ceil_div(
                fn * (ld_v - ln_v) * (kd - kn) * scale_s,
                fd * ld_v * kd,
            )
    else:
        for v in range(11):
            if use_secant_p7[v]:
                model = sec_models[v]
                assert model is not None
                val_fr = model.secant_35_u_t_q(k7)
                val_int = ceil_div(scale_s * val_fr.numerator, val_fr.denominator)
                head_loss_v[v] += ceil_div(fn * val_int, fd)
            else:
                if kn <= max_k * kd:
                    k_i, rem_t = divmod(kn, kd)
                    if rem_t == 0:
                        ex_7 = tab_ints[v][k_i]
                    else:
                        ex_7 = ceil_div(
                            (kd - rem_t) * tab_ints[v][k_i] + rem_t * tab_ints[v][k_i + 1],
                            kd,
                        )
                else:
                    ex_7 = ceil_div(4 * e3_0_int * kd * kd, 27 * kn * kn)
                head_loss_v[v] += ceil_div(fn * ex_7, fd)
    return head_loss_v, head_j_base


def run_verification(
    schedules_path: str,
    with_ablation: bool = False,
) -> dict[str, object]:
    data = load_json_strict(schedules_path)

    schema = require_str(data["schema"], "schema")
    scale_s = require_int(data["scale_S"], "scale_S")
    b_head = require_int(data["B_head"], "B_head")
    n_cut = require_int(data["N_cut"], "N_cut")
    n_cut_exp = require_int(data["N_cut_exp"], "N_cut_exp")
    max_k = require_int(data["max_k"], "max_k")
    k_sec = require_int(data["K_sec"], "K_sec")
    k_max_sf = require_int(data["K_max_sf"], "K_max_sf")
    a_max_ext = require_int(data["A_max_ext"], "A_max_ext")
    a_m = require_int(data["A_M"], "A_M")
    b5_m = require_int(data["B5_M"], "B5_M")
    r_lim = require_int(data["r_lim"], "r_lim")

    tail_split_raw = data["tail_split_pct"]
    if not isinstance(tail_split_raw, list) or len(tail_split_raw) != 3:
        raise ValueError("tail_split_pct must be a 3-element list of ints")
    a1_p = require_int(tail_split_raw[0], "tail_split_pct[0]")
    a2_p = require_int(tail_split_raw[1], "tail_split_pct[1]")
    a3_p = require_int(tail_split_raw[2], "tail_split_pct[2]")

    grid_spec = data["four_r_grid_spec"]
    if not isinstance(grid_spec, dict):
        raise ValueError("four_r_grid_spec must be an object")
    exact_from = require_int(grid_spec["exact_from"], "exact_from")
    exact_to = require_int(grid_spec["exact_to"], "exact_to")
    max_val = require_int(grid_spec["max_val"], "max_val")
    ratio_num = require_int(grid_spec["ratio_num"], "ratio_num")
    ratio_den = require_int(grid_spec["ratio_den"], "ratio_den")

    assert exact_from == 4 and exact_to >= exact_from
    assert ratio_num > ratio_den > 0 and max_val > exact_to

    four_r = list(range(exact_from, exact_to + 1))
    cur = exact_to
    while cur < max_val:
        nxt = ceil_div(cur * ratio_num, ratio_den)
        if nxt == cur:
            nxt += 1
        four_r.append(nxt)
        cur = nxt

    nr = len(four_r)
    four_r_max = four_r[-1]
    ysf_max = 1 << (k_max_sf - 1)
    assert all(four_r[i] < four_r[i + 1] for i in range(nr - 1))

    r_mult: list[list[int]] = []
    for a in range(a_max_ext):
        if a <= 1:
            r_mult.append(list(range(nr)))
        else:
            row_m: list[int] = []
            for j in range(nr):
                req = ceil_div(four_r[j] * (1 + a), 2)
                idx = bisect_left(four_r, req)
                row_m.append(idx if idx < nr else nr - 1)
            r_mult.append(row_m)

    # Step 1: Global Structural, Grid, & Terminal Assertions
    assert schema == "erdos7_v11_sqfree_recip_schedules"
    assert scale_s == 10 ** 30
    assert n_cut == (1 << n_cut_exp) and n_cut_exp == 24 and max_k < (1 << r_lim)
    assert ysf_max > b_head and four_r_max > 4 * b_head
    assert 1 <= k_sec <= max_k and a_m >= 3 and b5_m >= 1 and a_max_ext >= 10
    assert a1_p > 0 and a2_p > 0 and a3_p > 0 and a1_p + a2_p + a3_p == 100
    assert 10 * (3520 ** 64) <= 37 * (3449 ** 64)
    assert (
        10 * 2 * (7 * n_cut * n_cut - 2 * n_cut + 1) * n_cut
        <= 142 * ((n_cut - 1) ** 3)
    )

    certs = data["certificates"]
    if not isinstance(certs, dict) or "V11_sqfree_recip_p7_003" not in certs:
        raise ValueError("Missing certificate V11_sqfree_recip_p7_003")
    cert = certs["V11_sqfree_recip_p7_003"]
    if not isinstance(cert, dict):
        raise ValueError("Certificate V11_sqfree_recip_p7_003 must be an object")

    cert_type = require_str(cert["type"], "cert.type")
    assert cert_type == "squarefree_transversal_allstage_secant_j1"

    base_primes_raw = cert["base_primes"]
    if not isinstance(base_primes_raw, list):
        raise ValueError("base_primes must be a list")
    base_primes = [require_int(x, "base_primes[]") for x in base_primes_raw]
    assert base_primes == [3, 5]

    p0 = require_int(cert["p0"], "p0")
    assert p0 == 7

    sigma_raw = cert["sigma"]
    if not isinstance(sigma_raw, list) or len(sigma_raw) != 2:
        raise ValueError("sigma must be a 2-element int list [num, den]")
    sn = require_int(sigma_raw[0], "sigma[0]")
    sd = require_int(sigma_raw[1], "sigma[1]")
    assert sd > 0
    sigma = Fr(sn, sd)
    assert Fr(0) < sigma <= Fr(1, 2)
    assert Fr(1, 337 - 2) < sigma

    # Step 2A: Exponential Bounds & Compound-Poisson T PMF
    lam = sigma * Fr(p0 - 1, p0)
    e1_t = exp_upper_rational(sigma, 14)
    e3_t = exp_upper_rational(
        sigma * Fr(7 * p0 * p0 - 2 * p0 + 1, (p0 - 1) ** 2),
        16,
    )
    eneg_up = exp_neg_upper_rational(lam, 7)
    eneg_lo = exp_neg_lower_rational(lam, 7)
    assert Fr(0) < eneg_lo <= eneg_up

    pz = {1 + a: Fr(p0 - 1, p0 ** a) for a in range(1, max_k)}
    pmf_t: dict[int, Fr] = {1: eneg_up}
    cur_pmf: dict[int, Fr] = {1: Fr(1)}
    w_r = eneg_up
    for r in range(1, r_lim):
        w_r = w_r * lam / Fr(r)
        nxt_pmf: dict[int, Fr] = {}
        for v_val, pv in cur_pmf.items():
            for u_val, pu in pz.items():
                prod = v_val * u_val
                if prod <= max_k:
                    nxt_pmf[prod] = nxt_pmf.get(prod, Fr(0)) + pv * pu
        cur_pmf = nxt_pmf
        for m_val, pr in cur_pmf.items():
            pmf_t[m_val] = pmf_t.get(m_val, Fr(0)) + w_r * pr

    t_items = [
        (m_val, pr * eneg_lo / eneg_up)
        for m_val, pr in sorted(pmf_t.items())
        if m_val <= 60 and pr > Fr(0)
    ]
    assert sum((pr_lo for _, pr_lo in t_items), Fr(0)) <= Fr(1)
    e1_t_rem = e1_t - sum((Fr(m_val) * pr_lo for m_val, pr_lo in t_items), Fr(0))
    assert e1_t_rem >= Fr(0)

    # Step 2B: Unshrunk Excess Tables
    exc_u, e3_0 = build_unsh_q(Fr(2), pmf_t, e1_t, e3_t, max_k)
    exc_c1, _ = build_unsh_q(Fr(18, 11), pmf_t, e1_t, e3_t, max_k)
    exc_c0, _ = build_unsh_q(Fr(6, 5), pmf_t, e1_t, e3_t, max_k)
    e3_0_int = ceil_div(scale_s * e3_0.numerator, e3_0.denominator)

    # Step 3: 11-Endpoint Construction & Unified Monotonicity / Guardrail Checks
    (
        ep_names,
        l_vals,
        _m_brs,
        tab_int_prim,
        use_secant_p7_prim,
        sec_models_prim,
        min_margin_exact,
    ) = build_endpoints(
        sigma=sigma,
        e1_t=e1_t,
        e1_t_rem=e1_t_rem,
        t_items=t_items,
        exc_u=exc_u,
        exc_c1=exc_c1,
        exc_c0=exc_c0,
        max_k=max_k,
        k_sec=k_sec,
        a_m=a_m,
        b5_m=b5_m,
        scale_s=scale_s,
        use_secant=True,
    )

    tab_int_nosec: list[list[int]] | None = None
    use_secant_p7_nosec: list[bool] | None = None
    sec_models_nosec: list[SecantModel35UT | None] | None = None
    if with_ablation:
        (
            ep_names_ns,
            l_vals_ns,
            _m_brs_ns,
            tab_int_nosec,
            use_secant_p7_nosec,
            sec_models_nosec,
            _min_margin_ns,
        ) = build_endpoints(
            sigma=sigma,
            e1_t=e1_t,
            e1_t_rem=e1_t_rem,
            t_items=t_items,
            exc_u=exc_u,
            exc_c1=exc_c1,
            exc_c0=exc_c0,
            max_k=max_k,
            k_sec=k_sec,
            a_m=a_m,
            b5_m=b5_m,
            scale_s=scale_s,
            use_secant=False,
        )
        assert ep_names_ns == ep_names and l_vals_ns == l_vals

    l_num_den = [(lv.numerator, lv.denominator) for lv in l_vals]
    l_diff_den = [(lv.denominator - lv.numerator, lv.denominator) for lv in l_vals]

    # Step 4: Primes & Schedule Validation
    p_ext = sieve_primes_ge7(n_cut)
    head_cut_idx = bisect_right(p_ext, b_head)
    p_head = p_ext[:head_cut_idx]
    p_tail = p_ext[head_cut_idx:]
    assert len(p_head) > 0 and p_head[0] == 7

    head_sched_raw = cert["head_schedule"]
    if not isinstance(head_sched_raw, list):
        raise ValueError("head_schedule must be a list")
    sched: dict[int, Fr] = {}
    for row in head_sched_raw:
        if not isinstance(row, list) or len(row) != 3:
            raise ValueError("Each head_schedule entry must be [p, gn, gd]")
        p_val = require_int(row[0], "head_schedule.p")
        gn = require_int(row[1], "head_schedule.gn")
        gd = require_int(row[2], "head_schedule.gd")
        assert 0 < gd < gn < p_val * gd
        if p_val in sched:
            raise ValueError(f"Duplicate prime in head_schedule: {p_val}")
        sched[p_val] = Fr(gn, gd)
    assert len(sched) == len(p_head) and sorted(sched.keys()) == p_head

    # Initialize 2D DP & accumulators
    prob = [[0] * nr for _ in range(k_max_sf)]
    prob[0][0] = scale_s
    nz_r: list[list[int]] = [[] for _ in range(k_max_sf)]
    nz_r[0] = [0]

    m3 = scale_s
    m3_sf = scale_s
    ysf_p1_sq = (ysf_max + 1) ** 2
    four_r_max_sq = four_r_max ** 2

    # Score p == 7
    gam7 = sched[7]
    head_loss_prim, head_j_prim = score_p7_mode(
        gam=gam7,
        l_vals=l_vals,
        tab_ints=tab_int_prim,
        use_secant_p7=use_secant_p7_prim,
        sec_models=sec_models_prim,
        max_k=max_k,
        e3_0_int=e3_0_int,
        scale_s=scale_s,
        use_j1=True,
    )
    if with_ablation:
        assert tab_int_nosec is not None
        assert use_secant_p7_nosec is not None
        assert sec_models_nosec is not None
        head_loss_nosec, head_j_nosec = score_p7_mode(
            gam=gam7,
            l_vals=l_vals,
            tab_ints=tab_int_nosec,
            use_secant_p7=use_secant_p7_nosec,
            sec_models=sec_models_nosec,
            max_k=max_k,
            e3_0_int=e3_0_int,
            scale_s=scale_s,
            use_j1=True,
        )
        head_loss_noj1, head_j_noj1 = score_p7_mode(
            gam=gam7,
            l_vals=l_vals,
            tab_ints=tab_int_prim,
            use_secant_p7=use_secant_p7_prim,
            sec_models=sec_models_prim,
            max_k=max_k,
            e3_0_int=e3_0_int,
            scale_s=scale_s,
            use_j1=False,
        )
    else:
        head_loss_nosec = []
        head_j_nosec = 0
        head_loss_noj1 = []
        head_j_noj1 = 0

    r_mult_2 = r_mult[2]
    r_mult_3 = r_mult[3]
    r_mult_4 = r_mult[4]
    last_r = nr - 1
    last_k = k_max_sf - 1
    ysf_list = [1 << k for k in range(k_max_sf)]

    def transition_prime(p: int, gam: Fr) -> None:
        nonlocal prob, nz_r, m3, m3_sf

        e3_fac = Fr(1) + gam * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)
        m3 = -((-m3 * e3_fac.numerator) // e3_fac.denominator)
        sf_fac = Fr(1) + Fr(7) * gam / Fr(p)
        m3_sf = -((-m3_sf * sf_fac.numerator) // sf_fac.denominator)

        p0_fr = Fr(1) - gam / Fr(p)
        assert p0_fr > Fr(0)
        p1_fr = gam / Fr(p) - gam / Fr(p * p)
        a_lim = a_max_ext if p <= 20 else (10 if p <= 200 else (7 if p <= 2000 else 5))

        p0_n, p0_d = p0_fr.numerator, p0_fr.denominator
        q0_n = p0_d - p0_n
        p0_th = (p0_d - 1) // q0_n

        p1_n, p1_d = p1_fr.numerator, p1_fr.denominator
        p1_th = p1_d // p1_n

        rem_fr = gam / Fr(p ** a_lim)
        rm_n, rm_d = rem_fr.numerator, rem_fr.denominator
        rm_th = rm_d // rm_n

        new_prob = [[0] * nr for _ in range(k_max_sf)]

        if a_lim == 5:
            p2_fr = gam / Fr(p ** 2) - gam / Fr(p ** 3)
            p3_fr = gam / Fr(p ** 3) - gam / Fr(p ** 4)
            p4_fr = gam / Fr(p ** 4) - gam / Fr(p ** 5)
            p2_n, p2_d = p2_fr.numerator, p2_fr.denominator
            p3_n, p3_d = p3_fr.numerator, p3_fr.denominator
            p4_n, p4_d = p4_fr.numerator, p4_fr.denominator
            p2_th = p2_d // p2_n
            p3_th = p3_d // p3_n
            p4_th = p4_d // p4_n
            assert p2_th <= p3_th <= p4_th <= rm_th

            for k in range(k_max_sf):
                row = prob[k]
                nz_k = nz_r[k]
                if not nz_k:
                    continue
                out_same = new_prob[k]
                out_next = new_prob[k + 1 if k < last_k else last_k]
                rem_acc = 0
                for r_idx in nz_k:
                    pj = row[r_idx]
                    out_same[r_idx] += pj if pj <= p0_th else pj - (pj * q0_n) // p0_d
                    out_next[r_idx] += 1 if pj <= p1_th else -((-pj * p1_n) // p1_d)
                    if pj <= p2_th:
                        out_next[r_mult_2[r_idx]] += 1
                        out_next[r_mult_3[r_idx]] += 1
                        out_next[r_mult_4[r_idx]] += 1
                        rem_acc += 1
                    else:
                        out_next[r_mult_2[r_idx]] += -((-pj * p2_n) // p2_d)
                        if pj <= p3_th:
                            out_next[r_mult_3[r_idx]] += 1
                            out_next[r_mult_4[r_idx]] += 1
                            rem_acc += 1
                        else:
                            out_next[r_mult_3[r_idx]] += -((-pj * p3_n) // p3_d)
                            if pj <= p4_th:
                                out_next[r_mult_4[r_idx]] += 1
                                rem_acc += 1
                            else:
                                out_next[r_mult_4[r_idx]] += -((-pj * p4_n) // p4_d)
                                rem_acc += (
                                    1 if pj <= rm_th else -((-pj * rm_n) // rm_d)
                                )
                out_next[last_r] += rem_acc
        else:
            pa_nd = []
            for a in range(2, a_lim):
                pa_fr = gam / Fr(p ** a) - gam / Fr(p ** (a + 1))
                pa_nd.append((r_mult[a], pa_fr.numerator, pa_fr.denominator))
            for k in range(k_max_sf):
                row = prob[k]
                nz_k = nz_r[k]
                if not nz_k:
                    continue
                out_same = new_prob[k]
                out_next = new_prob[k + 1 if k < last_k else last_k]
                rem_acc = 0
                for r_idx in nz_k:
                    pj = row[r_idx]
                    out_same[r_idx] += -((-pj * p0_n) // p0_d)
                    out_next[r_idx] += -((-pj * p1_n) // p1_d)
                    for rm_a, pan, pad in pa_nd:
                        out_next[rm_a[r_idx]] += -((-pj * pan) // pad)
                    rem_acc += -((-pj * rm_n) // rm_d)
                out_next[last_r] += rem_acc

        prob = new_prob
        # Update nonzero column index lists (only needs refresh while growing)
        if p <= 2000:
            nz_r = [[j for j, val in enumerate(row) if val > 0] for row in prob]
        else:
            # Verify no new nonzero indices can appear after stabilization; still
            # refresh only if needed (e.g. first prime after 2000 or count change).
            for k in range(k_max_sf):
                row = prob[k]
                nz_k = nz_r[k]
                # Since p0_fr > 0, existing nonzero entries stay > 0; check if
                # any zero became nonzero only when len(nz_k) < nr.
                if len(nz_k) < nr:
                    new_nz = [j for j, val in enumerate(row) if val > 0]
                    if len(new_nz) != len(nz_k):
                        nz_r[k] = new_nz

    # Apply p == 7 transition
    transition_prime(7, gam7)

    # Head DP loop for 11 <= p <= B_head
    for p_idx in range(1, len(p_head)):
        p = p_head[p_idx]
        gam = sched[p]
        kp = Fr(p - 1) * (Fr(1) - Fr(1) / gam)
        kn, kd = kp.numerator, kp.denominator
        fac = gam / Fr(p - 1)
        fn, fd = fac.numerator, fac.denominator
        kn_p = kn * p
        four_kn = 4 * kn
        e3_kd2 = e3_0_int * kd * kd
        p27 = 27 * p

        bucket = [0] * (max_k + 2)
        sum_px_hi = 0
        w_hi_sum = 0
        jb_num_sum = 0

        # No-J1 extra accumulators (only populated when with_ablation)
        extra_b0_noj1 = 0
        extra_b1_noj1 = 0
        w_hi_sum_noj1 = 0
        jb_num_sum_noj1 = 0

        for k in range(k_max_sf):
            nz_k = nz_r[k]
            if not nz_k:
                continue
            row = prob[k]
            ysf = ysf_list[k]
            an = (p - 1) * (ysf - 1)
            four_an = 4 * an
            p_ysf = p * ysf
            # Monotone check: Wn >= 4*p for r_idx = 0 implies for all r_idx >= 0
            assert p_ysf * four_r[0] - four_an >= 4 * p

            ysf_kd = ysf * kd
            r_split = bisect_right(four_r, four_kn // ysf_kd)
            an_kd = an * kd

            if r_split == 0:
                # Entire row satisfies four_y * Kd > 4 * Kn (Y > Kp)
                sum_pj = 0
                sum_pj_fr = 0
                for r_idx in nz_k:
                    pj = row[r_idx]
                    sum_pj += pj
                    sum_pj_fr += pj * four_r[r_idx]
                jb_row = ysf_kd * sum_pj_fr - four_kn * sum_pj
                w_row = p_ysf * sum_pj_fr - four_an * sum_pj
                jb_num_sum += jb_row
                w_hi_sum += w_row
                if with_ablation:
                    if an_kd > kn_p:
                        jb_num_sum_noj1 += (an_kd - kn_p) * sum_pj
                        w_hi_sum_noj1 += w_row
                    else:
                        t_n_row = 4 * (kn_p - an_kd)
                        assert t_n_row >= 0
                        extra_b0_noj1 += kd * w_row - t_n_row * sum_pj
                        extra_b1_noj1 += t_n_row * sum_pj
            else:
                # Since A < Y always, existence of Y <= Kp guarantees A < Kp
                assert an_kd <= kn_p
                t_n = 4 * (kn_p - an_kd)
                den_hi = p27 * t_n * t_n

                # Find split inside nz_k
                nz_split = bisect_left(nz_k, r_split)

                # Cells with r_idx < r_split (Y <= Kp, t >= 1)
                for idx_i in range(nz_split):
                    r_idx = nz_k[idx_i]
                    pj = row[r_idx]
                    wn = p_ysf * four_r[r_idx] - four_an
                    t_d = kd * wn
                    assert t_n >= t_d
                    if t_n <= max_k * t_d:
                        k_int, rem_t = divmod(t_n, t_d)
                        bucket[k_int] += pj * (t_d - rem_t)
                        bucket[k_int + 1] += pj * rem_t
                    else:
                        ex_hi = -((-e3_kd2 * wn * wn * wn) // den_hi)
                        sum_px_hi += pj * ex_hi

                # Cells with r_idx >= r_split (Y > Kp)
                if nz_split < len(nz_k):
                    sum_pj = 0
                    sum_pj_fr = 0
                    for idx_i in range(nz_split, len(nz_k)):
                        r_idx = nz_k[idx_i]
                        pj = row[r_idx]
                        sum_pj += pj
                        sum_pj_fr += pj * four_r[r_idx]
                    jb_row = ysf_kd * sum_pj_fr - four_kn * sum_pj
                    w_row = p_ysf * sum_pj_fr - four_an * sum_pj
                    jb_num_sum += jb_row
                    w_hi_sum += w_row
                    if with_ablation:
                        extra_b0_noj1 += kd * w_row - t_n * sum_pj
                        extra_b1_noj1 += t_n * sum_pj

        nz_buckets = [(idx, wt) for idx, wt in enumerate(bucket) if wt]
        sum_px_lo_prim = [0] * 11
        for v in range(11):
            tv = tab_int_prim[v]
            acc_v = 0
            for idx, wt in nz_buckets:
                acc_v += wt * tv[idx]
            sum_px_lo_prim[v] = acc_v

        ov_m3_int = ceil_div(m3, ysf_p1_sq) + ceil_div(16 * m3, four_r_max_sq)

        den_4pkds = fd * 4 * p * kd * scale_s
        den_fds = fd * scale_s
        den_4ps = fd * 4 * p * scale_s
        den_4kd = fd * 4 * kd
        term_hi_common = ceil_div(fn * sum_px_hi, den_fds)

        j_inc_prim = ceil_div(fn * jb_num_sum, den_4kd) + ceil_div(fn * ov_m3_int, fd)
        head_j_prim += j_inc_prim
        for v in range(11):
            ld_m_ln, ld_v = l_diff_den[v]
            t1_v = tab_int_prim[v][1]
            head_loss_prim[v] += (
                ceil_div(fn * sum_px_lo_prim[v], den_4pkds)
                + term_hi_common
                + ceil_div(fn * w_hi_sum * t1_v, den_4ps)
                + ceil_div(fn * ld_m_ln * jb_num_sum, ld_v * den_4kd)
                + ceil_div(fn * (scale_s + t1_v) * ov_m3_int, den_fds)
            )

        if with_ablation:
            assert tab_int_nosec is not None
            head_j_nosec += j_inc_prim
            for v in range(11):
                ld_m_ln, ld_v = l_diff_den[v]
                tv_ns = tab_int_nosec[v]
                acc_ns = 0
                for idx, wt in nz_buckets:
                    acc_ns += wt * tv_ns[idx]
                t1_ns = tv_ns[1]
                head_loss_nosec[v] += (
                    ceil_div(fn * acc_ns, den_4pkds)
                    + term_hi_common
                    + ceil_div(fn * w_hi_sum * t1_ns, den_4ps)
                    + ceil_div(fn * ld_m_ln * jb_num_sum, ld_v * den_4kd)
                    + ceil_div(fn * (scale_s + t1_ns) * ov_m3_int, den_fds)
                )

            den_pkd = fd * p * kd
            head_j_noj1 += ceil_div(fn * jb_num_sum_noj1, den_pkd) + ceil_div(
                fn * m3, fd * ysf_p1_sq
            )
            for v in range(11):
                ld_m_ln, ld_v = l_diff_den[v]
                t0_v = tab_int_prim[v][0]
                t1_v = tab_int_prim[v][1]
                sum_lo_nj = sum_px_lo_prim[v] + extra_b0_noj1 * t0_v + extra_b1_noj1 * t1_v
                head_loss_noj1[v] += (
                    ceil_div(fn * sum_lo_nj, den_4pkds)
                    + term_hi_common
                    + ceil_div(fn * w_hi_sum_noj1 * t0_v, den_4ps)
                    + ceil_div(fn * ld_m_ln * jb_num_sum_noj1, ld_v * den_pkd)
                    + ceil_div(fn * (scale_s + t0_v) * ov_m3_int, den_fds)
                )

        # Transition M3, M3_sf, and prob through p
        # (Skip building next prob only after last prime in p_head; still update M3, M3_sf!)
        if p_idx + 1 < len(p_head):
            transition_prime(p, gam)
        else:
            e3_fac = Fr(1) + gam * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)
            m3 = ceil_div(m3 * e3_fac.numerator, e3_fac.denominator)
            sf_fac = Fr(1) + Fr(7) * gam / Fr(p)
            m3_sf = ceil_div(m3_sf * sf_fac.numerator, sf_fac.denominator)

    # Full-M3 Tail Loop: B_head < p <= N_cut
    tail_sf = 0
    tail_nsf = 0
    tail_hi_c = 0
    tail_hi_m3 = 0
    tail_j_base = 0

    c_sf_num = 32 * 10000
    c_sf_den = 27 * (a1_p ** 2)
    c_nsf_num = 32 * e3_0_int * 10000
    c_nsf_den = 27 * (a2_p ** 2) * scale_s
    c_hic_num = 128 * e3_0_int * 10000
    c_hic_den = 27 * (a3_p ** 2)
    c_him3_den = 27 * (a3_p ** 2) * scale_s

    for p in p_tail:
        pm1 = p - 1
        pm1_3 = pm1 * pm1 * pm1
        p3 = p * p * p
        tail_sf += -((-c_sf_num * m3_sf) // (c_sf_den * pm1_3))
        tail_nsf += -((-c_nsf_num * m3) // (c_nsf_den * pm1_3))
        tail_hi_c += -((-c_hic_num) // (c_hic_den * pm1_3))
        tail_hi_m3 += -((-c_hic_num * m3) // (c_him3_den * p3 * pm1_3))
        tail_j_base += -((-32 * m3) // (27 * pm1_3))
        m3 = -((-m3 * (pm1_3 + 2 * (7 * p * p - 2 * p + 1))) // pm1_3)
        m3_sf = -((-m3_sf * (p + 14)) // p)

    # Step 5: RS1962 Terminal Terms (p > N_cut = 2^24) & Output Totals
    assert m3_sf <= m3

    term_sf = ceil_div(
        32 * m3 * 37 * 2 * 40 * 10000,
        27 * (a1_p ** 2) * 10 * 24 * 3 * (n_cut ** 2),
    )
    term_nsf = ceil_div(
        32 * e3_0_int * m3 * 37 * 2 * 40 * 10000,
        27 * (a2_p ** 2) * 10 * 24 * 3 * (n_cut ** 2) * scale_s,
    )
    term_hi_m3 = ceil_div(
        128 * e3_0_int * m3 * 37 * 2 * 40 * 10000,
        27 * (a3_p ** 2) * 10 * 24 * 3 * (n_cut ** 5) * scale_s,
    )
    term_hi_c_fr = (
        Fr(16, 27)
        * Fr(4)
        * e3_0
        / ((Fr(a3_p, 100) ** 2) * Fr(n_cut - 1) * Fr(n_cut))
    )
    term_hi_c = ceil_div(scale_s * term_hi_c_fr.numerator, term_hi_c_fr.denominator)
    term_j_base = ceil_div(
        32 * m3 * 37 * 2 * 40,
        27 * 10 * 24 * 3 * (n_cut ** 2),
    )

    tail_tot = (
        tail_sf
        + tail_nsf
        + tail_hi_c
        + tail_hi_m3
        + term_sf
        + term_nsf
        + term_hi_c
        + term_hi_m3
    )

    def summarize_endpoints(head_loss_v: list[int]) -> tuple[list[int], int, int]:
        objs: list[int] = []
        worst_idx = 0
        worst_val = -1
        for v in range(11):
            ln_v, ld_v = l_num_den[v]
            obj_v = ceil_div(scale_s * ln_v, ld_v) + head_loss_v[v] + tail_tot
            objs.append(obj_v)
            if obj_v > worst_val:
                worst_val = obj_v
                worst_idx = v
        return objs, worst_idx, worst_val

    objs_prim, worst_idx_prim, worst_obj_prim = summarize_endpoints(head_loss_prim)
    j_base_prim = head_j_prim + tail_j_base + term_j_base

    endpoints_out: dict[str, dict[str, str]] = {}
    for v in range(11):
        endpoints_out[ep_names[v]] = {
            "OBJ_int": str(objs_prim[v]),
            "L_H": fmt_frac(l_vals[v]),
        }

    cert_out: dict[str, object] = {
        "type": cert_type,
        "base_primes": base_primes,
        "p0": p0,
        "sigma": fmt_frac(sigma),
        "n_endpoints_checked": 11,
        "OBJ_int": str(worst_obj_prim),
        "worst_vertex": ep_names[worst_idx_prim],
        "worst_L_H": fmt_frac(l_vals[worst_idx_prim]),
        "J_base_int": str(j_base_prim),
        "head_J_base": str(head_j_prim),
        "tail_J_base": str(tail_j_base),
        "term_J_base": str(term_j_base),
        "tail_tot": str(tail_tot),
        "tail_sf": str(tail_sf),
        "tail_nsf": str(tail_nsf),
        "tail_hi_c": str(tail_hi_c),
        "tail_hi_m3": str(tail_hi_m3),
        "term_sf": str(term_sf),
        "term_nsf": str(term_nsf),
        "term_hi_c": str(term_hi_c),
        "term_hi_m3": str(term_hi_m3),
        "M3_final": str(m3),
        "M3_sf_final": str(m3_sf),
        "min_M_minus_1mL_exact": fmt_frac(min_margin_exact),
        "NR": nr,
        "FOUR_R_MAX": four_r_max,
        "endpoints": endpoints_out,
    }

    receipt: dict[str, object] = {
        "schema": "erdos7_v11_sqfree_recip_receipt",
        "scale_S": str(scale_s),
        "certificates": {
            "V11_sqfree_recip_p7_003": cert_out,
        },
    }

    if with_ablation:
        _objs_ns, worst_idx_ns, worst_obj_ns = summarize_endpoints(head_loss_nosec)
        j_base_ns = head_j_nosec + tail_j_base + term_j_base
        receipt["ablation_no_secant"] = {
            "n_endpoints_checked": 11,
            "max_OBJ_int": str(worst_obj_ns),
            "worst_vertex": ep_names[worst_idx_ns],
            "worst_L_H": fmt_frac(l_vals[worst_idx_ns]),
            "J_base_int": str(j_base_ns),
            "M3_final": str(m3),
            "M3_sf_final": str(m3_sf),
        }

        _objs_nj, worst_idx_nj, worst_obj_nj = summarize_endpoints(head_loss_noj1)
        j_base_nj = head_j_noj1 + tail_j_base + term_j_base
        receipt["ablation_no_j1"] = {
            "n_endpoints_checked": 11,
            "max_OBJ_int": str(worst_obj_nj),
            "worst_vertex": ep_names[worst_idx_nj],
            "worst_L_H": fmt_frac(l_vals[worst_idx_nj]),
            "J_base_int": str(j_base_nj),
            "M3_final": str(m3),
            "M3_sf_final": str(m3_sf),
        }

    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact zero-float scale-10^30 V11 verifier (cert_v11_sqfree_recip)."
    )
    parser.add_argument(
        "--schedules",
        required=True,
        help="Path to schedules_v11.json",
    )
    parser.add_argument(
        "--out",
        default=None,
        help="Optional output path for pretty-printed JSON receipt (default: stdout)",
    )
    parser.add_argument(
        "--with-ablation",
        action="store_true",
        help="Also compute ablation_no_secant and ablation_no_j1",
    )
    args = parser.parse_args(argv)

    receipt = run_verification(
        schedules_path=args.schedules,
        with_ablation=args.with_ablation,
    )
    rendered = json.dumps(receipt, indent=2, allow_nan=False) + "\n"
    if args.out is not None:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(rendered)
    else:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
