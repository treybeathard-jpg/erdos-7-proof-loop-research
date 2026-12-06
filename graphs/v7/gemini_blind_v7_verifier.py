#!/usr/bin/env python3
"""
Independent, blind, 100% zero-float exact-arithmetic implementation of the V7
scale-10^30 specification (CLAIM_V7_BLIND.txt).

Strictly standard library only. Uses only exact Python int and fractions.Fraction.
No floating-point literals, no float(), no math module, and no sign comparisons
against S.
"""

import argparse
from bisect import bisect_left
from fractions import Fraction as Fr
import hashlib
import json
import os
import sys
import time


def ceil_div(n: int, d: int) -> int:
    if d <= 0:
        raise ValueError(f"ceil_div requires d > 0, got {d}")
    return -((-n) // d)


def int_gcd(a: int, b: int) -> int:
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def int_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return (a // int_gcd(a, b)) * b


def _reject_float(token: str):
    raise ValueError(f"Float literal rejected by strict integer JSON loader: {token!r}")


def _reject_constant(token: str):
    raise ValueError(f"Non-finite constant rejected by strict JSON loader: {token!r}")


def _no_dup_object_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        obj[k] = v
    return obj


def require_exact_int(val, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"Expected exact int for {name}, got {type(val).__name__}: {val!r}")
    return val


def load_strict_json(path: str):
    with open(path, "rb") as f:
        raw_bytes = f.read()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    text = raw_bytes.decode("utf-8")
    data = json.loads(
        text,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
        object_pairs_hook=_no_dup_object_pairs,
    )
    return data, sha256_hex


def build_grid(exact_up_to: int, max_val: int, ratio_num: int, ratio_den: int):
    assert exact_up_to >= 1 and max_val > exact_up_to and ratio_num > ratio_den > 0
    G = list(range(1, exact_up_to + 1))
    cur = exact_up_to
    while cur < max_val:
        nxt = ceil_div(cur * ratio_num, ratio_den)
        if nxt == cur:
            nxt += 1
        G.append(nxt)
        cur = nxt
    return G


def sieve_primes_odd_up_to(limit: int):
    """Exact Sieve of Eratosthenes returning all odd primes <= limit (using pure integer ops)."""
    if limit < 3:
        return []
    # Index i represents odd integer 2*i + 1, for i = 0 .. (limit - 1) // 2
    half = (limit - 1) // 2
    is_prime = bytearray(b"\x01") * (half + 1)
    is_prime[0] = 0  # 1 is not prime
    i = 1
    while True:
        p = 2 * i + 1
        p2 = p * p
        if p2 > limit:
            break
        if is_prime[i]:
            start = (p2 - 1) // 2
            step = p
            count = (half - start) // step + 1
            is_prime[start : half + 1 : step] = bytearray(count)
        i += 1
    primes = [2 * idx + 1 for idx, flag in enumerate(is_prime) if flag]
    return primes


def exact_exc_fixed(head_primes, max_k: int, c3_cap: Fr):
    """Helper 2A: exact zero-dropped-mass unshrunk exc[0..max_k+1], e1_tot, e3_tot."""
    pmf = {1: Fr(1)}
    e1_tot = Fr(1)
    e3_tot = Fr(1)
    for p in head_primes:
        cp = c3_cap if p == 3 else Fr(p - 1, p - 2)
        assert Fr(0) < cp <= Fr(p)
        e1_tot *= Fr(1) + cp / Fr(p - 1)
        e3_tot *= Fr(1) + cp * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)
        pp = {}
        rem = Fr(1)
        p_pow = p
        for a in range(max_k):
            tn = min(Fr(1), cp / Fr(p_pow))
            pp[1 + a] = rem - tn
            rem = tn
            p_pow *= p
        npmf = {}
        for v, pr in pmf.items():
            if pr == 0:
                continue
            for mu, mp in pp.items():
                nv = v * mu
                if nv <= max_k:
                    if mp != 0:
                        npmf[nv] = npmf.get(nv, Fr(0)) + pr * mp
        pmf = npmf

    exc = [Fr(0)] * (max_k + 2)
    below_m = Fr(0)
    below_w = Fr(0)
    exc[0] = e1_tot
    assert exc[0] >= 0
    for k in range(1, max_k + 2):
        pm = pmf.get(k - 1, Fr(0))
        below_m += pm
        below_w += Fr(k - 1) * pm
        val = e1_tot - Fr(k) + Fr(k) * below_m - below_w
        assert val >= 0
        exc[k] = val
    return exc, e1_tot, e3_tot


def max_L_subcase_exact(p1: int, p2: int, M3_s: Fr, q, vR, vB, y5_mode: str, w0: Fr):
    """Helper 2B: exact rational upper bound L_v and maximum coordinate coverage."""
    assert p1 == 11 and p2 == 13
    s = [Fr(1, 3), Fr(1, 9), Fr(1, 11)]
    c3 = Fr(1, 18) / M3_s
    pR = q[0] + q[1] + q[2]
    pB = q[3] + q[4]
    pair_s = {(0, 1): s[0] * s[1], (0, 2): s[0] * s[2], (1, 2): s[1] * s[2]}
    trip_s = s[0] * s[1] * s[2]
    base = (
        c3 * (s[0] + s[1] + s[2])
        + c3 * (pair_s[(0, 1)] + pair_s[(0, 2)] + pair_s[(1, 2)])
        + trip_s * (Fr(1) + max(pR, pB) + max(q) + c3)
    )

    if y5_mode == "B":
        assert w0 == 0
        cfgs = [(y5m, y5h, Fr(4, 15), Fr(1, 15)) for y5m in (3, 4) for y5h in range(5)]
    elif y5_mode == "R0":
        assert Fr(0) <= w0 <= Fr(4, 15)
        cfgs = [(0, y5h, w0, Fr(1, 15)) for y5h in range(5)]
    elif y5_mode == "UNSPLIT":
        assert w0 == 0
        cfgs = [(y5m, None, Fr(1, 3), Fr(0)) for y5m in range(5)]
    else:
        raise ValueError(f"Unknown y5_mode: {y5_mode!r}")

    best_L = None
    max_cov = Fr(0)
    base_cov0 = [vR[0], vR[0], vR[0], vB[0], vB[0]]
    base_cov1 = [vR[1], vR[1], vR[1], vB[1], vB[1]]
    base_cov2 = [vR[2], vR[2], vR[2], vB[2], vB[2]]

    for y5m, y5h, w_main, w_hi in cfgs:
        c0 = base_cov0[:]
        c0[y5m] += w_main
        if y5h is not None:
            c0[y5h] += w_hi
        for v in c0:
            assert v < Fr(1)
            if v > max_cov:
                max_cov = v
        om0 = [Fr(1) - v for v in c0]
        q_om0 = [q[i] * om0[i] for i in range(5)]
        d0 = pair_s[(1, 2)] * (
            q_om0[0] + q_om0[1] + q_om0[2] + q_om0[3] + q_om0[4]
            + max(q_om0[0] + q_om0[1] + q_om0[2], q_om0[3] + q_om0[4])
            + max(q_om0)
        )

        for y11 in range(5):
            c1 = base_cov1[:]
            c1[y11] += s[1]
            for v in c1:
                assert v < Fr(1)
                if v > max_cov:
                    max_cov = v
            om1 = [Fr(1) - v for v in c1]
            q_om1 = [q[i] * om1[i] for i in range(5)]
            d1 = pair_s[(0, 2)] * (
                q_om1[0] + q_om1[1] + q_om1[2] + q_om1[3] + q_om1[4]
                + max(q_om1[0] + q_om1[1] + q_om1[2], q_om1[3] + q_om1[4])
                + max(q_om1)
            )
            om01 = [om0[i] * om1[i] for i in range(5)]

            for y13 in range(5):
                c2 = base_cov2[:]
                c2[y13] += s[2]
                for v in c2:
                    assert v < Fr(1)
                    if v > max_cov:
                        max_cov = v
                om2 = [Fr(1) - v for v in c2]
                q_om2 = [q[i] * om2[i] for i in range(5)]
                d2 = pair_s[(0, 1)] * (
                    q_om2[0] + q_om2[1] + q_om2[2] + q_om2[3] + q_om2[4]
                    + max(q_om2[0] + q_om2[1] + q_om2[2], q_om2[3] + q_om2[4])
                    + max(q_om2)
                )

                v12 = Fr(0)
                for i in range(5):
                    v12 += q[i] * (Fr(1) - om01[i] * om2[i])
                tot = v12 + d0 + d1 + d2 + base
                if best_L is None or tot > best_L:
                    best_L = tot

    return best_L, max_cov


def make_atoms_table(max_k: int):
    atoms = {}
    for p in (5, 11, 13):
        cp = Fr(p - 1, p - 2)
        p_pow = p
        lst = []
        for b in range(1, max_k):
            nxt = p_pow * p
            lst.append((1 + b, cp / Fr(p_pow) - cp / Fr(nxt)))
            p_pow = nxt
        atoms[p] = lst
    return atoms


def make_d12_cache(atoms, max_k: int):
    cache = {}
    c11 = Fr(10, 9)
    c13 = Fr(12, 11)
    a11 = atoms[11]
    a13 = atoms[13]

    def get_d12(v11: Fr, v13: Fr):
        key = (v11, v13)
        if key in cache:
            return cache[key]
        w0_11 = Fr(1) - c11 / Fr(11) - v11
        w0_13 = Fr(1) - c13 / Fr(13) - v13
        assert w0_11 > 0 and w0_13 > 0
        d11 = [(1, w0_11)] + a11
        d13 = [(1, w0_13)] + a13
        conv = {}
        for m11, p11 in d11:
            for m13, p13 in d13:
                m = m11 * m13
                if m > max_k:
                    break
                conv[m] = conv.get(m, Fr(0)) + p11 * p13
        cache[key] = conv
        return conv

    return get_d12


def exact_exc_cell45_livebox(
    M3_s: Fr, q, vR, vB, w0: Fr, max_k: int, e3_0: Fr, L_v: Fr, atoms, get_d12
):
    """Helper 2C: exact closed-form M_br0, E1_br0, E3_br0, and zero-dropped-mass exc[0..max_k+1]."""
    qR = q[0] + q[1] + q[2]
    qRcut = q[1] + q[2]
    qB = q[3] + q[4]
    qmax = max(q)
    c3_cap = Fr(1) / M3_s
    p_hi5 = Fr(4, 15)

    assert sum(q) == Fr(1)
    assert qR > qRcut > qmax > c3_cap / Fr(27)
    assert qB > qmax > c3_cap / Fr(27)
    assert Fr(0) <= w0 <= Fr(4, 15)

    tR_cut = Fr(1) - vR[0] - w0
    tR_top = Fr(1) - vR[0]
    tB_top = Fr(1) - vB[0]
    assert tR_cut > p_hi5 and tB_top > p_hi5

    len_A = min(tR_cut, tB_top)
    len_B = max(Fr(0), min(tR_top, tB_top) - tR_cut)
    len_C = max(Fr(0), tR_cut - tB_top)
    len_D = max(Fr(0), tR_top - max(tB_top, tR_cut))
    len_E = max(Fr(0), tB_top - tR_top)

    assert len_A >= p_hi5
    assert len_A + len_C == tR_cut
    assert len_B + len_D == w0
    assert len_A + len_B + len_E == tB_top

    M_br0 = (
        (qR * tR_top - q[0] * w0) * (Fr(1) - vR[1]) * (Fr(1) - vR[2])
        + qB * tB_top * (Fr(1) - vB[1]) * (Fr(1) - vB[2])
    )

    def phi1(qb: Fr) -> Fr:
        return Fr(2) * qb + min(qb, qmax) + c3_cap / Fr(18)

    def pair1(qa: Fr, qb: Fr) -> Fr:
        return phi1(max(qa, qb)) + min(qa, qb)

    c11 = Fr(10, 9)
    c13 = Fr(12, 11)
    e12_R = (c11 - vR[1]) * (c13 - vR[2])
    e12_B = (c11 - vB[1]) * (c13 - vB[2])
    e12_RB = (c11 - max(vR[1], vB[1])) * (c13 - max(vR[2], vB[2]))
    e12_Ro = e12_R - e12_RB
    e12_Bo = e12_B - e12_RB

    E1_br0 = (
        (len_A + Fr(1, 3)) * (e12_RB * pair1(qR, qB) + e12_Ro * phi1(qR) + e12_Bo * phi1(qB))
        + len_B * (e12_RB * pair1(qRcut, qB) + e12_Ro * phi1(qRcut) + e12_Bo * phi1(qB))
        + len_C * e12_R * phi1(qR)
        + len_D * e12_R * phi1(qRcut)
        + len_E * e12_B * phi1(qB)
    )

    def e3_jump(p: int) -> Fr:
        return Fr(p - 1, p - 2) * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)

    def e3_p(p: int, t_p: Fr) -> Fr:
        return t_p + e3_jump(p)

    def phi3(qb: Fr) -> Fr:
        return Fr(8) * qb + Fr(19) * min(qb, qmax) + c3_cap * Fr(101, 36)

    def pair3(qa: Fr, qb: Fr) -> Fr:
        return phi3(max(qa, qb)) + min(qa, qb)

    e3_12_R = e3_p(11, Fr(1) - vR[1]) * e3_p(13, Fr(1) - vR[2])
    e3_12_B = e3_p(11, Fr(1) - vB[1]) * e3_p(13, Fr(1) - vB[2])
    e3_12_RB = e3_p(11, Fr(1) - max(vR[1], vB[1])) * e3_p(13, Fr(1) - max(vR[2], vB[2]))
    e3_5_A = len_A + e3_jump(5)
    assert e3_jump(5) == Fr(83, 24)

    E3_br0 = (
        e3_5_A
        * (
            e3_12_RB * pair3(qR, qB)
            + (e3_12_R - e3_12_RB) * phi3(qR)
            + (e3_12_B - e3_12_RB) * phi3(qB)
        )
        + len_B
        * (
            e3_12_RB * pair3(qRcut, qB)
            + (e3_12_R - e3_12_RB) * phi3(qRcut)
            + (e3_12_B - e3_12_RB) * phi3(qB)
        )
        + len_C * e3_12_R * phi3(qR)
        + len_D * e3_12_R * phi3(qRcut)
        + len_E * e3_12_B * phi3(qB)
    )
    assert E3_br0 <= e3_0
    margin = M_br0 - (Fr(1) - L_v)
    assert margin >= 0

    d12_R = get_d12(vR[1], vR[2])
    d12_B = get_d12(vB[1], vB[2])
    d12_RB = get_d12(max(vR[1], vB[1]), max(vR[2], vB[2]))
    d5_A = [(1, len_A - Fr(4, 15))] + atoms[5]

    # Accumulate linear weights per base multiplier m <= max_k (algebraically exact over Q).
    wt_pair_RB = {}
    wt_phi_R = {}
    wt_phi_B = {}
    wt_pair_RcB = {}
    wt_phi_Rc = {}

    all_m12 = set(d12_R.keys()) | set(d12_B.keys()) | set(d12_RB.keys())
    for m12 in all_m12:
        wR12 = d12_R.get(m12, Fr(0))
        wB12 = d12_B.get(m12, Fr(0))
        wRB12 = d12_RB.get(m12, Fr(0))
        wRo = wR12 - wRB12
        wBo = wB12 - wRB12
        assert wRo >= 0 and wBo >= 0

        # Zone A
        for m5, p5 in d5_A:
            m = m12 * m5
            if m > max_k:
                break
            if p5 > 0:
                if wRB12 > 0:
                    wt_pair_RB[m] = wt_pair_RB.get(m, Fr(0)) + p5 * wRB12
                if wRo > 0:
                    wt_phi_R[m] = wt_phi_R.get(m, Fr(0)) + p5 * wRo
                if wBo > 0:
                    wt_phi_B[m] = wt_phi_B.get(m, Fr(0)) + p5 * wBo

        # Zone B
        if len_B > 0:
            if wRB12 > 0:
                wt_pair_RcB[m12] = wt_pair_RcB.get(m12, Fr(0)) + len_B * wRB12
            if wRo > 0:
                wt_phi_Rc[m12] = wt_phi_Rc.get(m12, Fr(0)) + len_B * wRo
            if wBo > 0:
                wt_phi_B[m12] = wt_phi_B.get(m12, Fr(0)) + len_B * wBo

        # Zone C
        if len_C > 0 and wR12 > 0:
            wt_phi_R[m12] = wt_phi_R.get(m12, Fr(0)) + len_C * wR12

        # Zone D
        if len_D > 0 and wR12 > 0:
            wt_phi_Rc[m12] = wt_phi_Rc.get(m12, Fr(0)) + len_D * wR12

        # Zone E
        if len_E > 0 and wB12 > 0:
            wt_phi_B[m12] = wt_phi_B.get(m12, Fr(0)) + len_E * wB12

    pmf = {}

    def add_phi(m: int, wt: Fr, qb: Fr):
        if wt <= 0:
            return
        if 2 * m <= max_k and qb > qmax:
            pmf[2 * m] = pmf.get(2 * m, Fr(0)) + wt * (qb - qmax)
        hi = qmax
        a = 2
        p3 = 27
        while (1 + a) * m <= max_k:
            lo = c3_cap / Fr(p3)
            if hi > lo:
                idx = (1 + a) * m
                pmf[idx] = pmf.get(idx, Fr(0)) + wt * (hi - lo)
                hi = lo
            a += 1
            p3 *= 3

    def add_pair(m: int, wt: Fr, qa: Fr, qb: Fr):
        if wt <= 0:
            return
        q_big = qa if qa >= qb else qb
        q_sm = qb if qa >= qb else qa
        add_phi(m, wt, q_big)
        if m <= max_k and q_sm > 0:
            pmf[m] = pmf.get(m, Fr(0)) + wt * q_sm

    for m, wt in wt_pair_RB.items():
        add_pair(m, wt, qR, qB)
    for m, wt in wt_phi_R.items():
        add_phi(m, wt, qR)
    for m, wt in wt_phi_B.items():
        add_phi(m, wt, qB)
    for m, wt in wt_pair_RcB.items():
        add_pair(m, wt, qRcut, qB)
    for m, wt in wt_phi_Rc.items():
        add_phi(m, wt, qRcut)

    exc = [Fr(0)] * (max_k + 2)
    below_m = Fr(0)
    below_w = Fr(0)
    exc[0] = E1_br0
    assert exc[0] >= 0
    for k in range(1, max_k + 2):
        pm = pmf.get(k - 1, Fr(0))
        below_m += pm
        below_w += Fr(k - 1) * pm
        val = E1_br0 - Fr(k) * M_br0 + Fr(k) * below_m - below_w
        assert val >= 0
        exc[k] = val

    return exc, M_br0, E1_br0, E3_br0, margin


def gridQ(tlen: Fr, p: int, cp: Fr, n_exps: int, qmax=None):
    if qmax is not None:
        assert p == 3
        rs = [tlen, min(tlen, qmax)] + [
            min(qmax, cp / Fr(3 ** a)) for a in range(3, n_exps + 1)
        ]
    else:
        rs = [min(tlen, cp / Fr(p ** e)) for e in range(1, n_exps + 1)]
    pts = sorted(set([Fr(0), tlen] + [r for r in rs if Fr(0) < r < tlen]))
    ws = []
    ls = []
    half = Fr(1, 2)
    for k in range(len(pts) - 1):
        w = pts[k + 1] - pts[k]
        assert w > 0
        mid = (pts[k] + pts[k + 1]) * half
        lv = sum(1 for r in rs if mid <= r)
        ws.append(w)
        ls.append(lv)
    return tuple(ws), tuple(ls)


def bslQ_exact_int(w3, l3, w5, l5, w11, l11, w13, l13, t_fr: Fr, cutoffs):
    """
    Exact rational 4D box slope integral computed over exact scaled integers.
    Returns (base: Fr, S_flat: list[int], DEN: int) such that for all
    a in 1..A_M, b5 in 0..B5_M, b11 in 0..B11_M, b13 in 0..B13_M:
        S[a][b5][b11][b13] == Fr(S_flat[idx], DEN) identically.
    """
    A_M, B5_M, B11_M, B13_M = cutoffs

    D3 = 1
    for x in w3:
        D3 = int_lcm(D3, x.denominator)
    W3 = [x.numerator * (D3 // x.denominator) for x in w3]

    D5 = 1
    for x in w5:
        D5 = int_lcm(D5, x.denominator)
    W5 = [x.numerator * (D5 // x.denominator) for x in w5]

    D11 = 1
    for x in w11:
        D11 = int_lcm(D11, x.denominator)
    W11 = [x.numerator * (D11 // x.denominator) for x in w11]

    D13 = 1
    for x in w13:
        D13 = int_lcm(D13, x.denominator)
    W13 = [x.numerator * (D13 // x.denominator) for x in w13]

    Kn = t_fr.numerator
    Kd = t_fr.denominator

    W3_sum = sum(W3)
    base_int = 0
    L_M = 1
    for i5, lv5 in enumerate(l5):
        w5_v = W5[i5]
        f5 = 1 + lv5
        for i11, lv11 in enumerate(l11):
            w511 = w5_v * W11[i11]
            f511 = f5 * (1 + lv11)
            for i13, lv13 in enumerate(l13):
                A0 = f511 * (1 + lv13)
                b0_num = A0 * Kd - Kn
                if b0_num > 0:
                    base_int += w511 * W13[i13] * b0_num
                elif b0_num < 0:
                    for lv3 in l3:
                        M = lv3 * A0
                        if (A0 + M) * Kd > Kn:
                            L_M = int_lcm(L_M, M)

    D_prod = D3 * D5 * D11 * D13
    base = Fr(W3_sum * base_int, D_prod * Kd)

    S13 = B13_M + 1
    S11 = (B11_M + 1) * S13
    S5 = (B5_M + 1) * S11
    H = [0] * ((A_M + 1) * S5)
    full_slope = Kd * L_M

    for i3, lv3 in enumerate(l3):
        assert 1 <= lv3 <= A_M
        w3_v = W3[i3]
        off3 = lv3 * S5
        for i5, lv5 in enumerate(l5):
            assert 0 <= lv5 <= B5_M
            w35 = w3_v * W5[i5]
            off5 = off3 + lv5 * S11
            f5 = 1 + lv5
            for i11, lv11 in enumerate(l11):
                assert 0 <= lv11 <= B11_M
                w3511 = w35 * W11[i11]
                off11 = off5 + lv11 * S13
                f511 = f5 * (1 + lv11)
                for i13, lv13 in enumerate(l13):
                    assert 0 <= lv13 <= B13_M
                    A0 = f511 * (1 + lv13)
                    M = lv3 * A0
                    assert M >= 1
                    if A0 * Kd >= Kn:
                        slope_scaled = full_slope
                    else:
                        bM_num = (A0 + M) * Kd - Kn
                        if bM_num <= 0:
                            continue
                        slope_scaled = bM_num * (L_M // M)
                    H[off11 + lv13] += w3511 * W13[i13] * slope_scaled

    # 4D suffix sum in place over a in 1..A_M, b5 in 0..B5_M, b11 in 0..B11_M, b13 in 0..B13_M
    for a in range(A_M - 1, 0, -1):
        base_a = a * S5
        next_a = base_a + S5
        for idx in range(S5):
            H[base_a + idx] += H[next_a + idx]

    for a in range(1, A_M + 1):
        base_a = a * S5
        for b5 in range(B5_M - 1, -1, -1):
            base_5 = base_a + b5 * S11
            next_5 = base_5 + S11
            for idx in range(S11):
                H[base_5 + idx] += H[next_5 + idx]

    for a in range(1, A_M + 1):
        base_a = a * S5
        for b5 in range(B5_M + 1):
            base_5 = base_a + b5 * S11
            for b11 in range(B11_M - 1, -1, -1):
                base_11 = base_5 + b11 * S13
                next_11 = base_11 + S13
                for b13 in range(S13):
                    H[base_11 + b13] += H[next_11 + b13]

    for a in range(1, A_M + 1):
        base_a = a * S5
        for b5 in range(B5_M + 1):
            base_5 = base_a + b5 * S11
            for b11 in range(B11_M + 1):
                base_11 = base_5 + b11 * S13
                for b13 in range(B13_M - 1, -1, -1):
                    H[base_11 + b13] += H[base_11 + b13 + 1]

    DEN = D_prod * Kd * L_M
    return base, H, DEN


def bslQ_naive_fraction(w3, l3, w5, l5, w11, l11, w13, l13, t_fr: Fr, cutoffs):
    """Direct Fraction reference implementation for cross-checking bslQ_exact_int."""
    A_M, B5_M, B11_M, B13_M = cutoffs
    base = Fr(0)
    H = [
        [[[Fr(0) for _ in range(B13_M + 1)] for _ in range(B11_M + 1)] for _ in range(B5_M + 1)]
        for _ in range(A_M + 1)
    ]
    for i3, lv3 in enumerate(l3):
        for i5, lv5 in enumerate(l5):
            for i11, lv11 in enumerate(l11):
                for i13, lv13 in enumerate(l13):
                    wt = w3[i3] * w5[i5] * w11[i11] * w13[i13]
                    A0 = Fr((1 + lv5) * (1 + lv11) * (1 + lv13))
                    M = Fr(lv3) * A0
                    assert M >= 1
                    b0 = max(Fr(0), A0 - t_fr)
                    bM = max(Fr(0), A0 + M - t_fr)
                    base += wt * b0
                    H[lv3][lv5][lv11][lv13] += wt * (bM - b0) / M

    for a in range(A_M - 1, 0, -1):
        for b5 in range(B5_M + 1):
            for b11 in range(B11_M + 1):
                for b13 in range(B13_M + 1):
                    H[a][b5][b11][b13] += H[a + 1][b5][b11][b13]
    for a in range(1, A_M + 1):
        for b5 in range(B5_M - 1, -1, -1):
            for b11 in range(B11_M + 1):
                for b13 in range(B13_M + 1):
                    H[a][b5][b11][b13] += H[a][b5 + 1][b11][b13]
    for a in range(1, A_M + 1):
        for b5 in range(B5_M + 1):
            for b11 in range(B11_M - 1, -1, -1):
                for b13 in range(B13_M + 1):
                    H[a][b5][b11][b13] += H[a][b5][b11 + 1][b13]
    for a in range(1, A_M + 1):
        for b5 in range(B5_M + 1):
            for b11 in range(B11_M + 1):
                for b13 in range(B13_M - 1, -1, -1):
                    H[a][b5][b11][b13] += H[a][b5][b11][b13 + 1]
    return base, H


class SecantStage7Engine:
    """Helper 2D with exact rational memoization of bslQ."""

    def __init__(self, cutoffs):
        self.cutoffs = tuple(cutoffs)
        A_M, B5_M, B11_M, B13_M = self.cutoffs
        self.S13 = B13_M + 1
        self.S11 = (B11_M + 1) * self.S13
        self.S5 = (B5_M + 1) * self.S11
        self.N_total = (A_M + 1) * self.S5
        self.TAIL_UNIF_Q = (
            Fr(2, 3 ** A_M) * Fr(4, 3) * Fr(10, 9) * Fr(12, 11)
            + Fr(8, 3) * Fr(1, 3 * (5 ** B5_M)) * Fr(10, 9) * Fr(12, 11)
            + Fr(8, 3) * Fr(1, 9 * (11 ** B11_M)) * Fr(4, 3) * Fr(12, 11)
            + Fr(8, 3) * Fr(1, 11 * (13 ** B13_M)) * Fr(4, 3) * Fr(10, 9)
        )
        self._grid_cache = {}
        self._bsl_cache = {}

    def _get_grid(self, tlen: Fr, p: int, cp: Fr, n_exps: int, qmax=None):
        key = (tlen, p, cp, n_exps, qmax)
        res = self._grid_cache.get(key)
        if res is None:
            res = gridQ(tlen, p, cp, n_exps, qmax)
            self._grid_cache[key] = res
        return res

    def _get_bsl(self, g3, g5, g11, g13, t_fr: Fr):
        key = (g3, g5, g11, g13, t_fr)
        res = self._bsl_cache.get(key)
        if res is None:
            res = bslQ_exact_int(
                g3[0], g3[1], g5[0], g5[1], g11[0], g11[1], g13[0], g13[1], t_fr, self.cutoffs
            )
            self._bsl_cache[key] = res
        return res

    def eval_secant(self, M3_s: Fr, q, vR, vB, w0: Fr, t_fr: Fr) -> Fr:
        A_M, B5_M, B11_M, B13_M = self.cutoffs
        qR = q[0] + q[1] + q[2]
        qRcut = q[1] + q[2]
        qB = q[3] + q[4]
        qmax = max(q)
        c3_cap = Fr(1) / M3_s

        g3_R = self._get_grid(qR, 3, c3_cap, A_M, qmax)
        g5_R = self._get_grid(Fr(1) - vR[0] - w0, 5, Fr(4, 3), B5_M, None)
        g11_R = self._get_grid(Fr(1) - vR[1], 11, Fr(10, 9), B11_M, None)
        g13_R = self._get_grid(Fr(1) - vR[2], 13, Fr(12, 11), B13_M, None)
        bR, SR, DEN_R = self._get_bsl(g3_R, g5_R, g11_R, g13_R, t_fr)

        g3_B = self._get_grid(qB, 3, c3_cap, A_M, qmax)
        g5_B = self._get_grid(Fr(1) - vB[0], 5, Fr(4, 3), B5_M, None)
        g11_B = self._get_grid(Fr(1) - vB[1], 11, Fr(10, 9), B11_M, None)
        g13_B = self._get_grid(Fr(1) - vB[2], 13, Fr(12, 11), B13_M, None)
        bB, SB, DEN_B = self._get_bsl(g3_B, g5_B, g11_B, g13_B, t_fr)

        if w0 > 0:
            g3_Rc = self._get_grid(qRcut, 3, c3_cap, A_M, qmax)
            g5_Rc = ((w0,), (0,))
            bRc, SRc, DEN_Rc = self._get_bsl(g3_Rc, g5_Rc, g11_R, g13_R, t_fr)
            bR = bR + bRc
            g = int_gcd(DEN_R, DEN_Rc)
            mR = DEN_Rc // g
            mRc = DEN_R // g
            DEN_R_new = (DEN_R // g) * DEN_Rc
            SR_comb = [0] * self.N_total
            for idx in range(self.S5, self.N_total):
                SR_comb[idx] = SR[idx] * mR + SRc[idx] * mRc
            SR = SR_comb
            DEN_R = DEN_R_new

        g = int_gcd(DEN_R, DEN_B)
        mR = DEN_B // g
        mB = DEN_R // g
        DEN_comb = (DEN_R // g) * DEN_B
        s_max_int = 0
        for idx in range(self.S5, self.N_total):
            v1 = SR[idx] * mR
            v2 = SB[idx] * mB
            s_max_int += v1 if v1 >= v2 else v2

        return bR + bB + self.TAIL_UNIF_Q + Fr(s_max_int, DEN_comb)

    def verify_against_naive(self, M3_s: Fr, q, vR, vB, w0: Fr, t_fr: Fr):
        """Assert bit-for-bit equality between fast integer bslQ and naive Fraction bslQ."""
        A_M, B5_M, B11_M, B13_M = self.cutoffs
        qR = q[0] + q[1] + q[2]
        qRcut = q[1] + q[2]
        qB = q[3] + q[4]
        qmax = max(q)
        c3_cap = Fr(1) / M3_s

        g3_R = gridQ(qR, 3, c3_cap, A_M, qmax)
        g5_R = gridQ(Fr(1) - vR[0] - w0, 5, Fr(4, 3), B5_M, None)
        g11_R = gridQ(Fr(1) - vR[1], 11, Fr(10, 9), B11_M, None)
        g13_R = gridQ(Fr(1) - vR[2], 13, Fr(12, 11), B13_M, None)
        bR_n, SR_n = bslQ_naive_fraction(
            g3_R[0], g3_R[1], g5_R[0], g5_R[1], g11_R[0], g11_R[1], g13_R[0], g13_R[1], t_fr, self.cutoffs
        )

        g3_B = gridQ(qB, 3, c3_cap, A_M, qmax)
        g5_B = gridQ(Fr(1) - vB[0], 5, Fr(4, 3), B5_M, None)
        g11_B = gridQ(Fr(1) - vB[1], 11, Fr(10, 9), B11_M, None)
        g13_B = gridQ(Fr(1) - vB[2], 13, Fr(12, 11), B13_M, None)
        bB_n, SB_n = bslQ_naive_fraction(
            g3_B[0], g3_B[1], g5_B[0], g5_B[1], g11_B[0], g11_B[1], g13_B[0], g13_B[1], t_fr, self.cutoffs
        )

        if w0 > 0:
            g3_Rc = gridQ(qRcut, 3, c3_cap, A_M, qmax)
            bRc_n, SRc_n = bslQ_naive_fraction(
                g3_Rc[0], g3_Rc[1], (w0,), (0,), g11_R[0], g11_R[1], g13_R[0], g13_R[1], t_fr, self.cutoffs
            )
            bR_n += bRc_n
            for a in range(1, A_M + 1):
                for b5 in range(B5_M + 1):
                    for b11 in range(B11_M + 1):
                        for b13 in range(B13_M + 1):
                            SR_n[a][b5][b11][b13] += SRc_n[a][b5][b11][b13]

        s_max_n = Fr(0)
        for a in range(1, A_M + 1):
            for b5 in range(B5_M + 1):
                for b11 in range(B11_M + 1):
                    for b13 in range(B13_M + 1):
                        s_max_n += max(SR_n[a][b5][b11][b13], SB_n[a][b5][b11][b13])
        ref_val = bR_n + bB_n + self.TAIL_UNIF_Q + s_max_n
        fast_val = self.eval_secant(M3_s, q, vR, vB, w0, t_fr)
        assert fast_val == ref_val, f"Secant mismatch: fast={fast_val} vs ref={ref_val}"


def fmt_fr(x: Fr) -> str:
    return f"{x.numerator}/{x.denominator}"


def run_verification(schedule_path: str, output_path: str, with_ablations: bool = True):
    t0_ns = time.perf_counter_ns()

    data, input_sha256 = load_strict_json(schedule_path)

    # Validate top-level schema
    assert data["schema"] == "erdos7_v7_tau3_schedules"
    S = require_exact_int(data["scale_S"], "scale_S")
    assert S == 10 ** 30
    B_head = require_exact_int(data["B_head"], "B_head")
    assert B_head == 60000
    N_cut = require_exact_int(data["N_cut"], "N_cut")
    N_cut_exp = require_exact_int(data["N_cut_exp"], "N_cut_exp")
    th_list = data["theta"]
    assert isinstance(th_list, list) and len(th_list) == 2
    th_n = require_exact_int(th_list[0], "theta[0]")
    th_d = require_exact_int(th_list[1], "theta[1]")
    max_k = require_exact_int(data["max_k"], "max_k")
    secant_cutoffs = [require_exact_int(x, "secant_cutoffs[i]") for x in data["secant_cutoffs"]]
    assert secant_cutoffs == [16, 10, 6, 6]

    gs = data["grid_spec"]
    exact_up_to = require_exact_int(gs["exact_up_to"], "grid_spec.exact_up_to")
    max_val = require_exact_int(gs["max_val"], "grid_spec.max_val")
    ratio_num = require_exact_int(gs["ratio_num"], "grid_spec.ratio_num")
    ratio_den = require_exact_int(gs["ratio_den"], "grid_spec.ratio_den")

    certs = data["certificates"]
    assert isinstance(certs, dict) and list(certs.keys()) == ["V7_TAU3_35_11_13"]
    cert = certs["V7_TAU3_35_11_13"]
    assert cert["type"] == "secant7_cell45_livebox"
    head_primes = [require_exact_int(p, "head_primes[i]") for p in cert["head_primes"]]
    assert head_primes == [3, 5, 11, 13]
    raw_sched = cert["head_schedule"]
    assert isinstance(raw_sched, list)

    # Build grid G
    G = build_grid(exact_up_to, max_val, ratio_num, ratio_den)
    R = len(G)
    g_max = G[-1]

    # Step 1: Structural & RS1962 Assertions
    assert N_cut == (1 << N_cut_exp) and N_cut_exp == 24 and 0 < th_n < th_d
    assert g_max > B_head
    assert 10 * (3520 ** 64) <= 37 * (3449 ** 64)
    assert 10 * 2 * (7 * N_cut * N_cut - 2 * N_cut + 1) * N_cut <= 142 * ((N_cut - 1) ** 3)
    s_bud = [Fr(1, 3), Fr(1, 9), Fr(1, 11)]
    for l_idx in range(3):
        others = [j for j in range(3) if j != l_idx]
        o0, o1 = others[0], others[1]
        assert (Fr(1) - Fr(2) * s_bud[o0]) * (Fr(1) - Fr(2) * s_bud[o1]) > Fr(3) * s_bud[o0] * s_bud[o1]

    # Step 2: Unshrunk exact_exc_fixed instances
    _, _, e3_0 = exact_exc_fixed(head_primes, max_k, Fr(2, 1))
    e3_0_int = ceil_div(S * e3_0.numerator, e3_0.denominator)

    exc_c1_fr, _, e3_c1 = exact_exc_fixed(head_primes, max_k, Fr(18, 11))
    assert e3_c1 <= e3_0

    exc_c0_fr, _, e3_c0 = exact_exc_fixed(head_primes, max_k, Fr(6, 5))
    assert e3_c0 <= e3_0

    sum_s = s_bud[0] + s_bud[1] + s_bud[2]
    non3 = (
        s_bud[0] * s_bud[1]
        + s_bud[0] * s_bud[2]
        + s_bud[1] * s_bud[2]
        + s_bud[0] * s_bud[1] * s_bud[2]
    )
    L_c1 = Fr(9, 11) * sum_s + Fr(20, 11) * non3
    L_c0 = Fr(3, 5) * sum_s + Fr(8, 5) * non3
    assert L_c1 == Fr(637, 1089)
    assert L_c0 == Fr(223, 495)

    # Step 3: Endpoint Registration
    verts_s_3 = [
        ("v_B", Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9))),
        ("v_R", Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9))),
        ("v_none", Fr(5, 9), (Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5))),
    ]
    verts_s_4 = [
        ("v_B", Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9))),
        ("v_R_other", Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9))),
        ("v_R_0", Fr(1, 2), (Fr(1, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9))),
        ("v_none", Fr(5, 9), (Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5))),
    ]
    corners = [(c0, c1, c2) for c0 in range(3) for c1 in range(3) for c2 in range(3)]

    atoms = make_atoms_table(max_k)
    get_d12 = make_d12_cache(atoms, max_k)

    # Cache exact_exc_cell45_livebox by exact box tuple (M3_s, q, vR, vB, w0)
    # Note: M_br0 >= 1 - L_v is still checked per endpoint against that endpoint's L_v!
    livebox_exc_cache = {}

    def get_livebox_exc(M3_s, q, vR, vB, w0, L_v):
        key = (M3_s, q, vR, vB, w0)
        cached = livebox_exc_cache.get(key)
        if cached is None:
            exc_fr, M_br0, E1_br0, E3_br0, _ = exact_exc_cell45_livebox(
                M3_s, q, vR, vB, w0, max_k, e3_0, L_v, atoms, get_d12
            )
            exc_i = tuple(ceil_div(S * x.numerator, x.denominator) for x in exc_fr)
            cached = (exc_i, M_br0, E1_br0, E3_br0)
            livebox_exc_cache[key] = cached
        exc_i, M_br0, E1_br0, E3_br0 = cached
        margin = M_br0 - (Fr(1) - L_v)
        assert margin >= 0
        assert E3_br0 <= e3_0
        return exc_i, margin

    # Register all endpoints (299 primary + optionally 81 UNSPLIT ablation)
    # Each entry: dict with metadata, L_v, exc_int_tuple, secant params
    primary_eps = []
    primary_max_cov = Fr(0)
    primary_min_margin = None

    def register_livebox_group(target_list, group_name, verts, y5_mode, w0):
        max_cov_local = Fr(0)
        min_margin_local = None
        for v_name, M3_s, q in verts:
            for ch in corners:
                vR = tuple(s_bud[j] if ch[j] == 0 else Fr(0) for j in range(3))
                vB = tuple(s_bud[j] if ch[j] == 1 else Fr(0) for j in range(3))
                L_v, mc = max_L_subcase_exact(11, 13, M3_s, q, vR, vB, y5_mode, w0)
                if mc > max_cov_local:
                    max_cov_local = mc
                exc_i, margin = get_livebox_exc(M3_s, q, vR, vB, w0, L_v)
                if min_margin_local is None or margin < min_margin_local:
                    min_margin_local = margin
                target_list.append(
                    {
                        "group": group_name,
                        "label": f"{group_name}:{v_name}:ch{ch[0]}{ch[1]}{ch[2]}",
                        "L_v": L_v,
                        "exc_i": exc_i,
                        "use_secant7": True,
                        "secant_params": (M3_s, q, vR, vB, w0),
                    }
                )
        return max_cov_local, min_margin_local

    for g_name, verts, y5_mode, w0 in (
        ("SubA", verts_s_3, "B", Fr(0)),
        ("SubB_w4_15", verts_s_4, "R0", Fr(4, 15)),
        ("SubB_w0", verts_s_4, "R0", Fr(0)),
    ):
        mc, mm = register_livebox_group(primary_eps, g_name, verts, y5_mode, w0)
        if mc > primary_max_cov:
            primary_max_cov = mc
        if primary_min_margin is None or mm < primary_min_margin:
            primary_min_margin = mm

    exc_c1_i = tuple(ceil_div(S * x.numerator, x.denominator) for x in exc_c1_fr)
    exc_c0_i = tuple(ceil_div(S * x.numerator, x.denominator) for x in exc_c0_fr)

    primary_eps.append(
        {
            "group": "Case1",
            "label": "Case1:unshrunk",
            "L_v": L_c1,
            "exc_i": exc_c1_i,
            "use_secant7": False,
            "secant_params": None,
        }
    )
    primary_eps.append(
        {
            "group": "Case0",
            "label": "Case0:unshrunk",
            "L_v": L_c0,
            "exc_i": exc_c0_i,
            "use_secant7": False,
            "secant_params": None,
        }
    )
    assert len(primary_eps) == 299

    no45_unsplit_eps = []
    no45_max_cov = Fr(0)
    no45_min_margin = None
    if with_ablations:
        no45_max_cov, no45_min_margin = register_livebox_group(
            no45_unsplit_eps, "UNSPLIT", verts_s_3, "UNSPLIT", Fr(0)
        )
        assert len(no45_unsplit_eps) == 81

    all_eps = primary_eps + no45_unsplit_eps
    n_all = len(all_eps)

    # Deduplicate identical exc_i tuples for the shared DP loop (exact bijection)
    exc_to_uid = {}
    exc_uniq = []
    ep_uid = []
    for ep in all_eps:
        ex = ep["exc_i"]
        uid = exc_to_uid.get(ex)
        if uid is None:
            uid = len(exc_uniq)
            exc_to_uid[ex] = uid
            exc_uniq.append(ex)
        ep_uid.append(uid)
    n_uniq = len(exc_uniq)

    # Transpose exc_uniq -> exc_by_k[k][u] for fast exact inner loop
    exc_by_k = [[exc_uniq[u][k] for u in range(n_uniq)] for k in range(max_k + 2)]
    exc0_all = [ep["exc_i"][0] for ep in all_eps]
    Ln_all = [ep["L_v"].numerator for ep in all_eps]
    Ld_all = [ep["L_v"].denominator for ep in all_eps]
    one_m_L_num_all = [Ld_all[i] - Ln_all[i] for i in range(n_all)]

    # Step 4: Sieve primes up to N_cut and validate head_schedule
    odd_primes = sieve_primes_odd_up_to(N_cut)
    head_set = {3, 5, 11, 13}
    P_ext = [p for p in odd_primes if p not in head_set]
    P_head = [p for p in P_ext if p <= B_head]
    P_tail = [p for p in P_ext if p > B_head]
    assert P_head[0] == 7

    sched = {}
    for row in raw_sched:
        assert isinstance(row, list) and len(row) == 3
        p = require_exact_int(row[0], "head_schedule.p")
        gn = require_exact_int(row[1], "head_schedule.gn")
        gd = require_exact_int(row[2], "head_schedule.gd")
        assert 0 < gd < gn < p * gd
        assert p not in sched
        sched[p] = Fr(gn, gd)
    assert sorted(sched.keys()) == P_head

    # Precompute fixed grid transition indices trans_idx[mult][j] for mult = 1..20
    max_ac = 20
    trans_idx = [None]
    for mult in range(1, max_ac + 1):
        row_idx = [0] * R
        for j in range(R):
            vn = G[j] * mult
            if vn <= g_max:
                row_idx[j] = (vn - 1) if vn <= exact_up_to else bisect_left(G, vn)
            else:
                row_idx[j] = R - 1
        trans_idx.append(row_idx)

    # Initialize exact DP state
    prob = [0] * R
    prob[0] = S
    M3 = S
    head_J_base = 0
    tail_Y = 0
    tail_X = 0
    tail_J_base = 0
    M_max_plus1_sq = (g_max + 1) ** 2

    # Stage p = 7
    p = 7
    gam7 = sched[7]
    K7 = Fr(6) * (Fr(1) - Fr(1) / gam7)
    assert K7 >= 0
    Kn7, Kd7 = K7.numerator, K7.denominator
    fac7 = gam7 / Fr(6)
    Fn7, Fd7 = fac7.numerator, fac7.denominator

    sec_engine = SecantStage7Engine(secant_cutoffs)
    # Cross-check fast integer bslQ against naive Fraction bslQ on 2 representative corners (w0=0 and w0=4/15)
    sec_engine.verify_against_naive(
        Fr(1, 2),
        (Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9)),
        (Fr(1, 3), Fr(0), Fr(1, 11)),
        (Fr(0), Fr(1, 9), Fr(0)),
        Fr(0),
        K7,
    )
    sec_engine.verify_against_naive(
        Fr(1, 2),
        (Fr(1, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9)),
        (Fr(1, 3), Fr(1, 9), Fr(0)),
        (Fr(0), Fr(0), Fr(1, 11)),
        Fr(4, 15),
        K7,
    )

    stage7_loss = [0] * n_all
    stage7_nosec7_loss = [0] * len(primary_eps) if with_ablations else None

    def eval_stage7_unsec(exc_i):
        if Kn7 <= max_k * Kd7:
            k, rem_t = divmod(Kn7, Kd7)
            if rem_t == 0:
                ex_7 = exc_i[k]
            else:
                ex_7 = ceil_div((Kd7 - rem_t) * exc_i[k] + rem_t * exc_i[k + 1], Kd7)
        else:
            ex_7 = ceil_div(4 * e3_0_int * Kd7 * Kd7, 27 * Kn7 * Kn7)
        return ceil_div(Fn7 * ex_7, Fd7)

    for i, ep in enumerate(all_eps):
        if ep["use_secant7"]:
            M3_s, q, vR, vB, w0 = ep["secant_params"]
            sec_fr = sec_engine.eval_secant(M3_s, q, vR, vB, w0, K7)
            sec_int = ceil_div(S * sec_fr.numerator, sec_fr.denominator)
            stage7_loss[i] = ceil_div(Fn7 * sec_int, Fd7)
        else:
            stage7_loss[i] = eval_stage7_unsec(ep["exc_i"])

    if with_ablations:
        for i, ep in enumerate(primary_eps):
            stage7_nosec7_loss[i] = eval_stage7_unsec(ep["exc_i"])

    def transition_stage(p_cur: int, gam_cur: Fr, ac_cur: int, M3_cur: int, prob_cur):
        e3_fac = Fr(1) + gam_cur * Fr(7 * p_cur * p_cur - 2 * p_cur + 1, (p_cur - 1) ** 3)
        M3_nxt = ceil_div(M3_cur * e3_fac.numerator, e3_fac.denominator)
        rem = Fr(1)
        p_pow = p_cur
        steps = []
        for a in range(ac_cur):
            tn = gam_cur / Fr(p_pow)
            kp = rem - tn
            assert kp >= 0
            steps.append((trans_idx[1 + a], kp.numerator, kp.denominator))
            rem = tn
            p_pow *= p_cur
        rem_n, rem_d = rem.numerator, rem.denominator
        new_prob = [0] * R
        last_idx = R - 1
        for j in range(R):
            pj = prob_cur[j]
            if pj == 0:
                continue
            for tidx_row, kn, kd in steps:
                new_prob[tidx_row[j]] += (pj * kn + kd - 1) // kd
            new_prob[last_idx] += (pj * rem_n + rem_d - 1) // rem_d
        return M3_nxt, new_prob

    M3, prob = transition_stage(7, gam7, 20, M3, prob)

    # Shared Y-process DP loop for 7 < p <= B_head
    post7_loss = [0] * n_all

    for p in P_head[1:]:
        gam = sched[p]
        Kp = Fr(p - 1) * (Fr(1) - Fr(1) / gam)
        Kn, Kd = Kp.numerator, Kp.denominator
        kp_plus_1_n = Kn + Kd
        fac = gam / Fr(p - 1)
        Fn, Fd = fac.numerator, fac.denominator

        sum_px_hi = 0
        sum_px_lo_u = [0] * n_uniq
        prob_neg_sum = 0
        jb_num_sum = 0
        max_k_kd = max_k * Kd

        for j in range(R):
            pj = prob[j]
            if pj == 0:
                continue
            gj_kd = G[j] * Kd
            if gj_kd <= kp_plus_1_n:
                t_n = kp_plus_1_n - gj_kd
                if t_n <= max_k_kd:
                    k, rem_t = divmod(t_n, Kd)
                    if rem_t == 0:
                        row0 = exc_by_k[k]
                        for u in range(n_uniq):
                            sum_px_lo_u[u] += pj * row0[u]
                    else:
                        a_w = Kd - rem_t
                        b_w = rem_t
                        kd_m1 = Kd - 1
                        row0 = exc_by_k[k]
                        row1 = exc_by_k[k + 1]
                        for u in range(n_uniq):
                            ex_j = (a_w * row0[u] + b_w * row1[u] + kd_m1) // Kd
                            sum_px_lo_u[u] += pj * ex_j
                else:
                    ex_hi = ceil_div(4 * e3_0_int * Kd * Kd, 27 * t_n * t_n)
                    sum_px_hi += pj * ex_hi
            else:
                prob_neg_sum += pj
                jb_num_sum += pj * (gj_kd - kp_plus_1_n)

        head_J_base += (
            ceil_div(Fn * jb_num_sum, Fd * Kd)
            + ceil_div(Fn * M3, Fd * M_max_plus1_sq)
        )

        fd_s = Fd * S
        fd_kd = Fd * Kd
        fd_mmax2 = Fd * M_max_plus1_sq
        fn_prob_neg = Fn * prob_neg_sum
        fn_jb = Fn * jb_num_sum
        fn_m3 = Fn * M3

        # Precompute term1 per unique exc_id
        term1_u = [ceil_div(Fn * (sum_px_lo_u[u] + sum_px_hi), fd_s) for u in range(n_uniq)]

        for i in range(n_all):
            ld_v = Ld_all[i]
            oml_v = one_m_L_num_all[i]
            post7_loss[i] += (
                term1_u[ep_uid[i]]
                + ceil_div(fn_prob_neg * exc0_all[i], fd_s)
                + ceil_div(fn_jb * oml_v, fd_kd * ld_v)
                + ceil_div(fn_m3 * oml_v, fd_mmax2 * ld_v)
            )

        ac = 20 if p <= 100 else (10 if p <= 2000 else 6)
        M3, prob = transition_stage(p, gam, ac, M3, prob)

    # Tail stage loop: B_head < p <= N_cut
    th_d_sq = th_d * th_d
    th_n_sq = th_n * th_n
    one_m_th_sq = (th_d - th_n) ** 2

    c32_thd2 = 32 * th_d_sq
    c27_omth2 = 27 * one_m_th_sq
    c32_e30_thd2 = 32 * e3_0_int * th_d_sq
    c27_thn2 = 27 * th_n_sq

    for p in P_tail:
        pm1 = p - 1
        pm1_3 = pm1 * pm1 * pm1
        d_y = c27_omth2 * pm1_3
        tail_Y += (c32_thd2 * M3 + d_y - 1) // d_y
        d_x = c27_thn2 * pm1_3
        tail_X += (c32_e30_thd2 + d_x - 1) // d_x
        d_j = 27 * pm1_3
        tail_J_base += (32 * M3 + d_j - 1) // d_j
        M3 = (M3 * (pm1_3 + 2 * (7 * p * p - 2 * p + 1)) + pm1_3 - 1) // pm1_3

    M3_final = M3

    # Step 5: RS1962 Terminal Terms & Output Totals
    term_Y = ceil_div(
        32 * M3_final * 37 * 2 * 40 * th_d_sq,
        27 * one_m_th_sq * 10 * 24 * 3 * (N_cut ** 2),
    )
    term_J_base = ceil_div(
        32 * M3_final * 37 * 2 * 40,
        27 * 10 * 24 * 3 * (N_cut ** 2),
    )
    term_X_fr = Fr(16, 27) * e3_0 / (Fr(th_n, th_d) ** 2 * Fr(N_cut - 1) * Fr(N_cut))
    term_X = ceil_div(S * term_X_fr.numerator, term_X_fr.denominator)

    J_base_int = head_J_base + tail_J_base + term_J_base
    tail_tot = tail_Y + tail_X + term_Y + term_X

    def summarize_mode(indices, s7_list):
        overall_max = None
        overall_argmax = None
        group_max = {}
        group_detail = {}
        for pos, ep_idx in enumerate(indices):
            ep = all_eps[ep_idx]
            L_v = ep["L_v"]
            L_int = ceil_div(S * L_v.numerator, L_v.denominator)
            h_loss = s7_list[pos] + post7_loss[ep_idx]
            obj_v = L_int + h_loss + tail_tot
            grp = ep["group"]
            if overall_max is None or obj_v > overall_max:
                overall_max = obj_v
                overall_argmax = {
                    "label": ep["label"],
                    "group": grp,
                    "L_v_exact": fmt_fr(L_v),
                    "L_v_int": str(L_int),
                    "stage7_loss_int": str(s7_list[pos]),
                    "post7_loss_int": str(post7_loss[ep_idx]),
                    "head_loss_int": str(h_loss),
                    "OBJ_int": str(obj_v),
                }
            if grp not in group_max or obj_v > group_max[grp]:
                group_max[grp] = obj_v
                group_detail[grp] = {
                    "OBJ_int": str(obj_v),
                    "argmax_label": ep["label"],
                    "L_v_exact": fmt_fr(L_v),
                    "stage7_loss_int": str(s7_list[pos]),
                    "post7_loss_int": str(post7_loss[ep_idx]),
                    "head_loss_int": str(h_loss),
                }
        return overall_max, overall_argmax, group_max, group_detail

    primary_indices = list(range(len(primary_eps)))
    primary_s7 = [stage7_loss[i] for i in primary_indices]
    prim_max, prim_argmax, prim_gmax, prim_gdetail = summarize_mode(primary_indices, primary_s7)

    receipt = {
        "schema": data["schema"],
        "certificate": "V7_TAU3_35_11_13",
        "type": cert["type"],
        "input_path": os.path.abspath(schedule_path),
        "input_sha256": input_sha256,
        "scale_S": str(S),
        "B_head": B_head,
        "N_cut": N_cut,
        "N_cut_exp": N_cut_exp,
        "theta": [th_n, th_d],
        "max_k": max_k,
        "secant_cutoffs": secant_cutoffs,
        "grid_R": R,
        "grid_g_max": g_max,
        "num_head_primes": len(P_head),
        "num_tail_primes": len(P_tail),
        "num_primary_endpoints": len(primary_eps),
        "num_unique_exc_tables": n_uniq,
        "bslQ_cache_entries": len(sec_engine._bsl_cache),
        "e3_0_exact": fmt_fr(e3_0),
        "e3_0_int": str(e3_0_int),
        "e3_c1_exact": fmt_fr(e3_c1),
        "e3_c0_exact": fmt_fr(e3_c0),
        "L_c1_exact": fmt_fr(L_c1),
        "L_c0_exact": fmt_fr(L_c0),
        "TAIL_UNIF_Q_exact": fmt_fr(sec_engine.TAIL_UNIF_Q),
        "OBJ_int": str(prim_max),
        "J_base_int": str(J_base_int),
        "M3_final": str(M3_final),
        "head_J_base": str(head_J_base),
        "tail_J_base": str(tail_J_base),
        "term_J_base": str(term_J_base),
        "tail_Y": str(tail_Y),
        "tail_X": str(tail_X),
        "term_Y": str(term_Y),
        "term_X": str(term_X),
        "tail_tot": str(tail_tot),
        "max_cov_exact": fmt_fr(primary_max_cov),
        "min_M_minus_1mL_exact": fmt_fr(primary_min_margin),
        "per_group_maxima": {k: str(prim_gmax[k]) for k in ("SubA", "SubB_w4_15", "SubB_w0", "Case1", "Case0")},
        "primary": {
            "n_endpoints": len(primary_eps),
            "OBJ_int": str(prim_max),
            "argmax_endpoint": prim_argmax,
            "max_cov_exact": fmt_fr(primary_max_cov),
            "min_M_minus_1mL_exact": fmt_fr(primary_min_margin),
            "group_details": prim_gdetail,
        },
    }

    if with_ablations:
        # Ablation A: ablation_no45 (81 UNSPLIT + Case1 + Case0 = 83 endpoints)
        no45_indices = list(range(len(primary_eps), n_all)) + [len(primary_eps) - 2, len(primary_eps) - 1]
        assert len(no45_indices) == 83
        no45_s7 = [stage7_loss[i] for i in no45_indices]
        no45_max, no45_argmax, no45_gmax, no45_gdetail = summarize_mode(no45_indices, no45_s7)

        # Ablation B: ablation_no_secant7 (same 299 endpoints, use_secant7=False for all)
        nosec7_max, nosec7_argmax, nosec7_gmax, nosec7_gdetail = summarize_mode(
            primary_indices, stage7_nosec7_loss
        )

        receipt["ablation_no45_OBJ_int"] = str(no45_max)
        receipt["ablation_no_secant7_OBJ_int"] = str(nosec7_max)
        receipt["ablation_no45"] = {
            "n_endpoints": len(no45_indices),
            "OBJ_int": str(no45_max),
            "argmax_endpoint": no45_argmax,
            "max_cov_exact": fmt_fr(no45_max_cov),
            "min_M_minus_1mL_exact": fmt_fr(no45_min_margin),
            "per_group_maxima": {k: str(no45_gmax[k]) for k in ("UNSPLIT", "Case1", "Case0")},
            "group_details": no45_gdetail,
        }
        receipt["ablation_no_secant7"] = {
            "n_endpoints": len(primary_eps),
            "OBJ_int": str(nosec7_max),
            "argmax_endpoint": nosec7_argmax,
            "max_cov_exact": fmt_fr(primary_max_cov),
            "min_M_minus_1mL_exact": fmt_fr(primary_min_margin),
            "per_group_maxima": {
                k: str(nosec7_gmax[k]) for k in ("SubA", "SubB_w4_15", "SubB_w0", "Case1", "Case0")
            },
            "group_details": nosec7_gdetail,
        }

    t1_ns = time.perf_counter_ns()
    elapsed_ns = t1_ns - t0_ns
    receipt["runtime_ns"] = elapsed_ns
    receipt["runtime_ms_int"] = elapsed_ns // 1_000_000

    out_text = json.dumps(receipt, indent=2, sort_keys=False) + "\n"
    with open(output_path, "wb") as f:
        f.write(out_text.encode("utf-8"))
    return receipt


def main(argv=None):
    script_dir = os.path.dirname(os.path.abspath(__file__))
    default_sched = os.path.join(script_dir, "schedules_v7.json")
    default_out = os.path.join(script_dir, "gemini_blind_v7_receipt.json")

    parser = argparse.ArgumentParser(
        description="Exact zero-float scale-10^30 V7 computation."
    )
    parser.add_argument("--schedules", default=default_sched)
    parser.add_argument("--output", default=default_out)
    parser.add_argument("--with-ablations", action="store_true", default=True)
    parser.add_argument("--no-ablations", dest="with_ablations", action="store_false")
    args = parser.parse_args(argv)

    receipt = run_verification(args.schedules, args.output, with_ablations=args.with_ablations)
    sys.stdout.write(json.dumps(receipt, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
