#!/usr/bin/env python3
"""
Independent blind exact-arithmetic verifier for V8 (V4V6HeadClosures complete 22-head suite).

Strict zero-float implementation using only Python 3 standard library (`int` and `fractions.Fraction`).
Implements every assertion, helper, DP step, tail loop, terminal term, and output field directly
from CLAIM_V8_ALL22_BLIND.txt and schedules_v8.json.
"""

from __future__ import annotations

import argparse
from array import array
from bisect import bisect_left, bisect_right
from fractions import Fraction as Fr
from itertools import compress, product
import json
import math
from multiprocessing import Pool
from multiprocessing.shared_memory import SharedMemory
import os
import sys
import time
from typing import Any


# ---------------------------------------------------------------------------
# Strict zero-float JSON loading and integer utilities
# ---------------------------------------------------------------------------

def _reject_float(s: str) -> Any:
    raise ValueError(f"Float literal rejected in strict zero-float JSON mode: {s!r}")


def _reject_constant(s: str) -> Any:
    raise ValueError(f"JSON constant rejected in strict zero-float JSON mode: {s!r}")


def _no_duplicate_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def load_strict_json(path: str) -> dict[str, Any]:
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(
            fh,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_duplicate_keys_hook,
        )
    if not isinstance(data, dict):
        raise ValueError("Top-level JSON value must be an object")
    return data


def require_exact_int(x: Any, name: str) -> int:
    if type(x) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(x).__name__}: {x!r}")
    return x


def ceil_div(n: int, d: int) -> int:
    if d <= 0:
        raise ValueError(f"ceil_div requires d > 0, got {d}")
    return -((-n) // d)


def frac_str(x: Fr) -> str:
    return f"{x.numerator}/{x.denominator}"


def assert_no_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float found in output JSON at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{idx}]")


# ---------------------------------------------------------------------------
# Grid and prime sieve
# ---------------------------------------------------------------------------

def build_grid(grid_spec: dict[str, Any]) -> tuple[list[int], int]:
    exact_up_to = require_exact_int(grid_spec["exact_up_to"], "grid_spec.exact_up_to")
    max_val = require_exact_int(grid_spec["max_val"], "grid_spec.max_val")
    ratio_num = require_exact_int(grid_spec["ratio_num"], "grid_spec.ratio_num")
    ratio_den = require_exact_int(grid_spec["ratio_den"], "grid_spec.ratio_den")
    assert exact_up_to >= 1 and max_val >= exact_up_to
    assert ratio_num > ratio_den > 0

    G = list(range(1, exact_up_to + 1))
    cur = exact_up_to
    while cur < max_val:
        nxt = ceil_div(cur * ratio_num, ratio_den)
        if nxt == cur:
            nxt += 1
        G.append(nxt)
        cur = nxt
    return G, exact_up_to


def sieve_odd_primes(limit: int) -> array:
    """Return array('I') of all odd primes p with 3 <= p <= limit."""
    if limit < 3:
        return array("I")
    half = (limit - 1) // 2  # index i represents odd integer 2*i + 3
    sieve = bytearray(b"\x01") * half
    r = math.isqrt(limit)
    for i in range((r - 1) // 2):
        if sieve[i]:
            p = 2 * i + 3
            start = (p * p - 3) // 2
            sieve[start::p] = bytes((half - 1 - start) // p + 1)
    return array("I", compress(range(3, limit + 1, 2), sieve))


def build_trans_idx(G: list[int], exact_up_to: int, max_mult: int = 20) -> list[list[int]]:
    """Precompute grid transition target index for vn = G[j] * mult (exact line 276 formula)."""
    R = len(G)
    g_max = G[-1]
    rm1 = R - 1
    table: list[list[int]] = [[]]  # dummy index 0
    for mult in range(1, max_mult + 1):
        row = [0] * R
        for j, gj in enumerate(G):
            vn = gj * mult
            if vn <= g_max:
                row[j] = (vn - 1) if vn <= exact_up_to else bisect_left(G, vn)
            else:
                row[j] = rm1
        table.append(row)
    return table


# ---------------------------------------------------------------------------
# Step 1: Global structural, transversal, & terminal assertions
# ---------------------------------------------------------------------------

def run_global_assertions(
    N_cut: int,
    N_cut_exp: int,
    th_n: int,
    th_d: int,
    max_k: int,
    r_lim: int,
    g_max: int,
    B_head: int,
) -> None:
    assert N_cut == (1 << N_cut_exp) and N_cut_exp == 24 and 0 < th_n < th_d
    assert max_k < (1 << r_lim)
    assert g_max > B_head
    assert 10 * (3520 ** 64) <= 37 * (3449 ** 64)
    assert 10 * 2 * (7 * N_cut * N_cut - 2 * N_cut + 1) * N_cut <= 142 * ((N_cut - 1) ** 3)
    assert Fr(1, 29 - 2) < Fr(21, 500)
    assert Fr(1, 37 - 2) < Fr(29, 1000)
    assert Fr(1, 29 - 2) < Fr(19, 500)
    assert Fr(1, 23 - 2) < Fr(6, 125)
    assert Fr(1, 29 - 2) + Fr(1, 31 - 2) < Fr(2, 25)


# ---------------------------------------------------------------------------
# Step 2: Inlined exact-Q helpers
# ---------------------------------------------------------------------------

MOD9_V3: tuple[tuple[Fr, tuple[Fr, ...]], ...] = (
    (Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9))),
    (Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9))),
    (Fr(5, 9), (Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5))),
)

VERTS_S_3: tuple[tuple[Fr, tuple[Fr, ...]], ...] = MOD9_V3

VERTS_S_4: tuple[tuple[Fr, tuple[Fr, ...]], ...] = (
    (Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9))),
    (Fr(1, 2), (Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9))),
    (Fr(1, 2), (Fr(1, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9))),
    (Fr(5, 9), (Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5))),
)


def exp_upper_rational(x: Fr, N: int) -> Fr:
    assert Fr(0) <= x < Fr(N + 1)
    s = Fr(1)
    term = Fr(1)
    for k in range(1, N + 1):
        term = term * x / Fr(k)
        s += term
    return s + term * (x / Fr(N + 1)) * Fr(N + 1, Fr(N + 1) - x)


def exp_neg_upper_rational(lam: Fr, M: int = 7) -> Fr:
    assert Fr(0) <= lam <= Fr(1)
    s = Fr(1)
    term = Fr(1)
    for n in range(1, 2 * M + 1):
        term = -term * lam / Fr(n)
        s += term
    return s


def _assert_3factor_disc_monotonicity(s: list[Fr]) -> None:
    for l in range(3):
        o0, o1 = [j for j in range(3) if j != l]
        assert (Fr(1) - 2 * s[o0]) * (Fr(1) - 2 * s[o1]) >= 3 * s[o0] * s[o1]


def exact_L_H_fixed(head_primes: list[int]) -> Fr:
    assert len(head_primes) == 4 and head_primes[0] == 3 and head_primes[1] == 5
    other = [head_primes[1], head_primes[2], head_primes[3]]
    s = [Fr(1, p - 2) for p in other]
    pair_s = {
        (0, 1): s[0] * s[1],
        (0, 2): s[0] * s[2],
        (1, 2): s[1] * s[2],
    }
    trip_s = s[0] * s[1] * s[2]
    _assert_3factor_disc_monotonicity(s)

    sum_s = s[0] + s[1] + s[2]
    sum_pair_s = pair_s[(0, 1)] + pair_s[(0, 2)] + pair_s[(1, 2)]
    non3 = sum_pair_s + trip_s
    c0 = Fr(3, 5) * sum_s + Fr(8, 5) * non3
    c1 = Fr(9, 11) * sum_s + Fr(20, 11) * non3

    b2 = Fr(0)
    one = Fr(1)
    for M3_s, q in MOD9_V3:
        q0, q1, q2, q3, q4 = q
        c3 = Fr(1, 18) / M3_s
        pR = q0 + q1 + q2
        pB = q3 + q4
        base = c3 * sum_s + c3 * sum_pair_s + trip_s * (one + max(pR, pB) + max(q) + c3)

        # Precompute per-coordinate (1 - cov[i][j]) and disc contribution for each (xb_j, yc_j)
        # Note: algebraically identical to looping over xb in {0,1}^3, yc in {0..4}^3.
        pair_for_l = (pair_s[(1, 2)], pair_s[(0, 2)], pair_s[(0, 1)])
        coord_data: list[list[tuple[tuple[Fr, Fr, Fr, Fr, Fr], Fr]]] = []
        for j in range(3):
            sj = s[j]
            ps_l = pair_for_l[j]
            entries = []
            for xbj in (0, 1):
                b0 = sj if xbj == 0 else Fr(0)
                b1 = sj if xbj == 1 else Fr(0)
                for ycj in range(5):
                    c_vec = [
                        b0 + (sj if ycj == 0 else Fr(0)),
                        b0 + (sj if ycj == 1 else Fr(0)),
                        b0 + (sj if ycj == 2 else Fr(0)),
                        b1 + (sj if ycj == 3 else Fr(0)),
                        b1 + (sj if ycj == 4 else Fr(0)),
                    ]
                    for cv in c_vec:
                        assert cv < one
                    om = (one - c_vec[0], one - c_vec[1], one - c_vec[2], one - c_vec[3], one - c_vec[4])
                    r0 = q0 * om[0]
                    r1 = q1 * om[1]
                    r2 = q2 * om[2]
                    r3 = q3 * om[3]
                    r4 = q4 * om[4]
                    sR = r0 + r1 + r2
                    sB = r3 + r4
                    d_j = ps_l * ((sR + sB) + (sR if sR >= sB else sB) + max(r0, r1, r2, r3, r4))
                    entries.append((om, d_j))
            coord_data.append(entries)

        e0_list, e1_list, e2_list = coord_data
        for om0, d0 in e0_list:
            qom0_0 = q0 * om0[0]
            qom0_1 = q1 * om0[1]
            qom0_2 = q2 * om0[2]
            qom0_3 = q3 * om0[3]
            qom0_4 = q4 * om0[4]
            base_d0 = base + d0
            for om1, d1 in e1_list:
                t0 = qom0_0 * om1[0]
                t1 = qom0_1 * om1[1]
                t2 = qom0_2 * om1[2]
                t3 = qom0_3 * om1[3]
                t4 = qom0_4 * om1[4]
                base_d01 = base_d0 + d1
                for om2, d2 in e2_list:
                    # sum_i q[i] * (1 - om0[i]*om1[i]*om2[i]) = 1 - sum_i q[i]*om0[i]*om1[i]*om2[i]
                    # because sum(q) == 1.
                    v12 = one - (t0 * om2[0] + t1 * om2[1] + t2 * om2[2] + t3 * om2[3] + t4 * om2[4])
                    val = v12 + base_d01 + d2
                    if val > b2:
                        b2 = val

    L_H = max(c0, c1, b2)
    assert Fr(0) <= L_H < Fr(1)
    return L_H


def exact_L_H_transversal(base_primes: list[int], sigma: Fr) -> Fr:
    assert Fr(0) <= sigma <= Fr(1, 2)
    one = Fr(1)
    ex1 = exp_upper_rational(sigma, 14) - one

    if base_primes == [3, 5]:
        s0 = Fr(1, 3)
        ex2 = ex1 - sigma
        rem_non3 = s0 * ex1 + ex2
        sum_s = s0 + sigma
        c0 = Fr(3, 5) * sum_s + Fr(8, 5) * rem_non3
        c1 = Fr(9, 11) * sum_s + Fr(20, 11) * rem_non3

        b2 = Fr(0)
        for M3_s, q in MOD9_V3:
            c3 = Fr(1, 18) / M3_s
            pR = q[0] + q[1] + q[2]
            pB = q[3] + q[4]
            base = c3 * sum_s + rem_non3 * (one + max(pR, pB) + max(q) + c3)
            for xb0, xb1 in product((0, 1), repeat=2):
                for yc0, yc1 in product(range(5), repeat=2):
                    v12 = Fr(0)
                    for i in range(5):
                        br = 0 if i < 3 else 1
                        a0 = (s0 if xb0 == br else Fr(0)) + (s0 if yc0 == i else Fr(0))
                        a1 = (sigma if xb1 == br else Fr(0)) + (sigma if yc1 == i else Fr(0))
                        assert a0 < one and a1 < one
                        v12 += q[i] * (a0 + (one - a0) * a1)
                    val = v12 + base
                    if val > b2:
                        b2 = val

        L_H = max(c0, c1, b2)
        assert Fr(0) <= L_H < one
        return L_H

    if len(base_primes) == 3 and base_primes[0] == 3 and base_primes[1] == 5 and base_primes[2] >= 7:
        p1 = base_primes[2]
        s0 = Fr(1, 3)
        s1 = Fr(1, p1 - 2)
        rem_non3 = s0 * s1 + ((one + s0) * (one + s1) * ex1 - sigma)
        sum_s = s0 + s1 + sigma
        c0 = Fr(3, 5) * sum_s + Fr(8, 5) * rem_non3
        c1 = Fr(9, 11) * sum_s + Fr(20, 11) * rem_non3

        b2 = Fr(0)
        s_vec = (s0, s1, sigma)
        for M3_s, q in MOD9_V3:
            q0, q1, q2, q3, q4 = q
            c3 = Fr(1, 18) / M3_s
            pR = q0 + q1 + q2
            pB = q3 + q4
            base = c3 * sum_s + rem_non3 * (one + max(pR, pB) + max(q) + c3)

            om_lists: list[list[tuple[Fr, Fr, Fr, Fr, Fr]]] = []
            for j in range(3):
                sj = s_vec[j]
                entries = []
                for xbj in (0, 1):
                    b0 = sj if xbj == 0 else Fr(0)
                    b1 = sj if xbj == 1 else Fr(0)
                    for ycj in range(5):
                        a_vec = (
                            b0 + (sj if ycj == 0 else Fr(0)),
                            b0 + (sj if ycj == 1 else Fr(0)),
                            b0 + (sj if ycj == 2 else Fr(0)),
                            b1 + (sj if ycj == 3 else Fr(0)),
                            b1 + (sj if ycj == 4 else Fr(0)),
                        )
                        for av in a_vec:
                            assert av < one
                        entries.append((one - a_vec[0], one - a_vec[1], one - a_vec[2], one - a_vec[3], one - a_vec[4]))
                om_lists.append(entries)

            e0_list, e1_list, e2_list = om_lists
            for om0 in e0_list:
                qom0_0 = q0 * om0[0]
                qom0_1 = q1 * om0[1]
                qom0_2 = q2 * om0[2]
                qom0_3 = q3 * om0[3]
                qom0_4 = q4 * om0[4]
                for om1 in e1_list:
                    t0 = qom0_0 * om1[0]
                    t1 = qom0_1 * om1[1]
                    t2 = qom0_2 * om1[2]
                    t3 = qom0_3 * om1[3]
                    t4 = qom0_4 * om1[4]
                    for om2 in e2_list:
                        v12 = one - (t0 * om2[0] + t1 * om2[1] + t2 * om2[2] + t3 * om2[3] + t4 * om2[4])
                        val = v12 + base
                        if val > b2:
                            b2 = val

        L_H = max(c0, c1, b2)
        assert Fr(0) <= L_H < one
        return L_H

    raise ValueError(f"Unsupported base_primes for transversal: {base_primes!r}")


def max_L_subcase_exact(
    p1: int,
    p2: int,
    M3_s: Fr,
    q: tuple[Fr, ...],
    vR: list[Fr],
    vB: list[Fr],
    y5_mode: str,
    w0: Fr,
) -> tuple[Fr, Fr]:
    one = Fr(1)
    s = [Fr(1, 3), Fr(1, p1 - 2), Fr(1, p2 - 2)]
    pair_s = {
        (0, 1): s[0] * s[1],
        (0, 2): s[0] * s[2],
        (1, 2): s[1] * s[2],
    }
    trip_s = s[0] * s[1] * s[2]
    _assert_3factor_disc_monotonicity(s)

    sum_s = s[0] + s[1] + s[2]
    sum_pair_s = pair_s[(0, 1)] + pair_s[(0, 2)] + pair_s[(1, 2)]
    q0, q1, q2, q3, q4 = q
    c3 = Fr(1, 18) / M3_s
    pR = q0 + q1 + q2
    pB = q3 + q4
    base = c3 * sum_s + c3 * sum_pair_s + trip_s * (one + max(pR, pB) + max(q) + c3)

    if y5_mode == "UNSPLIT":
        assert w0 == Fr(0)
        y5_configs = [(y5m, None, Fr(1, 3), Fr(0)) for y5m in range(5)]
    elif y5_mode == "B":
        assert w0 == Fr(0)
        y5_configs = [(y5m, y5h, Fr(4, 15), Fr(1, 15)) for y5m in (3, 4) for y5h in range(5)]
    elif y5_mode == "R0":
        assert Fr(0) <= w0 <= Fr(4, 15)
        y5_configs = [(0, y5h, w0, Fr(1, 15)) for y5h in range(5)]
    else:
        raise ValueError(f"Unknown y5_mode: {y5_mode!r}")

    max_cov = Fr(0)

    # Coordinate 0 (p=5)
    e0_list: list[tuple[tuple[Fr, Fr, Fr, Fr, Fr], Fr]] = []
    ps_l0 = pair_s[(1, 2)]
    for y5m, y5h, w_main, w_hi in y5_configs:
        c_vec = [vR[0], vR[0], vR[0], vB[0], vB[0]]
        c_vec[y5m] += w_main
        if y5h is not None:
            c_vec[y5h] += w_hi
        for cv in c_vec:
            assert cv < one
            if cv > max_cov:
                max_cov = cv
        om = (one - c_vec[0], one - c_vec[1], one - c_vec[2], one - c_vec[3], one - c_vec[4])
        r0, r1, r2, r3, r4 = q0 * om[0], q1 * om[1], q2 * om[2], q3 * om[3], q4 * om[4]
        sR = r0 + r1 + r2
        sB = r3 + r4
        d0 = ps_l0 * ((sR + sB) + (sR if sR >= sB else sB) + max(r0, r1, r2, r3, r4))
        e0_list.append((om, d0))

    # Coordinate 1 (p1)
    e1_list: list[tuple[tuple[Fr, Fr, Fr, Fr, Fr], Fr]] = []
    ps_l1 = pair_s[(0, 2)]
    s1 = s[1]
    for y1 in range(5):
        c_vec = [vR[1], vR[1], vR[1], vB[1], vB[1]]
        c_vec[y1] += s1
        for cv in c_vec:
            assert cv < one
            if cv > max_cov:
                max_cov = cv
        om = (one - c_vec[0], one - c_vec[1], one - c_vec[2], one - c_vec[3], one - c_vec[4])
        r0, r1, r2, r3, r4 = q0 * om[0], q1 * om[1], q2 * om[2], q3 * om[3], q4 * om[4]
        sR = r0 + r1 + r2
        sB = r3 + r4
        d1 = ps_l1 * ((sR + sB) + (sR if sR >= sB else sB) + max(r0, r1, r2, r3, r4))
        e1_list.append((om, d1))

    # Coordinate 2 (p2)
    e2_list: list[tuple[tuple[Fr, Fr, Fr, Fr, Fr], Fr]] = []
    ps_l2 = pair_s[(0, 1)]
    s2 = s[2]
    for y2 in range(5):
        c_vec = [vR[2], vR[2], vR[2], vB[2], vB[2]]
        c_vec[y2] += s2
        for cv in c_vec:
            assert cv < one
            if cv > max_cov:
                max_cov = cv
        om = (one - c_vec[0], one - c_vec[1], one - c_vec[2], one - c_vec[3], one - c_vec[4])
        r0, r1, r2, r3, r4 = q0 * om[0], q1 * om[1], q2 * om[2], q3 * om[3], q4 * om[4]
        sR = r0 + r1 + r2
        sB = r3 + r4
        d2 = ps_l2 * ((sR + sB) + (sR if sR >= sB else sB) + max(r0, r1, r2, r3, r4))
        e2_list.append((om, d2))

    L_v = Fr(0)
    for om0, d0 in e0_list:
        qom0_0 = q0 * om0[0]
        qom0_1 = q1 * om0[1]
        qom0_2 = q2 * om0[2]
        qom0_3 = q3 * om0[3]
        qom0_4 = q4 * om0[4]
        base_d0 = base + d0
        for om1, d1 in e1_list:
            t0 = qom0_0 * om1[0]
            t1 = qom0_1 * om1[1]
            t2 = qom0_2 * om1[2]
            t3 = qom0_3 * om1[3]
            t4 = qom0_4 * om1[4]
            base_d01 = base_d0 + d1
            for om2, d2 in e2_list:
                v12 = one - (t0 * om2[0] + t1 * om2[1] + t2 * om2[2] + t3 * om2[3] + t4 * om2[4])
                val = v12 + base_d01 + d2
                if val > L_v:
                    L_v = val

    assert Fr(0) <= L_v < one
    return L_v, max_cov


def _convolve_trunc(pmf: dict[int, Fr], pp: dict[int, Fr], max_k: int) -> dict[int, Fr]:
    out: dict[int, Fr] = {}
    pp_items = sorted((mu, pmu) for mu, pmu in pp.items() if pmu != 0)
    for v, pv in pmf.items():
        if pv == 0:
            continue
        lim = max_k // v
        for mu, pmu in pp_items:
            if mu > lim:
                break
            nv = v * mu
            cur = out.get(nv)
            out[nv] = (pv * pmu) if cur is None else (cur + pv * pmu)
    return out


def _exc_from_pmf(e1: Fr, m_weight: Fr, pmf: dict[int, Fr], max_k: int) -> list[Fr]:
    """Compute exc[k] = e1 - k*m_weight + sum_{m < k} (k - m)*pmf[m] for k = 0..max_k+1."""
    exc: list[Fr] = [Fr(0)] * (max_k + 2)
    cdf = Fr(0)
    s_acc = Fr(0)
    for k in range(max_k + 2):
        if k > 0:
            cdf += pmf.get(k - 1, Fr(0))
            s_acc += cdf
        val = e1 - Fr(k) * m_weight + s_acc
        assert val >= 0
        exc[k] = val
    return exc


def exact_exc_fixed(head_primes: list[int], max_k: int, c3_cap: Fr) -> tuple[list[Fr], Fr, Fr]:
    pmf: dict[int, Fr] = {1: Fr(1)}
    e1_tot = Fr(1)
    e3_tot = Fr(1)
    for p in head_primes:
        cp = c3_cap if p == 3 else Fr(p - 1, p - 2)
        assert Fr(0) < cp <= Fr(p)
        e1_tot *= Fr(1) + cp / Fr(p - 1)
        e3_tot *= Fr(1) + cp * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)
        pp: dict[int, Fr] = {}
        rem = Fr(1)
        p_pow = p
        for a in range(max_k):
            tn = min(Fr(1), cp / Fr(p_pow))
            pp[1 + a] = rem - tn
            rem = tn
            p_pow *= p
        pmf = _convolve_trunc(pmf, pp, max_k)
    exc = _exc_from_pmf(e1_tot, Fr(1), pmf, max_k)
    return exc, e1_tot, e3_tot


def exact_exc_transversal(
    base_primes: list[int],
    p0: int,
    sigma: Fr,
    max_k: int,
    r_lim: int,
) -> tuple[list[Fr], Fr, Fr]:
    assert max_k < (1 << r_lim)
    lam = sigma * Fr(p0 - 1, p0)
    e1_T_ub = exp_upper_rational(sigma, 14)
    e3_T_ub = exp_upper_rational(sigma * Fr(7 * p0 * p0 - 2 * p0 + 1, (p0 - 1) ** 2), 16)
    e_neg_ub = exp_neg_upper_rational(lam, 7)

    pz: dict[int, Fr] = {}
    p0_pow = 1
    base_factor = Fr(p0 - 1, p0)
    for a in range(1, max_k):
        pz[1 + a] = base_factor / Fr(p0_pow)
        p0_pow *= p0

    pmf_T: dict[int, Fr] = {1: e_neg_ub}
    cur: dict[int, Fr] = {1: Fr(1)}
    w = e_neg_ub
    for r in range(1, r_lim):
        w = w * lam / Fr(r)
        cur = _convolve_trunc(cur, pz, max_k)
        for v, pr in cur.items():
            pmf_T[v] = pmf_T.get(v, Fr(0)) + w * pr

    pmf = pmf_T
    e1_tot = e1_T_ub
    e3_tot = e3_T_ub
    for p in base_primes:
        cp = Fr(p - 1, p - 2)
        e1_tot *= Fr(1) + cp / Fr(p - 1)
        e3_tot *= Fr(1) + cp * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)
        pp: dict[int, Fr] = {}
        rem = Fr(1)
        p_pow = p
        for a in range(max_k):
            tn = min(Fr(1), cp / Fr(p_pow))
            pp[1 + a] = rem - tn
            rem = tn
            p_pow *= p
        pmf = _convolve_trunc(pmf, pp, max_k)

    exc = _exc_from_pmf(e1_tot, Fr(1), pmf, max_k)
    return exc, e1_tot, e3_tot


def _build_atoms_p(p: int, max_k: int) -> list[tuple[int, Fr]]:
    c_p = Fr(p - 1, p - 2)
    atoms: list[tuple[int, Fr]] = []
    p_pow = p
    for b in range(1, max_k):
        p_next = p_pow * p
        atoms.append((1 + b, c_p / Fr(p_pow) - c_p / Fr(p_next)))
        p_pow = p_next
    return atoms


def _convolve_pairs_trunc(
    d1: list[tuple[int, Fr]],
    d2: list[tuple[int, Fr]],
    max_k: int,
) -> dict[int, Fr]:
    out: dict[int, Fr] = {}
    for m1, w1 in d1:
        if w1 == 0:
            continue
        lim = max_k // m1
        for m2, w2 in d2:
            if m2 > lim:
                break
            if w2 == 0:
                continue
            m = m1 * m2
            cur = out.get(m)
            out[m] = (w1 * w2) if cur is None else (cur + w1 * w2)
    return out


def _e3_jump(p: int) -> Fr:
    return Fr(p - 1, p - 2) * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)


def exact_exc_cell45_livebox(
    rest: list[int],
    M3_s: Fr,
    q: tuple[Fr, ...],
    vR: list[Fr],
    vB: list[Fr],
    w0: Fr,
    max_k: int,
    e3_0_ref: Fr,
    L_v: Fr,
    atoms_cache: dict[int, list[tuple[int, Fr]]],
    d12_cache: dict[tuple[Fr, Fr, Fr, Fr], tuple[dict[int, Fr], dict[int, Fr], dict[int, Fr]]],
) -> tuple[list[Fr], Fr, Fr]:
    assert len(rest) == 3 and rest[0] == 5
    p1, p2 = rest[1], rest[2]
    one = Fr(1)
    qR = q[0] + q[1] + q[2]
    qRcut = q[1] + q[2]
    qB = q[3] + q[4]
    qmax = max(q)
    c3_cap = one / M3_s
    p_hi5 = Fr(4, 15)

    assert sum(q) == one
    assert qR > qRcut > qmax > c3_cap / Fr(27)
    assert qB > qmax > c3_cap / Fr(27)
    assert Fr(0) <= w0 <= Fr(4, 15)

    tR_cut = one - vR[0] - w0
    tR_top = one - vR[0]
    tB_top = one - vB[0]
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
        (qR * tR_top - q[0] * w0) * (one - vR[1]) * (one - vR[2])
        + qB * tB_top * (one - vB[1]) * (one - vB[2])
    )

    def phi1(qb: Fr) -> Fr:
        return 2 * qb + min(qb, qmax) + c3_cap / Fr(18)

    def pair1(qa: Fr, qb: Fr) -> Fr:
        return phi1(max(qa, qb)) + min(qa, qb)

    cp1 = Fr(p1 - 1, p1 - 2)
    cp2 = Fr(p2 - 1, p2 - 2)
    e12_R = (cp1 - vR[1]) * (cp2 - vR[2])
    e12_B = (cp1 - vB[1]) * (cp2 - vB[2])
    e12_RB = (cp1 - max(vR[1], vB[1])) * (cp2 - max(vR[2], vB[2]))
    e12_Ro = e12_R - e12_RB
    e12_Bo = e12_B - e12_RB

    E1_br0 = (
        (len_A + Fr(1, 3)) * (e12_RB * pair1(qR, qB) + e12_Ro * phi1(qR) + e12_Bo * phi1(qB))
        + len_B * (e12_RB * pair1(qRcut, qB) + e12_Ro * phi1(qRcut) + e12_Bo * phi1(qB))
        + len_C * e12_R * phi1(qR)
        + len_D * e12_R * phi1(qRcut)
        + len_E * e12_B * phi1(qB)
    )

    def phi3(qb: Fr) -> Fr:
        return 8 * qb + 19 * min(qb, qmax) + c3_cap * Fr(101, 36)

    def pair3(qa: Fr, qb: Fr) -> Fr:
        return phi3(max(qa, qb)) + min(qa, qb)

    e3j5 = _e3_jump(5)
    e3j1 = _e3_jump(p1)
    e3j2 = _e3_jump(p2)
    e3_12_R = (one - vR[1] + e3j1) * (one - vR[2] + e3j2)
    e3_12_B = (one - vB[1] + e3j1) * (one - vB[2] + e3j2)
    e3_12_RB = (one - max(vR[1], vB[1]) + e3j1) * (one - max(vR[2], vB[2]) + e3j2)
    e3_5_A = len_A + e3j5

    E3_br0 = (
        e3_5_A * (e3_12_RB * pair3(qR, qB) + (e3_12_R - e3_12_RB) * phi3(qR) + (e3_12_B - e3_12_RB) * phi3(qB))
        + len_B * (e3_12_RB * pair3(qRcut, qB) + (e3_12_R - e3_12_RB) * phi3(qRcut) + (e3_12_B - e3_12_RB) * phi3(qB))
        + len_C * e3_12_R * phi3(qR)
        + len_D * e3_12_R * phi3(qRcut)
        + len_E * e3_12_B * phi3(qB)
    )

    assert E3_br0 <= e3_0_ref
    assert M_br0 >= one - L_v

    # Cached d12 triples on {p1, p2}
    key12 = (vR[1], vR[2], vB[1], vB[2])
    cached12 = d12_cache.get(key12)
    if cached12 is None:
        atoms_p1 = atoms_cache[p1]
        atoms_p2 = atoms_cache[p2]

        def make_dp(p: int, cp: Fr, atoms: list[tuple[int, Fr]], v_cut: Fr) -> list[tuple[int, Fr]]:
            base_w = one - cp / Fr(p) - v_cut
            assert base_w > 0
            return [(1, base_w)] + atoms

        d12_R = _convolve_pairs_trunc(make_dp(p1, cp1, atoms_p1, vR[1]), make_dp(p2, cp2, atoms_p2, vR[2]), max_k)
        d12_B = _convolve_pairs_trunc(make_dp(p1, cp1, atoms_p1, vB[1]), make_dp(p2, cp2, atoms_p2, vB[2]), max_k)
        d12_RB = _convolve_pairs_trunc(
            make_dp(p1, cp1, atoms_p1, max(vR[1], vB[1])),
            make_dp(p2, cp2, atoms_p2, max(vR[2], vB[2])),
            max_k,
        )
        cached12 = (d12_R, d12_B, d12_RB)
        d12_cache[key12] = cached12
    else:
        d12_R, d12_B, d12_RB = cached12

    d5_A = [(1, len_A - p_hi5)] + atoms_cache[5]

    # Accumulate linear weights per m <= max_k (exact linearity of add_phi / add_pair for non-negative weights)
    acc_pair_RB: dict[int, Fr] = {}
    acc_pair_RcutB: dict[int, Fr] = {}
    acc_phi_R: dict[int, Fr] = {}
    acc_phi_Rcut: dict[int, Fr] = {}
    acc_phi_B: dict[int, Fr] = {}

    all_m12 = set(d12_R.keys()) | set(d12_B.keys()) | set(d12_RB.keys())
    for m12 in all_m12:
        wR12 = d12_R.get(m12, Fr(0))
        wB12 = d12_B.get(m12, Fr(0))
        wRB12 = d12_RB.get(m12, Fr(0))
        wRo = wR12 - wRB12
        wBo = wB12 - wRB12
        assert wRo >= 0 and wBo >= 0

        lim5 = max_k // m12
        for m5, p5 in d5_A:
            if m5 > lim5:
                break
            if p5 == 0:
                continue
            m = m12 * m5
            if wRB12 > 0:
                acc_pair_RB[m] = acc_pair_RB.get(m, Fr(0)) + p5 * wRB12
            if wRo > 0:
                acc_phi_R[m] = acc_phi_R.get(m, Fr(0)) + p5 * wRo
            if wBo > 0:
                acc_phi_B[m] = acc_phi_B.get(m, Fr(0)) + p5 * wBo

        if len_B > 0:
            if wRB12 > 0:
                acc_pair_RcutB[m12] = acc_pair_RcutB.get(m12, Fr(0)) + len_B * wRB12
            if wRo > 0:
                acc_phi_Rcut[m12] = acc_phi_Rcut.get(m12, Fr(0)) + len_B * wRo
            if wBo > 0:
                acc_phi_B[m12] = acc_phi_B.get(m12, Fr(0)) + len_B * wBo
        if len_C > 0 and wR12 > 0:
            acc_phi_R[m12] = acc_phi_R.get(m12, Fr(0)) + len_C * wR12
        if len_D > 0 and wR12 > 0:
            acc_phi_Rcut[m12] = acc_phi_Rcut.get(m12, Fr(0)) + len_D * wR12
        if len_E > 0 and wB12 > 0:
            acc_phi_B[m12] = acc_phi_B.get(m12, Fr(0)) + len_E * wB12

    pmf: dict[int, Fr] = {}

    def add_phi(m: int, wt: Fr, qb: Fr) -> None:
        if wt <= 0:
            return
        if 2 * m <= max_k and qb > qmax:
            k2 = 2 * m
            pmf[k2] = pmf.get(k2, Fr(0)) + wt * (qb - qmax)
        hi = qmax
        a = 2
        p3 = 27
        while (1 + a) * m <= max_k:
            lo = c3_cap / Fr(p3)
            if hi > lo:
                ka = (1 + a) * m
                pmf[ka] = pmf.get(ka, Fr(0)) + wt * (hi - lo)
                hi = lo
            a += 1
            p3 *= 3

    def add_pair(m: int, wt: Fr, qa: Fr, qb: Fr) -> None:
        if wt <= 0:
            return
        if qa >= qb:
            add_phi(m, wt, qa)
            mn = qb
        else:
            add_phi(m, wt, qb)
            mn = qa
        if m <= max_k and mn > 0:
            pmf[m] = pmf.get(m, Fr(0)) + wt * mn

    for m, wt in acc_pair_RB.items():
        add_pair(m, wt, qR, qB)
    for m, wt in acc_pair_RcutB.items():
        add_pair(m, wt, qRcut, qB)
    for m, wt in acc_phi_R.items():
        add_phi(m, wt, qR)
    for m, wt in acc_phi_Rcut.items():
        add_phi(m, wt, qRcut)
    for m, wt in acc_phi_B.items():
        add_phi(m, wt, qB)

    exc = _exc_from_pmf(E1_br0, M_br0, pmf, max_k)
    return exc, M_br0, E3_br0


# ---------------------------------------------------------------------------
# Step 3, Step 4, Step 5: Per-certificate evaluation
# ---------------------------------------------------------------------------

def _scale_exc_list(exc_fr: list[Fr], S: int) -> list[int]:
    return [ceil_div(S * x.numerator, x.denominator) for x in exc_fr]


def evaluate_single_certificate(
    tag: str,
    cfg: dict[str, Any],
    mode_override: str | None,
    params: dict[str, Any],
    odd_primes: Any,
    G: list[int],
    trans_idx: list[list[int]],
) -> dict[str, Any]:
    S: int = params["scale_S"]
    B_head: int = params["B_head"]
    N_cut: int = params["N_cut"]
    th_n: int = params["th_n"]
    th_d: int = params["th_d"]
    max_k: int = params["max_k"]
    r_lim: int = params["r_lim"]

    cert_type: str = mode_override if mode_override is not None else cfg["type"]
    R = len(G)
    g_max = G[-1]

    L_list: list[Fr] = []
    exc_int_list: list[list[int]] = []
    group_names: list[str] = []
    max_cov_exact: Fr | None = None
    min_M_minus_1mL_exact: Fr | None = None

    if cert_type == "fixed_head":
        head_primes = [require_exact_int(p, f"{tag}.head_primes") for p in cfg["head_primes"]]
        H_excl = set(head_primes)
        L_list = [exact_L_H_fixed(head_primes)]
        exc_fr, _, e3_0 = exact_exc_fixed(head_primes, max_k, Fr(2, 1))
        exc_int_list = [_scale_exc_list(exc_fr, S)]
        group_names = ["fixed_head"]

    elif cert_type == "transversal_sigma":
        base_primes = [require_exact_int(p, f"{tag}.base_primes") for p in cfg["base_primes"]]
        p0 = require_exact_int(cfg["p0"], f"{tag}.p0")
        sig_raw = cfg["sigma"]
        assert isinstance(sig_raw, list) and len(sig_raw) == 2
        sig = Fr(require_exact_int(sig_raw[0], f"{tag}.sigma[0]"), require_exact_int(sig_raw[1], f"{tag}.sigma[1]"))
        H_excl = set(base_primes)

        # Verify p0 is prime and find least prime > p0
        idx_p0 = bisect_left(odd_primes, p0)
        assert idx_p0 < len(odd_primes) and odd_primes[idx_p0] == p0
        p0_next = int(odd_primes[idx_p0 + 1])

        if len(base_primes) == 3:
            assert Fr(1, p0 - 2) < sig
        elif len(base_primes) == 2:
            assert Fr(1, p0 - 2) + Fr(1, p0_next - 2) < sig
        else:
            raise ValueError(f"Unexpected base_primes length for {tag}: {base_primes!r}")

        L_list = [exact_L_H_transversal(base_primes, sig)]
        exc_fr, _, e3_0 = exact_exc_transversal(base_primes, p0, sig, max_k, r_lim)
        exc_int_list = [_scale_exc_list(exc_fr, S)]
        group_names = ["transversal_sigma"]

    elif cert_type in ("branch_livebox", "cell45_livebox"):
        head_primes = [require_exact_int(p, f"{tag}.head_primes") for p in cfg["head_primes"]]
        assert len(head_primes) == 4 and head_primes[0] == 3 and head_primes[1] == 5
        H_excl = set(head_primes)
        p1, p2 = head_primes[2], head_primes[3]
        rest = [5, p1, p2]
        s_bud = [Fr(1, 3), Fr(1, p1 - 2), Fr(1, p2 - 2)]
        sum_s = s_bud[0] + s_bud[1] + s_bud[2]
        non3 = (
            s_bud[0] * s_bud[1]
            + s_bud[0] * s_bud[2]
            + s_bud[1] * s_bud[2]
            + s_bud[0] * s_bud[1] * s_bud[2]
        )

        _, _, e3_0 = exact_exc_fixed(head_primes, max_k, Fr(2, 1))
        exc_c1_fr, _, e3_c1 = exact_exc_fixed(head_primes, max_k, Fr(18, 11))
        assert e3_c1 <= e3_0
        exc_c0_fr, _, e3_c0 = exact_exc_fixed(head_primes, max_k, Fr(6, 5))
        assert e3_c0 <= e3_0
        L_c1 = Fr(9, 11) * sum_s + Fr(20, 11) * non3
        L_c0 = Fr(3, 5) * sum_s + Fr(8, 5) * non3
        assert Fr(0) <= L_c1 < Fr(1) and Fr(0) <= L_c0 < Fr(1)

        atoms_cache = {
            5: _build_atoms_p(5, max_k),
            p1: _build_atoms_p(p1, max_k),
            p2: _build_atoms_p(p2, max_k),
        }
        d12_cache: dict[tuple[Fr, Fr, Fr, Fr], tuple[dict[int, Fr], dict[int, Fr], dict[int, Fr]]] = {}
        # Cache exact_exc_cell45_livebox by (M3_s, qR, qRcut_eff, qB, qmax, q0_eff, vR, vB, w0)
        # Wait: even simpler and 100% exact: cache by (M3_s, q, tuple(vR), tuple(vB), w0)
        # while STILL checking assert M_br0 >= 1 - L_v for every endpoint!
        exc_livebox_cache: dict[tuple[Any, ...], tuple[list[int], Fr, Fr]] = {}

        def register_case2_group(
            grp_name: str,
            verts: tuple[tuple[Fr, tuple[Fr, ...]], ...],
            y5_mode: str,
            w0: Fr,
        ) -> None:
            nonlocal max_cov_exact, min_M_minus_1mL_exact
            for M3_s, q in verts:
                for ch in product((0, 1, 2), repeat=3):
                    vR = [s_bud[j] if ch[j] == 0 else Fr(0) for j in range(3)]
                    vB = [s_bud[j] if ch[j] == 1 else Fr(0) for j in range(3)]
                    L_v, mc = max_L_subcase_exact(p1, p2, M3_s, q, vR, vB, y5_mode, w0)
                    if max_cov_exact is None or mc > max_cov_exact:
                        max_cov_exact = mc

                    # When w0 == 0, Helper 2G depends only on (M3_s, qR, qB, qmax, vR, vB, w0)
                    # Let's key strictly on exact (M3_s, q, tuple(vR), tuple(vB), w0)
                    # AND note SubA vs SubB_w0 share (M3_s, q, vR, vB, 0) for verts_s_3!
                    ckey = (M3_s, q, tuple(vR), tuple(vB), w0)
                    cached_ex = exc_livebox_cache.get(ckey)
                    if cached_ex is None:
                        exc_fr, M_br0, E3_br0 = exact_exc_cell45_livebox(
                            rest, M3_s, q, vR, vB, w0, max_k, e3_0, L_v, atoms_cache, d12_cache
                        )
                        exc_i = _scale_exc_list(exc_fr, S)
                        exc_livebox_cache[ckey] = (exc_i, M_br0, E3_br0)
                    else:
                        exc_i, M_br0, E3_br0 = cached_ex
                        assert E3_br0 <= e3_0
                        assert M_br0 >= Fr(1) - L_v

                    slack = M_br0 - (Fr(1) - L_v)
                    if min_M_minus_1mL_exact is None or slack < min_M_minus_1mL_exact:
                        min_M_minus_1mL_exact = slack

                    L_list.append(L_v)
                    exc_int_list.append(exc_i)
                    group_names.append(grp_name)

        if cert_type == "branch_livebox":
            register_case2_group("Case2_unsplit", VERTS_S_3, "UNSPLIT", Fr(0))
        else:
            register_case2_group("SubA", VERTS_S_3, "B", Fr(0))
            register_case2_group("SubB_w4_15", VERTS_S_4, "R0", Fr(4, 15))
            register_case2_group("SubB_w0", VERTS_S_4, "R0", Fr(0))

        L_list.append(L_c1)
        exc_int_list.append(_scale_exc_list(exc_c1_fr, S))
        group_names.append("Case1")

        L_list.append(L_c0)
        exc_int_list.append(_scale_exc_list(exc_c0_fr, S))
        group_names.append("Case0")

        expected_nv = 83 if cert_type == "branch_livebox" else 299
        assert len(L_list) == expected_nv
    else:
        raise ValueError(f"Unsupported certificate type for {tag}: {cert_type!r}")

    n_v = len(L_list)

    # Parse and strictly validate head_schedule
    idx_B = bisect_right(odd_primes, B_head)
    P_head = [int(odd_primes[i]) for i in range(idx_B) if int(odd_primes[i]) not in H_excl]

    sched_raw = cfg["head_schedule"]
    sched: dict[int, Fr] = {}
    for row in sched_raw:
        assert isinstance(row, list) and len(row) == 3
        p_s = require_exact_int(row[0], f"{tag}.head_schedule.p")
        gn = require_exact_int(row[1], f"{tag}.head_schedule.gn")
        gd = require_exact_int(row[2], f"{tag}.head_schedule.gd")
        assert 0 < gd < gn < p_s * gd
        if p_s in sched:
            raise ValueError(f"Duplicate prime {p_s} in {tag}.head_schedule")
        sched[p_s] = Fr(gn, gd)
    assert sorted(sched.keys()) == P_head

    # Deduplicate identical exc_int vectors and transpose by k for exact rapid inner loop
    uid_map: dict[tuple[int, ...], int] = {}
    exc_u_list: list[list[int]] = []
    v_to_u: list[int] = []
    for ev in exc_int_list:
        t = tuple(ev)
        u = uid_map.get(t)
        if u is None:
            u = len(exc_u_list)
            uid_map[t] = u
            exc_u_list.append(ev)
        v_to_u.append(u)
    n_u = len(exc_u_list)
    exc_u_by_k: list[list[int]] = [[exc_u_list[u][k] for u in range(n_u)] for k in range(max_k + 2)]
    exc_0_list = [exc_int_list[v][0] for v in range(n_v)]

    Ln_list = [L_v.numerator for L_v in L_list]
    Ld_list = [L_v.denominator for L_v in L_list]
    Ld_minus_Ln_list = [Ld_list[v] - Ln_list[v] for v in range(n_v)]

    # Step 4 initialization
    e3_0_int = ceil_div(S * e3_0.numerator, e3_0.denominator)
    M_max_plus1_sq = (g_max + 1) ** 2
    prob = [0] * R
    prob[0] = S
    M3 = S
    head_loss_v = [0] * n_v
    head_J_base = 0
    tail_Y = 0
    tail_X = 0
    tail_J_base = 0
    rm1 = R - 1

    # Head DP loop: p in P_head (all p <= B_head, p not in H_excl)
    for p in P_head:
        gam = sched[p]
        pm1 = p - 1
        Kp = Fr(pm1) * (Fr(1) - Fr(1) / gam)
        Kn = Kp.numerator
        Kd = Kp.denominator
        kp_plus_1_n = Kn + Kd
        fac = gam / Fr(pm1)
        Fn = fac.numerator
        Fd = fac.denominator

        k0, rem_t = divmod(kp_plus_1_n, Kd)
        g_lo = (k0 - max_k) if rem_t == 0 else (k0 - max_k + 1)
        j_split1 = bisect_left(G, g_lo)
        j_split2 = bisect_right(G, k0)

        # Subbranch 1b: 0 <= j < j_split1 (G[j] * Kd <= kp_plus_1_n and t_n > max_k * Kd)
        sum_px_hi = 0
        if j_split1 > 0:
            num_hi = 4 * e3_0_int * Kd * Kd
            for j in range(j_split1):
                pj = prob[j]
                if pj:
                    t_n = kp_plus_1_n - G[j] * Kd
                    den_hi = 27 * t_n * t_n
                    sum_px_hi += pj * ((num_hi + den_hi - 1) // den_hi)

        # Subbranch 1a: j_split1 <= j < j_split2 (0 <= t_n <= max_k * Kd)
        if n_u == 1:
            sum_lo_0 = 0
            e_single = exc_u_list[0]
            if rem_t == 0:
                for j in range(j_split1, j_split2):
                    pj = prob[j]
                    if pj:
                        sum_lo_0 += pj * e_single[k0 - G[j]]
            else:
                a = Kd - rem_t
                b = rem_t
                Kd_m1 = Kd - 1
                for j in range(j_split1, j_split2):
                    pj = prob[j]
                    if pj:
                        k = k0 - G[j]
                        sum_lo_0 += pj * ((a * e_single[k] + b * e_single[k + 1] + Kd_m1) // Kd)
            sum_px_lo_u = [sum_lo_0]
        else:
            sum_px_lo_u = [0] * n_u
            if rem_t == 0:
                for j in range(j_split1, j_split2):
                    pj = prob[j]
                    if pj:
                        ek = exc_u_by_k[k0 - G[j]]
                        for u in range(n_u):
                            sum_px_lo_u[u] += pj * ek[u]
            else:
                a = Kd - rem_t
                b = rem_t
                Kd_m1 = Kd - 1
                for j in range(j_split1, j_split2):
                    pj = prob[j]
                    if pj:
                        k = k0 - G[j]
                        ek = exc_u_by_k[k]
                        ek1 = exc_u_by_k[k + 1]
                        for u in range(n_u):
                            sum_px_lo_u[u] += pj * ((a * ek[u] + b * ek1[u] + Kd_m1) // Kd)

        # Branch 2: j_split2 <= j < R (G[j] * Kd > kp_plus_1_n)
        prob_neg_sum = 0
        pj_g_sum = 0
        for j in range(j_split2, R):
            pj = prob[j]
            if pj:
                prob_neg_sum += pj
                pj_g_sum += pj * G[j]
        jb_num_sum = Kd * pj_g_sum - kp_plus_1_n * prob_neg_sum

        # Update head_J_base and head_loss_v
        Fd_Kd = Fd * Kd
        Fd_S = Fd * S
        Fd_Msq = Fd * M_max_plus1_sq
        Fn_jb = Fn * jb_num_sum
        Fn_M3 = Fn * M3
        Fn_pneg = Fn * prob_neg_sum

        head_J_base += ((Fn_jb + Fd_Kd - 1) // Fd_Kd) + ((Fn_M3 + Fd_Msq - 1) // Fd_Msq)

        if n_v == 1:
            Ld0 = Ld_list[0]
            dm0 = Ld_minus_Ln_list[0]
            den3 = Fd_Kd * Ld0
            den4 = Fd_Msq * Ld0
            head_loss_v[0] += (
                ((Fn * (sum_px_lo_u[0] + sum_px_hi) + Fd_S - 1) // Fd_S)
                + ((Fn_pneg * exc_0_list[0] + Fd_S - 1) // Fd_S)
                + ((Fn_jb * dm0 + den3 - 1) // den3)
                + ((Fn_M3 * dm0 + den4 - 1) // den4)
            )
        else:
            # Compute term 1 per unique u first
            t1_u = [(Fn * (sum_px_lo_u[u] + sum_px_hi) + Fd_S - 1) // Fd_S for u in range(n_u)]
            for v in range(n_v):
                Ldv = Ld_list[v]
                dmv = Ld_minus_Ln_list[v]
                den3 = Fd_Kd * Ldv
                den4 = Fd_Msq * Ldv
                head_loss_v[v] += (
                    t1_u[v_to_u[v]]
                    + ((Fn_pneg * exc_0_list[v] + Fd_S - 1) // Fd_S)
                    + ((Fn_jb * dmv + den3 - 1) // den3)
                    + ((Fn_M3 * dmv + den4 - 1) // den4)
                )

        # Cubic moment update
        e3_fac = Fr(1) + gam * Fr(7 * p * p - 2 * p + 1, pm1 * pm1 * pm1)
        e3_n = e3_fac.numerator
        e3_d = e3_fac.denominator
        M3 = (M3 * e3_n + e3_d - 1) // e3_d

        # Grid transition
        ac = 20 if p <= 100 else (10 if p <= 2000 else 6)
        rem = Fr(1)
        p_pow = p
        # a = 0 (mult = 1, idx2 == j)
        tn = gam / Fr(p_pow)
        kp0 = rem - tn
        assert kp0 >= 0
        rem = tn
        p_pow *= p
        kn0, kd0 = kp0.numerator, kp0.denominator
        kd0_m1 = kd0 - 1
        new_prob = [(pj * kn0 + kd0_m1) // kd0 if pj else 0 for pj in prob]

        # Collect non-zero entries once for a = 1 .. ac - 1 and rem
        nz = [(j, pj) for j, pj in enumerate(prob) if pj]
        for a in range(1, ac):
            tn = gam / Fr(p_pow)
            kp = rem - tn
            assert kp >= 0
            rem = tn
            p_pow *= p
            kn, kd = kp.numerator, kp.denominator
            kd_m1 = kd - 1
            tidx = trans_idx[1 + a]
            for j, pj in nz:
                new_prob[tidx[j]] += (pj * kn + kd_m1) // kd

        rem_n, rem_d = rem.numerator, rem.denominator
        rem_d_m1 = rem_d - 1
        tail_add = 0
        for _, pj in nz:
            tail_add += (pj * rem_n + rem_d_m1) // rem_d
        new_prob[rm1] += tail_add
        prob = new_prob

    # Tail loop: B_head < p <= N_cut (note: check p not in H_excl if any H_excl > B_head)
    th_d_sq = th_d * th_d
    th_n_sq = th_n * th_n
    one_m_th_sq = (th_d - th_n) * (th_d - th_n)
    c_Y_num = 32 * th_d_sq
    c_Y_den = 27 * one_m_th_sq
    c_X_num = 32 * e3_0_int * th_d_sq
    c_X_den = 27 * th_n_sq

    has_large_excl = any(h > B_head for h in H_excl)
    n_primes_tot = len(odd_primes)
    for i in range(idx_B, n_primes_tot):
        p = int(odd_primes[i])
        if has_large_excl and p in H_excl:
            continue
        pm1 = p - 1
        pm1_3 = pm1 * pm1 * pm1
        dY = c_Y_den * pm1_3
        dX = c_X_den * pm1_3
        dJ = 27 * pm1_3
        tail_Y += (c_Y_num * M3 + dY - 1) // dY
        tail_X += (c_X_num + dX - 1) // dX
        tail_J_base += (32 * M3 + dJ - 1) // dJ
        M3 = (M3 * (pm1_3 + 2 * (7 * p * p - 2 * p + 1)) + pm1_3 - 1) // pm1_3

    # Step 5: Terminal terms & output totals
    N_cut_sq = N_cut * N_cut
    term_Y = ceil_div(32 * M3 * 37 * 2 * 40 * th_d_sq, 27 * one_m_th_sq * 10 * 24 * 3 * N_cut_sq)
    term_J_base = ceil_div(32 * M3 * 37 * 2 * 40, 27 * 10 * 24 * 3 * N_cut_sq)
    term_X_fr = Fr(16, 27) * e3_0 / (Fr(th_n, th_d) ** 2 * Fr(N_cut - 1) * Fr(N_cut))
    term_X = ceil_div(S * term_X_fr.numerator, term_X_fr.denominator)

    J_base_int = head_J_base + tail_J_base + term_J_base
    tail_tot = tail_Y + tail_X + term_Y + term_X

    OBJ_list = [
        ceil_div(S * Ln_list[v], Ld_list[v]) + head_loss_v[v] + tail_tot
        for v in range(n_v)
    ]

    worst_idx = max(range(n_v), key=lambda v: OBJ_list[v])
    max_OBJ = OBJ_list[worst_idx]
    worst_L_H = L_list[worst_idx]
    max_L_H = max(L_list)

    if mode_override is not None:
        # Ablation output format
        return {
            "n_endpoints_checked": n_v,
            "max_OBJ_int": str(max_OBJ),
            "worst_L_H": frac_str(worst_L_H),
            "max_L_H": frac_str(max_L_H),
            "J_base_int": str(J_base_int),
            "M3_final": str(M3),
        }

    result: dict[str, Any] = {
        "type": cert_type,
        "n_endpoints_checked": n_v,
        "OBJ_int": str(max_OBJ),
        "worst_L_H": frac_str(worst_L_H),
        "J_base_int": str(J_base_int),
        "head_J_base": str(head_J_base),
        "tail_J_base": str(tail_J_base),
        "term_J_base": str(term_J_base),
        "tail_Y": str(tail_Y),
        "tail_X": str(tail_X),
        "term_Y": str(term_Y),
        "term_X": str(term_X),
        "M3_final": str(M3),
    }

    if cert_type in ("branch_livebox", "cell45_livebox"):
        assert max_cov_exact is not None and min_M_minus_1mL_exact is not None
        result["max_L_H"] = frac_str(max_L_H)
        result["max_cov_exact"] = frac_str(max_cov_exact)
        result["min_M_minus_1mL_exact"] = frac_str(min_M_minus_1mL_exact)
        ordered_groups = (
            ("Case2_unsplit", "Case1", "Case0")
            if cert_type == "branch_livebox"
            else ("SubA", "SubB_w4_15", "SubB_w0", "Case1", "Case0")
        )
        groups_out: dict[str, Any] = {}
        for gname in ordered_groups:
            idxs = [v for v, gn in enumerate(group_names) if gn == gname]
            assert len(idxs) > 0
            g_worst_idx = max(idxs, key=lambda v: OBJ_list[v])
            g_max_obj = OBJ_list[g_worst_idx]
            g_worst_L = L_list[g_worst_idx]
            g_max_L = max(L_list[v] for v in idxs)
            groups_out[gname] = {
                "count": len(idxs),
                "max_OBJ_int": str(g_max_obj),
                "worst_L_H": frac_str(g_worst_L),
                "max_L_H": frac_str(g_max_L),
            }
        result["groups"] = groups_out

    return result


# ---------------------------------------------------------------------------
# Multiprocessing worker state (shared read-only prime array)
# ---------------------------------------------------------------------------

_WORKER_SHM: SharedMemory | None = None
_WORKER_PRIMES: Any = None
_WORKER_G: list[int] | None = None
_WORKER_TRANS_IDX: list[list[int]] | None = None
_WORKER_PARAMS: dict[str, Any] | None = None


def _init_worker(
    shm_name: str,
    n_primes: int,
    G: list[int],
    trans_idx: list[list[int]],
    params: dict[str, Any],
) -> None:
    global _WORKER_SHM, _WORKER_PRIMES, _WORKER_G, _WORKER_TRANS_IDX, _WORKER_PARAMS
    _WORKER_SHM = SharedMemory(name=shm_name, create=False)
    _WORKER_PRIMES = memoryview(_WORKER_SHM.buf).cast("I")[:n_primes]
    _WORKER_G = G
    _WORKER_TRANS_IDX = trans_idx
    _WORKER_PARAMS = params


def _worker_run(job: tuple[str, str, dict[str, Any], str | None]) -> tuple[str, str, dict[str, Any]]:
    kind, tag, cfg, mode_override = job
    assert _WORKER_PRIMES is not None and _WORKER_G is not None
    assert _WORKER_TRANS_IDX is not None and _WORKER_PARAMS is not None
    res = evaluate_single_certificate(
        tag, cfg, mode_override, _WORKER_PARAMS, _WORKER_PRIMES, _WORKER_G, _WORKER_TRANS_IDX
    )
    return kind, tag, res


# ---------------------------------------------------------------------------
# CLI entry point
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    t0_ns = time.monotonic_ns()
    parser = argparse.ArgumentParser(
        description="Independent blind exact zero-float scale-10^30 V8 verifier."
    )
    parser.add_argument("--schedules", required=True, help="Path to schedules_v8.json")
    parser.add_argument("--out", default=None, help="Optional output path for pretty JSON")
    parser.add_argument(
        "--with-ablation",
        action="store_true",
        help="Also evaluate the 83-endpoint unsplit no-45 ablation on V8_35_11_17",
    )
    parser.add_argument(
        "--only",
        default=None,
        help="Optional single certificate tag to compute into 'certificates'",
    )
    args = parser.parse_args(argv)

    data = load_strict_json(args.schedules)
    assert data.get("schema") == "erdos7_v8_all22_schedules"

    S = require_exact_int(data["scale_S"], "scale_S")
    B_head = require_exact_int(data["B_head"], "B_head")
    N_cut = require_exact_int(data["N_cut"], "N_cut")
    N_cut_exp = require_exact_int(data["N_cut_exp"], "N_cut_exp")
    theta = data["theta"]
    assert isinstance(theta, list) and len(theta) == 2
    th_n = require_exact_int(theta[0], "theta[0]")
    th_d = require_exact_int(theta[1], "theta[1]")
    max_k = require_exact_int(data["max_k"], "max_k")
    r_lim = require_exact_int(data["r_lim"], "r_lim")
    grid_spec = data["grid_spec"]
    certs_in = data["certificates"]
    assert isinstance(certs_in, dict) and len(certs_in) > 0

    G, exact_up_to = build_grid(grid_spec)
    g_max = G[-1]

    run_global_assertions(N_cut, N_cut_exp, th_n, th_d, max_k, r_lim, g_max, B_head)

    if args.only is not None:
        if args.only not in certs_in:
            raise ValueError(f"Requested --only tag {args.only!r} not found in schedules")
        selected_tags = [args.only]
    else:
        selected_tags = list(certs_in.keys())

    odd_primes = sieve_odd_primes(N_cut)
    n_primes = len(odd_primes)
    trans_idx = build_trans_idx(G, exact_up_to, max_mult=20)

    params = {
        "scale_S": S,
        "B_head": B_head,
        "N_cut": N_cut,
        "th_n": th_n,
        "th_d": th_d,
        "max_k": max_k,
        "r_lim": r_lim,
    }

    jobs: list[tuple[str, str, dict[str, Any], str | None]] = [
        ("cert", tag, certs_in[tag], None) for tag in selected_tags
    ]
    if args.with_ablation:
        if "V8_35_11_17" not in certs_in:
            raise ValueError("--with-ablation requires 'V8_35_11_17' in schedules")
        jobs.append(("ablation", "V8_35_11_17", certs_in["V8_35_11_17"], "branch_livebox"))

    cert_results: dict[str, Any] = {}
    ablation_result: dict[str, Any] | None = None

    if len(jobs) == 1:
        kind, tag, cfg, mode_ov = jobs[0]
        res = evaluate_single_certificate(tag, cfg, mode_ov, params, odd_primes, G, trans_idx)
        if kind == "cert":
            cert_results[tag] = res
        else:
            ablation_result = res
    else:
        raw_bytes = odd_primes.tobytes()
        shm = SharedMemory(create=True, size=len(raw_bytes))
        try:
            shm.buf[: len(raw_bytes)] = raw_bytes
            n_workers = min(len(jobs), os.cpu_count() or 1)
            with Pool(
                processes=n_workers,
                initializer=_init_worker,
                initargs=(shm.name, n_primes, G, trans_idx, params),
            ) as pool:
                for kind, tag, res in pool.imap_unordered(_worker_run, jobs):
                    if kind == "cert":
                        cert_results[tag] = res
                    else:
                        ablation_result = res
        finally:
            shm.close()
            try:
                shm.unlink()
            except FileNotFoundError:
                pass

    ordered_certs = {tag: cert_results[tag] for tag in selected_tags}
    output: dict[str, Any] = {
        "schema": "erdos7_v8_all22_exact_receipt",
        "scale_S": str(S),
        "certificates": ordered_certs,
    }
    if args.with_ablation:
        assert ablation_result is not None
        output["ablation_no45_V8_35_11_17"] = ablation_result

    assert_no_floats(output)
    rendered = json.dumps(output, indent=2) + "\n"

    # Re-parse with strict zero-float parser to guarantee zero floats in serialized output
    json.loads(
        rendered,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
        object_pairs_hook=_no_duplicate_keys_hook,
    )

    if args.out is not None:
        with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(rendered)
    else:
        sys.stdout.write(rendered)

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    sys.stderr.write(f"[gemini_blind_v8_verifier] Completed {len(jobs)} job(s) in {elapsed_ms} ms\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
