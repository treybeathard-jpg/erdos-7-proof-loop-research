#!/usr/bin/env python3
"""Independent blind exact-arithmetic verifier for V10 (cert_v10_tau4_p19).

Strictly Python stdlib only, 100% zero-float integer/Fraction arithmetic.
Implements every step, assertion, strict JSON check, and exact directed-rounding
scale-10^30 calculation specified in CLAIM_V10_TAU4_P19_BLIND.txt.
"""

from __future__ import annotations

import argparse
from bisect import bisect_left
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
import itertools
import json
import math
import os
import sys
import time
from typing import Any


def ceil_div(n: int, d: int) -> int:
    if d <= 0:
        raise ValueError(f"ceil_div requires d > 0, got {d}")
    return -((-n) // d)


def _reject_float(s: str) -> Any:
    raise ValueError(f"Float literal rejected by strict JSON parser: {s!r}")


def _reject_constant(s: str) -> Any:
    raise ValueError(f"JSON constant rejected by strict JSON parser: {s!r}")


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key rejected: {k!r}")
        out[k] = v
    return out


def load_strict_json(path: str) -> Any:
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(
            fh,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_duplicate_keys,
        )


def require_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be exact int, got {type(val).__name__}: {val!r}")
    return val


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n == 2 or n == 3:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    r = math.isqrt(n)
    k = 5
    while k <= r:
        if n % k == 0 or n % (k + 2) == 0:
            return False
        k += 6
    return True


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    if limit >= 4:
        is_p[4 : limit + 1 : 2] = bytearray((limit - 4) // 2 + 1)
    r = math.isqrt(limit)
    for p in range(3, r + 1, 2):
        if is_p[p]:
            start = p * p
            step = 2 * p
            is_p[start : limit + 1 : step] = bytearray((limit - start) // step + 1)
    return [2] + [i for i in range(3, limit + 1, 2) if is_p[i]]


def build_grid(grid_spec: dict[str, Any]) -> tuple[list[int], list[list[int]]]:
    exact_up_to = require_int(grid_spec["exact_up_to"], "grid_spec.exact_up_to")
    max_val = require_int(grid_spec["max_val"], "grid_spec.max_val")
    ratio_num = require_int(grid_spec["ratio_num"], "grid_spec.ratio_num")
    ratio_den = require_int(grid_spec["ratio_den"], "grid_spec.ratio_den")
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

    R = len(G)
    g_max = G[-1]
    M2D: list[list[int]] = []
    for a in range(20):
        mul = 1 + a
        row = [0] * R
        for j in range(R):
            vn = G[j] * mul
            if vn <= exact_up_to:
                row[j] = vn - 1
            elif vn <= g_max:
                row[j] = bisect_left(G, vn)
            else:
                row[j] = R - 1
        M2D.append(row)
    return G, M2D


# ---------------------------------------------------------------------------
# Step 2A: Exact Rational Exponential Bounds & Compound-Poisson T PMF
# ---------------------------------------------------------------------------


def exp_upper_rational(x: Fr, N: int) -> Fr:
    assert Fr(0) <= x < Fr(N + 1)
    s = Fr(0)
    term = Fr(1)
    for k in range(N + 1):
        if k > 0:
            term = term * x / Fr(k)
        s += term
    np1 = Fr(N + 1)
    return s + term * (x / np1) * (np1 / (np1 - x))


def exp_neg_upper_rational(lam: Fr, M: int = 7) -> Fr:
    assert Fr(0) <= lam <= Fr(1)
    s = Fr(0)
    term = Fr(1)
    for n in range(2 * M + 1):
        if n > 0:
            term = term * (-lam) / Fr(n)
        s += term
    return s


def exp_neg_lower_rational(lam: Fr, M: int = 7) -> Fr:
    assert Fr(0) <= lam <= Fr(1)
    s = Fr(0)
    term = Fr(1)
    for n in range(2 * M + 2):
        if n > 0:
            term = term * (-lam) / Fr(n)
        s += term
    assert s > Fr(0)
    return s


def build_T_pmf_Q(
    p0: int, sigma: Fr, max_k: int, r_lim: int
) -> tuple[dict[int, Fr], Fr, Fr, Fr, Fr]:
    assert p0 >= 5 and Fr(0) <= sigma <= Fr(1, 2)
    lam = sigma * Fr(p0 - 1, p0)
    e1_T = exp_upper_rational(sigma, 14)
    e3_T = exp_upper_rational(sigma * Fr(7 * p0 * p0 - 2 * p0 + 1, (p0 - 1) ** 2), 16)
    eneg_up = exp_neg_upper_rational(lam, 7)
    eneg_lo = exp_neg_lower_rational(lam, 7)
    assert Fr(0) < eneg_lo <= eneg_up

    pz: list[tuple[int, Fr]] = [
        (1 + a, Fr(p0 - 1, p0**a)) for a in range(1, max_k)
    ]
    pmf: dict[int, Fr] = {1: eneg_up}
    cur: dict[int, Fr] = {1: Fr(1)}
    w = eneg_up
    for r in range(1, r_lim):
        w = w * lam / Fr(r)
        nxt: dict[int, Fr] = {}
        for v, pr in cur.items():
            lim = max_k // v
            for mu, mp in pz:
                if mu > lim:
                    break
                if mp > 0:
                    vm = v * mu
                    nxt[vm] = nxt.get(vm, Fr(0)) + pr * mp
        cur = nxt
        for v, pr in cur.items():
            pmf[v] = pmf.get(v, Fr(0)) + w * pr
    return pmf, e1_T, e3_T, eneg_up, eneg_lo


# ---------------------------------------------------------------------------
# Step 2B: Exact Unshrunk Excess Table
# ---------------------------------------------------------------------------


def build_unshrunk_exc_Q(
    head_primes: list[int],
    c3_cap: Fr,
    max_k: int,
    init_pmf: dict[int, Fr] | None = None,
    init_e1: Fr = Fr(1),
    init_e3: Fr = Fr(1),
) -> tuple[list[Fr], Fr]:
    pmf: dict[int, Fr] = dict(init_pmf) if init_pmf is not None else {1: Fr(1)}
    e1 = init_e1
    e3 = init_e3
    for p in head_primes:
        cp = c3_cap if p == 3 else Fr(p - 1, p - 2)
        e1 = e1 * (Fr(1) + cp / Fr(p - 1))
        e3 = e3 * (Fr(1) + cp * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3))
        pp_nz: list[tuple[int, Fr]] = []
        rem = Fr(1)
        tn = cp / Fr(p)
        for a in range(max_k):
            t2 = tn if tn < Fr(1) else Fr(1)
            mp = rem - t2
            if mp > 0:
                pp_nz.append((1 + a, mp))
            rem = t2
            tn = tn / Fr(p)
        nxt: dict[int, Fr] = {}
        for v, pr in pmf.items():
            if pr <= 0:
                continue
            lim = max_k // v
            for mu, mp in pp_nz:
                if mu > lim:
                    break
                vm = v * mu
                nxt[vm] = nxt.get(vm, Fr(0)) + pr * mp
        pmf = nxt

    exc = [Fr(0)] * (max_k + 2)
    bm = Fr(0)
    bw = Fr(0)
    for k in range(max_k + 2):
        if k > 0:
            pr = pmf.get(k - 1, Fr(0))
            bm += pr
            bw += Fr(k - 1) * pr
        val = e1 - Fr(k) + Fr(k) * bm - bw
        exc[k] = val if val > Fr(0) else Fr(0)
    return exc, e3


# ---------------------------------------------------------------------------
# Step 2C: Exact 1D Breakpoint Grid
# ---------------------------------------------------------------------------


def make_1d_Q(
    tlen: Fr, p_val: int, cp: Fr, n_exps: int, qmax: Fr | None = None
) -> tuple[list[Fr], list[int]]:
    if tlen <= Fr(0):
        return [], []
    if qmax is not None:
        assert n_exps >= 3
        rs = [tlen, min(tlen, qmax)] + [
            min(tlen, min(qmax, cp / Fr(3**a))) for a in range(3, n_exps + 1)
        ]
    else:
        assert n_exps >= 1
        rs = [min(tlen, cp / Fr(p_val**e)) for e in range(1, n_exps + 1)]
    pts = sorted(set([Fr(0), tlen] + [r for r in rs if Fr(0) < r < tlen]))
    ws: list[Fr] = []
    ls: list[int] = []
    for k in range(len(pts) - 1):
        w = pts[k + 1] - pts[k]
        if w > 0:
            mid = (pts[k] + pts[k + 1]) * Fr(1, 2)
            lv = sum(1 for r in rs if mid <= r)
            ws.append(w)
            ls.append(lv)
    return ws, ls


# ---------------------------------------------------------------------------
# Exact Integer-Cleared d-Dimensional Box Secant Evaluator
# ---------------------------------------------------------------------------


class ExactBoxSecantEngine:
    """Bit-for-bit exact d-dimensional box secant evaluator using common-denominator ints."""

    def __init__(self, exps: list[int]) -> None:
        self.exps = list(exps)
        self.d = len(exps)
        # Axis 0 is a in 1..exps[0] (size exps[0]); axis r>=1 is b_r in 0..exps[r] (size exps[r]+1).
        self.dims = [exps[0]] + [e + 1 for e in exps[1:]]
        self.strides = [1] * self.d
        for r in range(self.d - 2, -1, -1):
            self.strides[r] = self.strides[r + 1] * self.dims[r + 1]
        self.n_cells = self.strides[0] * self.dims[0]

        # Precompute exact LCM of all M = a * prod_{r>=1}(1 + b_r)
        lcm_m = 1
        for a in range(1, exps[0] + 1):
            lcm_m = math.lcm(lcm_m, a)
        # For products, lcm over all tuples (a, b_1, ..., b_{d-1}) equals product of per-axis lcms!
        for e in exps[1:]:
            axis_lcm = 1
            for b in range(e + 1):
                axis_lcm = math.lcm(axis_lcm, 1 + b)
            lcm_m *= axis_lcm
        self.L_M = lcm_m

        self._raw_boxes: dict[Any, tuple[dict[int, tuple[int, int, Fr]], Fr]] = {}
        self._compiled_boxes: dict[Any, list[tuple[int, int, int, int, int]]] = {}
        self.D_all = 1
        self._eval_cache: dict[tuple[Any, Fr], tuple[Fr, list[int]]] = {}
        self._compiled = False

    def register_box(
        self, key: Any, axes_1d: list[tuple[list[Fr], list[int]]]
    ) -> Fr:
        if key in self._raw_boxes:
            return self._raw_boxes[key][1]
        assert not self._compiled
        assert len(axes_1d) == self.d

        # Build sparse outer product iteratively
        # Each entry: (flat_idx, a0_prod, a_val, wt)
        w0, l0 = axes_1d[0]
        for lv in l0:
            assert 1 <= lv <= self.exps[0], f"Expected a >= 1, got {lv}"
        st0 = self.strides[0]
        # Aggregate per-axis first (in case an axis ever has repeated levels)
        cur_list: list[tuple[int, int, int, Fr]] = []
        agg0: dict[int, Fr] = {}
        for w, lv in zip(w0, l0):
            if w > 0:
                agg0[lv] = agg0.get(lv, Fr(0)) + w
        for lv, w in agg0.items():
            cur_list.append(((lv - 1) * st0, 1, lv, w))

        for axis in range(1, self.d):
            wr, lr = axes_1d[axis]
            aggr: dict[int, Fr] = {}
            for w, lv in zip(wr, lr):
                if w > 0:
                    assert 0 <= lv <= self.exps[axis]
                    aggr[lv] = aggr.get(lv, Fr(0)) + w
            str_r = self.strides[axis]
            nxt_list: list[tuple[int, int, int, Fr]] = []
            for flat_p, a0_p, a_val, wt_p in cur_list:
                for lv, w in aggr.items():
                    nxt_list.append(
                        (flat_p + lv * str_r, a0_p * (1 + lv), a_val, wt_p * w)
                    )
            cur_list = nxt_list

        hist: dict[int, tuple[int, int, Fr]] = {}
        total_w = Fr(0)
        for flat, a0, a_val, wt in cur_list:
            if wt <= 0:
                continue
            total_w += wt
            if flat in hist:
                old_a0, old_m, old_wt = hist[flat]
                assert old_a0 == a0 and old_m == a_val * a0
                hist[flat] = (old_a0, old_m, old_wt + wt)
            else:
                hist[flat] = (a0, a_val * a0, wt)

        self._raw_boxes[key] = (hist, total_w)
        return total_w

    def compile(self) -> None:
        if self._compiled:
            return
        d_all = 1
        for hist, _ in self._raw_boxes.values():
            for _, _, wt in hist.values():
                d_all = math.lcm(d_all, wt.denominator)
        self.D_all = d_all
        L_M = self.L_M
        for key, (hist, _) in self._raw_boxes.items():
            cells: list[tuple[int, int, int, int, int]] = []
            for flat, (a0, m_val, wt) in hist.items():
                wt_int = wt.numerator * (d_all // wt.denominator)
                assert L_M % m_val == 0
                wt_over_m_int = wt_int * (L_M // m_val)
                cells.append((flat, a0, m_val, wt_int, wt_over_m_int))
            self._compiled_boxes[key] = cells
        self._compiled = True

    def box_total_weight(self, key: Any) -> Fr:
        return self._raw_boxes[key][1]

    def eval_box(self, key: Any, t_fr: Fr) -> tuple[Fr, list[int]]:
        cache_key = (key, t_fr)
        res = self._eval_cache.get(cache_key)
        if res is not None:
            return res
        assert self._compiled
        t_n = t_fr.numerator
        t_d = t_fr.denominator
        cells = self._compiled_boxes[key]
        S = [0] * self.n_cells
        base_num = 0

        if t_n == 0:
            L_M = self.L_M
            for flat, a0, _m_val, wt_int, _wt_over_m_int in cells:
                base_num += wt_int * a0
                S[flat] = wt_int * L_M
        else:
            for flat, a0, m_val, wt_int, wt_over_m_int in cells:
                a0_td = a0 * t_d
                b0_num = a0_td - t_n if a0_td > t_n else 0
                am_td = a0_td + m_val * t_d
                bM_num = am_td - t_n if am_td > t_n else 0
                if b0_num:
                    base_num += wt_int * b0_num
                diff_num = bM_num - b0_num
                if diff_num:
                    S[flat] = wt_over_m_int * diff_num

        # Exact d-dimensional backward suffix sum
        n_cells = self.n_cells
        for r in range(self.d - 1, -1, -1):
            st = self.strides[r]
            dim = self.dims[r]
            if dim <= 1:
                continue
            blk = st * dim
            if st == 1:
                for base_i in range(0, n_cells, blk):
                    for idx in range(base_i + dim - 2, base_i - 1, -1):
                        S[idx] += S[idx + 1]
            else:
                for base_i in range(0, n_cells, blk):
                    for k in range(dim - 2, -1, -1):
                        dst = base_i + k * st
                        src = dst + st
                        for off in range(st):
                            S[dst + off] += S[src + off]

        base_fr = Fr(base_num, self.D_all * t_d)
        res = (base_fr, S)
        self._eval_cache[cache_key] = res
        return res


# ---------------------------------------------------------------------------
# Vertices
# ---------------------------------------------------------------------------

VERTS_S_3: list[tuple[str, Fr, list[Fr]]] = [
    ("v_B", Fr(1, 2), [Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9)]),
    ("v_R", Fr(1, 2), [Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9)]),
    ("v_none", Fr(5, 9), [Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5)]),
]

VERTS_S_4: list[tuple[str, Fr, list[Fr]]] = [
    ("v_B", Fr(1, 2), [Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(1, 9)]),
    ("v_R_other", Fr(1, 2), [Fr(2, 9), Fr(2, 9), Fr(1, 9), Fr(2, 9), Fr(2, 9)]),
    ("v_R_0", Fr(1, 2), [Fr(1, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9), Fr(2, 9)]),
    ("v_none", Fr(5, 9), [Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5), Fr(1, 5)]),
]


# ---------------------------------------------------------------------------
# Step 2D: Exact 5-Prime cell45 Endpoints (893 endpoints)
# ---------------------------------------------------------------------------


def _pair_disc_int(w0: int, w1: int, w2: int, w3: int, w4: int) -> int:
    sR = w0 + w1 + w2
    sB = w3 + w4
    mx = w0
    if w1 > mx:
        mx = w1
    if w2 > mx:
        mx = w2
    if w3 > mx:
        mx = w3
    if w4 > mx:
        mx = w4
    return sR + sB + (sR if sR >= sB else sB) + mx


def max_L_5prime_Q(
    p1: int,
    p2: int,
    p3: int,
    s: list[Fr],
    sum_s: Fr,
    pair_sum: Fr,
    hi_non3: Fr,
    M3_s: Fr,
    q: list[Fr],
    vR: list[Fr],
    vB: list[Fr],
    y5_mode: str,
    w0: Fr,
) -> Fr:
    c3 = Fr(1, 18) / M3_s
    pR = q[0] + q[1] + q[2]
    pB = q[3] + q[4]
    m3_mult = Fr(1) + max(pR, pB) + max(q) + c3
    base = c3 * sum_s + c3 * pair_sum + hi_non3 * m3_mult

    d1 = p1 - 2
    d2 = p2 - 2
    d3 = p3 - 2
    D = 45 * 15 * d1 * d2 * d3

    q_int: list[int] = []
    for qi in q:
        q45 = qi * 45
        assert q45.denominator == 1
        q_int.append(q45.numerator)
    assert sum(q_int) == 45
    q0, q1, q2, q3, q4 = q_int

    vR0_f = vR[0] * 15
    vB0_f = vB[0] * 15
    assert vR0_f.denominator == 1 and vB0_f.denominator == 1
    vR0_i, vB0_i = vR0_f.numerator, vB0_f.numerator

    if y5_mode == "B":
        cands5_i = [(ym, yh, 4, 1) for ym in (3, 4) for yh in range(5)]
    elif y5_mode == "R0":
        w0_f = w0 * 15
        assert w0_f.denominator == 1
        w0_i = w0_f.numerator
        cands5_i = [(0, yh, w0_i, 1) for yh in range(5)]
    else:
        raise ValueError(f"Unknown y5_mode: {y5_mode!r}")

    r0_list: list[tuple[int, int, int, int, int]] = []
    for ym, yh, wm_i, wh_i in cands5_i:
        r0 = [
            15
            - (
                (vR0_i if i < 3 else vB0_i)
                + (wm_i if i == ym else 0)
                + (wh_i if i == yh else 0)
            )
            for i in range(5)
        ]
        assert r0[0] > 0 and r0[1] > 0 and r0[2] > 0 and r0[3] > 0 and r0[4] > 0
        r0_list.append((r0[0], r0[1], r0[2], r0[3], r0[4]))

    r_j_arrs: list[list[tuple[int, int, int, int, int]]] = []
    for j, dj in ((1, d1), (2, d2), (3, d3)):
        vRj_f = vR[j] * dj
        vBj_f = vB[j] * dj
        assert vRj_f.denominator == 1 and vBj_f.denominator == 1
        vRj_i, vBj_i = vRj_f.numerator, vBj_f.numerator
        arr: list[tuple[int, int, int, int, int]] = []
        for y in range(5):
            row = [
                dj - (vRj_i if i < 3 else vBj_i) - (1 if i == y else 0)
                for i in range(5)
            ]
            assert (
                row[0] > 0 and row[1] > 0 and row[2] > 0 and row[3] > 0 and row[4] > 0
            )
            arr.append((row[0], row[1], row[2], row[3], row[4]))
        r_j_arrs.append(arr)
    r1_arr, r2_arr, r3_arr = r_j_arrs

    # Precompute the 6 pair discriminant tables (all scaled by exact denominator D)
    # (0,1)->(2,3) mult 5; (0,2)->(1,3) mult 5; (0,3)->(1,2) mult 5
    d01 = [
        [
            5
            * _pair_disc_int(
                q0 * r2_arr[y2][0] * r3_arr[y3][0],
                q1 * r2_arr[y2][1] * r3_arr[y3][1],
                q2 * r2_arr[y2][2] * r3_arr[y3][2],
                q3 * r2_arr[y2][3] * r3_arr[y3][3],
                q4 * r2_arr[y2][4] * r3_arr[y3][4],
            )
            for y3 in range(5)
        ]
        for y2 in range(5)
    ]
    d02 = [
        [
            5
            * _pair_disc_int(
                q0 * r1_arr[y1][0] * r3_arr[y3][0],
                q1 * r1_arr[y1][1] * r3_arr[y3][1],
                q2 * r1_arr[y1][2] * r3_arr[y3][2],
                q3 * r1_arr[y1][3] * r3_arr[y3][3],
                q4 * r1_arr[y1][4] * r3_arr[y3][4],
            )
            for y3 in range(5)
        ]
        for y1 in range(5)
    ]
    d03 = [
        [
            5
            * _pair_disc_int(
                q0 * r1_arr[y1][0] * r2_arr[y2][0],
                q1 * r1_arr[y1][1] * r2_arr[y2][1],
                q2 * r1_arr[y1][2] * r2_arr[y2][2],
                q3 * r1_arr[y1][3] * r2_arr[y2][3],
                q4 * r1_arr[y1][4] * r2_arr[y2][4],
            )
            for y2 in range(5)
        ]
        for y1 in range(5)
    ]

    n0 = len(r0_list)
    # (1,2)->(0,3) mult 1; (1,3)->(0,2) mult 1; (2,3)->(0,1) mult 1
    d12 = [
        [
            _pair_disc_int(
                q0 * r0_list[i0][0] * r3_arr[y3][0],
                q1 * r0_list[i0][1] * r3_arr[y3][1],
                q2 * r0_list[i0][2] * r3_arr[y3][2],
                q3 * r0_list[i0][3] * r3_arr[y3][3],
                q4 * r0_list[i0][4] * r3_arr[y3][4],
            )
            for y3 in range(5)
        ]
        for i0 in range(n0)
    ]
    d13 = [
        [
            _pair_disc_int(
                q0 * r0_list[i0][0] * r2_arr[y2][0],
                q1 * r0_list[i0][1] * r2_arr[y2][1],
                q2 * r0_list[i0][2] * r2_arr[y2][2],
                q3 * r0_list[i0][3] * r2_arr[y2][3],
                q4 * r0_list[i0][4] * r2_arr[y2][4],
            )
            for y2 in range(5)
        ]
        for i0 in range(n0)
    ]
    d23 = [
        [
            _pair_disc_int(
                q0 * r0_list[i0][0] * r1_arr[y1][0],
                q1 * r0_list[i0][1] * r1_arr[y1][1],
                q2 * r0_list[i0][2] * r1_arr[y1][2],
                q3 * r0_list[i0][3] * r1_arr[y1][3],
                q4 * r0_list[i0][4] * r1_arr[y1][4],
            )
            for y1 in range(5)
        ]
        for i0 in range(n0)
    ]

    best = -1
    for y1 in range(5):
        r1 = r1_arr[y1]
        qr1_0 = q0 * r1[0]
        qr1_1 = q1 * r1[1]
        qr1_2 = q2 * r1[2]
        qr1_3 = q3 * r1[3]
        qr1_4 = q4 * r1[4]
        d02_y1 = d02[y1]
        d03_y1 = d03[y1]
        for y2 in range(5):
            r2 = r2_arr[y2]
            qr12_0 = qr1_0 * r2[0]
            qr12_1 = qr1_1 * r2[1]
            qr12_2 = qr1_2 * r2[2]
            qr12_3 = qr1_3 * r2[3]
            qr12_4 = qr1_4 * r2[4]
            d01_y2 = d01[y2]
            d03_val = d03_y1[y2]
            for y3 in range(5):
                r3 = r3_arr[y3]
                p0_v = qr12_0 * r3[0]
                p1_v = qr12_1 * r3[1]
                p2_v = qr12_2 * r3[2]
                p3_v = qr12_3 * r3[3]
                p4_v = qr12_4 * r3[4]
                d_const = D + d01_y2[y3] + d02_y1[y3] + d03_val
                for i0 in range(n0):
                    r0 = r0_list[i0]
                    val = (
                        d_const
                        - (
                            r0[0] * p0_v
                            + r0[1] * p1_v
                            + r0[2] * p2_v
                            + r0[3] * p3_v
                            + r0[4] * p4_v
                        )
                        + d12[i0][y3]
                        + d13[i0][y2]
                        + d23[i0][y1]
                    )
                    if val > best:
                        best = val

    L_v = Fr(best, D) + base
    assert Fr(0) <= L_v < Fr(1), f"L_v out of range: {L_v}"
    return L_v


def build_5prime_endpoints(
    head_primes: list[int], max_k: int, K_sec_5p: int, ablation_no_secant: bool = False
) -> tuple[
    list[str],
    list[Fr],
    list[list[Fr]],
    list[bool],
    list[Any],
    Fr,
    int,
]:
    assert len(head_primes) == 5
    assert head_primes[0] == 3 and head_primes[1] == 5
    p1, p2, p3 = head_primes[2], head_primes[3], head_primes[4]
    assert 5 < p1 < p2 < p3
    for p in head_primes:
        assert is_prime_int(p), f"Non-prime in head_primes: {p}"

    s = [Fr(1, 3), Fr(1, p1 - 2), Fr(1, p2 - 2), Fr(1, p3 - 2)]

    # Assert 4-factor disc_4 monotonicity (>=)
    for l_idx in range(4):
        o0, o1, o2 = [j for j in range(4) if j != l_idx]
        lhs = (Fr(1) - 2 * s[o0]) * (Fr(1) - 2 * s[o1]) * (Fr(1) - 2 * s[o2])
        rhs = 3 * (s[o0] * s[o1] + s[o0] * s[o2] + s[o1] * s[o2])
        assert lhs >= rhs, f"disc_4 monotonicity failed at l={l_idx}: {lhs} < {rhs}"

    exc_u, e3_0 = build_unshrunk_exc_Q(head_primes, Fr(2), max_k)
    exc_c1, _ = build_unshrunk_exc_Q(head_primes, Fr(18, 11), max_k)
    exc_c0, _ = build_unshrunk_exc_Q(head_primes, Fr(6, 5), max_k)

    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    trips = [
        (i, j, k)
        for i in range(4)
        for j in range(i + 1, 4)
        for k in range(j + 1, 4)
    ]
    pair_sum = sum((s[i] * s[j] for i, j in pairs), Fr(0))
    hi_non3 = (
        sum((s[i] * s[j] * s[k] for i, j, k in trips), Fr(0))
        + s[0] * s[1] * s[2] * s[3]
    )
    sum_s = sum(s, Fr(0))
    non3 = pair_sum + hi_non3
    L_c1 = Fr(9, 11) * sum_s + Fr(20, 11) * non3
    L_c0 = Fr(3, 5) * sum_s + Fr(8, 5) * non3

    A_M, B5_M, B1_M, B2_M, B3_M = 10, 6, 3, 3, 3
    c1 = Fr(p1 - 1, p1 - 2)
    c2 = Fr(p2 - 1, p2 - 2)
    c3p = Fr(p3 - 1, p3 - 2)
    TAIL_5P = (
        Fr(2, 3**A_M) * Fr(4, 3) * c1 * c2 * c3p
        + Fr(8, 3) * Fr(1, 3 * (5**B5_M)) * c1 * c2 * c3p
        + Fr(8, 3) * Fr(4, 3) * Fr(1, (p1 - 2) * (p1**B1_M)) * c2 * c3p
        + Fr(8, 3) * Fr(4, 3) * c1 * Fr(1, (p2 - 2) * (p2**B2_M)) * c3p
        + Fr(8, 3) * Fr(4, 3) * c1 * c2 * Fr(1, (p3 - 2) * (p3**B3_M))
    )

    engine = ExactBoxSecantEngine([A_M, B5_M, B1_M, B2_M, B3_M])
    # Memoize 1D grids
    cache_1d: dict[Any, tuple[list[Fr], list[int]]] = {}

    def get_1d(
        tlen: Fr, p_val: int, cp: Fr, n_exps: int, qmax: Fr | None = None
    ) -> tuple[list[Fr], list[int]]:
        k = (tlen, p_val, cp, n_exps, qmax)
        res = cache_1d.get(k)
        if res is None:
            res = make_1d_Q(tlen, p_val, cp, n_exps, qmax=qmax)
            cache_1d[k] = res
        return res

    def reg_box5(
        qlen: Fr,
        qmax: Fr,
        c3: Fr,
        t5_spec: tuple[str, Fr],
        v1: Fr,
        v2: Fr,
        v3: Fr,
    ) -> Any:
        bkey = (qlen, qmax, c3, t5_spec, v1, v2, v3)
        if bkey not in engine._raw_boxes:
            a3 = get_1d(qlen, 3, c3, A_M, qmax=qmax)
            if t5_spec[0] == "ATOM0":
                a5 = ([t5_spec[1]], [0])
            else:
                assert t5_spec[0] == "STD"
                a5 = get_1d(t5_spec[1], 5, Fr(4, 3), B5_M)
            a1 = get_1d(Fr(1) - v1, p1, c1, B1_M)
            a2 = get_1d(Fr(1) - v2, p2, c2, B2_M)
            a_3 = get_1d(Fr(1) - v3, p3, c3p, B3_M)
            engine.register_box(bkey, [a3, a5, a1, a2, a_3])
        return bkey

    # Collect all 891 Case-2 endpoint specs
    ep_specs: list[
        tuple[str, Fr, list[Fr], list[Fr], list[Fr], str, Fr, Any, Any, Any]
    ] = []
    for ch in itertools.product((0, 1, 2), repeat=4):
        vR = [s[j] if ch[j] == 0 else Fr(0) for j in range(4)]
        vB = [s[j] if ch[j] == 1 else Fr(0) for j in range(4)]

        for snm, M3_s, q in VERTS_S_3:
            w0 = Fr(0)
            qR = q[0] + q[1] + q[2]
            qB = q[3] + q[4]
            qmax = max(q)
            c3 = Fr(1) / M3_s
            kR = (
                reg_box5(qR, qmax, c3, ("STD", Fr(1) - vR[0] - w0), vR[1], vR[2], vR[3])
                if not ablation_no_secant
                else None
            )
            kB = (
                reg_box5(qB, qmax, c3, ("STD", Fr(1) - vB[0]), vB[1], vB[2], vB[3])
                if not ablation_no_secant
                else None
            )
            ep_specs.append(
                (f"SubA:{snm}:{ch}", M3_s, q, vR, vB, "B", w0, kR, kB, None)
            )

        for snm, M3_s, q in VERTS_S_4:
            w0 = Fr(4, 15)
            qR = q[0] + q[1] + q[2]
            qRc = q[1] + q[2]
            qB = q[3] + q[4]
            qmax = max(q)
            c3 = Fr(1) / M3_s
            kR = (
                reg_box5(qR, qmax, c3, ("STD", Fr(1) - vR[0] - w0), vR[1], vR[2], vR[3])
                if not ablation_no_secant
                else None
            )
            kB = (
                reg_box5(qB, qmax, c3, ("STD", Fr(1) - vB[0]), vB[1], vB[2], vB[3])
                if not ablation_no_secant
                else None
            )
            kRc = (
                reg_box5(qRc, qmax, c3, ("ATOM0", w0), vR[1], vR[2], vR[3])
                if not ablation_no_secant
                else None
            )
            ep_specs.append(
                (f"SubB45:{snm}:{ch}", M3_s, q, vR, vB, "R0", w0, kR, kB, kRc)
            )

        for snm, M3_s, q in VERTS_S_4:
            w0 = Fr(0)
            qR = q[0] + q[1] + q[2]
            qB = q[3] + q[4]
            qmax = max(q)
            c3 = Fr(1) / M3_s
            kR = (
                reg_box5(qR, qmax, c3, ("STD", Fr(1) - vR[0] - w0), vR[1], vR[2], vR[3])
                if not ablation_no_secant
                else None
            )
            kB = (
                reg_box5(qB, qmax, c3, ("STD", Fr(1) - vB[0]), vB[1], vB[2], vB[3])
                if not ablation_no_secant
                else None
            )
            ep_specs.append(
                (f"SubB0:{snm}:{ch}", M3_s, q, vR, vB, "R0", w0, kR, kB, None)
            )

    if not ablation_no_secant:
        engine.compile()

    secant_memo: dict[tuple[Any, Any, Any, Fr], Fr] = {}

    def eval_secant_5p(kR: Any, kB: Any, kRc: Any, t_fr: Fr) -> Fr:
        mkey = (kR, kB, kRc, t_fr)
        val = secant_memo.get(mkey)
        if val is not None:
            return val
        bR, SR = engine.eval_box(kR, t_fr)
        bB, SB = engine.eval_box(kB, t_fr)
        if kRc is not None:
            bRc, SRc = engine.eval_box(kRc, t_fr)
            bR = bR + bRc
            max_sum = 0
            for r, rc, b in zip(SR, SRc, SB):
                rr = r + rc
                max_sum += rr if rr >= b else b
        else:
            max_sum = 0
            for r, b in zip(SR, SB):
                max_sum += r if r >= b else b
        den = engine.D_all * t_fr.denominator * engine.L_M
        val = bR + bB + TAIL_5P + Fr(max_sum, den)
        secant_memo[mkey] = val
        return val

    L_memo: dict[Any, Fr] = {}
    names: list[str] = []
    L_vals: list[Fr] = []
    tab_frs: list[list[Fr]] = []
    use_secant: list[bool] = []
    secant_fns: list[Any] = []

    for nm, M3_s, q, vR, vB, y5_mode, w0, kR, kB, kRc in ep_specs:
        lkey = (M3_s, tuple(q), tuple(vR), tuple(vB), y5_mode, w0)
        Lv = L_memo.get(lkey)
        if Lv is None:
            Lv = max_L_5prime_Q(
                p1, p2, p3, s, sum_s, pair_sum, hi_non3, M3_s, q, vR, vB, y5_mode, w0
            )
            L_memo[lkey] = Lv
        names.append(nm)
        L_vals.append(Lv)
        if ablation_no_secant:
            use_secant.append(False)
            secant_fns.append(None)
            tab_frs.append(exc_u)
        else:
            use_secant.append(True)
            # Capture kR, kB, kRc by default arguments
            secant_fns.append(
                lambda t_fr, _kR=kR, _kB=kB, _kRc=kRc: eval_secant_5p(
                    _kR, _kB, _kRc, t_fr
                )
            )
            tab = [Fr(0)] * (max_k + 2)
            for k in range(K_sec_5p):
                tab[k] = eval_secant_5p(kR, kB, kRc, Fr(k))
            sk = eval_secant_5p(kR, kB, kRc, Fr(K_sec_5p))
            tab[K_sec_5p] = sk if sk >= exc_u[K_sec_5p] else exc_u[K_sec_5p]
            for k in range(K_sec_5p + 1, max_k + 2):
                tab[k] = exc_u[k]
            tab_frs.append(tab)

    # Plus Case1 and Case0
    names.append("Case1")
    L_vals.append(L_c1)
    tab_frs.append(exc_c1)
    use_secant.append(False)
    secant_fns.append(None)

    names.append("Case0")
    L_vals.append(L_c0)
    tab_frs.append(exc_c0)
    use_secant.append(False)
    secant_fns.append(None)

    assert len(names) == 893
    return names, L_vals, tab_frs, use_secant, secant_fns, e3_0, K_sec_5p


# ---------------------------------------------------------------------------
# Step 2E: Exact All-Stage Secant Transversal Endpoints
# ---------------------------------------------------------------------------


def max_L_transversal_Q(
    rest: list[int],
    sigma: Fr,
    sum_s: Fr,
    rem_non3: Fr,
    M3_s: Fr,
    q: list[Fr],
    vR: list[Fr],
    vB: list[Fr],
) -> Fr:
    c3 = Fr(1, 18) / M3_s
    pR = q[0] + q[1] + q[2]
    pB = q[3] + q[4]
    base = c3 * sum_s + rem_non3 * (Fr(1) + max(pR, pB) + max(q) + c3)

    q_int: list[int] = []
    for qi in q:
        q45 = qi * 45
        assert q45.denominator == 1
        q_int.append(q45.numerator)
    assert sum(q_int) == 45

    sn, sd = sigma.numerator, sigma.denominator
    rT_list: list[tuple[int, int, int, int, int]] = []
    for xb_T in (0, 1):
        for y_T in range(5):
            rT = [
                sd
                - (sn if xb_T == (0 if i < 3 else 1) else 0)
                - (sn if y_T == i else 0)
                for i in range(5)
            ]
            assert rT[0] > 0 and rT[1] > 0 and rT[2] > 0 and rT[3] > 0 and rT[4] > 0
            rT_list.append((rT[0], rT[1], rT[2], rT[3], rT[4]))

    n_rest = len(rest)
    D = 45 * sd
    rj_arrs: list[list[tuple[int, int, int, int, int]]] = []
    for j in range(n_rest):
        dj = rest[j] - 2
        D *= dj
        vRj_f = vR[j] * dj
        vBj_f = vB[j] * dj
        assert vRj_f.denominator == 1 and vBj_f.denominator == 1
        vRj_i, vBj_i = vRj_f.numerator, vBj_f.numerator
        arr: list[tuple[int, int, int, int, int]] = []
        for y in range(5):
            row = [
                dj - (vRj_i if i < 3 else vBj_i) - (1 if i == y else 0)
                for i in range(5)
            ]
            assert (
                row[0] > 0 and row[1] > 0 and row[2] > 0 and row[3] > 0 and row[4] > 0
            )
            arr.append((row[0], row[1], row[2], row[3], row[4]))
        rj_arrs.append(arr)

    best = -1
    for ys in itertools.product(range(5), repeat=n_rest):
        p0_v, p1_v, p2_v, p3_v, p4_v = q_int[0], q_int[1], q_int[2], q_int[3], q_int[4]
        for j in range(n_rest):
            rj = rj_arrs[j][ys[j]]
            p0_v *= rj[0]
            p1_v *= rj[1]
            p2_v *= rj[2]
            p3_v *= rj[3]
            p4_v *= rj[4]
        for rT in rT_list:
            v12_num = D - (
                rT[0] * p0_v
                + rT[1] * p1_v
                + rT[2] * p2_v
                + rT[3] * p3_v
                + rT[4] * p4_v
            )
            if v12_num > best:
                best = v12_num

    L_v = Fr(best, D) + base
    assert Fr(0) <= L_v < Fr(1), f"L_v out of range: {L_v}"
    return L_v


def build_transversal_endpoints(
    base_primes: list[int],
    p0: int,
    sigma: Fr,
    max_k: int,
    K_sec_t: int,
    r_lim: int,
) -> tuple[
    list[str],
    list[Fr],
    list[list[Fr]],
    list[bool],
    list[Any],
    Fr,
    int,
]:
    assert len(base_primes) in (2, 3, 4)
    assert base_primes[0] == 3 and base_primes[1] == 5
    for idx in range(len(base_primes)):
        assert is_prime_int(base_primes[idx])
        if idx > 0:
            assert base_primes[idx] > base_primes[idx - 1]
    assert p0 >= 5 and is_prime_int(p0)

    rest = base_primes[1:]
    s_b = [Fr(1, p - 2) for p in rest]

    pmf_T, e1_T, e3_T, eneg_up, eneg_lo = build_T_pmf_Q(p0, sigma, max_k, r_lim)
    exc_u, e3_0 = build_unshrunk_exc_Q(base_primes, Fr(2), max_k, pmf_T, e1_T, e3_T)
    exc_c1, _ = build_unshrunk_exc_Q(base_primes, Fr(18, 11), max_k, pmf_T, e1_T, e3_T)
    exc_c0, _ = build_unshrunk_exc_Q(base_primes, Fr(6, 5), max_k, pmf_T, e1_T, e3_T)

    ex1 = exp_upper_rational(sigma, 14) - Fr(1)
    prod_b = Fr(1)
    for sv in s_b:
        prod_b *= Fr(1) + sv
    rem_non3 = (prod_b - Fr(1) - sum(s_b, Fr(0))) + (prod_b * ex1 - sigma)
    sum_s = sum(s_b, Fr(0)) + sigma
    L_c1 = Fr(9, 11) * sum_s + Fr(20, 11) * rem_non3
    L_c0 = Fr(3, 5) * sum_s + Fr(8, 5) * rem_non3

    T_items: list[tuple[int, Fr]] = [
        (m, pr * eneg_lo / eneg_up)
        for m, pr in sorted(pmf_T.items())
        if m <= 60 and pr > 0
    ]
    assert sum((pr_lo for _, pr_lo in T_items), Fr(0)) <= Fr(1)
    e1_T_rem = e1_T - sum((Fr(m) * pr_lo for m, pr_lo in T_items), Fr(0))
    assert e1_T_rem >= Fr(0)

    exps = [14] + [8 if p == 5 else 4 for p in rest]
    c_prod = [Fr(4, 3) if p == 5 else Fr(p - 1, p - 2) for p in rest]
    prod_c = Fr(1)
    for cv in c_prod:
        prod_c *= cv
    TAIL_BASE = Fr(2, 3 ** exps[0]) * prod_c
    for j in range(len(rest)):
        prod_other = Fr(1)
        for k in range(len(rest)):
            if k != j:
                prod_other *= c_prod[k]
        TAIL_BASE += (
            Fr(8, 3) * Fr(1, (rest[j] - 2) * (rest[j] ** exps[1 + j])) * prod_other
        )

    engine = ExactBoxSecantEngine(exps)
    cache_1d: dict[Any, tuple[list[Fr], list[int]]] = {}

    def get_1d(
        tlen: Fr, p_val: int, cp: Fr, n_exps: int, qmax: Fr | None = None
    ) -> tuple[list[Fr], list[int]]:
        k = (tlen, p_val, cp, n_exps, qmax)
        res = cache_1d.get(k)
        if res is None:
            res = make_1d_Q(tlen, p_val, cp, n_exps, qmax=qmax)
            cache_1d[k] = res
        return res

    def reg_box_d(qlen: Fr, qmax: Fr, c3: Fr, vs: list[Fr]) -> Any:
        bkey = (qlen, qmax, c3, tuple(vs))
        if bkey not in engine._raw_boxes:
            axes = [get_1d(qlen, 3, c3, exps[0], qmax=qmax)]
            for j in range(len(rest)):
                axes.append(get_1d(Fr(1) - vs[j], rest[j], c_prod[j], exps[1 + j]))
            engine.register_box(bkey, axes)
        return bkey

    ep_specs: list[tuple[str, Fr, list[Fr], list[Fr], list[Fr], Any, Any]] = []
    for snm, M3_s, q in VERTS_S_3:
        qR = q[0] + q[1] + q[2]
        qB = q[3] + q[4]
        qmax = max(q)
        c3 = Fr(1) / M3_s
        for ch in itertools.product((0, 1, 2), repeat=len(rest)):
            vR = [s_b[j] if ch[j] == 0 else Fr(0) for j in range(len(rest))]
            vB = [s_b[j] if ch[j] == 1 else Fr(0) for j in range(len(rest))]
            kR = reg_box_d(qR, qmax, c3, vR)
            kB = reg_box_d(qB, qmax, c3, vB)
            ep_specs.append((f"{snm}:{ch}", M3_s, q, vR, vB, kR, kB))

    engine.compile()

    sec_base_memo: dict[tuple[Any, Any, Fr], Fr] = {}
    sec_base_0_memo: dict[tuple[Any, Any], tuple[Fr, Fr]] = {}

    def eval_sec_base(kR: Any, kB: Any, t_fr: Fr) -> Fr:
        assert t_fr >= Fr(0)
        # Exact identity for 0 <= t_fr <= 1: since every cell has A0 >= 1 >= t_fr,
        # b0 = A0 - t_fr, bM = A0 + M - t_fr, so bM - b0 = M and H(t_fr) == H(0),
        # hence sec_base(t_fr) == sec_base(0) - t_fr * (W_R + W_B).
        if t_fr <= Fr(1):
            pair_k = (kR, kB)
            pair_info = sec_base_0_memo.get(pair_k)
            if pair_info is None:
                bR0, SR0 = engine.eval_box(kR, Fr(0))
                bB0, SB0 = engine.eval_box(kB, Fr(0))
                max_sum0 = 0
                for r, b in zip(SR0, SB0):
                    max_sum0 += r if r >= b else b
                s0 = bR0 + bB0 + TAIL_BASE + Fr(max_sum0, engine.D_all * engine.L_M)
                wt_tot = engine.box_total_weight(kR) + engine.box_total_weight(kB)
                pair_info = (s0, wt_tot)
                sec_base_0_memo[pair_k] = pair_info
            return pair_info[0] - t_fr * pair_info[1]

        mkey = (kR, kB, t_fr)
        val = sec_base_memo.get(mkey)
        if val is not None:
            return val
        bR, SR = engine.eval_box(kR, t_fr)
        bB, SB = engine.eval_box(kB, t_fr)
        max_sum = 0
        for r, b in zip(SR, SB):
            max_sum += r if r >= b else b
        den = engine.D_all * t_fr.denominator * engine.L_M
        val = bR + bB + TAIL_BASE + Fr(max_sum, den)
        sec_base_memo[mkey] = val
        return val

    def eval_sec_base_U_T(kR: Any, kB: Any, t_fr: Fr) -> Fr:
        s0 = eval_sec_base(kR, kB, Fr(0))
        acc = e1_T_rem * s0
        for m, pr in T_items:
            acc += pr * Fr(m) * eval_sec_base(kR, kB, t_fr / Fr(m))
        return acc

    names: list[str] = []
    L_vals: list[Fr] = []
    tab_frs: list[list[Fr]] = []
    use_secant: list[bool] = []
    secant_fns: list[Any] = []

    for nm, M3_s, q, vR, vB, kR, kB in ep_specs:
        Lv = max_L_transversal_Q(rest, sigma, sum_s, rem_non3, M3_s, q, vR, vB)
        names.append(nm)
        L_vals.append(Lv)
        use_secant.append(True)
        secant_fns.append(
            lambda t_fr, _kR=kR, _kB=kB: eval_sec_base_U_T(_kR, _kB, t_fr)
        )
        tab = [Fr(0)] * (max_k + 2)
        for k in range(K_sec_t):
            tab[k] = eval_sec_base_U_T(kR, kB, Fr(k))
        sk = eval_sec_base_U_T(kR, kB, Fr(K_sec_t))
        tab[K_sec_t] = sk if sk >= exc_u[K_sec_t] else exc_u[K_sec_t]
        for k in range(K_sec_t + 1, max_k + 2):
            tab[k] = exc_u[k]
        tab_frs.append(tab)

    names.append("Case1")
    L_vals.append(L_c1)
    tab_frs.append(exc_c1)
    use_secant.append(False)
    secant_fns.append(None)

    names.append("Case0")
    L_vals.append(L_c0)
    tab_frs.append(exc_c0)
    use_secant.append(False)
    secant_fns.append(None)

    expected_nv = 3 * (3 ** len(rest)) + 2
    assert len(names) == expected_nv
    return names, L_vals, tab_frs, use_secant, secant_fns, e3_0, K_sec_t


# ---------------------------------------------------------------------------
# Steps 3, 4, 5: Monotonicity, Scaling, Head DP, Tail Loop, RS1962 Terminal
# ---------------------------------------------------------------------------


def evaluate_certificate(
    tag: str,
    cert: dict[str, Any],
    cfg: dict[str, Any],
    primes: list[int],
    G: list[int],
    M2D: list[list[int]],
    ablation_no_secant: bool = False,
) -> dict[str, Any]:
    S: int = cfg["scale_S"]
    B_head: int = cfg["B_head"]
    N_cut: int = cfg["N_cut"]
    th_n: int = cfg["th_n"]
    th_d: int = cfg["th_d"]
    max_k: int = cfg["max_k"]
    K_sec_5p: int = cfg["K_sec_5p"]
    K_sec_t: int = cfg["K_sec_t"]
    r_lim: int = cfg["r_lim"]

    ctype = cert["type"]
    if ctype == "allstage_secant_5prime_cell45":
        head_primes = [require_int(x, f"{tag}.head_primes") for x in cert["head_primes"]]
        H_set = set(head_primes)
        names, L_vals, tab_frs, use_secant, secant_fns, e3_0, K_sec = (
            build_5prime_endpoints(
                head_primes, max_k, K_sec_5p, ablation_no_secant=ablation_no_secant
            )
        )
        extra_meta: dict[str, Any] = {"head_primes": head_primes}
    elif ctype == "allstage_secant_transversal":
        assert not ablation_no_secant
        base_primes = [require_int(x, f"{tag}.base_primes") for x in cert["base_primes"]]
        p0 = require_int(cert["p0"], f"{tag}.p0")
        sig_raw = cert["sigma"]
        assert isinstance(sig_raw, list) and len(sig_raw) == 2
        sn = require_int(sig_raw[0], f"{tag}.sigma[0]")
        sd = require_int(sig_raw[1], f"{tag}.sigma[1]")
        assert sn > 0 and sd > 0
        sigma = Fr(sn, sd)
        H_set = set(base_primes)
        names, L_vals, tab_frs, use_secant, secant_fns, e3_0, K_sec = (
            build_transversal_endpoints(base_primes, p0, sigma, max_k, K_sec_t, r_lim)
        )
        extra_meta = {
            "base_primes": base_primes,
            "p0": p0,
            "sigma": f"{sigma.numerator}/{sigma.denominator}",
        }
    else:
        raise ValueError(f"Unknown certificate type for {tag}: {ctype!r}")

    n_v = len(names)

    # Step 3: Unified Monotonicity Check & Integer Table Scaling (ALL n_v endpoints)
    tab_int: list[list[int]] = []
    # Deduplicate scaling when identical list object is shared (e.g. ablation exc_u)
    scaled_cache: dict[int, list[int]] = {}
    for v in range(n_v):
        Lv = L_vals[v]
        assert Fr(0) <= Lv < Fr(1), f"{tag} endpoint {names[v]} L_v out of range: {Lv}"
        tf = tab_frs[v]
        assert len(tf) == max_k + 2
        tid = id(tf)
        ti = scaled_cache.get(tid)
        if ti is None:
            for k in range(max_k + 1):
                assert tf[k] >= tf[k + 1] >= Fr(0), (
                    f"{tag} endpoint {names[v]} monotonicity failed at k={k}: "
                    f"{tf[k]} vs {tf[k + 1]}"
                )
            ti = [ceil_div(S * x.numerator, x.denominator) for x in tf]
            scaled_cache[tid] = ti
        tab_int.append(ti)

    e3_0_int = ceil_div(S * e3_0.numerator, e3_0.denominator)

    # Step 4: Parse and validate head_schedule against P_head
    P_ext = [p for p in primes if 3 <= p <= N_cut and p not in H_set]
    P_head = [p for p in P_ext if p <= B_head]
    P_tail = [p for p in P_ext if p > B_head]

    raw_sched = cert["head_schedule"]
    assert isinstance(raw_sched, list)
    sched: dict[int, Fr] = {}
    for row in raw_sched:
        assert isinstance(row, list) and len(row) == 3
        p_s = require_int(row[0], f"{tag}.sched.p")
        gn = require_int(row[1], f"{tag}.sched.gn")
        gd = require_int(row[2], f"{tag}.sched.gd")
        assert 0 < gd < gn < p_s * gd, f"{tag} invalid schedule row {row}"
        assert p_s not in sched, f"{tag} duplicate prime in head_schedule: {p_s}"
        sched[p_s] = Fr(gn, gd)
    assert sorted(sched.keys()) == P_head, f"{tag} head_schedule keys != P_head"

    R = len(G)
    g_max = G[-1]
    G_MAX_P1_SQ = (g_max + 1) ** 2

    # Pre-extract per-endpoint integer quantities for inner DP speed (exact bit-for-bit)
    n_case2 = n_v - 2
    Ln_arr = [Lv.numerator for Lv in L_vals]
    Ld_arr = [Lv.denominator for Lv in L_vals]
    Ldiff_arr = [Ld_arr[v] - Ln_arr[v] for v in range(n_v)]
    tab0_arr = [tab_int[v][0] for v in range(n_v)]
    S_plus_tab0_arr = [S + tab0_arr[v] for v in range(n_v)]
    # All Case-2 endpoints share tab_int[v][k] for k > K_sec (all equal to scaled exc_u[k])
    common_hi_tab = tab_int[0]
    for v in range(1, n_case2):
        assert tab_int[v][K_sec + 1 :] == common_hi_tab[K_sec + 1 :]
    if ablation_no_secant:
        for v in range(1, n_case2):
            assert tab_int[v] == common_hi_tab

    prob = [0] * R
    prob[0] = S
    M3 = S
    head_loss_v = [0] * n_v
    head_J_base = 0

    for idx, p in enumerate(P_head):
        gam = sched[p]
        Kp = Fr(p - 1) * (Fr(1) - Fr(1) / gam)
        assert Kp >= Fr(0)
        Kn, Kd = Kp.numerator, Kp.denominator
        fac = gam / Fr(p - 1)
        Fn, Fd = fac.numerator, fac.denominator

        if idx == 0:
            for v in range(n_v):
                if use_secant[v]:
                    val_fr = secant_fns[v](Kp)
                    val_int = ceil_div(S * val_fr.numerator, val_fr.denominator)
                    head_loss_v[v] += ceil_div(Fn * val_int, Fd)
                else:
                    if Kn <= max_k * Kd:
                        k_int, rem_t = divmod(Kn, Kd)
                        if rem_t == 0:
                            ex_0 = tab_int[v][k_int]
                        else:
                            ex_0 = ceil_div(
                                (Kd - rem_t) * tab_int[v][k_int]
                                + rem_t * tab_int[v][k_int + 1],
                                Kd,
                            )
                    else:
                        ex_0 = ceil_div(4 * e3_0_int * Kd * Kd, 27 * Kn * Kn)
                    head_loss_v[v] += ceil_div(Fn * ex_0, Fd)
        else:
            bin_w = [0] * (max_k + 2)
            neg_p_sum = 0
            neg_u_num = 0
            sum_hi = 0
            max_k_Kd = max_k * Kd
            Kn_plus_Kd = Kn + Kd
            e3_hi_num = 4 * e3_0_int * Kd * Kd

            for j in range(R):
                pj = prob[j]
                if pj == 0:
                    continue
                t_n = Kn_plus_Kd - G[j] * Kd
                if t_n <= 0:
                    neg_p_sum += pj
                    neg_u_num += pj * (-t_n)
                elif t_n <= max_k_Kd:
                    k_int, rem_t = divmod(t_n, Kd)
                    bin_w[k_int] += pj * (Kd - rem_t)
                    bin_w[k_int + 1] += pj * rem_t
                else:
                    d_hi = 27 * t_n * t_n
                    ex_hi = (e3_hi_num + d_hi - 1) // d_hi
                    sum_hi += pj * ex_hi

            nz_bins = [(k, w) for k, w in enumerate(bin_w) if w > 0]
            nz_lo = [(k, w) for k, w in nz_bins if k <= K_sec]
            sum_mid_hi_common = 0
            for k, w in nz_bins:
                if k > K_sec:
                    sum_mid_hi_common += w * common_hi_tab[k]

            ov_int = (M3 + G_MAX_P1_SQ - 1) // G_MAX_P1_SQ
            Fd_Kd = Fd * Kd
            head_J_base += (
                (Fn * neg_u_num + Fd_Kd - 1) // Fd_Kd
                + (Fn * ov_int + Fd - 1) // Fd
            )

            Fd_S = Fd * S
            Fd_S_m1 = Fd_S - 1
            Fd_Kd_S = Fd_Kd * S
            Fd_Kd_S_m1 = Fd_Kd_S - 1
            term_hi_common = (Fn * sum_hi + Fd_S_m1) // Fd_S
            Fn_neg_p = Fn * neg_p_sum
            Fn_neg_u = Fn * neg_u_num
            Fn_ov = Fn * ov_int

            if ablation_no_secant:
                # All Case-2 endpoints share tab_int == common_hi_tab
                sum_mid_c2 = sum_mid_hi_common
                for k, w in nz_lo:
                    sum_mid_c2 += w * common_hi_tab[k]
                c2_const = (
                    (Fn * sum_mid_c2 + Fd_Kd_S_m1) // Fd_Kd_S
                    + term_hi_common
                    + (Fn_neg_p * tab0_arr[0] + Fd_S_m1) // Fd_S
                    + (Fn_ov * S_plus_tab0_arr[0] + Fd_S_m1) // Fd_S
                )
                for v in range(n_case2):
                    den_u = Fd_Kd * Ld_arr[v]
                    head_loss_v[v] += (
                        c2_const + (Fn_neg_u * Ldiff_arr[v] + den_u - 1) // den_u
                    )
            else:
                if not nz_lo:
                    term_mid_c2 = (Fn * sum_mid_hi_common + Fd_Kd_S_m1) // Fd_Kd_S
                    base_c2 = term_mid_c2 + term_hi_common
                    for v in range(n_case2):
                        den_u = Fd_Kd * Ld_arr[v]
                        head_loss_v[v] += (
                            base_c2
                            + (Fn_neg_p * tab0_arr[v] + Fd_S_m1) // Fd_S
                            + (Fn_neg_u * Ldiff_arr[v] + den_u - 1) // den_u
                            + (Fn_ov * S_plus_tab0_arr[v] + Fd_S_m1) // Fd_S
                        )
                else:
                    for v in range(n_case2):
                        tv = tab_int[v]
                        sum_mid_v = sum_mid_hi_common
                        for k, w in nz_lo:
                            sum_mid_v += w * tv[k]
                        den_u = Fd_Kd * Ld_arr[v]
                        head_loss_v[v] += (
                            (Fn * sum_mid_v + Fd_Kd_S_m1) // Fd_Kd_S
                            + term_hi_common
                            + (Fn_neg_p * tab0_arr[v] + Fd_S_m1) // Fd_S
                            + (Fn_neg_u * Ldiff_arr[v] + den_u - 1) // den_u
                            + (Fn_ov * S_plus_tab0_arr[v] + Fd_S_m1) // Fd_S
                        )

            # Case1 and Case0
            for v in range(n_case2, n_v):
                tv = tab_int[v]
                sum_mid_v = 0
                for k, w in nz_bins:
                    sum_mid_v += w * tv[k]
                den_u = Fd_Kd * Ld_arr[v]
                head_loss_v[v] += (
                    (Fn * sum_mid_v + Fd_Kd_S_m1) // Fd_Kd_S
                    + term_hi_common
                    + (Fn_neg_p * tab0_arr[v] + Fd_S_m1) // Fd_S
                    + (Fn_neg_u * Ldiff_arr[v] + den_u - 1) // den_u
                    + (Fn_ov * S_plus_tab0_arr[v] + Fd_S_m1) // Fd_S
                )

        # Transition M3 and prob through prime p
        e3_fac = Fr(1) + gam * Fr(7 * p * p - 2 * p + 1, (p - 1) ** 3)
        M3 = ceil_div(M3 * e3_fac.numerator, e3_fac.denominator)

        ac = 20 if p <= 100 else (10 if p <= 2000 else 6)
        kp_nz: list[tuple[int, int, int, list[int]]] = []
        rem = Fr(1)
        tn = gam / Fr(p)
        for a in range(ac):
            kpa = rem - tn
            if a == 0:
                assert kpa > 0
            if kpa > 0:
                kp_nz.append((kpa.numerator, kpa.denominator, kpa.denominator - 1, M2D[a]))
            rem = tn
            tn = tn / Fr(p)

        nz_prob = [(j, pj) for j, pj in enumerate(prob) if pj > 0]
        new_prob = [0] * R
        for kn, kd, kd_m1, m2d_a in kp_nz:
            for j, pj in nz_prob:
                new_prob[m2d_a[j]] += (pj * kn + kd_m1) // kd
        if rem > 0:
            prob_sum = sum(pj for _, pj in nz_prob)
            new_prob[R - 1] += ceil_div(prob_sum * rem.numerator, rem.denominator)
        prob = new_prob

    # Step 5: Tail Loop (B_head < p <= N_cut)
    tail_a = 0
    tail_jb = 0
    tail_x = 0
    om_n = th_d - th_n
    c_a_num = 32 * (th_d**2)
    c_a_den = 27 * (om_n**2)
    c_x_num = 32 * e3_0_int * (th_d**2)
    c_x_den = 27 * (th_n**2)

    for p in P_tail:
        pm1 = p - 1
        pm1_3 = pm1 * pm1 * pm1
        da = c_a_den * pm1_3
        tail_a += (c_a_num * M3 + da - 1) // da
        djb = 27 * pm1_3
        tail_jb += (32 * M3 + djb - 1) // djb
        dx = c_x_den * pm1_3
        tail_x += (c_x_num + dx - 1) // dx
        M3 = (M3 * (pm1_3 + 2 * (7 * p * p - 2 * p + 1)) + pm1_3 - 1) // pm1_3

    # RS1962 Terminal Terms (p > N_cut = 2^24)
    term_a = ceil_div(
        32 * M3 * 37 * 2 * 40 * (th_d**2),
        27 * (om_n**2) * 10 * 24 * 3 * (N_cut**2),
    )
    term_jb = ceil_div(
        32 * M3 * 37 * 2 * 40,
        27 * 10 * 24 * 3 * (N_cut**2),
    )
    term_x_fr = Fr(16, 27) * e3_0 / ((Fr(th_n, th_d) ** 2) * Fr(N_cut - 1) * Fr(N_cut))
    term_x = ceil_div(S * term_x_fr.numerator, term_x_fr.denominator)

    J_base_int = head_J_base + tail_jb + term_jb
    tail_tot = tail_a + tail_x + term_a + term_x

    worst_v = -1
    worst_obj = -1
    for v in range(n_v):
        obj_v = ceil_div(S * Ln_arr[v], Ld_arr[v]) + head_loss_v[v] + tail_tot
        if obj_v > worst_obj:
            worst_obj = obj_v
            worst_v = v

    worst_L = L_vals[worst_v]
    worst_L_str = f"{worst_L.numerator}/{worst_L.denominator}"

    if ablation_no_secant:
        return {
            "n_endpoints_checked": n_v,
            "max_OBJ_int": str(worst_obj),
            "worst_vertex": names[worst_v],
            "worst_L_H": worst_L_str,
            "J_base_int": str(J_base_int),
            "M3_final": str(M3),
        }

    out: dict[str, Any] = {"type": ctype}
    out.update(extra_meta)
    out.update(
        {
            "n_endpoints_checked": n_v,
            "OBJ_int": str(worst_obj),
            "worst_vertex": names[worst_v],
            "worst_L_H": worst_L_str,
            "J_base_int": str(J_base_int),
            "head_J_base": str(head_J_base),
            "tail_jb": str(tail_jb),
            "term_jb": str(term_jb),
            "tail_tot": str(tail_tot),
            "tail_a": str(tail_a),
            "tail_x": str(tail_x),
            "term_a": str(term_a),
            "term_x": str(term_x),
            "M3_final": str(M3),
            "R_grid": R,
            "g_max": g_max,
        }
    )
    return out


# ---------------------------------------------------------------------------
# Worker Process State (for deterministic parallel evaluation across certs)
# ---------------------------------------------------------------------------

_W_CFG: dict[str, Any] | None = None
_W_PRIMES: list[int] | None = None
_W_G: list[int] | None = None
_W_M2D: list[list[int]] | None = None


def _worker_init(cfg: dict[str, Any], grid_spec: dict[str, Any]) -> None:
    global _W_CFG, _W_PRIMES, _W_G, _W_M2D
    _W_CFG = cfg
    _W_PRIMES = sieve_primes(cfg["N_cut"])
    _W_G, _W_M2D = build_grid(grid_spec)


def _worker_eval(args: tuple[str, dict[str, Any], bool]) -> tuple[str, bool, dict[str, Any]]:
    tag, cert, ablation = args
    assert _W_CFG is not None and _W_PRIMES is not None and _W_G is not None and _W_M2D is not None
    res = evaluate_certificate(
        tag, cert, _W_CFG, _W_PRIMES, _W_G, _W_M2D, ablation_no_secant=ablation
    )
    return tag, ablation, res


# ---------------------------------------------------------------------------
# Step 1: Global Structural, Transversal, & Terminal Assertions
# ---------------------------------------------------------------------------


def validate_global_assertions(
    data: dict[str, Any], G: list[int]
) -> dict[str, Any]:
    schema = data["schema"]
    S = require_int(data["scale_S"], "scale_S")
    B_head = require_int(data["B_head"], "B_head")
    N_cut = require_int(data["N_cut"], "N_cut")
    N_cut_exp = require_int(data["N_cut_exp"], "N_cut_exp")
    theta = data["theta"]
    assert isinstance(theta, list) and len(theta) == 2
    th_n = require_int(theta[0], "theta[0]")
    th_d = require_int(theta[1], "theta[1]")
    max_k = require_int(data["max_k"], "max_k")
    K_sec_5p = require_int(data["K_sec_5p"], "K_sec_5p")
    K_sec_t = require_int(data["K_sec_t"], "K_sec_t")
    r_lim = require_int(data["r_lim"], "r_lim")
    certs = data["certificates"]
    assert isinstance(certs, dict) and len(certs) == 17

    g_max = G[-1]

    # Step 1 assertions (items 1-6)
    assert schema == "erdos7_v10_tau4_p19_schedules" and S == 10**30
    assert N_cut == (1 << N_cut_exp) and N_cut_exp == 24 and 0 < th_n < th_d
    assert max_k < (1 << r_lim) and g_max > B_head
    assert 1 <= K_sec_5p <= max_k and 1 <= K_sec_t <= max_k
    assert 10 * (3520**64) <= 37 * (3449**64)
    assert 10 * 2 * (7 * (N_cut**2) - 2 * N_cut + 1) * N_cut <= 142 * ((N_cut - 1) ** 3)

    # Step 1 item 7: exact global C(P_{>=19}, 3) transversal coverage inequalities
    transversal_checks: list[tuple[str, list[int], int, Fr]] = [
        ("V10_tail_19_23_p47", [3, 5, 19, 23], 47, Fr(1, 47 - 2)),
        ("V10_tail_19_29_p37", [3, 5, 19, 29], 37, Fr(1, 37 - 2)),
        ("V10_tail_19_31_p37", [3, 5, 19, 31], 37, Fr(1, 37 - 2)),
        ("V10_tail_19_p37", [3, 5, 19], 37, Fr(1, 37 - 2) + Fr(1, 41 - 2)),
        ("V10_tail_23_29_p37", [3, 5, 23, 29], 37, Fr(1, 37 - 2)),
        ("V10_tail_23_p31", [3, 5, 23], 31, Fr(1, 31 - 2) + Fr(1, 37 - 2)),
        ("V10_tail_29_p31", [3, 5, 29], 31, Fr(1, 31 - 2) + Fr(1, 37 - 2)),
        (
            "V10_tail_35_p31",
            [3, 5],
            31,
            Fr(1, 31 - 2) + Fr(1, 37 - 2) + Fr(1, 41 - 2),
        ),
    ]
    for tag, exp_base, exp_p0, lhs in transversal_checks:
        assert tag in certs, f"Missing required transversal certificate {tag}"
        c = certs[tag]
        assert c["type"] == "allstage_secant_transversal"
        assert c["base_primes"] == exp_base, f"{tag} base_primes mismatch"
        assert require_int(c["p0"], f"{tag}.p0") == exp_p0, f"{tag} p0 mismatch"
        sig_raw = c["sigma"]
        assert isinstance(sig_raw, list) and len(sig_raw) == 2
        sn = require_int(sig_raw[0], f"{tag}.sigma[0]")
        sd = require_int(sig_raw[1], f"{tag}.sigma[1]")
        assert sn > 0 and sd > 0
        sigma = Fr(sn, sd)
        assert lhs < sigma, f"{tag} coverage inequality failed: {lhs} >= {sigma}"

    return {
        "schema": schema,
        "scale_S": S,
        "B_head": B_head,
        "N_cut": N_cut,
        "N_cut_exp": N_cut_exp,
        "th_n": th_n,
        "th_d": th_d,
        "max_k": max_k,
        "K_sec_5p": K_sec_5p,
        "K_sec_t": K_sec_t,
        "r_lim": r_lim,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Independent blind exact-arithmetic verifier for V10."
    )
    parser.add_argument("--schedules", required=True, help="Path to schedules_v10.json")
    parser.add_argument(
        "--out", default=None, help="Output JSON path (stdout if omitted)"
    )
    parser.add_argument(
        "--with-ablation",
        action="store_true",
        help="Also compute ablation_no_secant_19_23_29",
    )
    args = parser.parse_args()

    t0_ns = time.perf_counter_ns()
    data = load_strict_json(args.schedules)
    assert isinstance(data, dict)

    grid_spec = data["grid_spec"]
    assert isinstance(grid_spec, dict)
    G, M2D = build_grid(grid_spec)
    cfg = validate_global_assertions(data, G)

    certs: dict[str, dict[str, Any]] = data["certificates"]
    cert_tags = list(certs.keys())

    tasks: list[tuple[str, dict[str, Any], bool]] = [
        (tag, certs[tag], False) for tag in cert_tags
    ]
    if args.with_ablation:
        assert "V10_19_23_29" in certs
        tasks.append(("V10_19_23_29", certs["V10_19_23_29"], True))

    cpu_n = os.cpu_count() or 1
    n_workers = min(cpu_n, len(tasks), 8)

    cert_results: dict[str, dict[str, Any]] = {}
    ablation_result: dict[str, Any] | None = None

    if n_workers > 1:
        with ProcessPoolExecutor(
            max_workers=n_workers,
            initializer=_worker_init,
            initargs=(cfg, grid_spec),
        ) as ex:
            for tag, is_abl, res in ex.map(_worker_eval, tasks):
                if is_abl:
                    ablation_result = res
                else:
                    cert_results[tag] = res
    else:
        primes = sieve_primes(cfg["N_cut"])
        for tag, cert, is_abl in tasks:
            res = evaluate_certificate(
                tag, cert, cfg, primes, G, M2D, ablation_no_secant=is_abl
            )
            if is_abl:
                ablation_result = res
            else:
                cert_results[tag] = res

    # Preserve exact input certificate ordering
    ordered_certs = {tag: cert_results[tag] for tag in cert_tags}

    output: dict[str, Any] = {
        "schema": cfg["schema"],
        "scale_S": str(cfg["scale_S"]),
        "B_head": cfg["B_head"],
        "N_cut": cfg["N_cut"],
        "theta": f"{cfg['th_n']}/{cfg['th_d']}",
        "certificates": ordered_certs,
    }
    if args.with_ablation:
        assert ablation_result is not None
        output["ablation_no_secant_19_23_29"] = ablation_result

    text = json.dumps(output, indent=2, sort_keys=False, allow_nan=False) + "\n"
    if args.out is not None:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print(f"[v10-blind-verifier] completed in {elapsed_ms} ms", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
