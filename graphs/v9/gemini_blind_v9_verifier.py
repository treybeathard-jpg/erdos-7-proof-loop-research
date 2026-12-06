#!/usr/bin/env python3
"""
Independent blind exact-arithmetic verifier for V9 (Theorem XV: H = {3, 5}
squarefree k = 2 unsplit All-Stage Sec_35(0..K_sec) + optional --with-ablation).

Strictly Python 3 standard-library-only, 100% zero-float exact integer and
fractions.Fraction arithmetic throughout.
"""

from __future__ import annotations

import argparse
import bisect
from fractions import Fraction as Fr
import json
import math
import operator
import struct
import sys
from typing import Any


def ceil_div(n: int, d: int) -> int:
    if d <= 0:
        raise ValueError(f"ceil_div requires d > 0, got {d}")
    return -((-n) // d)


def _reject_float(val: str) -> Any:
    raise ValueError(f"Float literal rejected in strict integer JSON: {val!r}")


def _reject_constant(val: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {val!r}")


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
        out[k] = v
    return out


def _require_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise TypeError(f"Expected strict int for {name}, got {type(val).__name__}")
    return val


def load_strict_json(path: str) -> dict[str, Any]:
    with open(path, "r", encoding="utf-8") as fh:
        obj = json.load(
            fh,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_reject_duplicate_keys,
        )
    if not isinstance(obj, dict):
        raise TypeError("Top-level JSON must be an object")
    return obj


def assert_no_floats(obj: Any, path: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float found in output at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{i}]")


def fmt_fr(x: Fr) -> str:
    return f"{x.numerator}/{x.denominator}"


def sieve_primes_up_to(limit: int) -> list[int]:
    """Exact odd-only Sieve of Eratosthenes returning all primes <= limit."""
    if limit < 2:
        return []
    if limit == 2:
        return [2]
    size = (limit - 1) // 2  # index i represents odd integer 2*i + 3
    is_prime = bytearray(b"\x01") * size
    root = math.isqrt(limit)
    for i in range((root - 1) // 2):
        if is_prime[i]:
            p = 2 * i + 3
            start = (p * p - 3) // 2
            count = (size - 1 - start) // p + 1
            is_prime[start::p] = bytes(count)
    primes = [2]
    primes.extend(2 * i + 3 for i, flag in enumerate(is_prime) if flag)
    return primes


def build_r_grid(
    exact_four_r_up_to: int,
    r_max_target: int,
    ratio_num: int,
    ratio_den: int,
    a_max_ext: int,
) -> tuple[list[int], list[list[int]]]:
    assert exact_four_r_up_to >= 4
    assert ratio_num > ratio_den > 0
    four_r = list(range(4, exact_four_r_up_to + 1))
    target = 4 * r_max_target
    while four_r[-1] < target:
        nxt = ceil_div(four_r[-1] * ratio_num, ratio_den)
        if nxt == four_r[-1]:
            nxt += 1
        four_r.append(nxt)
    nr = len(four_r)
    assert four_r[0] == 4
    assert all(four_r[i] < four_r[i + 1] for i in range(nr - 1))

    r_mult: list[list[int]] = []
    for a in range(a_max_ext):
        if a <= 1:
            r_mult.append(list(range(nr)))
        else:
            row: list[int] = []
            for j in range(nr):
                req = ceil_div(four_r[j] * (1 + a), 2)
                idx = bisect.bisect_left(four_r, req)
                row.append(idx if idx < nr else (nr - 1))
            r_mult.append(row)
    return four_r, r_mult


# ---------------------------------------------------------------------------
# Step 2: Inlined Exact-Q Helpers
# ---------------------------------------------------------------------------


def exact_exc_unshrunk_35(max_k: int, c3_cap: Fr) -> tuple[list[Fr], Fr, Fr]:
    pmf: dict[int, Fr] = {1: Fr(1)}
    e1_tot = Fr(1)
    e3_tot = Fr(1)
    for p, cp in ((3, c3_cap), (5, Fr(4, 3))):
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
        new_pmf: dict[int, Fr] = {}
        for v, pv in pmf.items():
            if pv == 0:
                continue
            for mu, pmu in pp.items():
                if pmu == 0:
                    continue
                nv = v * mu
                if nv <= max_k:
                    new_pmf[nv] = new_pmf.get(nv, Fr(0)) + pv * pmu
        pmf = new_pmf

    exc: list[Fr] = []
    for k in range(max_k + 2):
        val = e1_tot - Fr(k) + sum(((k - m) * pm for m, pm in pmf.items() if m < k), Fr(0))
        assert val >= Fr(0)
        exc.append(val)
    return exc, e1_tot, e3_tot


def exact_exc_box35_unsplit(
    m3_s: Fr,
    q: list[Fr],
    v5r: Fr,
    v5b: Fr,
    max_k: int,
    e3_0_ref: Fr,
    l_v: Fr,
) -> tuple[list[Fr], Fr, Fr, Fr]:
    q_r = q[0] + q[1] + q[2]
    q_b = q[3] + q[4]
    qmax = max(q)
    c3_cap = Fr(1) / m3_s
    phi5 = Fr(4, 15)

    assert sum(q, Fr(0)) == Fr(1)
    assert q_r > qmax > c3_cap / Fr(27)
    assert q_b > qmax > c3_cap / Fr(27)

    t_r = Fr(1) - v5r
    t_b = Fr(1) - v5b
    assert t_r > phi5 and t_b > phi5

    len_a = min(t_r, t_b)
    len_c = max(Fr(0), t_r - t_b)
    len_e = max(Fr(0), t_b - t_r)

    m_br = q_r * t_r + q_b * t_b
    assert m_br >= Fr(1) - l_v

    def phi1(qb: Fr) -> Fr:
        return Fr(2) * qb + min(qb, qmax) + c3_cap / Fr(18)

    def pair1(qa: Fr, qb: Fr) -> Fr:
        return phi1(max(qa, qb)) + min(qa, qb)

    e1_br = (len_a + Fr(1, 3)) * pair1(q_r, q_b) + len_c * phi1(q_r) + len_e * phi1(q_b)

    e3_jump_5 = Fr(4, 3) * Fr(7 * 25 - 10 + 1, 64)
    assert e3_jump_5 == Fr(83, 24)

    def phi3(qb: Fr) -> Fr:
        return Fr(8) * qb + Fr(19) * min(qb, qmax) + c3_cap * Fr(101, 36)

    def pair3(qa: Fr, qb: Fr) -> Fr:
        return phi3(max(qa, qb)) + min(qa, qb)

    e3_br = (len_a + e3_jump_5) * pair3(q_r, q_b) + len_c * phi3(q_r) + len_e * phi3(q_b)
    assert e3_br <= e3_0_ref

    pmf: dict[int, Fr] = {}
    atoms_5 = [
        (1 + b, Fr(4, 3) / Fr(5**b) - Fr(4, 3) / Fr(5 ** (b + 1)))
        for b in range(1, max_k)
    ]
    d5_a = [(1, len_a - phi5)] + atoms_5

    def add_phi(m: int, wt: Fr, qb: Fr) -> None:
        if wt <= Fr(0):
            return
        if 2 * m <= max_k and qb > qmax:
            pmf[2 * m] = pmf.get(2 * m, Fr(0)) + wt * (qb - qmax)
        hi = qmax
        a = 2
        p3 = 27
        while (1 + a) * m <= max_k:
            lo = c3_cap / Fr(p3)
            if hi > lo:
                pmf[(1 + a) * m] = pmf.get((1 + a) * m, Fr(0)) + wt * (hi - lo)
                hi = lo
            a += 1
            p3 *= 3

    def add_pair(m: int, wt: Fr, qa: Fr, qb: Fr) -> None:
        if wt <= Fr(0):
            return
        add_phi(m, wt, max(qa, qb))
        if m <= max_k and min(qa, qb) > Fr(0):
            pmf[m] = pmf.get(m, Fr(0)) + wt * min(qa, qb)

    for m5, p5 in d5_a:
        if m5 <= max_k:
            add_pair(m5, p5, q_r, q_b)
    if len_c > Fr(0):
        add_phi(1, len_c, q_r)
    if len_e > Fr(0):
        add_phi(1, len_e, q_b)

    exc: list[Fr] = []
    for k in range(max_k + 2):
        val = e1_br - Fr(k) * m_br + sum(((k - m) * pm for m, pm in pmf.items() if m < k), Fr(0))
        assert val >= Fr(0)
        exc.append(val)
    return exc, m_br, e1_br, e3_br


def secant_35_q(
    m3_s: Fr,
    q: list[Fr],
    v5r: Fr,
    v5b: Fr,
    t_fr: Fr,
    cutoffs: tuple[int, int],
) -> Fr:
    a_m, b5_m = cutoffs
    tail_unif_q = Fr(2, 3**a_m) * Fr(4, 3) + Fr(8, 3) * Fr(1, 3 * (5**b5_m))

    def grid_q(tlen: Fr, p: int, cp: Fr, n_exps: int, qmax: Fr | None = None) -> tuple[list[Fr], list[int]]:
        if qmax is not None:
            assert p == 3
            rs = [tlen, min(tlen, qmax)] + [
                min(qmax, cp / Fr(3**a)) for a in range(3, n_exps + 1)
            ]
        else:
            assert p == 5
            rs = [min(tlen, cp / Fr(5**e)) for e in range(1, n_exps + 1)]
        pts = sorted({Fr(0), tlen} | {r for r in rs if Fr(0) < r < tlen})
        ws: list[Fr] = []
        ls: list[int] = []
        for k in range(len(pts) - 1):
            w = pts[k + 1] - pts[k]
            assert w > Fr(0)
            mid = (pts[k] + pts[k + 1]) / Fr(2)
            lv = sum(1 for r in rs if mid <= r)
            ws.append(w)
            ls.append(lv)
        return ws, ls

    def bsl2_q(
        w3: list[Fr],
        l3: list[int],
        w5: list[Fr],
        l5: list[int],
        t_val: Fr,
    ) -> tuple[Fr, list[list[Fr]]]:
        base = Fr(0)
        h = [[Fr(0)] * (b5_m + 1) for _ in range(a_m + 1)]
        for i3, lv3 in enumerate(l3):
            w3_i = w3[i3]
            for i5, lv5 in enumerate(l5):
                wt = w3_i * w5[i5]
                a0 = Fr(1 + lv5)
                m = Fr(lv3) * a0
                assert m >= Fr(1)
                b0 = max(Fr(0), a0 - t_val)
                bm = max(Fr(0), a0 + m - t_val)
                base += wt * b0
                h[lv3][lv5] += wt * (bm - b0) / m
        # 2D suffix sum over a in 1..a_m, b5 in 0..b5_m
        for a in range(a_m, 0, -1):
            row = h[a]
            for b5 in range(b5_m - 1, -1, -1):
                row[b5] += row[b5 + 1]
        for a in range(a_m - 1, 0, -1):
            row = h[a]
            nxt = h[a + 1]
            for b5 in range(b5_m + 1):
                row[b5] += nxt[b5]
        return base, h

    q_r = q[0] + q[1] + q[2]
    q_b = q[3] + q[4]
    qmax = max(q)
    c3_cap = Fr(1) / m3_s

    w3r, l3r = grid_q(q_r, 3, c3_cap, a_m, qmax)
    w5r, l5r = grid_q(Fr(1) - v5r, 5, Fr(4, 3), b5_m)
    b_r, s_r = bsl2_q(w3r, l3r, w5r, l5r, t_fr)

    w3b, l3b = grid_q(q_b, 3, c3_cap, a_m, qmax)
    w5b, l5b = grid_q(Fr(1) - v5b, 5, Fr(4, 3), b5_m)
    b_b, s_b = bsl2_q(w3b, l3b, w5b, l5b, t_fr)

    max_sum = Fr(0)
    for a in range(1, a_m + 1):
        sr_a = s_r[a]
        sb_a = s_b[a]
        for b5 in range(b5_m + 1):
            va = sr_a[b5]
            vb = sb_a[b5]
            max_sum += va if va >= vb else vb
    return b_r + b_b + tail_unif_q + max_sum


# ---------------------------------------------------------------------------
# Exact Bit-Packed Row Transition & Evaluation Engine (Zero Floats)
# ---------------------------------------------------------------------------


class PackedRowEngine:
    """
    Bit-packs each row prob[k][0..NR-1] into a single exact Python int with
    lane stride W_bits (a multiple of 8).

    Exactness theorem for ceil_div(x * num, den) with 0 <= x < B = 2^LANE_BITS
    and 0 < num < den:
        Choose K = LANE_BITS + den.bit_length(), so 2^K > B * den.
        Let M = (num << K) // den (so M < 2^K and M*den + r = num*2^K, 0 <= r < den).
        Then for every integer 0 <= x < B:
            0 <= x * M + (2^K - 1) < B * 2^K = 2^(LANE_BITS + K) <= 2^W_bits,
            and ((x * M + (2^K - 1)) >> K) == ceil_div(x * num, den).
        Proof:
            - x = 0: (2^K - 1) >> K = 0 = ceil_div(0, den).
            - 1 <= x < B: write x*num = q*den - s (0 <= s < den, q = ceil_div(x*num, den)).
              Then x*M = q*2^K - Delta where Delta = (s*2^K + x*r)/den is an integer.
              Clearly Delta >= 0, and
              Delta <= ((den - 1)*2^K + (B - 1)*(den - 1))/den
                     = 2^K - (2^K - (B - 1)*(den - 1))/den < 2^K - 1
              because 2^K > B*den >= (B - 1)*(den - 1) + den.
              Hence 0 <= (2^K - 1 - Delta) <= 2^K - 1, so
              (x*M + (2^K - 1)) >> K = q. QED.
    """

    def __init__(
        self,
        nr: int,
        r_mult: list[list[int]],
        a_max_ext: int,
        scale_s: int,
        max_den_bits: int,
    ) -> None:
        self.nr = nr
        self.lane_bits = scale_s.bit_length() + 6
        min_w_bits = 2 * self.lane_bits + max_den_bits + 2
        self.w_bytes = max(16, ceil_div(min_w_bits, 8))
        self.w_bits = 8 * self.w_bytes
        self.total_bytes = nr * self.w_bytes

        lane_mask_1 = (1 << self.lane_bits) - 1
        unit_mask = 0
        for r in range(nr):
            unit_mask |= 1 << (r * self.w_bits)
        self.unit_mask = unit_mask
        self.lane_mask = unit_mask * lane_mask_1

        # Guard mask covering padding bits [lane_bits .. w_bits - 1] in every lane,
        # plus anything above lane nr - 1.
        pad_mask_1 = ((1 << self.w_bits) - 1) ^ lane_mask_1
        self.overflow_guard_mask = unit_mask * pad_mask_1
        self.row_bit_limit = nr * self.w_bits

        self.sat_shift = (nr - 1) * self.w_bits
        self.lin_cutoff = min(36, nr)
        mask_lin = 0
        for r in range(self.lin_cutoff):
            mask_lin |= lane_mask_1 << (r * self.w_bits)
        self.mask_lin = mask_lin

        # Precompute shift plans for every a in 2 .. a_max_ext - 1
        self.shift_plans: dict[
            int,
            tuple[
                list[tuple[int, int]],
                list[tuple[int, int]],
                int,
                list[tuple[int, int]],
            ],
        ] = {}
        for a in range(2, a_max_ext):
            rm = r_mult[a]
            lin_d: dict[int, list[int]] = {}
            geo_d: dict[int, list[int]] = {}
            sat: list[int] = []
            for r in range(nr):
                dst = rm[r]
                if dst == nr - 1:
                    sat.append(r)
                elif r < self.lin_cutoff:
                    lin_d.setdefault(dst - r, []).append(r)
                else:
                    geo_d.setdefault(dst - r, []).append(r)
            assert sat and sat == list(range(sat[0], nr))
            lin_plan = [
                (sum(lane_mask_1 << (r * self.w_bits) for r in rs), d * self.w_bits)
                for d, rs in lin_d.items()
            ]
            geo_plan = [
                (sum(lane_mask_1 << (r * self.w_bits) for r in rs), d * self.w_bits)
                for d, rs in geo_d.items()
            ]
            r0 = sat[0]
            sat_len = nr - r0
            s_steps = self._make_fold_steps(sat_len)
            self.shift_plans[a] = (lin_plan, geo_plan, r0 * self.w_bits, s_steps)

        self.full_fold_steps = self._make_fold_steps(nr)

        # Fast struct unpacker when lane_bits <= 128 (two uint64 limbs per lane)
        if self.lane_bits <= 128:
            pad = self.w_bytes - 16
            self.unpacker = struct.Struct("<" + f"QQ{pad}x" * nr).unpack
        else:
            self.unpacker = None

    def _make_fold_steps(self, length: int) -> list[tuple[int, int]]:
        steps: list[tuple[int, int]] = []
        n = 1
        while n < length:
            n <<= 1
        h = n >> 1
        while h >= 1:
            steps.append(((1 << (h * self.w_bits)) - 1, h * self.w_bits))
            h >>= 1
        return steps

    def assert_row_in_bounds(self, pk: int) -> None:
        if pk < 0 or pk.bit_length() > self.row_bit_limit or (pk & self.overflow_guard_mask) != 0:
            raise AssertionError("Packed row overflowed LANE_BITS guard")

    def make_mul(self, fr: Fr) -> tuple[int, int, int]:
        num = fr.numerator
        den = fr.denominator
        assert 0 < num < den
        k_shift = self.lane_bits + den.bit_length()
        assert self.lane_bits + k_shift <= self.w_bits
        m = (num << k_shift) // den
        add_mask = ((1 << k_shift) - 1) * self.unit_mask
        return m, k_shift, add_mask

    def unpack_row_lo_hi(self, pk: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
        buf = pk.to_bytes(self.total_bytes, "little")
        assert self.unpacker is not None
        vals = self.unpacker(buf)
        return vals[0::2], vals[1::2]

    def unpack_row_ints(self, pk: int) -> list[int]:
        if self.unpacker is not None:
            lo, hi = self.unpack_row_lo_hi(pk)
            return [l_v | (h_v << 64) for l_v, h_v in zip(lo, hi)]
        buf = pk.to_bytes(self.total_bytes, "little")
        nbytes = ceil_div(self.lane_bits, 8)
        wb = self.w_bytes
        return [
            int.from_bytes(buf[r * wb : r * wb + nbytes], "little")
            for r in range(self.nr)
        ]

    def transition(
        self,
        prob_rows: list[int],
        k_max_sf: int,
        p0_fr: Fr,
        p1_fr: Fr,
        pa_frs: list[tuple[int, Fr]],
        rem_fr: Fr,
    ) -> list[int]:
        m0, k0, add0 = self.make_mul(p0_fr)
        m1, k1, add1 = self.make_mul(p1_fr)
        ma_list = [(a, *self.make_mul(fr), self.shift_plans[a]) for a, fr in pa_frs]
        mr, kr, addr = self.make_mul(rem_fr)

        lane_mask = self.lane_mask
        mask_lin = self.mask_lin
        sat_shift = self.sat_shift
        full_fold_steps = self.full_fold_steps
        last_k = k_max_sf - 1

        new_rows = [0] * k_max_sf
        for k, pk in enumerate(prob_rows):
            if not pk:
                continue
            self.assert_row_in_bounds(pk)
            nk = k + 1 if k < last_k else last_k

            new_rows[k] += ((pk * m0 + add0) >> k0) & lane_mask
            acc = ((pk * m1 + add1) >> k1) & lane_mask
            acc_lin = 0

            for _a, ma, ka, adda, (lin_plan, geo_plan, sat_sh, s_steps) in ma_list:
                qa = ((pk * ma + adda) >> ka) & lane_mask
                qlin = qa & mask_lin
                if qlin:
                    for md, sh in lin_plan:
                        acc_lin += (qlin & md) << sh
                for md, sh in geo_plan:
                    acc += (qa & md) << sh
                qsat = qa >> sat_sh
                if qsat:
                    x = qsat
                    for fm, fsh in s_steps:
                        x = (x & fm) + (x >> fsh)
                    acc += x << sat_shift

            qr = ((pk * mr + addr) >> kr) & lane_mask
            if qr:
                x = qr
                for fm, fsh in full_fold_steps:
                    x = (x & fm) + (x >> fsh)
                acc += x << sat_shift

            new_rows[nk] += acc + acc_lin

        for pk in new_rows:
            if pk:
                self.assert_row_in_bounds(pk)
        return new_rows


# ---------------------------------------------------------------------------
# Main Verification Routine
# ---------------------------------------------------------------------------


def build_endpoints_and_tables(
    scale_s: int,
    max_k: int,
    k_sec: int,
    secant_cutoffs: tuple[int, int],
    e3_0: Fr,
    exc_c1_fr: list[Fr],
    exc_c0_fr: list[Fr],
    with_ablation: bool,
) -> tuple[
    list[dict[str, Any]],
    list[list[int]],
    list[bool],
    list[list[int]] | None,
    Fr,
]:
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

    endpoints: list[dict[str, Any]] = []
    tab_int_prim: list[list[int]] = []
    use_secant_p7_prim: list[bool] = []
    tab_int_abl: list[list[int]] | None = [] if with_ablation else None
    min_m_minus_1ml: Fr | None = None

    for v3_name, m3_s, q in verts_s_3:
        q_r = q[0] + q[1] + q[2]
        q_b = q[3] + q[4]
        qmax = max(q)
        for v5_name, v5r, v5b in v5_corners:
            name = f"Case2:{v3_name}:{v5_name}"
            l_v = q_r * v5r + q_b * v5b + (qmax + Fr(1, 18) / m3_s) / Fr(3)
            assert Fr(0) <= l_v < Fr(1)

            exc_box, m_br, _e1_br, _e3_br = exact_exc_box35_unsplit(
                m3_s, q, v5r, v5b, max_k, e3_0, l_v
            )
            diff = m_br - (Fr(1) - l_v)
            if min_m_minus_1ml is None or diff < min_m_minus_1ml:
                min_m_minus_1ml = diff

            # Primary table (Secant for 0..K_sec-1, max at K_sec, exc_box for K_sec+1..max_k+1)
            tab_p: list[Fr] = []
            for k in range(k_sec):
                tab_p.append(secant_35_q(m3_s, q, v5r, v5b, Fr(k), secant_cutoffs))
            sec_k = secant_35_q(m3_s, q, v5r, v5b, Fr(k_sec), secant_cutoffs)
            tab_p.append(sec_k if sec_k >= exc_box[k_sec] else exc_box[k_sec])
            tab_p.extend(exc_box[k_sec + 1 :])
            assert len(tab_p) == max_k + 2
            for k in range(max_k + 1):
                assert tab_p[k] >= tab_p[k + 1] >= Fr(0)
            tab_int_prim.append([ceil_div(scale_s * x.numerator, x.denominator) for x in tab_p])
            use_secant_p7_prim.append(True)

            if tab_int_abl is not None:
                assert len(exc_box) == max_k + 2
                for k in range(max_k + 1):
                    assert exc_box[k] >= exc_box[k + 1] >= Fr(0)
                tab_int_abl.append([ceil_div(scale_s * x.numerator, x.denominator) for x in exc_box])

            endpoints.append(
                {
                    "name": name,
                    "L_v": l_v,
                    "M3_s": m3_s,
                    "q": q,
                    "v5R": v5r,
                    "v5B": v5b,
                }
            )

    # Case1 and Case0
    for name, l_v, exc_fr in (("Case1", Fr(3, 11), exc_c1_fr), ("Case0", Fr(1, 5), exc_c0_fr)):
        assert Fr(0) <= l_v < Fr(1)
        assert len(exc_fr) == max_k + 2
        for k in range(max_k + 1):
            assert exc_fr[k] >= exc_fr[k + 1] >= Fr(0)
        scaled = [ceil_div(scale_s * x.numerator, x.denominator) for x in exc_fr]
        tab_int_prim.append(scaled)
        use_secant_p7_prim.append(False)
        if tab_int_abl is not None:
            tab_int_abl.append(scaled)
        endpoints.append({"name": name, "L_v": l_v})

    assert len(endpoints) == 11
    assert min_m_minus_1ml is not None
    return endpoints, tab_int_prim, use_secant_p7_prim, tab_int_abl, min_m_minus_1ml


def run_verification(schedules_path: str, with_ablation: bool = False) -> dict[str, Any]:
    data = load_strict_json(schedules_path)

    schema = data["schema"]
    assert schema == "erdos7_v9_squarefree_k2_schedule", f"Unexpected schema: {schema!r}"
    scale_s = _require_int(data["scale_S"], "scale_S")
    assert scale_s == 10**30, f"Expected scale_S == 10^30, got {scale_s}"
    b_head = _require_int(data["B_head"], "B_head")
    n_cut = _require_int(data["N_cut"], "N_cut")
    n_cut_exp = _require_int(data["N_cut_exp"], "N_cut_exp")
    max_k = _require_int(data["max_k"], "max_k")
    k_sec = _require_int(data["K_sec"], "K_sec")
    secant_cutoffs_raw = data["secant_cutoffs"]
    assert isinstance(secant_cutoffs_raw, list) and len(secant_cutoffs_raw) == 2
    a_m = _require_int(secant_cutoffs_raw[0], "secant_cutoffs[0]")
    b5_m = _require_int(secant_cutoffs_raw[1], "secant_cutoffs[1]")
    secant_cutoffs = (a_m, b5_m)
    k_max_sf = _require_int(data["K_max_sf"], "K_max_sf")
    a_max_ext = _require_int(data["A_max_ext"], "A_max_ext")

    tail_split = data["tail_split_pct"]
    assert isinstance(tail_split, list) and len(tail_split) == 3
    a1_p = _require_int(tail_split[0], "tail_split_pct[0]")
    a2_p = _require_int(tail_split[1], "tail_split_pct[1]")
    a3_p = _require_int(tail_split[2], "tail_split_pct[2]")

    r_spec = data["R_grid_spec"]
    assert isinstance(r_spec, dict)
    exact_four_r_up_to = _require_int(r_spec["exact_four_r_up_to"], "R_grid_spec.exact_four_r_up_to")
    r_max_target = _require_int(r_spec["r_max_target"], "R_grid_spec.r_max_target")
    ratio_num = _require_int(r_spec["ratio_num"], "R_grid_spec.ratio_num")
    ratio_den = _require_int(r_spec["ratio_den"], "R_grid_spec.ratio_den")

    certs = data["certificates"]
    assert isinstance(certs, dict) and list(certs.keys()) == ["V9_THM15_SQFREE_35"]
    cert = certs["V9_THM15_SQFREE_35"]
    assert isinstance(cert, dict)
    cert_type = cert["type"]
    assert cert_type == "squarefree_k2_unsplit_allstage_sec35"
    head_primes = [_require_int(x, "head_primes[]") for x in cert["head_primes"]]
    head_schedule_raw = cert["head_schedule"]
    assert isinstance(head_schedule_raw, list)

    # Build R grid and transition map
    four_r, r_mult = build_r_grid(
        exact_four_r_up_to, r_max_target, ratio_num, ratio_den, a_max_ext
    )
    nr = len(four_r)
    four_r_max = four_r[-1]
    ysf_max = 1 << (k_max_sf - 1)

    # Step 1: Global Structural & RS1962 Assertions
    assert n_cut == (1 << n_cut_exp) and n_cut_exp == 24
    assert a1_p > 0 and a2_p > 0 and a3_p > 0 and (a1_p + a2_p + a3_p == 100)
    assert (
        0 < k_sec < max_k
        and four_r_max >= 4 * r_max_target
        and b_head < n_cut
        and ysf_max > b_head
        and four_r_max > 4 * b_head
        and a_m >= 3
        and b5_m >= 1
        and a_max_ext >= 10
    )
    assert 10 * (3520**64) <= 37 * (3449**64)
    assert 10 * 2 * (7 * n_cut * n_cut - 2 * n_cut + 1) * n_cut <= 142 * ((n_cut - 1) ** 3)
    assert head_primes == [3, 5]

    # Step 2: Unshrunk exact-Q baselines
    _, _, e3_0 = exact_exc_unshrunk_35(max_k, Fr(2, 1))
    assert e3_0 == Fr(3317, 48)
    e3_0_int = ceil_div(scale_s * e3_0.numerator, e3_0.denominator)

    exc_c1_fr, _e1_c1, e3_c1 = exact_exc_unshrunk_35(max_k, Fr(18, 11))
    assert e3_c1 <= e3_0
    exc_c0_fr, _e1_c0, e3_c0 = exact_exc_unshrunk_35(max_k, Fr(6, 5))
    assert e3_c0 <= e3_0

    # Step 3: 11-Endpoint Construction (primary + optional ablation)
    (
        endpoints,
        tab_int_prim,
        use_secant_p7_prim,
        tab_int_abl,
        min_m_minus_1ml,
    ) = build_endpoints_and_tables(
        scale_s, max_k, k_sec, secant_cutoffs, e3_0, exc_c1_fr, exc_c0_fr, with_ablation
    )

    # Step 4: Sieve primes up to N_cut and validate head_schedule
    all_primes = sieve_primes_up_to(n_cut)
    p_ext = [p for p in all_primes if p >= 7]
    p_head = [p for p in p_ext if p <= b_head]
    assert p_head and p_head[0] == 7

    sched: dict[int, Fr] = {}
    max_den_bits = 0
    for row in head_schedule_raw:
        assert isinstance(row, list) and len(row) == 3
        p_val = _require_int(row[0], "head_schedule.p")
        gn = _require_int(row[1], "head_schedule.gn")
        gd = _require_int(row[2], "head_schedule.gd")
        assert 0 < gd < gn < p_val * gd
        assert p_val not in sched, f"Duplicate prime {p_val} in head_schedule"
        gam = Fr(gn, gd)
        sched[p_val] = gam
        a_lim = a_max_ext if p_val <= 20 else (10 if p_val <= 200 else (7 if p_val <= 2000 else 5))
        den_bound = gam.denominator * (p_val**a_lim)
        bl = den_bound.bit_length()
        if bl > max_den_bits:
            max_den_bits = bl
    assert sorted(sched.keys()) == p_head

    # Initialize exact bit-packed row engine
    engine = PackedRowEngine(nr, r_mult, a_max_ext, scale_s, max_den_bits)
    prob_rows = [0] * k_max_sf
    prob_rows[0] = scale_s  # prob[0][0] = S at lane 0

    m3 = scale_s
    m3_sf = scale_s
    head_loss_prim = [0] * 11
    head_loss_abl = [0] * 11 if with_ablation else None
    head_j_base = 0
    tail_sf = 0
    tail_nsf = 0
    tail_hi_c = 0
    tail_hi_m3 = 0
    tail_j_base = 0
    ysf_p1_sq = (ysf_max + 1) ** 2
    four_r_max_sq = four_r_max**2

    l_nums = [ep["L_v"].numerator for ep in endpoints]
    l_dens = [ep["L_v"].denominator for ep in endpoints]
    l_dmns = [ld - ln for ln, ld in zip(l_nums, l_dens)]
    tab0_prim = [tab_int_prim[v][0] for v in range(11)]
    tab0_abl = [tab_int_abl[v][0] for v in range(11)] if tab_int_abl is not None else None
    four_r_t = tuple(four_r)
    mul_op = operator.mul
    bisect_right = bisect.bisect_right

    def apply_p_transition(p_cur: int, gam_cur: Fr) -> None:
        nonlocal m3, m3_sf, prob_rows
        e3_fac = Fr(1) + gam_cur * Fr(7 * p_cur * p_cur - 2 * p_cur + 1, (p_cur - 1) ** 3)
        m3 = ceil_div(m3 * e3_fac.numerator, e3_fac.denominator)
        sf_fac = Fr(1) + Fr(7) * gam_cur / Fr(p_cur)
        m3_sf = ceil_div(m3_sf * sf_fac.numerator, sf_fac.denominator)

        p0_fr = Fr(1) - gam_cur / Fr(p_cur)
        assert p0_fr > Fr(0)
        p1_fr = gam_cur / Fr(p_cur) - gam_cur / Fr(p_cur * p_cur)
        a_lim = a_max_ext if p_cur <= 20 else (10 if p_cur <= 200 else (7 if p_cur <= 2000 else 5))
        pa_frs: list[tuple[int, Fr]] = []
        p_pow = p_cur * p_cur
        for a in range(2, a_lim):
            p_next = p_pow * p_cur
            pa_frs.append((a, gam_cur / Fr(p_pow) - gam_cur / Fr(p_next)))
            p_pow = p_next
        rem_fr = gam_cur / Fr(p_pow)
        prob_rows = engine.transition(prob_rows, k_max_sf, p0_fr, p1_fr, pa_frs, rem_fr)

    # Case p == 7
    gam7 = sched[7]
    k7 = Fr(6) * (Fr(1) - Fr(1) / gam7)
    assert k7 >= Fr(0)
    kn7, kd7 = k7.numerator, k7.denominator
    fac7 = gam7 / Fr(6)
    fn7, fd7 = fac7.numerator, fac7.denominator

    for v in range(11):
        if use_secant_p7_prim[v]:
            ep = endpoints[v]
            val_fr = secant_35_q(ep["M3_s"], ep["q"], ep["v5R"], ep["v5B"], k7, secant_cutoffs)
            val_int = ceil_div(scale_s * val_fr.numerator, val_fr.denominator)
            head_loss_prim[v] += ceil_div(fn7 * val_int, fd7)
        else:
            if kn7 <= max_k * kd7:
                ki, rem_t = divmod(kn7, kd7)
                ex_7 = (
                    tab_int_prim[v][ki]
                    if rem_t == 0
                    else ceil_div((kd7 - rem_t) * tab_int_prim[v][ki] + rem_t * tab_int_prim[v][ki + 1], kd7)
                )
            else:
                ex_7 = ceil_div(4 * e3_0_int * kd7 * kd7, 27 * kn7 * kn7)
            head_loss_prim[v] += ceil_div(fn7 * ex_7, fd7)

        if head_loss_abl is not None and tab_int_abl is not None:
            if kn7 <= max_k * kd7:
                ki, rem_t = divmod(kn7, kd7)
                ex_7a = (
                    tab_int_abl[v][ki]
                    if rem_t == 0
                    else ceil_div((kd7 - rem_t) * tab_int_abl[v][ki] + rem_t * tab_int_abl[v][ki + 1], kd7)
                )
            else:
                ex_7a = ceil_div(4 * e3_0_int * kd7 * kd7, 27 * kn7 * kn7)
            head_loss_abl[v] += ceil_div(fn7 * ex_7a, fd7)

    apply_p_transition(7, gam7)

    # Case 11 <= p <= B_head (2D (Y_sf, 4*R) Head DP Loop)
    use_fast_lo_hi = engine.unpacker is not None
    for p in p_head[1:]:
        gam = sched[p]
        kp = Fr(p - 1) * (Fr(1) - Fr(1) / gam)
        kn, kd = kp.numerator, kp.denominator
        fac = gam / Fr(p - 1)
        fn, fd = fac.numerator, fac.denominator

        coeff = [0] * (max_k + 2)
        sum_px_hi = 0
        w_pos_sum = 0
        jb_num_sum = 0
        kn_p = kn * p
        four_kn_p = 4 * kn_p
        pm1 = p - 1

        for k in range(k_max_sf):
            pk = prob_rows[k]
            if not pk:
                continue
            ysf = 1 << k
            an = pm1 * (ysf - 1)
            an_kd = an * kd
            p_ysf = p * ysf
            four_an = 4 * an

            if use_fast_lo_hi:
                lo, hi = engine.unpack_row_lo_hi(pk)
                if an_kd > kn_p:
                    r_sum = sum(lo) + (sum(hi) << 64)
                    r_rsum = sum(map(mul_op, lo, four_r_t)) + (sum(map(mul_op, hi, four_r_t)) << 64)
                    jb_num_sum += r_sum * (an_kd - kn_p)
                    w_pos_sum += p_ysf * r_rsum - four_an * r_sum
                else:
                    t_n = 4 * (kn_p - an_kd)
                    num_lo = t_n + max_k * kd * four_an - 1
                    r_lo = bisect_right(four_r, num_lo // (max_k * kd * p_ysf)) if num_lo >= 0 else 0
                    r_zero = bisect_right(four_r, (4 * kn) // (kd * ysf))
                    if r_lo > 0:
                        den_hi = 27 * p * t_n * t_n
                        e3_kd2 = e3_0_int * kd * kd
                        for r in range(r_lo):
                            pj = lo[r] | (hi[r] << 64)
                            if pj:
                                wn = p_ysf * four_r_t[r] - four_an
                                ex_hi = -((-e3_kd2 * wn * wn * wn) // den_hi)
                                sum_px_hi += pj * ex_hi
                    for r in range(r_lo, r_zero):
                        pj = lo[r] | (hi[r] << 64)
                        if pj:
                            t_d = kd * (p_ysf * four_r_t[r] - four_an)
                            ki, rem_t = divmod(t_n, t_d)
                            coeff[ki] += pj * (t_d - rem_t)
                            coeff[ki + 1] += pj * rem_t
                    if r_zero < nr:
                        lc = lo[r_zero:]
                        hc = hi[r_zero:]
                        fc = four_r_t[r_zero:]
                        r_sum = sum(lc) + (sum(hc) << 64)
                        r_rsum = sum(map(mul_op, lc, fc)) + (sum(map(mul_op, hc, fc)) << 64)
                        coeff[0] += kd * p_ysf * r_rsum - four_kn_p * r_sum
                        coeff[1] += t_n * r_sum
            else:
                row_vals = engine.unpack_row_ints(pk)
                if an_kd > kn_p:
                    r_sum = sum(row_vals)
                    r_rsum = sum(map(mul_op, row_vals, four_r_t))
                    jb_num_sum += r_sum * (an_kd - kn_p)
                    w_pos_sum += p_ysf * r_rsum - four_an * r_sum
                else:
                    t_n = 4 * (kn_p - an_kd)
                    num_lo = t_n + max_k * kd * four_an - 1
                    r_lo = bisect_right(four_r, num_lo // (max_k * kd * p_ysf)) if num_lo >= 0 else 0
                    r_zero = bisect_right(four_r, (4 * kn) // (kd * ysf))
                    if r_lo > 0:
                        den_hi = 27 * p * t_n * t_n
                        e3_kd2 = e3_0_int * kd * kd
                        for r in range(r_lo):
                            pj = row_vals[r]
                            if pj:
                                wn = p_ysf * four_r_t[r] - four_an
                                ex_hi = -((-e3_kd2 * wn * wn * wn) // den_hi)
                                sum_px_hi += pj * ex_hi
                    for r in range(r_lo, r_zero):
                        pj = row_vals[r]
                        if pj:
                            t_d = kd * (p_ysf * four_r_t[r] - four_an)
                            ki, rem_t = divmod(t_n, t_d)
                            coeff[ki] += pj * (t_d - rem_t)
                            coeff[ki + 1] += pj * rem_t
                    if r_zero < nr:
                        rc = row_vals[r_zero:]
                        fc = four_r_t[r_zero:]
                        r_sum = sum(rc)
                        r_rsum = sum(map(mul_op, rc, fc))
                        coeff[0] += kd * p_ysf * r_rsum - four_kn_p * r_sum
                        coeff[1] += t_n * r_sum

        ov_m3_int = -((-m3) // ysf_p1_sq) + -((-(16 * m3)) // four_r_max_sq)
        head_j_base += -((-(fn * jb_num_sum)) // (fd * p * kd)) + -((-(fn * m3)) // (fd * ysf_p1_sq))

        nz_coeff = [(idx, cv) for idx, cv in enumerate(coeff) if cv]
        den_lo = fd * 4 * p * kd * scale_s
        den_hi_s = fd * scale_s
        den_wpos = fd * 4 * p * scale_s
        den_jb_base = fd * p * kd
        term_hi = -((-(fn * sum_px_hi)) // den_hi_s)

        for v in range(11):
            tv = tab_int_prim[v]
            s_lo = sum(cv * tv[idx] for idx, cv in nz_coeff)
            t0v = tab0_prim[v]
            jb_term = -((-(fn * l_dmns[v] * jb_num_sum)) // (den_jb_base * l_dens[v]))
            head_loss_prim[v] += (
                -((-(fn * s_lo)) // den_lo)
                + term_hi
                + -((-(fn * w_pos_sum * t0v)) // den_wpos)
                + jb_term
                + -((-(fn * (scale_s + t0v) * ov_m3_int)) // den_hi_s)
            )
            if head_loss_abl is not None and tab_int_abl is not None and tab0_abl is not None:
                if v < 9:
                    tva = tab_int_abl[v]
                    s_loa = sum(cv * tva[idx] for idx, cv in nz_coeff)
                    t0va = tab0_abl[v]
                    head_loss_abl[v] += (
                        -((-(fn * s_loa)) // den_lo)
                        + term_hi
                        + -((-(fn * w_pos_sum * t0va)) // den_wpos)
                        + jb_term
                        + -((-(fn * (scale_s + t0va) * ov_m3_int)) // den_hi_s)
                    )
                else:
                    head_loss_abl[v] = head_loss_prim[v]

        apply_p_transition(p, gam)

    # Case p > B_head (Zero-Subtraction Pure-Positive Tail Loop)
    c_sf_d = 27 * a1_p * a1_p
    c_nsf_n = 320000 * e3_0_int
    c_nsf_d = 27 * a2_p * a2_p * scale_s
    c_hic_n = 1280000 * e3_0_int
    c_hic_d = 27 * a3_p * a3_p
    c_him3_n = 1280000 * e3_0_int
    c_him3_d = 27 * a3_p * a3_p * scale_s

    head_len = len(p_head)
    for p in p_ext[head_len:]:
        pm1 = p - 1
        pm1_3 = pm1 * pm1 * pm1
        p3 = p * p * p
        tail_sf += -((-(320000 * m3_sf)) // (c_sf_d * pm1_3))
        tail_nsf += -((-(c_nsf_n * m3)) // (c_nsf_d * pm1_3))
        tail_hi_c += -((-c_hic_n) // (c_hic_d * pm1_3))
        tail_hi_m3 += -((-(c_him3_n * m3)) // (c_him3_d * p3 * pm1_3))
        tail_j_base += -((-(32 * m3_sf)) // (27 * pm1_3))
        m3 = -((-(m3 * (pm1_3 + 2 * (7 * p * p - 2 * p + 1)))) // pm1_3)
        m3_sf = -((-(m3_sf * (p + 14))) // p)

    # Step 5: RS1962 Terminal Terms & Output Totals
    assert m3_sf <= m3
    term_sf = ceil_div(32 * m3 * 37 * 2 * 40 * 10000, 27 * (a1_p**2) * 10 * 24 * 3 * (n_cut**2))
    term_nsf = ceil_div(
        32 * e3_0_int * m3 * 37 * 2 * 40 * 10000,
        27 * (a2_p**2) * 10 * 24 * 3 * (n_cut**2) * scale_s,
    )
    term_hi_m3 = ceil_div(
        128 * e3_0_int * m3 * 37 * 2 * 40 * 10000,
        27 * (a3_p**2) * 10 * 24 * 3 * (n_cut**5) * scale_s,
    )
    term_hi_c_fr = (
        Fr(16, 27) * Fr(4) * e3_0 / ((Fr(a3_p, 100) ** 2) * Fr(n_cut - 1) * Fr(n_cut))
    )
    term_hi_c = ceil_div(scale_s * term_hi_c_fr.numerator, term_hi_c_fr.denominator)
    term_j_base = ceil_div(32 * m3 * 37 * 2 * 40, 27 * 10 * 24 * 3 * (n_cut**2))
    j_base_int = head_j_base + tail_j_base + term_j_base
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

    ep_out: dict[str, dict[str, str]] = {}
    worst_idx = 0
    worst_obj = -1
    for v, ep in enumerate(endpoints):
        obj_v = ceil_div(scale_s * l_nums[v], l_dens[v]) + head_loss_prim[v] + tail_tot
        ep_out[ep["name"]] = {
            "OBJ_int": str(obj_v),
            "L_H": fmt_fr(ep["L_v"]),
        }
        if obj_v > worst_obj:
            worst_obj = obj_v
            worst_idx = v

    cert_result: dict[str, Any] = {
        "type": cert_type,
        "head_primes": head_primes,
        "n_endpoints_checked": len(endpoints),
        "OBJ_int": str(worst_obj),
        "worst_vertex": endpoints[worst_idx]["name"],
        "worst_L_H": fmt_fr(endpoints[worst_idx]["L_v"]),
        "J_base_int": str(j_base_int),
        "head_J_base": str(head_j_base),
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
        "min_M_minus_1mL_exact": fmt_fr(min_m_minus_1ml),
        "NR": nr,
        "FOUR_R_MAX": four_r_max,
        "endpoints": ep_out,
    }

    result: dict[str, Any] = {
        "schema": schema,
        "scale_S": str(scale_s),
        "B_head": b_head,
        "N_cut": n_cut,
        "certificates": {
            "V9_THM15_SQFREE_35": cert_result,
        },
    }

    if with_ablation and head_loss_abl is not None:
        worst_idx_a = 0
        worst_obj_a = -1
        for v in range(11):
            obj_va = ceil_div(scale_s * l_nums[v], l_dens[v]) + head_loss_abl[v] + tail_tot
            if obj_va > worst_obj_a:
                worst_obj_a = obj_va
                worst_idx_a = v
        result["ablation_no_secant"] = {
            "n_endpoints_checked": len(endpoints),
            "max_OBJ_int": str(worst_obj_a),
            "worst_vertex": endpoints[worst_idx_a]["name"],
            "worst_L_H": fmt_fr(endpoints[worst_idx_a]["L_v"]),
            "J_base_int": str(j_base_int),
            "M3_final": str(m3),
            "M3_sf_final": str(m3_sf),
        }

    assert_no_floats(result)
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact zero-float scale-10^30 verifier for V9 squarefree k=2."
    )
    parser.add_argument("--schedules", required=True, help="Path to schedules_v9.json")
    parser.add_argument("--out", default=None, help="Optional output JSON file path")
    parser.add_argument(
        "--with-ablation",
        action="store_true",
        help="Also compute ablation_no_secant variant",
    )
    args = parser.parse_args(argv)

    result = run_verification(args.schedules, with_ablation=args.with_ablation)
    payload = json.dumps(result, indent=2) + "\n"
    if args.out is not None:
        with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(payload)
    else:
        sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
