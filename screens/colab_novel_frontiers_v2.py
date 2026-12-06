"""
Colab Aggressive Novel Frontiers v2 (MEASURED exploratory sweeps):
  - Exact calibration check: ZERO-7K cap31 SUP4 <= 0.9987 (under_1=True).
  - Self-tested finite height h_max in {1, 2, 3} stage operator eval_stage_hk & env_upd_hk.
  (A) F-343 + ZERO-11K (h7=2, h11=inf) across cap in {13, 17, 19, 23, 29, 31, sqf_all_p>=13}
  (B) F-343 (h7=2) minimal squares on Z/45Z (all p>=11 unres, cap=11, cap=13, cap=17)
  (C) F-2401 (h7=3, allowing 343 | Q, forbidding 2401) across cap in {17, 19, 23, 29}
  (D) ZERO-7K (h7=inf) hybrid h_p=2 (p^3) on 31, 29, 23
  (E) F-125 (25 | Q allowed, R_225 71 cells) single-shot sqf_all_p>=11 check (d7=2/7)
"""
import base64
import hashlib
import json
import sys
import time
import zlib
from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import numpy as np
from scipy.optimize import linprog

SCHED_ZLIB_B64 = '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'

STD_H1_DLTS = {
    11: Q(3, 11),
    13: Q(4, 13),
    17: Q(6, 17),
    19: Q(6, 19),
    23: Q(8, 23),
    29: Q(8, 29),
    31: Q(10, 31),
}


def ceil_div(x: int, y: int) -> int:
    return -((-x) // y)


def sieve(limit: int) -> list[int]:
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start : limit + 1 : p] = b"\x00" * ((limit - start) // p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def kernel_limit(p: int, p_cutoff: int = 10**12) -> int:
    power = 1
    j = 0
    while power < p_cutoff:
        power *= p
        j += 1
    return min(15, max(2, j))


def tracked_states(height: int, n_cut: int):
    base = [1]
    for factor in (2, 3, 5, 7, 11, 13):
        expanded = []
        for b in base:
            v = b
            while v <= height:
                expanded.append(v)
                v *= factor
        base = expanded
    base.sort()
    tracked = set()
    for n in range(1, n_cut + 1):
        for b in base:
            val = n * b
            if val > height:
                break
            tracked.add(val)
    states = sorted(tracked)
    st_idx = [-1] * (height + 1)
    for idx, val in enumerate(states):
        st_idx[val] = idx
    neighbors = []
    for val in states:
        row = []
        for mult in range(2, 17):
            nxt = val * mult
            if nxt > height or st_idx[nxt] < 0:
                break
            row.append(st_idx[nxt])
        neighbors.append(row)
    return states, st_idx, neighbors


def exact_suffix_p100k(primes_all, sched_map, want_l3: set[int]):
    t0 = time.monotonic()
    scale = 10**24
    height, n_cut = 24576, 288
    small_cnt = bisect_right(primes_all, 100_000)
    stage_primes = primes_all[bisect_left(primes_all, 17) : small_cnt]
    states, st_idx, neighbors = tracked_states(height, n_cut)
    cubes = [n * n * n for n in states]
    plans = {j: [row[:j] for row in neighbors] for j in sorted({kernel_limit(p) for p in stage_primes})}

    k_top = ceil_div(1792 * scale, 621 * (10**14))
    for i in range(len(primes_all) - 1, small_cnt - 1, -1):
        v = primes_all[i] - 1
        v2 = v * v
        v3 = v2 * v
        k_top = ceil_div(32 * scale + 27 * (v3 + 14 * v2 + 24 * v + 12) * k_top, 27 * v3)
    assert k_top == 13875070128289

    an, kn = 0, k_top
    prev = [k_top * c for c in cubes]
    snaps, envs = {}, {}
    for p in reversed(stage_primes):
        j = kernel_limit(p)
        m = p - 1
        p2 = p * p
        m2 = m * m
        m3 = m2 * m
        m4 = m2 * m2
        pows = [1]
        for _ in range(j + 2):
            pows.append(pows[-1] * p)
        ap = j + 2
        s1_num = ap * m + 1
        s3_num = ap**3 * m3 + 3 * ap**2 * m2 + 3 * ap * (p + 1) * m + (p2 + 4 * p + 1)
        tail1 = [0] * (j + 1)
        tail3 = [0] * (j + 1)
        for k in range(j - 1, -1, -1):
            mult = k + 2
            wt = pows[j - k - 1]
            tail1[k] = tail1[k + 1] + mult * wt
            tail3[k] = tail3[k + 1] + (mult**3) * wt
        inside_scale = [m4 * pows[j - k] for k in range(j + 1)]
        linear = [an * (m4 * tail1[k] + m2 * s1_num) for k in range(j + 1)]
        cubic = [kn * (m4 * tail3[k] + s3_num) for k in range(j + 1)]
        zero_scale = m3 * pows[j]
        common = m2 * pows[j + 1]
        scale_common = scale * common
        a = sched_map[str(p)]
        d = m - a
        an = ceil_div(scale + an * (p - a), d)
        k_den = m2 * d
        kn = ceil_div(kn * (k_den + 7 * p2 - 2 * p + 1), k_den)
        den_a = common * d
        thr = scale * den_a
        new_prev = [0] * len(states)
        for idx, (n, n3, h0, inside) in enumerate(zip(states, cubes, prev, plans[j])):
            wi = 0
            for tgt in inside:
                wi = wi * p + prev[tgt]
            k = len(inside)
            tv = inside_scale[k] * wi - zero_scale * h0 + linear[k] * n + cubic[k] * n3
            if n >= a:
                den = den_a
                num = h0 * den + tv + (n - a) * scale_common
            else:
                bden = m - n
                if tv > thr:
                    den = den_a * bden
                    num = h0 * den + tv * bden - (a - n) * thr
                else:
                    den = common * bden
                    num = h0 * den + tv
            new_prev[idx] = min(ceil_div(num, den), an * n + kn * n3)
        prev = new_prev
        if p in want_l3:
            snaps[p] = {n: Q(prev[st_idx[n]], scale) for n in states}
            envs[p] = (Q(an, scale), Q(kn, scale))

    an1, kn1 = 0, k_top
    prev1 = [k_top * c for c in cubes]
    double_idx = [st_idx[2 * n] if (2 * n <= height and st_idx[2 * n] >= 0) else -1 for n in states]
    for p in reversed(stage_primes):
        a = sched_map[str(p)]
        d = p - a
        an1 = ceil_div(scale + an1 * (d + 1), d)
        kn1 = ceil_div(kn1 * (d + 7), d)
        new_p1 = [0] * len(states)
        for idx, (n, n3, h0, di) in enumerate(zip(states, cubes, prev1, double_idx)):
            h1 = prev1[di] if di >= 0 else (an1 * (2 * n) + kn1 * (8 * n3))
            if n >= a:
                val = ceil_div((n - a) * scale + (d - 1) * h0 + h1, d)
            else:
                bn = p - n
                v1_num = (bn - 1) * h0 + h1
                v2_num = bn * ((d - 1) * h0 + h1) - d * (a - n) * scale
                val = ceil_div(v1_num, bn) if v1_num * d >= v2_num else ceil_div(v2_num, d * bn)
            new_p1[idx] = min(val, an1 * n + kn1 * n3)
        prev1 = new_p1
    sqf_17 = ({n: Q(prev1[st_idx[n]], scale) for n in states}, (Q(an1, scale), Q(kn1, scale)))
    print(f"Built p100k L^3 ({len(snaps)}) + h1_sqf17 in {time.monotonic()-t0:.2f}s", flush=True)
    return snaps, envs, sqf_17


def one_stage(a: Q, dlt: Q, V_fn) -> Q:
    c = Q(1) / (1 - dlt)
    g = c * max(a - dlt, Q(0))
    ac = min(a, dlt)
    kap = Q(1) / (1 - ac)
    return g + V_fn(c) if kap == c else g + max(V_fn(kap), V_fn(c) - (c - kap) / c)


def env_upd_h1(p: int, dlt: Q, A: Q, K: Q):
    c = Q(1) / (1 - dlt)
    return c / p + A * (1 + c / p), K * (1 + 7 * c / p)


def env_upd_inf(p: int, dlt: Q, A: Q, K: Q):
    c = Q(1) / (1 - dlt)
    m = p - 1
    return c / m + A * (1 + c / m), K * (1 + c * Q(7 * p * p - 2 * p + 1, m**3))


def weights_hk(p: int, h_max: int):
    ws = [Q(p - 1, p ** (t + 1)) for t in range(1, h_max)] + [Q(1, p**h_max)]
    assert sum(ws) == Q(1, p)
    return ws


def env_upd_hk(p: int, h_max: int, dlt: Q, A: Q, K: Q):
    c = Q(1) / (1 - dlt)
    ws = weights_hk(p, h_max)
    s1 = sum(t * wt for t, wt in enumerate(ws, start=1))
    s3_diff = sum((((t + 1) ** 3) - 1) * wt for t, wt in enumerate(ws, start=1))
    return c * s1 + A * (1 + c * s1), K * (1 + c * s3_diff)


def eval_stage_h1(p: int, dlt: Q, nxt, n: int) -> Q:
    v0 = nxt(n)
    v1 = nxt(2 * n)
    return one_stage(Q(n, p), dlt, lambda rho: (1 - rho / p) * v0 + (rho / p) * v1)


def eval_stage_hk(p: int, h_max: int, dlt: Q, nxt, n: int) -> Q:
    assert h_max >= 1
    ws = weights_hk(p, h_max)
    vs = [nxt(n * (t + 1)) for t in range(h_max + 1)]
    a = Q(n * (p**h_max - 1), (p - 1) * (p**h_max))

    def V(rho: Q) -> Q:
        return (1 - rho / p) * vs[0] + rho * sum(ws[t - 1] * vs[t] for t in range(1, h_max + 1))

    return one_stage(a, dlt, V)


def eval_stage_inf(p: int, dlt: Q, nxt, An: Q, Kn: Q, J: int, n: int) -> Q:
    vs = [nxt(n * (1 + t)) for t in range(J + 1)]
    b = J + 2
    s = Q(1, p - 1)
    E1 = s
    E2 = 2 * s * s + s
    E3 = 6 * s**3 + 6 * s * s + s
    tail = Q(1, p ** (J + 1)) * (
        An * n * (b + E1) + Kn * (n**3) * (b**3 + 3 * b * b * E1 + 3 * b * E2 + E3)
    )

    def V(rho: Q) -> Q:
        return (1 - rho / p) * vs[0] + rho * sum(Q(p - 1, p ** (t + 1)) * vs[t] for t in range(1, J + 1)) + rho * tail

    return one_stage(Q(n, p - 1), dlt, V)


def step_chain(pr_spec, fn_in, A_in: Q, K_in: Q):
    pr, mode, dlt = pr_spec
    if mode == "h1":
        A_n, K_n = env_upd_h1(pr, dlt, A_in, K_in)
        memo = {}

        def fn_out(n, pf=fn_in, p_=pr, d_=dlt, A_=A_n, K_=K_n, m_=memo):
            if n not in m_:
                m_[n] = min(eval_stage_h1(p_, d_, pf, n), A_ * n + K_ * (n**3))
            return m_[n]

        return fn_out, A_n, K_n
    elif mode in ("h2", "h3"):
        hm = 2 if mode == "h2" else 3
        A_n, K_n = env_upd_hk(pr, hm, dlt, A_in, K_in)
        memo = {}

        def fn_out(n, pf=fn_in, p_=pr, hm_=hm, d_=dlt, A_=A_n, K_=K_n, m_=memo):
            if n not in m_:
                m_[n] = min(eval_stage_hk(p_, hm_, d_, pf, n), A_ * n + K_ * (n**3))
            return m_[n]

        return fn_out, A_n, K_n
    elif mode == "inf":
        A_n, K_n = env_upd_inf(pr, dlt, A_in, K_in)
        memo = {}

        def fn_out(n, pf=fn_in, p_=pr, d_=dlt, A_=A_n, K_=K_n, m_=memo):
            if n not in m_:
                m_[n] = min(eval_stage_inf(p_, d_, pf, A_, K_, 16, n), A_ * n + K_ * (n**3))
            return m_[n]

        return fn_out, A_n, K_n
    raise ValueError(mode)


def eval_mod45_f7(specs_desc, base_snap, base_env):
    A_c, K_c = base_env
    fn = lambda n, s=base_snap, A=A_c, K=K_c: s[n] if n in s else A * n + K * (n**3)
    for sp in specs_desc:
        fn, A_c, K_c = step_chain(sp, fn, A_c, K_c)
    return {k: fn(k) for k in range(1, 7)}


def freeze_weights(w_full, denom=10**9):
    w_act = np.maximum(w_full, 0.0)
    s = float(np.sum(w_act))
    assert s > 0.0
    w_num = np.rint((w_act / s) * denom).astype(np.int64)
    w_num[int(np.argmax(w_num))] += int(denom - int(np.sum(w_num)))
    assert int(np.sum(w_num)) == denom and np.all(w_num >= 0)
    return w_num, denom


def solve_km(Km, f_dict, max_k, frontier, tag, profile, rounds=55):
    nt = max_k - 1
    f_vals = [f_dict[k] for k in range(1, max_k + 1)]
    betas = [f_vals[1] - f_vals[0]] + [f_vals[t + 1] - 2 * f_vals[t] + f_vals[t - 1] for t in range(1, nt)]
    if not all(b > 0 for b in betas):
        return {"frontier": frontier, "tag": tag, "profile": profile, "non_convex": True, "under_1": False}
    betas_f = [float(b) for b in betas]
    f0 = float(f_vals[0])
    n = Km.shape[1]
    w = np.full(n, 1.0 / n, dtype=np.float64)
    c_lp = np.zeros(n + nt, dtype=np.float64)
    c_lp[n:] = betas_f
    A_eq = np.zeros((1, n + nt), dtype=np.float64)
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0], dtype=np.float64)
    A_ub, b_ub = [], []
    lb, ub = 0.0, 999.0
    for _ in range(rounds):
        tot = f0
        for ti in range(nt):
            t = ti + 1
            h = np.maximum(Km - t, 0)
            b = np.maximum(Km + 1 - t, 0) - h
            sc = h @ w + np.max(b * w[None, :], axis=1)
            i0 = int(np.argmax(sc))
            c0 = int(np.argmax(b[i0] * w))
            rv = h[i0].astype(np.float64)
            rv[c0] += float(b[i0, c0])
            tot += betas_f[ti] * float(sc[i0])
            row = np.zeros(n + nt, dtype=np.float64)
            row[:n] = rv
            row[n + ti] = -1.0
            A_ub.append(row)
            b_ub.append(0.0)
        ub = tot
        res = linprog(c_lp, A_ub=np.asarray(A_ub), b_ub=np.asarray(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        assert res.success
        lb = f0 + float(res.fun)
        w = res.x[:n]
        if abs(ub - lb) < 2e-5 or lb > 1.0005:
            break

    w_num, w_den = freeze_weights(w)
    Km64 = Km.astype(np.int64)
    wn64 = w_num.astype(np.int64)
    exact_Q = f_vals[0]
    for ti in range(nt):
        t = ti + 1
        h = np.maximum(Km64 - t, 0) * wn64[None, :]
        hp = np.maximum(Km64 + 1 - t, 0) * wn64[None, :]
        mx = int(np.max(h.sum(axis=1) + (hp - h).max(axis=1)))
        exact_Q += betas[ti] * Q(mx, w_den)
    val_f = float(exact_Q)
    print(f"  [{frontier} | {tag} | {profile}] lb={lb:.6f} ub={ub:.6f} exact_Q={val_f:.6f} under_1={exact_Q < 1}", flush=True)
    return {
        "frontier": frontier,
        "tag": tag,
        "profile": profile,
        "exact_lb": round(lb, 6),
        "lp_ub": round(ub, 6),
        "exact_frozen_Q_ub": round(val_f, 9),
        "exact_frozen_Q_num": str(exact_Q.numerator),
        "exact_frozen_Q_den": str(exact_Q.denominator),
        "under_1": bool(exact_Q < 1),
    }


def solve_factored_f125(MA, MB, f_dict, max_k, tag, rounds=45):
    nt = max_k - 1
    f_vals = [f_dict[k] for k in range(1, max_k + 1)]
    betas = [f_vals[1] - f_vals[0]] + [f_vals[t + 1] - 2 * f_vals[t] + f_vals[t - 1] for t in range(1, nt)]
    if not all(b > 0 for b in betas):
        return {"frontier": "F125_sqf11", "tag": tag, "non_convex": True, "under_1": False}
    betas_f = [float(b) for b in betas]
    f0 = float(f_vals[0])
    n = MA.shape[1]

    def oracle(w_vec, t):
        supp = np.where(w_vec > 1e-12)[0]
        if len(supp) == 0:
            supp = np.arange(n, dtype=np.int32)
        ws = w_vec[supp].astype(np.float32)
        MA_s = np.unique(MA[:, supp], axis=0)
        MB_s = np.unique(MB[:, supp], axis=0)
        bv = -1.0
        best_a, best_b, best_c = 0, 0, int(supp[0])
        bsz = 64
        for a0 in range(0, len(MA_s), bsz):
            a1 = min(len(MA_s), a0 + bsz)
            Kb = 1 + MA_s[a0:a1, None, :] + MB_s[None, :, :]
            h = np.maximum(Kb - t, 0)
            g = (Kb >= t)
            base = (h * ws[None, None, :]).sum(axis=2)
            dg = g * ws[None, None, :]
            sc = base + dg.max(axis=2)
            idx = int(np.argmax(sc))
            ia_loc, ib = divmod(idx, len(MB_s))
            v = float(sc[ia_loc, ib])
            if v > bv:
                bv = v
                best_a = a0 + ia_loc
                best_b = ib
                best_c = int(supp[int(np.argmax(dg[ia_loc, ib]))])
        ra_idx = int(np.where((MA[:, supp] == MA_s[best_a]).all(axis=1))[0][0])
        rb_idx = int(np.where((MB[:, supp] == MB_s[best_b]).all(axis=1))[0][0])
        k_full = (1 + MA[ra_idx] + MB[rb_idx]).astype(np.int64)
        k_full[best_c] += 1
        return bv, np.maximum(k_full - t, 0).astype(np.float64)

    w = np.full(n, 1.0 / n, dtype=np.float64)
    c_lp = np.zeros(n + nt, dtype=np.float64)
    c_lp[n:] = betas_f
    A_eq = np.zeros((1, n + nt), dtype=np.float64)
    A_eq[0, :n] = 1.0
    b_eq = np.array([1.0], dtype=np.float64)
    A_ub, b_ub = [], []
    lb, ub = 0.0, 999.0
    for _ in range(rounds):
        tot = f0
        for ti in range(nt):
            v, rv = oracle(w, ti + 1)
            tot += betas_f[ti] * v
            row = np.zeros(n + nt, dtype=np.float64)
            row[:n] = rv
            row[n + ti] = -1.0
            A_ub.append(row)
            b_ub.append(0.0)
        ub = tot
        res = linprog(c_lp, A_ub=np.asarray(A_ub), b_ub=np.asarray(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        assert res.success
        lb = f0 + float(res.fun)
        w = res.x[:n]
        if abs(ub - lb) < 2e-5 or lb > 1.0005:
            break

    w_num, w_den = freeze_weights(w)
    supp = np.where(w_num > 0)[0]
    wn64 = w_num[supp].astype(np.int64)[None, None, :]
    MA_sq = np.unique(MA[:, supp], axis=0).astype(np.int64)
    MB_sq = np.unique(MB[:, supp], axis=0).astype(np.int64)
    max_num = [0] * nt
    for a0 in range(0, len(MA_sq), 64):
        a1 = min(len(MA_sq), a0 + 64)
        Kb = 1 + MA_sq[a0:a1, None, :] + MB_sq[None, :, :]
        for ti in range(nt):
            t = ti + 1
            h = np.maximum(Kb - t, 0) * wn64
            hp = np.maximum(Kb + 1 - t, 0) * wn64
            sc = h.sum(axis=2) + (hp - h).max(axis=2)
            mx = int(np.max(sc))
            if mx > max_num[ti]:
                max_num[ti] = mx
    exact_Q = f_vals[0] + sum(betas[ti] * Q(max_num[ti], w_den) for ti in range(nt))
    val_f = float(exact_Q)
    print(f"  [F125_sqf11 | {tag} | canon_R225] lb={lb:.6f} ub={ub:.6f} exact_Q={val_f:.6f} under_1={exact_Q < 1}", flush=True)
    return {
        "frontier": "F125_sqf11",
        "tag": tag,
        "exact_lb": round(lb, 6),
        "lp_ub": round(ub, 6),
        "exact_frozen_Q_ub": round(val_f, 9),
        "exact_frozen_Q_num": str(exact_Q.numerator),
        "exact_frozen_Q_den": str(exact_Q.denominator),
        "under_1": bool(exact_Q < 1),
    }


def build_domains():
    SUPS45 = {
        "SUP0": [2, 4, 7, 8, 11, 13, 14, 17, 23, 26, 29, 32, 34, 38, 41, 43, 44],
        "SUP1": [4, 7, 8, 11, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
        "SUP2": [2, 4, 7, 8, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
        "SUP3": [2, 4, 7, 8, 13, 14, 16, 17, 23, 29, 31, 32, 34, 38, 43, 44],
        "SUP4": [2, 4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 32, 34, 38, 43, 44],
        "SUP5": [4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 31, 32, 34, 38, 43, 44],
    }
    KM45 = {}
    for sn, R in SUPS45.items():
        rows = sorted(
            {
                tuple(1 + int(x % 3 == a3) + int(x % 5 == a5) + int(x % 9 == a9) + int(x % 15 == a15) for x in R)
                for a3 in range(3) for a5 in range(5) for a9 in range(9) for a15 in range(15)
            }
        )
        KM45[sn] = np.asarray(rows, dtype=np.int16)

    R225 = [x for x in range(225) if (x % 3 > 0) and (x % 5 > 0)]
    for d in (9, 15, 25, 45, 75, 225):
        best_a = max(range(d), key=lambda a: sum(1 for x in R225 if x % d == a))
        R225 = [x for x in R225 if x % d not in (best_a,)]
    assert len(R225) == 71
    Ra = np.asarray(R225, dtype=np.int32)
    MA125 = np.asarray(sorted({tuple(sum((Ra % d == a).astype(np.int16) for d, a in zip((3, 9, 15, 45), c)).tolist()) for c in product(range(3), range(9), range(15), range(45))}), dtype=np.int16)
    MB125 = np.asarray(sorted({tuple(sum((Ra % d == a).astype(np.int16) for d, a in zip((5, 25, 75), c)).tolist()) for c in product(range(5), range(25), range(75))}), dtype=np.int16)
    return KM45, MA125, MB125


def run_self_test():
    fn_toy = lambda n: Q(n * 7 + n**3, 1000)
    A0, K0 = Q(7, 1000), Q(1, 1000)
    for n in (1, 2, 5):
        v1 = eval_stage_h1(7, Q(1, 3), fn_toy, n)
        vh1 = eval_stage_hk(7, 1, Q(1, 3), fn_toy, n)
        assert v1 == vh1, f"h1 mismatch at n={n}: {v1} vs {vh1}"
        vh16 = eval_stage_hk(7, 16, Q(1, 3), fn_toy, n)
        vinf = eval_stage_inf(7, Q(1, 3), fn_toy, A0, K0, 16, n)
        assert vh16 <= vinf, f"h16 > inf at n={n}: {vh16} vs {vinf}"
    assert env_upd_h1(7, Q(1, 3), A0, K0) == env_upd_hk(7, 1, Q(1, 3), A0, K0)
    Ae_16, Ke_16 = env_upd_hk(7, 16, Q(1, 3), A0, K0)
    Ai, Ki = env_upd_inf(7, Q(1, 3), A0, K0)
    assert Ae_16 < Ai and Ke_16 < Ki
    KM45, MA125, MB125 = build_domains()
    assert len(KM45) == 6 and MA125.shape[1] == 71 and MB125.shape[1] == 71
    print("SELF_TEST_NOVEL_V2_OK | eval_stage_hk_exact=True")


def eval_mod45_sweep(KM45, frontier, tag, specs_desc, base_snap, base_env, out_list):
    f7 = eval_mod45_f7(specs_desc, base_snap, base_env)
    r4 = solve_km(KM45["SUP4"], f7, 6, frontier, tag, "SUP4")
    r0 = solve_km(KM45["SUP0"], f7, 6, frontier, tag, "SUP0")
    out_list.extend([r4, r0])
    if r4["under_1"] and r0["under_1"]:
        print(f"  >>> {frontier} | {tag} CLEARED SUP4 & SUP0 -> checking all 6 mod-45 supports", flush=True)
        for sn in ("SUP1", "SUP2", "SUP3", "SUP5"):
            out_list.append(solve_km(KM45[sn], f7, 6, frontier, tag, sn))


def main():
    if "--self-test" in sys.argv:
        run_self_test()
        return
    t0 = time.monotonic()
    sched_map = json.loads(zlib.decompress(base64.b64decode(SCHED_ZLIB_B64)).decode("utf-8"))["a"]
    KM45, MA125, MB125 = build_domains()
    primes = sieve(10_000_000)

    want_l3 = {17, 19, 23, 29, 31, 37}
    snaps, envs, sqf17 = exact_suffix_p100k(primes, sched_map, want_l3)
    res = {"calibration": [], "A_F343_ZERO11K": [], "B_F343_min_squares": [], "C_F2401_h7_3": [], "D_ZERO7K_hybrid_h2": [], "E_F125_sqf11": []}

    cal_specs = [(p, "h1", STD_H1_DLTS[p]) for p in (31, 29, 23, 19, 17, 13, 11)] + [(7, "inf", Q(1, 3))]
    cal_f7 = eval_mod45_f7(cal_specs, snaps[37], envs[37])
    cal_r = solve_km(KM45["SUP4"], cal_f7, 6, "CALIB", "cap31_d7=1/3", "SUP4")
    assert cal_r["under_1"] is True and cal_r["exact_frozen_Q_ub"] <= 0.9987, f"Calibration failed: {cal_r}"
    res["calibration"].append(cal_r)

    print("=== (A) F-343 + ZERO-11K (h7=2, h11=inf) ===", flush=True)
    for cap_p in (13, 17, 19, 23, 29, 31):
        p_next = {13: 17, 17: 19, 19: 23, 23: 29, 29: 31, 31: 37}[cap_p]
        h1_ps = [p for p in (31, 29, 23, 19, 17, 13) if p <= cap_p]
        for d11 in (Q(1, 4), Q(2, 7), Q(3, 10), Q(1, 3)):
            for d7 in (Q(2, 7), Q(3, 10), Q(1, 3)):
                specs = [(p, "h1", STD_H1_DLTS[p]) for p in h1_ps] + [(11, "inf", d11), (7, "h2", d7)]
                eval_mod45_sweep(KM45, "A_F343_ZERO11K", f"cap{cap_p}_d11={d11}_d7={d7}", specs, snaps[p_next], envs[p_next], res["A_F343_ZERO11K"])
    for d11 in (Q(1, 4), Q(2, 7), Q(3, 10), Q(1, 3)):
        for d7 in (Q(2, 7), Q(3, 10), Q(1, 3)):
            specs = [(13, "h1", STD_H1_DLTS[13]), (11, "inf", d11), (7, "h2", d7)]
            eval_mod45_sweep(KM45, "A_F343_ZERO11K", f"sqf13_d11={d11}_d7={d7}", specs, sqf17[0], sqf17[1], res["A_F343_ZERO11K"])

    print("=== (B) F-343 (h7=2) minimal squares ===", flush=True)
    for d7 in (Q(2, 7), Q(3, 10), Q(1, 3)):
        for tag_b, specs_b, b_s, b_e in [
            (f"all_p>=11_unres_tail17_d7={d7}", [(13, "inf", Q(4, 13)), (11, "inf", Q(3, 11)), (7, "h2", d7)], snaps[17], envs[17]),
            (f"cap11_only_13sqf_d7={d7}", [(13, "h1", STD_H1_DLTS[13]), (11, "h1", STD_H1_DLTS[11]), (7, "h2", d7)], sqf17[0], sqf17[1]),
            (f"cap11_no169_tail17_d7={d7}", [(13, "inf", Q(4, 13)), (11, "h1", STD_H1_DLTS[11]), (7, "h2", d7)], snaps[17], envs[17]),
            (f"cap13_d7={d7}", [(13, "h1", STD_H1_DLTS[13]), (11, "h1", STD_H1_DLTS[11]), (7, "h2", d7)], snaps[17], envs[17]),
            (f"cap17_d7={d7}", [(17, "h1", STD_H1_DLTS[17]), (13, "h1", STD_H1_DLTS[13]), (11, "h1", STD_H1_DLTS[11]), (7, "h2", d7)], snaps[19], envs[19]),
        ]:
            eval_mod45_sweep(KM45, "B_F343_min_squares", tag_b, specs_b, b_s, b_e, res["B_F343_min_squares"])

    print("=== (C) F-2401 (h7=3) ===", flush=True)
    for cap_p in (17, 19, 23, 29):
        p_next = {17: 19, 19: 23, 23: 29, 29: 31}[cap_p]
        h1_ps = [p for p in (29, 23, 19, 17, 13, 11) if p <= cap_p]
        for d7 in (Q(3, 10), Q(1, 3)):
            specs = [(p, "h1", STD_H1_DLTS[p]) for p in h1_ps] + [(7, "h3", d7)]
            eval_mod45_sweep(KM45, "C_F2401_h7_3", f"cap{cap_p}_d7={d7}", specs, snaps[p_next], envs[p_next], res["C_F2401_h7_3"])

    print("=== (D) ZERO-7K hybrid h2 ===", flush=True)
    for tag_d, modes_d in [
        ("cap29_31h2", [(31, "h2", STD_H1_DLTS[31])] + [(p, "h1", STD_H1_DLTS[p]) for p in (29, 23, 19, 17, 13, 11)] + [(7, "inf", Q(1, 3))]),
        ("cap23_29h2_31h2", [(31, "h2", STD_H1_DLTS[31]), (29, "h2", STD_H1_DLTS[29])] + [(p, "h1", STD_H1_DLTS[p]) for p in (23, 19, 17, 13, 11)] + [(7, "inf", Q(1, 3))]),
        ("cap19_23h2_29h2_31h2", [(31, "h2", STD_H1_DLTS[31]), (29, "h2", STD_H1_DLTS[29]), (23, "h2", STD_H1_DLTS[23])] + [(p, "h1", STD_H1_DLTS[p]) for p in (19, 17, 13, 11)] + [(7, "inf", Q(1, 3))]),
    ]:
        eval_mod45_sweep(KM45, "D_ZERO7K_hybrid_h2", tag_d, modes_d, snaps[37], envs[37], res["D_ZERO7K_hybrid_h2"])

    print("=== (E) F-125 sqf11 (R225) ===", flush=True)
    f125_specs = [(13, "h1", STD_H1_DLTS[13]), (11, "h1", STD_H1_DLTS[11]), (7, "h1", Q(2, 7))]
    A_c, K_c = sqf17[1]
    fn = lambda n, s=sqf17[0], A=A_c, K=K_c: s[n] if n in s else A * n + K * (n**3)
    for sp in f125_specs:
        fn, A_c, K_c = step_chain(sp, fn, A_c, K_c)
    f7_125 = {k: fn(k) for k in range(1, 10)}
    res["E_F125_sqf11"].append(solve_factored_f125(MA125, MB125, f7_125, 9, "sqf11_d7=2/7", rounds=45))

    res["elapsed_seconds"] = round(time.monotonic() - t0, 2)
    print("=== COLAB_NOVEL_V2_START ===")
    print(json.dumps(res, indent=2))
    print("=== COLAB_NOVEL_V2_END ===")


if __name__ == "__main__":
    main()
