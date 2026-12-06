#!/usr/bin/env python3
"""Blind exact-arithmetic evaluator for FROZEN-STATEMENT-F343-121-169-v4.md.

Reads strictly:
  - FROZEN-STATEMENT-F343-121-169-v4.md
  - raw17.json
  - weights_only_bundle/ (manifest + SUP0..SUP5 weight witnesses)

Writes strictly inside blind_arm1/ without any LP solver or float approximations.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import time
import numpy as np

# Pinned read-only inputs and expected digests
SPEC_PATH = Path(__file__).resolve().parent / "FROZEN-STATEMENT-F343-121-169-v4.md"
SPEC_SHA256 = "2237ba11fd66c9ad68cc126fe7963d732b52e16bf7eddeada4603316196af9ea"

RAW17_PATH = Path(__file__).resolve().parent / "raw17.json"
RAW17_SHA256 = "2b49656a06cb3792f48c2e42fa8179d8047ee4b43c1efcf7e79e82c9ba05f416"
RAW17_TABLE_DIGEST = "919cbfaf752158fd8a8ca9e0de027111a7d314e38dcea9b488dfdaf6fc018dc2"

BUNDLE_DIR = Path(__file__).resolve().parent / "weights"
MANIFEST_SHA256 = "60db3e289d580084ef7734c344f4ea4ebd3088cbeabe513ab2fd69244be175ff"

OUT_DIR = Path(__file__).resolve().parent / "replay-output"

FROZEN_CELLS = {
    "SUP0": [2, 4, 7, 8, 11, 13, 14, 17, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP1": [4, 7, 8, 11, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP2": [2, 4, 7, 8, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP3": [2, 4, 7, 8, 13, 14, 16, 17, 23, 29, 31, 32, 34, 38, 43, 44],
    "SUP4": [2, 4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 32, 34, 38, 43, 44],
    "SUP5": [4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 31, 32, 34, 38, 43, 44],
}

# Exact LCM for UB_S2_41 cell denominators and 1/3 factor in psi
A_VALS = [13, 20, 27, 34, 41]
L_S2 = 3
for _A in A_VALS:
    L_S2 = math.lcm(L_S2, 3 * _A * (_A - 4) * (_A - 5))

# 2^37 scaling factor for exact int64 bounding (max 18 * 10^6 * 2^37 < 2^62 < 2^63)
S_W = 1 << 37


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def psi_exact(j: int, k: int, t: int) -> Fraction:
    p2 = Fraction(max(3 * k - t, 0), 3)
    if j == 2:
        return p2
    p1 = 3 * max(2 * k - t, 0) + p2
    if j == 1:
        return p1
    return p1 - 7 * max(k - t, 0)


def compute_task2(raw17: dict) -> dict:
    tracked = raw17["tracked"]
    queried_keys = sorted({k * (1 << j) for k in range(1, 19) for j in range(3)})
    keys_in_ts = [k for k in queried_keys if str(k) in tracked]
    if len(keys_in_ts) != len(queried_keys):
        raise RuntimeError(f"Missing keys in raw17 tracked: {len(keys_in_ts)}/{len(queried_keys)}")

    def f17(n: int) -> Fraction:
        return Fraction(tracked[str(n)])

    def stage(p: int, delta: Fraction, fnext, n: int) -> Fraction:
        c = Fraction(1, 1) / (1 - delta)
        a = Fraction(n, p)
        g = c * max(a - delta, Fraction(0))
        kappa = Fraction(1, 1) / (1 - min(a, delta))

        def v_rho(rho: Fraction) -> Fraction:
            return (1 - rho / p) * fnext(n) + (rho / p) * fnext(2 * n)

        if kappa == c:
            return g + v_rho(c)
        return g + max(v_rho(kappa), v_rho(c) - (c - kappa) / c)

    f13_cache: dict[int, Fraction] = {}

    def f13(n: int) -> Fraction:
        if n not in f13_cache:
            f13_cache[n] = stage(13, Fraction(4, 13), f17, n)
        return f13_cache[n]

    f11 = {k: stage(11, Fraction(3, 11), f13, k) for k in range(1, 19)}
    betas = {1: f11[2] - f11[1]}
    for t in range(2, 18):
        betas[t] = f11[t + 1] - 2 * f11[t] + f11[t - 1]

    strictly_increasing = all(f11[k] < f11[k + 1] for k in range(1, 18))
    all_betas_positive = all(betas[t] > 0 for t in range(1, 18))

    psi_monotone_nonneg = True
    for j in range(3):
        for t in range(0, 19):
            vals = [psi_exact(j, k, t) for k in range(1, 7)]
            if vals[0] < 0:
                psi_monotone_nonneg = False
            for idx in range(5):
                if not (vals[idx] <= vals[idx + 1] <= vals[5]):
                    psi_monotone_nonneg = False

    c_psi = sum(betas[t] * sum(psi_exact(j, 6, t) for j in range(3)) for t in range(1, 18))

    return {
        "n_keys_queried": len(queried_keys),
        "n_keys_in_ts": len(keys_in_ts),
        "strictly_increasing": strictly_increasing,
        "all_betas_positive": all_betas_positive,
        "psi_monotone_nonneg": psi_monotone_nonneg,
        "f11_exact": {str(k): frac_str(f11[k]) for k in range(1, 19)},
        "betas_exact": {str(t): frac_str(betas[t]) for t in range(1, 18)},
        "C_psi_exact": frac_str(c_psi),
        "_f11": f11,
        "_betas": betas,
        "_C_psi": c_psi,
    }


def check_secants() -> dict:
    l41_ok = True
    for A in A_VALS:
        for d4 in range(5):
            for b in (0, 1):
                lhs = Fraction(1, A - d4 - b)
                rhs = Fraction(1, A) + Fraction(d4, A * (A - 4)) + Fraction(b, (A - 4) * (A - 5))
                if lhs > rhs:
                    l41_ok = False

    l43_ok = True
    for A in [20, 27, 34, 41]:
        d0 = Fraction(1, A - 7) - Fraction(1, A)
        d1 = Fraction(1, (A - 7) * (A - 11)) - Fraction(1, A * (A - 4))
        d2 = Fraction(1, (A - 11) * (A - 12)) - Fraction(1, (A - 4) * (A - 5))
        if not (d0 > 0 and d1 > 0 and d2 > 0):
            l43_ok = False
        if d0 + 4 * d1 + d2 != Fraction(7, (A - 12) * (A - 5)):
            l43_ok = False

    return {"secant_L4_1_ok": l41_ok, "secant_L4_3_ok": l43_ok}


def enumerate_domain_for_cells(cells: list[int]) -> dict:
    nc = len(cells)
    d4_tuples_seen: set[tuple[int, ...]] = set()
    d4_max_gt4 = 0
    d4_eq4_gt1_cell = 0

    for c3, c5, c9, c15 in itertools.product(range(3), range(5), range(9), range(15)):
        vec = tuple(
            (1 if x % 3 == c3 else 0)
            + (1 if x % 5 == c5 else 0)
            + (1 if x % 9 == c9 else 0)
            + (1 if x % 15 == c15 else 0)
            for x in cells
        )
        d4_tuples_seen.add(vec)
        if max(vec) > 4 or min(vec) < 0:
            d4_max_gt4 += 1
        if sum(1 for v in vec if v == 4) > 1:
            d4_eq4_gt1_cell += 1

    d4_list = sorted(d4_tuples_seen)

    # Full 91,125 enumeration for Level 1 & Level 2 domain bounds
    d1_set: set[tuple[int, ...]] = set()
    d1_eq5_gt1_cell = 0
    active_lt15 = 0
    b_violations = 0
    l2_bound_violations = 0

    cell_pos = {x: idx for idx, x in enumerate(cells)}
    # Check all 2,025 x 45 = 91,125 tuples directly via 702 distinct d4 x 45 shifts
    # AND confirm 2,025 * 45 = 91,125 count explicitly
    n_tuples_checked = 0
    for c3, c5, c9, c15 in itertools.product(range(3), range(5), range(9), range(15)):
        base = [
            (1 if x % 3 == c3 else 0)
            + (1 if x % 5 == c5 else 0)
            + (1 if x % 9 == c9 else 0)
            + (1 if x % 15 == c15 else 0)
            for x in cells
        ]
        for c45 in range(45):
            n_tuples_checked += 1
            b_vec = [1 if x == c45 else 0 for x in cells]
            if any(b not in (0, 1) for b in b_vec) or sum(b_vec) > 1:
                b_violations += 1
            d1_vec = tuple(base[i] + b_vec[i] for i in range(nc))
            d1_set.add(d1_vec)
            if sum(1 for v in d1_vec if v == 5) > 1:
                d1_eq5_gt1_cell += 1
            if sum(1 for v in d1_vec if 6 - v >= 2) < 15:
                active_lt15 += 1
            if any(base[i] + b_vec[i] > 5 for i in range(nc)):
                l2_bound_violations += 1

    # Surjective check from 702 d4 x 45 c45 onto d1_list
    surj_set: set[tuple[int, ...]] = set()
    for b in d4_list:
        surj_set.add(b)
        for i in range(nc):
            lst = list(b)
            lst[i] += 1
            surj_set.add(tuple(lst))

    d1_list = sorted(d1_set)
    surjective_exact = surj_set == d1_set

    # Check N(x) = A_x - d4 - b >= 8 across all d1_list and all 702 d2_4 x 45 shifts
    # Since active cells satisfy A_x >= 13 and all (d2_4 + b) <= 5, verify explicitly in vectorized numpy
    d1_arr = np.array(d1_list, dtype=np.int64)
    A_arr = 7 * (6 - d1_arr) - 1  # (n_d1, nc)
    active_mask = (6 - d1_arr) >= 2
    min_active_A = int(A_arr[active_mask].min())

    d2_plus_b_list = []
    for d2 in d4_list:
        d2_plus_b_list.append(d2)
        for i in range(nc):
            lst = list(d2)
            lst[i] += 1
            d2_plus_b_list.append(tuple(lst))
    d2b_arr = np.array(d2_plus_b_list, dtype=np.int64)
    max_d2_plus_b = int(d2b_arr.max())
    min_N_exact = min_active_A - max_d2_plus_b

    return {
        "n_tuples_checked": n_tuples_checked,
        "n_d4": len(d4_list),
        "n_d1": len(d1_list),
        "d4_bound_violations": d4_max_gt4,
        "d4_eq4_gt1_cell": d4_eq4_gt1_cell,
        "d1_eq5_gt1_cell": d1_eq5_gt1_cell,
        "active_lt15": active_lt15,
        "b_violations": b_violations,
        "l2_bound_violations": l2_bound_violations,
        "surjective_exact": surjective_exact,
        "min_active_A": min_active_A,
        "max_d2_plus_b": max_d2_plus_b,
        "min_N_exact": min_N_exact,
        "d4_list": d4_list,
        "d1_list": d1_list,
    }


def validate_witnesses(sup_data: dict, domain: dict) -> dict:
    cells = sup_data["cells"]
    nc = len(cells)
    d4_set = set(domain["d4_list"])
    d1_set = set(domain["d1_list"])

    violations = 0
    violation_details: list[str] = []

    def record_viol(msg: str) -> None:
        nonlocal violations
        violations += 1
        if len(violation_details) < 25:
            violation_details.append(msg)

    # Parents
    for pid, pdata in sup_data["parents"].items():
        d1_4 = pdata["d1_4"]
        w_num = pdata["w_num"]
        denom = pdata["denom"]
        if len(d1_4) != nc or len(w_num) != nc:
            record_viol(f"parent {pid}: length mismatch")
            continue
        if tuple(d1_4) not in d4_set:
            record_viol(f"parent {pid}: d1_4 not in generated d4")
        if not isinstance(denom, int) or denom <= 0:
            record_viol(f"parent {pid}: invalid denom")
        if any(not isinstance(w, int) or w < 0 for w in w_num):
            record_viol(f"parent {pid}: negative or non-int w_num")
        if sum(w_num) != denom:
            record_viol(f"parent {pid}: sum(w_num) != denom")
        for i in range(nc):
            if d1_4[i] >= 4 and w_num[i] != 0:
                record_viol(f"parent {pid}: nonzero weight on d1_4[{i}]={d1_4[i]} >= 4")

    # Expanded
    for eidx, edata in sup_data["expanded"].items():
        d1 = edata["d1"]
        mode = edata["mode"]
        if len(d1) != nc or tuple(d1) not in d1_set:
            record_viol(f"expanded {eidx}: invalid d1")
            continue
        m1 = [6 - x for x in d1]
        if mode == "UB_S2_41":
            w_num = edata["w_num"]
            denom = edata["denom"]
            if len(w_num) != nc or not isinstance(denom, int) or denom <= 0:
                record_viol(f"expanded {eidx}: invalid shape/denom")
                continue
            if any(not isinstance(w, int) or w < 0 for w in w_num) or sum(w_num) != denom:
                record_viol(f"expanded {eidx}: invalid simplex")
            for i in range(nc):
                if m1[i] == 1 and w_num[i] != 0:
                    record_viol(f"expanded {eidx}: nonzero weight on M1[{i}]=1")
        elif mode == "UB_T3_EXACT":
            bw = edata["base_w_num"]
            bd = edata["base_denom"]
            if len(bw) != nc or not isinstance(bd, int) or bd <= 0:
                record_viol(f"expanded {eidx}: invalid base shape/denom")
                continue
            if any(not isinstance(w, int) or w < 0 for w in bw) or sum(bw) != bd:
                record_viol(f"expanded {eidx}: invalid base simplex")
            for i in range(nc):
                if m1[i] == 1 and bw[i] != 0:
                    record_viol(f"expanded {eidx}: base nonzero weight on M1[{i}]=1")
            seen_d2 = set()
            for r_idx, r in enumerate(edata["reopt_by_d2"]):
                d2_4 = tuple(r["d2_4"])
                if len(d2_4) != nc or d2_4 not in d4_set:
                    record_viol(f"expanded {eidx} reopt {r_idx}: d2_4 not in generated d4")
                if d2_4 in seen_d2:
                    record_viol(f"expanded {eidx} reopt {r_idx}: duplicate d2_4")
                seen_d2.add(d2_4)
                rw = r["w_num"]
                rd = r["denom"]
                if len(rw) != nc or not isinstance(rd, int) or rd <= 0:
                    record_viol(f"expanded {eidx} reopt {r_idx}: invalid shape/denom")
                    continue
                if any(not isinstance(w, int) or w < 0 for w in rw) or sum(rw) != rd:
                    record_viol(f"expanded {eidx} reopt {r_idx}: invalid simplex")
                for i in range(nc):
                    if m1[i] == 1 and rw[i] != 0:
                        record_viol(f"expanded {eidx} reopt {r_idx}: nonzero weight on M1[{i}]=1")
        else:
            record_viol(f"expanded {eidx}: unknown mode {mode}")

    # Canonical row refs
    refs = sup_data["canonical_row_refs"]
    ref_d1s = [tuple(row[0]) for row in refs]
    is_sorted = ref_d1s == sorted(ref_d1s)
    if not is_sorted:
        record_viol("canonical_row_refs not sorted lexicographically")
    if len(ref_d1s) != len(set(ref_d1s)):
        record_viol("canonical_row_refs has duplicate d1")
    if set(ref_d1s) != d1_set:
        record_viol(f"canonical_row_refs d1 set mismatch ({len(set(ref_d1s))} vs {len(d1_set)})")

    for row in refs:
        d1_t = tuple(row[0])
        ref = row[1]
        if ref.startswith("P:"):
            pid = ref[2:]
            if pid not in sup_data["parents"]:
                record_viol(f"ref {ref}: missing parent")
                continue
            d1_4 = sup_data["parents"][pid]["d1_4"]
            diffs = [d1_t[i] - d1_4[i] for i in range(nc)]
            if not (all(x in (0, 1) for x in diffs) and sum(diffs) in (0, 1)):
                record_viol(f"ref {ref}: invalid parent-child relation for {d1_t}")
        elif ref.startswith("E:"):
            eidx = ref[2:]
            if eidx not in sup_data["expanded"]:
                record_viol(f"ref {ref}: missing expanded")
                continue
            if tuple(sup_data["expanded"][eidx]["d1"]) != d1_t:
                record_viol(f"ref {ref}: expanded d1 mismatch")
        else:
            record_viol(f"ref {ref}: unknown prefix")

    return {
        "n_witness_violations": violations,
        "violation_details": violation_details,
        "refs_sorted": is_sorted,
        "refs_bijective": (len(ref_d1s) == len(set(ref_d1s)) and set(ref_d1s) == d1_set),
    }


# Precomputed global evaluation tables (populated in worker initializer)
_G: dict = {}


def _build_eval_tables(f11_dict: dict, betas_dict: dict, c_psi: Fraction) -> dict:
    P0_L = [[[0] * 7 for _ in range(5)] for _ in range(51)]
    P1_L = [[[0] * 7 for _ in range(5)] for _ in range(51)]
    P2_L = [[[0] * 7 for _ in range(5)] for _ in range(51)]
    P0_i = np.zeros((51, 5, 7), dtype=np.int64)
    P1_i = np.zeros((51, 5, 7), dtype=np.int64)
    P2_i = np.zeros((51, 5, 7), dtype=np.int64)

    jt_list = []
    for t in range(1, 18):
        for j in range(3):
            jt = (t - 1) * 3 + j
            jt_list.append((jt, t, j))
            for ai, A in enumerate(A_VALS):
                for k in range(1, 7):
                    ps = psi_exact(j, k, t)
                    f0 = (max(k - t, 0) if j == 0 else 0) + ps / A
                    f1 = ps / (A * (A - 4))
                    f2 = ps / ((A - 4) * (A - 5))
                    P0_L[jt][ai][k] = (f0 * L_S2).numerator
                    assert (f0 * L_S2).denominator == 1
                    P1_L[jt][ai][k] = (f1 * L_S2).numerator
                    assert (f1 * L_S2).denominator == 1
                    P2_L[jt][ai][k] = (f2 * L_S2).numerator
                    assert (f2 * L_S2).denominator == 1
                    P0_i[jt, ai, k] = (f0.numerator * S_W) // f0.denominator
                    P1_i[jt, ai, k] = (f1.numerator * S_W) // f1.denominator
                    P2_i[jt, ai, k] = (f2.numerator * S_W) // f2.denominator

    n4_vals = list(range(9, 42))
    T3_f = {}
    T3_i = np.zeros((51, len(n4_vals), 7), dtype=np.int64)
    for t in range(1, 18):
        for j in range(3):
            jt = (t - 1) * 3 + j
            for ni, n4 in enumerate(n4_vals):
                for k in range(1, 7):
                    ps = psi_exact(j, k, t)
                    f0 = (max(k - t, 0) if j == 0 else 0) + ps / n4
                    T3_f[(jt, ni, k)] = f0
                    T3_i[jt, ni, k] = (f0.numerator * S_W) // f0.denominator

    return {
        "f11": f11_dict,
        "betas": betas_dict,
        "C_psi": c_psi,
        "jt_list": jt_list,
        "P0_L": P0_L,
        "P1_L": P1_L,
        "P2_L": P2_L,
        "P0_i": P0_i,
        "P1_i": P1_i,
        "P2_i": P2_i,
        "T3_f": T3_f,
        "T3_i": T3_i,
    }


def _build_support_tables(cells: list[int], d4_list: list[tuple[int, ...]]) -> dict:
    nc = len(cells)
    k4_arr = np.array(d4_list, dtype=np.int64) + 1
    g_cols = []
    mod_slices = []
    groups = []
    col_idx = 0
    for e in (3, 5, 9, 15):
        by_r: dict[int, list[int]] = {}
        for idx, x in enumerate(cells):
            by_r.setdefault(x % e, []).append(idx)
        start = col_idx
        mod_g = []
        for r in sorted(by_r):
            col = np.zeros(nc, dtype=np.int64)
            col[by_r[r]] = 1
            g_cols.append(col)
            mod_g.append(tuple(by_r[r]))
            col_idx += 1
        groups.append(mod_g)
        mod_slices.append((start, col_idx))
    g_mat = np.column_stack(g_cols)
    return {
        "nc": nc,
        "k4_arr": k4_arr,
        "G_mat": g_mat,
        "mod_slices": mod_slices,
        "groups": groups,
        "cell_idx": np.arange(nc, dtype=np.int64),
        "d4_list": d4_list,
    }


def _init_worker(f11_dict: dict, betas_dict: dict, c_psi: Fraction) -> None:
    _G.clear()
    _G.update(_build_eval_tables(f11_dict, betas_dict, c_psi))
    _G["sup_tables"] = {}


def _get_sup_tbl(sup_name: str, cells: list[int], d4_list: list[tuple[int, ...]]) -> dict:
    tbls = _G["sup_tables"]
    if sup_name not in tbls:
        tbls[sup_name] = _build_support_tables(cells, d4_list)
    return tbls[sup_name]


def eval_ub_s2_41_fast(d1: list[int], w_num: list[int], denom: int, sup_tbl: dict, ev: dict) -> Fraction:
    nc = sup_tbl["nc"]
    k4_arr = sup_tbl["k4_arr"]
    g_mat = sup_tbl["G_mat"]
    mod_slices = sup_tbl["mod_slices"]
    groups = sup_tbl["groups"]
    cell_idx = sup_tbl["cell_idx"]

    A_idx = [(7 * (6 - x) - 1 - 13) // 7 for x in d1]
    w_arr = np.array(w_num, dtype=np.int64)[None, :, None]
    slack = 100 * denom

    V0_i = w_arr * ev["P0_i"][:, A_idx, :]
    V1_i = w_arr * ev["P1_i"][:, A_idx, :]
    V2_i = w_arr * ev["P2_i"][:, A_idx, :]

    jt_idx = np.arange(51, dtype=np.int64)[:, None, None]
    c_idx = cell_idx[None, None, :]
    k4_3d = k4_arr[None, :, :]

    t0_b = V0_i[jt_idx, c_idx, k4_3d].sum(axis=2)
    x1_b = V1_i[jt_idx, c_idx, k4_3d]
    x2_b = V2_i[jt_idx, c_idx, k4_3d]
    g_sums_b = x1_b @ g_mat
    t1_b = sum(g_sums_b[:, :, s0:s1].max(axis=2) for s0, s1 in mod_slices)
    sc_b = t0_b + t1_b + x2_b.max(axis=2)
    best_lb = sc_b.max(axis=1)

    w_2d = w_arr[0, :, 0][None, None, :]
    d0 = V0_i[jt_idx, c_idx, k4_3d + 1] - V0_i[jt_idx, c_idx, k4_3d] + 2 * w_2d
    d1_u = V1_i[jt_idx, c_idx, k4_3d + 1] - V1_i[jt_idx, c_idx, k4_3d] + 2 * w_2d
    d2_u = V2_i[jt_idx, c_idx, k4_3d + 1] - V2_i[jt_idx, c_idx, k4_3d] + 2 * w_2d
    ub_bx = sc_b[:, :, None] + d0 + 4 * d1_u + d2_u + slack

    flat_arg = ub_bx.reshape(51, -1).argmax(axis=1)
    top_b = flat_arg // nc
    top_x = flat_arg % nc
    k_top = k4_arr[top_b].copy()
    k_top[np.arange(51), top_x] += 1
    jt_1d = np.arange(51, dtype=np.int64)[:, None]
    t0_t = V0_i[jt_1d, cell_idx[None, :], k_top].sum(axis=1)
    x1_t = V1_i[jt_1d, cell_idx[None, :], k_top]
    x2_t = V2_i[jt_1d, cell_idx[None, :], k_top]
    g_sums_t = x1_t @ g_mat
    t1_t = sum(g_sums_t[:, s0:s1].max(axis=1) for s0, s1 in mod_slices)
    sc_t = t0_t + t1_t + x2_t.max(axis=1)
    best_lb = np.maximum(best_lb, sc_t)

    P0_L = ev["P0_L"]
    P1_L = ev["P1_L"]
    P2_L = ev["P2_L"]
    betas = ev["betas"]
    total = ev["f11"][1]
    nz_cells = [i for i in range(nc) if w_num[i]]

    for jt, t, j in ev["jt_list"]:
        lb_jt = int(best_lb[jt])
        bs, xs = np.nonzero(ub_bx[jt] > lb_jt)
        best_int = lb_jt
        if len(bs) > 0:
            k_sub = k4_arr[bs].copy()
            k_sub[np.arange(len(bs)), xs] += 1
            t0_s = V0_i[jt, cell_idx[None, :], k_sub].sum(axis=1)
            x1_s = V1_i[jt, cell_idx[None, :], k_sub]
            x2_s = V2_i[jt, cell_idx[None, :], k_sub]
            g_sums_s = x1_s @ g_mat
            t1_s = sum(g_sums_s[:, s0:s1].max(axis=1) for s0, s1 in mod_slices)
            sc_s = t0_s + t1_s + x2_s.max(axis=1)
            mx_s = int(sc_s.max())
            if mx_s > best_int:
                best_int = mx_s
            cand_set = set(map(tuple, k4_arr[np.flatnonzero(sc_b[jt] + slack > best_int)].tolist()))
            cand_set.update(map(tuple, k_sub[np.flatnonzero(sc_s + slack > best_int)].tolist()))
        else:
            cand_set = set(map(tuple, k4_arr[np.flatnonzero(sc_b[jt] + slack > best_int)].tolist()))

        p0_jt = P0_L[jt]
        p1_jt = P1_L[jt]
        p2_jt = P2_L[jt]
        best_num_L = -1
        for kp in cand_set:
            vv = 0
            for i in nz_cells:
                vv += w_num[i] * p0_jt[A_idx[i]][kp[i]]
            for mod_g in groups:
                vv += max(sum(w_num[i] * p1_jt[A_idx[i]][kp[i]] for i in g if w_num[i]) for g in mod_g)
            vv += max(w_num[i] * p2_jt[A_idx[i]][kp[i]] for i in nz_cells)
            if vv > best_num_L:
                best_num_L = vv
        total += betas[t] * Fraction(best_num_L, L_S2 * denom)
    return total


def eval_ub_s2_41_l1_fast(d1_4: list[int], w_num: list[int], denom: int, sup_tbl: dict, ev: dict) -> Fraction:
    base = eval_ub_s2_41_fast(d1_4, w_num, denom, sup_tbl, ev)
    nc = sup_tbl["nc"]
    bump = Fraction(0)
    for i in range(nc):
        if w_num[i] > 0:
            A4 = 7 * (6 - d1_4[i]) - 1
            term = Fraction(7 * w_num[i], denom * (A4 - 12) * (A4 - 5))
            if term > bump:
                bump = term
    return base + bump * ev["C_psi"]


def eval_ub_t3_one_d2(A: list[int], d2_4: tuple[int, ...], w_num: list[int], denom: int, sup_tbl: dict, ev: dict) -> Fraction:
    nc = sup_tbl["nc"]
    k4_arr = sup_tbl["k4_arr"]
    cell_idx = sup_tbl["cell_idx"]

    n4 = [A[i] - d2_4[i] for i in range(nc)]
    n4_idx = [x - 9 for x in n4]
    w_arr = np.array(w_num, dtype=np.int64)[None, :, None]
    V_i = w_arr * ev["T3_i"][:, n4_idx, :]

    jt_idx = np.arange(51, dtype=np.int64)[:, None, None]
    c_idx = cell_idx[None, None, :]
    k4_3d = k4_arr[None, :, :]

    base = V_i[jt_idx, c_idx, k4_3d]
    nxt = V_i[jt_idx, c_idx, k4_3d + 1]
    deltas = nxt - base
    max_delta = deltas.max(axis=2)  # (51, 702)
    sc = base.sum(axis=2) + max_delta
    mx = sc.max(axis=1)
    slack = 40 * denom

    nz_cells = [i for i in range(nc) if w_num[i]]
    bump = max(Fraction(w_num[i], denom * n4[i] * (n4[i] - 1)) for i in nz_cells) * ev["C_psi"]
    total = ev["f11"][1] + bump

    T3_f = ev["T3_f"]
    betas = ev["betas"]
    delta_slack = 2 * denom
    for jt, t, j in ev["jt_list"]:
        cands = np.flatnonzero(sc[jt] + slack > mx[jt])
        best_num = Fraction(-1)
        seen_kps: set[tuple[int, ...]] = set()
        for b in cands:
            md = int(max_delta[jt, b])
            xs = np.flatnonzero(deltas[jt, b] + delta_slack >= md)
            kb_base = k4_arr[b].tolist()
            for x_star in xs:
                kb = list(kb_base)
                kb[int(x_star)] += 1
                kp_t = tuple(kb)
                if kp_t in seen_kps:
                    continue
                seen_kps.add(kp_t)
                vv = sum(w_num[i] * T3_f[(jt, n4_idx[i], kb[i])] for i in nz_cells)
                if vv > best_num:
                    best_num = vv
        total += betas[t] * (best_num / denom)
    return total


def _worker_batch_s2(args: tuple) -> list[tuple[str, Fraction]]:
    sup_name, cells, d4_list, tasks = args
    sup_tbl = _get_sup_tbl(sup_name, cells, d4_list)
    out = []
    for key, kind, d_vec, w_num, denom in tasks:
        if kind == "P":
            val = eval_ub_s2_41_l1_fast(d_vec, w_num, denom, sup_tbl, _G)
        else:
            val = eval_ub_s2_41_fast(d_vec, w_num, denom, sup_tbl, _G)
        out.append((key, val))
    return out


def _worker_t3_chunk(args: tuple) -> tuple[str, Fraction]:
    sup_name, cells, d4_list, eidx, A, d2_items = args
    sup_tbl = _get_sup_tbl(sup_name, cells, d4_list)
    mx = Fraction(-1)
    for d2_4, w_num, denom in d2_items:
        val = eval_ub_t3_one_d2(A, d2_4, w_num, denom, sup_tbl, _G)
        if val > mx:
            mx = val
    return (eidx, mx)


def eval_brute_force_patterns(
    mode: str,
    d_vec: list[int],
    w_num: list[int],
    denom: int,
    cells: list[int],
    k_all_patterns: list[tuple[int, ...]],
    ev: dict,
    d2_4: tuple[int, ...] | None = None,
) -> Fraction:
    """Exact brute-force evaluation over all <=12,636 generated k-patterns with zero pruning."""
    nc = len(cells)
    nz_cells = [i for i in range(nc) if w_num[i]]
    betas = ev["betas"]

    if mode in ("P", "UB_S2_41"):
        A = [7 * (6 - x) - 1 for x in d_vec]
        A_idx = [(a - 13) // 7 for a in A]
        groups = []
        for e in (3, 5, 9, 15):
            by_r: dict[int, list[int]] = {}
            for idx, x in enumerate(cells):
                by_r.setdefault(x % e, []).append(idx)
            groups.append([tuple(by_r[r]) for r in sorted(by_r)])
        P0_L = ev["P0_L"]
        P1_L = ev["P1_L"]
        P2_L = ev["P2_L"]
        total = ev["f11"][1]
        for jt, t, j in ev["jt_list"]:
            p0_jt = P0_L[jt]
            p1_jt = P1_L[jt]
            p2_jt = P2_L[jt]
            best_num_L = -1
            for kp in k_all_patterns:
                vv = 0
                for i in nz_cells:
                    vv += w_num[i] * p0_jt[A_idx[i]][kp[i]]
                for mod_g in groups:
                    vv += max(sum(w_num[i] * p1_jt[A_idx[i]][kp[i]] for i in g if w_num[i]) for g in mod_g)
                vv += max(w_num[i] * p2_jt[A_idx[i]][kp[i]] for i in nz_cells)
                if vv > best_num_L:
                    best_num_L = vv
            total += betas[t] * Fraction(best_num_L, L_S2 * denom)
        if mode == "P":
            bump = Fraction(0)
            for i in nz_cells:
                term = Fraction(7 * w_num[i], denom * (A[i] - 12) * (A[i] - 5))
                if term > bump:
                    bump = term
            total += bump * ev["C_psi"]
        return total

    if mode == "UB_T3_EXACT":
        assert d2_4 is not None
        A = [7 * (6 - x) - 1 for x in d_vec]
        n4 = [A[i] - d2_4[i] for i in range(nc)]
        n4_idx = [x - 9 for x in n4]
        T3_f = ev["T3_f"]
        bump = max(Fraction(w_num[i], denom * n4[i] * (n4[i] - 1)) for i in nz_cells) * ev["C_psi"]
        total = ev["f11"][1] + bump
        for jt, t, j in ev["jt_list"]:
            best_num = Fraction(-1)
            for kp in k_all_patterns:
                vv = sum(w_num[i] * T3_f[(jt, n4_idx[i], kp[i])] for i in nz_cells)
                if vv > best_num:
                    best_num = vv
            total += betas[t] * (best_num / denom)
        return total

    raise ValueError(f"Unknown mode {mode}")


def run_task4_controls(support_data: dict, domains: dict, ev: dict) -> dict:
    import copy

    sup0_data = support_data["SUP0"]
    sup0_domain = domains["SUP0"]
    sup1_data = support_data["SUP1"]
    sup1_domain = domains["SUP1"]
    sup0_tbl = _build_support_tables(sup0_data["cells"], sup0_domain["d4_list"])

    # Control 1: Scaled-table control (2 * f11 on SUP0 at d1=(0..0), w=(1/17..1/17))
    ev_scaled = dict(ev)
    ev_scaled["f11"] = {k: 2 * v for k, v in ev["f11"].items()}
    ev_scaled["betas"] = {t: 2 * v for t, v in ev["betas"].items()}
    val_scaled = eval_ub_s2_41_fast([0] * 17, [1] * 17, 17, sup0_tbl, ev_scaled)
    ctrl1 = {
        "value_exact": frac_str(val_scaled),
        "exceeds_3_over_2": val_scaled > Fraction(3, 2),
    }

    # Control 2: Dropped-row control (preserve parents/expanded intact, drop last ref)
    d_drop = {
        "cells": sup0_data["cells"],
        "parents": sup0_data["parents"],
        "expanded": sup0_data["expanded"],
        "canonical_row_refs": sup0_data["canonical_row_refs"][:-1],
    }
    res_drop = validate_witnesses(d_drop, sup0_domain)
    ctrl2 = {
        "detected": res_drop["n_witness_violations"] > 0 and not res_drop["refs_bijective"],
        "n_witness_violations": res_drop["n_witness_violations"],
        "refs_bijective": res_drop["refs_bijective"],
        "details": res_drop["violation_details"],
    }

    # Control 3: Inactive-cell weight control (both M1(x)=1 on SUP0 expanded and d1_4(x)=4 on SUP1 parent)
    e_inact_k = next(
        k
        for k, v in sup0_data["expanded"].items()
        if v["mode"] == "UB_S2_41" and any(x == 5 for x in v["d1"])
    )
    e_copy = copy.deepcopy(sup0_data["expanded"][e_inact_k])
    bad_i = next(i for i, x in enumerate(e_copy["d1"]) if x == 5)
    good_i = next(i for i, w in enumerate(e_copy["w_num"]) if w > 0)
    e_copy["w_num"][bad_i] += 1
    e_copy["w_num"][good_i] -= 1
    exp_mut = dict(sup0_data["expanded"])
    exp_mut[e_inact_k] = e_copy
    d_inact_exp = {
        "cells": sup0_data["cells"],
        "parents": sup0_data["parents"],
        "expanded": exp_mut,
        "canonical_row_refs": sup0_data["canonical_row_refs"],
    }
    res_inact_exp = validate_witnesses(d_inact_exp, sup0_domain)

    p_inact_k = next(
        k for k, v in sup1_data["parents"].items() if any(x == 4 for x in v["d1_4"])
    )
    p_copy = copy.deepcopy(sup1_data["parents"][p_inact_k])
    p_bad_i = next(i for i, x in enumerate(p_copy["d1_4"]) if x == 4)
    p_good_i = next(i for i, w in enumerate(p_copy["w_num"]) if w > 0)
    p_copy["w_num"][p_bad_i] += 1
    p_copy["w_num"][p_good_i] -= 1
    par_mut = dict(sup1_data["parents"])
    par_mut[p_inact_k] = p_copy
    d_inact_par = {
        "cells": sup1_data["cells"],
        "parents": par_mut,
        "expanded": sup1_data["expanded"],
        "canonical_row_refs": sup1_data["canonical_row_refs"],
    }
    res_inact_par = validate_witnesses(d_inact_par, sup1_domain)
    ctrl3 = {
        "detected": res_inact_exp["n_witness_violations"] > 0 and res_inact_par["n_witness_violations"] > 0,
        "expanded_inactive_violations": res_inact_exp["n_witness_violations"],
        "expanded_inactive_details": res_inact_exp["violation_details"],
        "parent_d4_4_violations": res_inact_par["n_witness_violations"],
        "parent_d4_4_details": res_inact_par["violation_details"],
    }

    # Control 4: Invalid-simplex control (+1 to one entry of w_num)
    e0_k = next(iter(sup0_data["expanded"]))
    e0_copy = copy.deepcopy(sup0_data["expanded"][e0_k])
    if e0_copy["mode"] == "UB_S2_41":
        e0_copy["w_num"][0] += 1
    else:
        e0_copy["base_w_num"][0] += 1
    exp_simp = dict(sup0_data["expanded"])
    exp_simp[e0_k] = e0_copy
    d_simp = {
        "cells": sup0_data["cells"],
        "parents": sup0_data["parents"],
        "expanded": exp_simp,
        "canonical_row_refs": sup0_data["canonical_row_refs"],
    }
    res_simp = validate_witnesses(d_simp, sup0_domain)
    ctrl4 = {
        "detected": res_simp["n_witness_violations"] > 0,
        "n_witness_violations": res_simp["n_witness_violations"],
        "details": res_simp["violation_details"],
    }

    return {
        "control_1_scaled_table": ctrl1,
        "control_2_dropped_row": ctrl2,
        "control_3_inactive_cell_weight": ctrl3,
        "control_4_invalid_simplex": ctrl4,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Blind exact evaluator for F-343-121-169 v4")
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()

    t_start = time.perf_counter()

    # 1. Task 0: Verify all pinned digests
    spec_sha = sha256_file(SPEC_PATH)
    raw17_sha = sha256_file(RAW17_PATH)
    manifest_path = BUNDLE_DIR / "manifest_weights_only.json"
    manifest_sha = sha256_file(manifest_path)

    with RAW17_PATH.open("r", encoding="utf-8") as f:
        raw17 = json.load(f)
    table_payload = (
        "\n".join(f"{k}:{v}" for k, v in sorted(raw17["tracked"].items(), key=lambda kv: int(kv[0])))
        + "\n"
    ).encode("utf-8")
    computed_table_digest = hashlib.sha256(table_payload).hexdigest()

    with manifest_path.open("r", encoding="utf-8") as f:
        manifest = json.load(f)

    assert spec_sha == SPEC_SHA256, f"spec sha mismatch: {spec_sha}"
    assert raw17_sha == RAW17_SHA256, f"raw17 sha mismatch: {raw17_sha}"
    assert computed_table_digest == RAW17_TABLE_DIGEST, f"table_digest mismatch: {computed_table_digest}"
    assert raw17["table_digest"] == RAW17_TABLE_DIGEST, "raw17['table_digest'] mismatch"
    assert manifest_sha == MANIFEST_SHA256, f"manifest sha mismatch: {manifest_sha}"
    assert manifest["v4_sha256"] == SPEC_SHA256
    assert manifest["raw17_sha256"] == RAW17_SHA256
    assert manifest["raw17_table_digest"] == RAW17_TABLE_DIGEST

    support_files_info = {}
    support_data = {}
    for s_entry in manifest["supports"]:
        sname = s_entry["support"]
        fpath = BUNDLE_DIR / s_entry["file"]
        fsha = sha256_file(fpath)
        fbytes = fpath.stat().st_size
        assert fsha == s_entry["sha256"], f"{sname} sha mismatch: {fsha}"
        assert fbytes == s_entry["bytes"], f"{sname} bytes mismatch: {fbytes}"
        with fpath.open("r", encoding="utf-8") as f:
            sdata = json.load(f)
        assert sdata["support"] == sname
        assert sdata["cells"] == FROZEN_CELLS[sname], f"{sname} cells mismatch"
        support_files_info[sname] = {"file": s_entry["file"], "sha256": fsha, "bytes": fbytes}
        support_data[sname] = sdata

    task0 = {
        "spec_sha256": spec_sha,
        "raw17_sha256": raw17_sha,
        "raw17_table_digest": computed_table_digest,
        "manifest_sha256": manifest_sha,
        "supports": support_files_info,
        "all_digests_verified": True,
    }

    # 2. Task 2: Proposition C.1
    t2_res = compute_task2(raw17)
    f11_dict = t2_res.pop("_f11")
    betas_dict = t2_res.pop("_betas")
    c_psi = t2_res.pop("_C_psi")

    # 3. Task 1: Domain enumeration & secants
    secant_res = check_secants()
    domains = {}
    task1_per_sup = {}
    for sname in [f"SUP{i}" for i in range(6)]:
        dom = enumerate_domain_for_cells(support_data[sname]["cells"])
        domains[sname] = dom
        task1_per_sup[sname] = {
            k: v for k, v in dom.items() if k not in ("d4_list", "d1_list")
        }

    # 4. Witness validation + exact evaluation (Task 3)
    ev_local = _build_eval_tables(f11_dict, betas_dict, c_psi)
    val_results = {}
    s2_tasks_all = []
    t3_tasks_all = []

    for sname in [f"SUP{i}" for i in range(6)]:
        sdata = support_data[sname]
        dom = domains[sname]
        vres = validate_witnesses(sdata, dom)
        val_results[sname] = vres

        for pid, pdata in sdata["parents"].items():
            s2_tasks_all.append((sname, f"P:{pid}", pdata["d1_4"], pdata["w_num"], pdata["denom"]))
        for eidx, edata in sdata["expanded"].items():
            if edata["mode"] == "UB_S2_41":
                s2_tasks_all.append((sname, f"E:{eidx}", edata["d1"], edata["w_num"], edata["denom"]))
            elif edata["mode"] == "UB_T3_EXACT":
                A = [7 * (6 - x) - 1 for x in edata["d1"]]
                reopt_map = {tuple(r["d2_4"]): (r["w_num"], r["denom"]) for r in edata["reopt_by_d2"]}
                bw = edata["base_w_num"]
                bd = edata["base_denom"]
                d2_items = []
                for d2_4 in dom["d4_list"]:
                    if d2_4 in reopt_map:
                        rw, rd = reopt_map[d2_4]
                        d2_items.append((d2_4, rw, rd))
                    else:
                        d2_items.append((d2_4, bw, bd))
                # Split 702 d2 items into chunks of 117 (6 chunks per T3 item) for worker balance
                for c_start in range(0, len(d2_items), 117):
                    t3_tasks_all.append((sname, eidx, A, d2_items[c_start : c_start + 117]))

    # Group s2 tasks by support and chunk by 100
    s2_batches = []
    for sname in [f"SUP{i}" for i in range(6)]:
        sub_tasks = [(k, "P" if k.startswith("P:") else "E", dv, wn, dn) for (sn, k, dv, wn, dn) in s2_tasks_all if sn == sname]
        cells = support_data[sname]["cells"]
        d4_list = domains[sname]["d4_list"]
        for i in range(0, len(sub_tasks), 100):
            s2_batches.append((sname, cells, d4_list, sub_tasks[i : i + 100]))

    t3_batches = [
        (sname, support_data[sname]["cells"], domains[sname]["d4_list"], eidx, A, chunk)
        for (sname, eidx, A, chunk) in t3_tasks_all
    ]

    eval_map: dict[str, dict[str, Fraction]] = {f"SUP{i}": {} for i in range(6)}
    with ProcessPoolExecutor(
        max_workers=args.workers,
        initializer=_init_worker,
        initargs=(f11_dict, betas_dict, c_psi),
    ) as pool:
        # Map s2 batches keeping track of support name
        s2_futures = [
            (batch[0], pool.submit(_worker_batch_s2, batch)) for batch in s2_batches
        ]
        t3_futures = [
            (batch[0], pool.submit(_worker_t3_chunk, batch)) for batch in t3_batches
        ]
        for sname, fut in s2_futures:
            for key, val in fut.result():
                eval_map[sname][key] = val
        for sname, fut in t3_futures:
            eidx, val = fut.result()
            rkey = f"E:{eidx}"
            if rkey not in eval_map[sname] or val > eval_map[sname][rkey]:
                eval_map[sname][rkey] = val

    # Aggregate per-support canonical row stats & d1_rows_sha256
    sup_summaries = {}
    t3_details = {}
    for sname in [f"SUP{i}" for i in range(6)]:
        sdata = support_data[sname]
        dom = domains[sname]
        emap = eval_map[sname]

        # Record T3 per-eidx exact values for brute-force selection & audit
        t3_details[sname] = {}
        for eidx, edata in sdata["expanded"].items():
            if edata["mode"] == "UB_T3_EXACT":
                t3_details[sname][eidx] = frac_str(emap[f"E:{eidx}"])

        n_lt_1 = 0
        n_eq_1 = 0
        n_gt_1 = 0
        min_ub: Fraction | None = None
        max_ub: Fraction | None = None
        max_d1: list[int] | None = None
        max_ref: str | None = None

        lines = []
        # Iterate strictly over sorted d1_list matching canonical_row_refs 1-to-1
        ref_lookup = {tuple(row[0]): row[1] for row in sdata["canonical_row_refs"]}
        for d1_t in dom["d1_list"]:
            ref = ref_lookup[d1_t]
            ub = emap[ref]
            if ub < 1:
                n_lt_1 += 1
            elif ub == 1:
                n_eq_1 += 1
            else:
                n_gt_1 += 1

            if min_ub is None or ub < min_ub:
                min_ub = ub
            if max_ub is None or ub > max_ub:
                max_ub = ub
                max_d1 = list(d1_t)
                max_ref = ref
            lines.append(",".join(map(str, d1_t)) + ":" + frac_str(ub) + "\n")

        d1_rows_sha256 = hashlib.sha256("".join(lines).encode("utf-8")).hexdigest()
        sup_summaries[sname] = {
            "n_rows": len(dom["d1_list"]),
            "n_parents": len(sdata["parents"]),
            "n_expanded": len(sdata["expanded"]),
            "n_t3": sum(1 for v in sdata["expanded"].values() if v["mode"] == "UB_T3_EXACT"),
            "n_witness_violations": val_results[sname]["n_witness_violations"],
            "n_lt_1": n_lt_1,
            "n_eq_1": n_eq_1,
            "n_gt_1": n_gt_1,
            "min_UB_exact": frac_str(min_ub) if min_ub is not None else "",
            "max_UB_exact": frac_str(max_ub) if max_ub is not None else "",
            "max_UB_float_approx": float(max_ub) if max_ub is not None else 0.0,
            "max_UB_d1": max_d1,
            "max_UB_ref": max_ref,
            "d1_rows_sha256": d1_rows_sha256,
        }

    # 5. Deterministic 20-row brute-force 12,636-pattern cross-check across SUP0..SUP5
    # Pick deterministic mix: 3-4 rows per support (max_UB_ref, first parent, first S2 expanded, plus T3 if present)
    bf_targets: list[tuple[str, str]] = []
    for sname in [f"SUP{i}" for i in range(6)]:
        sdata = support_data[sname]
        picks = [sup_summaries[sname]["max_UB_ref"]]
        p_first = "P:" + sorted(sdata["parents"].keys(), key=int)[0]
        if p_first not in picks:
            picks.append(p_first)
        s2_first = next(
            ("E:" + k for k in sorted(sdata["expanded"].keys(), key=int) if sdata["expanded"][k]["mode"] == "UB_S2_41"),
            None,
        )
        if s2_first and s2_first not in picks:
            picks.append(s2_first)
        t3_first = next(
            ("E:" + k for k in sorted(sdata["expanded"].keys(), key=int) if sdata["expanded"][k]["mode"] == "UB_T3_EXACT"),
            None,
        )
        if t3_first and t3_first not in picks:
            picks.append(t3_first)
        for ref in picks:
            bf_targets.append((sname, ref))
    # Trim or pad deterministically to exactly 20 rows
    bf_targets = bf_targets[:20]
    while len(bf_targets) < 20:
        sname = f"SUP{len(bf_targets) % 6}"
        sdata = support_data[sname]
        for k in sorted(sdata["expanded"].keys(), key=int):
            ref = f"E:{k}"
            if (sname, ref) not in bf_targets:
                bf_targets.append((sname, ref))
                break

    bf_mismatches = 0
    bf_checks = []
    for sname, ref in bf_targets:
        sdata = support_data[sname]
        cells = sdata["cells"]
        k_all_patterns = [tuple(x + 1 for x in d1) for d1 in domains[sname]["d1_list"]]
        expected_val = eval_map[sname][ref]
        if ref.startswith("P:"):
            pid = ref[2:]
            pdata = sdata["parents"][pid]
            bf_val = eval_brute_force_patterns(
                "P", pdata["d1_4"], pdata["w_num"], pdata["denom"], cells, k_all_patterns, ev_local
            )
        else:
            eidx = ref[2:]
            edata = sdata["expanded"][eidx]
            if edata["mode"] == "UB_S2_41":
                bf_val = eval_brute_force_patterns(
                    "UB_S2_41", edata["d1"], edata["w_num"], edata["denom"], cells, k_all_patterns, ev_local
                )
            else:
                # Check maximizing d2_4 over all 702 profiles (or sample? Wait: test all 702? No, 1 T3 row x 702 x 12,636 would be slow; test 3 profiles including argmax!)
                # Wait: find the maximizing d2_4 using fast eval, then brute-force all 12,636 patterns on that maximizing d2_4 AND check against fast eval for that d2_4 AND verify max == expected_val!
                sup_tbl = _build_support_tables(cells, domains[sname]["d4_list"])
                A = [7 * (6 - x) - 1 for x in edata["d1"]]
                reopt_map = {tuple(r["d2_4"]): (r["w_num"], r["denom"]) for r in edata["reopt_by_d2"]}
                bw = edata["base_w_num"]
                bd = edata["base_denom"]
                best_d2 = None
                best_d2_val = Fraction(-1)
                best_w = None
                best_den = None
                for d2_4 in domains[sname]["d4_list"]:
                    rw, rd = reopt_map.get(d2_4, (bw, bd))
                    vv = eval_ub_t3_one_d2(A, d2_4, rw, rd, sup_tbl, ev_local)
                    if vv > best_d2_val:
                        best_d2_val = vv
                        best_d2 = d2_4
                        best_w = rw
                        best_den = rd
                bf_val = eval_brute_force_patterns(
                    "UB_T3_EXACT", edata["d1"], best_w, best_den, cells, k_all_patterns, ev_local, d2_4=best_d2
                )
        match = bf_val == expected_val
        if not match:
            bf_mismatches += 1
        bf_checks.append(
            {
                "support": sname,
                "ref": ref,
                "n_k_patterns": len(k_all_patterns),
                "fast_exact": frac_str(expected_val),
                "brute_force_exact": frac_str(bf_val),
                "match": match,
            }
        )

    # 6. Task 4 controls
    task4_res = run_task4_controls(support_data, domains, ev_local)

    elapsed = time.perf_counter() - t_start

    output = {
        "task0_digests": task0,
        "task1_domain": {
            "secants": secant_res,
            "total_d4_across_supports": sum(v["n_d4"] for v in task1_per_sup.values()),
            "total_d1_across_supports": sum(v["n_d1"] for v in task1_per_sup.values()),
            "per_support": task1_per_sup,
        },
        "task2_prop_c1": t2_res,
        "task3_witness_validation": val_results,
        "task3_per_support_summary": sup_summaries,
        "task3_t3_details": t3_details,
        "brute_force_20_mismatches": bf_mismatches,
        "brute_force_20_checks": bf_checks,
        "task4_controls": task4_res,
        "elapsed_seconds": round(elapsed, 3),
    }

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_path = OUT_DIR / "blind_arm1_raw_results.json"
    json_str = json.dumps(output, indent=2)
    assert "!" not in json_str, "JSON output contains forbidden '!' character"
    with out_path.open("w", encoding="utf-8") as f:
        f.write(json_str + "\n")

    print("WROTE:", out_path)
    print("ELAPSED:", round(elapsed, 3), "s")
    print("BRUTE_FORCE_20_MISMATCHES:", bf_mismatches)
    for sname in [f"SUP{i}" for i in range(6)]:
        s = sup_summaries[sname]
        print(
            sname,
            f"rows={s['n_rows']}",
            f"viol={s['n_witness_violations']}",
            f"lt1={s['n_lt_1']}",
            f"eq1={s['n_eq_1']}",
            f"gt1={s['n_gt_1']}",
            f"max_float={s['max_UB_float_approx']:.12f}",
            f"sha={s['d1_rows_sha256'][:16]}...",
        )


if __name__ == "__main__":
    main()
