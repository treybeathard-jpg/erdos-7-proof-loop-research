"""Independent Blind Arm 2 exact-arithmetic evaluator for ZERO-7K (v4).

Uses exclusively Python stdlib (int and fractions.Fraction for all math).
"""

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
import time


EXPECTED_SCHEDULE_SHA256 = (
    "0c9bbfdea725baea6981e5ef8af67d2750510077facef59347de4f93b3ad95dd"
)
EXPECTED_WEIGHTS_SHA256 = (
    "e7a9c390c002435f62fb1719d3c3b865073751362beb8be2d0225ecf9d89536b"
)

FROZEN_SUPPORTS = {
    "SUP0": [2, 4, 7, 8, 11, 13, 14, 17, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP1": [4, 7, 8, 11, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP2": [2, 4, 7, 8, 13, 14, 17, 22, 23, 26, 29, 32, 34, 38, 41, 43, 44],
    "SUP3": [2, 4, 7, 8, 13, 14, 16, 17, 23, 29, 31, 32, 34, 38, 43, 44],
    "SUP4": [2, 4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 32, 34, 38, 43, 44],
    "SUP5": [4, 7, 8, 13, 14, 16, 17, 22, 23, 29, 31, 32, 34, 38, 43, 44],
}

SUPPORT_NAMES = ("SUP0", "SUP1", "SUP2", "SUP3", "SUP4", "SUP5")

CAP_DELTAS = (
    (31, Fraction(10, 31)),
    (29, Fraction(8, 29)),
    (23, Fraction(8, 23)),
    (19, Fraction(6, 19)),
    (17, Fraction(6, 17)),
    (13, Fraction(4, 13)),
    (11, Fraction(3, 11)),
)

FORBIDDEN_POWERS = (27, 25, 121, 169, 289, 361, 529, 841, 961)

W_SCALE = 10 ** 24
H_CUTOFF = 24576
N_CUT = 288
P_STAR = 100000
N_MID = 10000000
W_DEN = 10 ** 9


def ceil_div(num: int, den: int) -> int:
    """Exact integer ceiling division ceil(num / den) for den > 0."""
    if den <= 0:
        raise ValueError("den must be positive")
    return -((-num) // den)


def frac_str(val: Fraction) -> str:
    """Format an exact Fraction strictly as p/q."""
    return f"{val.numerator}/{val.denominator}"


def is_strict_int(val) -> bool:
    """True iff val is an int and not a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def _reject_float(token: str):
    raise ValueError(f"JSON float rejected: {token}")


def _reject_constant(token: str):
    raise ValueError(f"JSON constant rejected: {token}")


def _reject_duplicate_keys(pairs):
    obj = {}
    for key, val in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key rejected: {key}")
        obj[key] = val
    return obj


def strict_json_loads(raw_text: str):
    """Parse JSON while rejecting floats, NaN/Infinity, and duplicate keys."""
    return json.loads(
        raw_text,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
        object_pairs_hook=_reject_duplicate_keys,
    )


def sieve_primes(limit: int) -> list:
    """Return all primes <= limit using pure integer bytearray sieve."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    if limit >= 4:
        is_prime[4::2] = bytearray((limit - 4) // 2 + 1)
    bound = math.isqrt(limit)
    for p in range(3, bound + 1, 2):
        if is_prime[p]:
            start = p * p
            step = 2 * p
            is_prime[start::step] = bytearray((limit - start) // step + 1)
    primes = [2]
    primes.extend(itertools.compress(range(3, limit + 1, 2), is_prime[3::2]))
    return primes


def build_ts288() -> list:
    """Generate sorted TS_288 = {n0 * b <= 24576 : 1 <= n0 <= 288, b 13-smooth}."""
    smooth = [1]
    for prime in (2, 3, 5, 7, 11, 13):
        next_smooth = []
        for val in smooth:
            cur = val
            while cur <= H_CUTOFF:
                next_smooth.append(cur)
                cur *= prime
        smooth = next_smooth
    ts_set = set()
    for n0 in range(1, N_CUT + 1):
        for b_val in smooth:
            prod = n0 * b_val
            if prod <= H_CUTOFF:
                ts_set.add(prod)
    ts288 = sorted(ts_set)
    if not (len(ts288) == 7120):
        raise ValueError(f"Unexpected TS_288 size: {len(ts288)}")
    return ts288


def validate_schedule_data(data: dict, suffix_primes: list) -> bool:
    """Validate schedule object and 0 < 2 * a_p < p - 1 for all suffix primes."""
    if not isinstance(data, dict) or "a" not in data:
        raise ValueError("Missing schedule key 'a'")
    a_map = data["a"]
    if not isinstance(a_map, dict):
        raise ValueError("Schedule 'a' must be an object")
    all_valid = True
    for p in suffix_primes:
        key = str(p)
        if key not in a_map:
            raise ValueError(f"Missing suffix prime {key} in schedule")
        a_p = a_map[key]
        if not is_strict_int(a_p):
            raise ValueError(f"Non-integer breakpoint for prime {key}")
        if not (0 < 2 * a_p < p - 1):
            all_valid = False
            raise ValueError(
                f"Invalid breakpoint for prime {p}: a_p={a_p}"
            )
    return all_valid


def load_schedule(path: Path, suffix_primes: list) -> tuple:
    """Load and SHA-256 verify frozen schedule.json."""
    raw_bytes = path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if not (digest == EXPECTED_SCHEDULE_SHA256):
        raise ValueError(f"Schedule SHA-256 mismatch: {digest}")
    data = strict_json_loads(raw_bytes.decode("utf-8"))
    all_valid = validate_schedule_data(data, suffix_primes)
    return data, digest, all_valid


def validate_weights_data(data: dict) -> dict:
    """Validate target-free structure, strict positivity, and exact sums."""
    if not isinstance(data, dict):
        raise ValueError("Weights root must be an object")
    expected_root_keys = {"schema", "mod", "supports"}
    if not (set(data.keys()) == expected_root_keys):
        raise ValueError("Unexpected top-level keys in weights JSON")
    if not (data["schema"] == "weights_only_zero7k_v1"):
        raise ValueError("Unexpected weights schema")
    if not (is_strict_int(data["mod"]) and data["mod"] == 45):
        raise ValueError("Unexpected weights modulus")
    supports = data["supports"]
    if not isinstance(supports, dict):
        raise ValueError("Supports must be an object")
    if not (set(supports.keys()) == set(SUPPORT_NAMES)):
        raise ValueError("Unexpected support keys")

    parsed = {}
    for name in SUPPORT_NAMES:
        entry = supports[name]
        if not isinstance(entry, dict):
            raise ValueError(f"Support {name} must be an object")
        if not (set(entry.keys()) == {"cells", "w_den", "w_num"}):
            raise ValueError(f"Unexpected keys in support {name}")
        cells = entry["cells"]
        w_den = entry["w_den"]
        w_num = entry["w_num"]
        if not isinstance(cells, list) or not isinstance(w_num, list):
            raise ValueError(f"Invalid lists in support {name}")
        if not (all(is_strict_int(c) for c in cells)):
            raise ValueError(f"Non-integer cell in support {name}")
        cells_ok = cells == FROZEN_SUPPORTS[name]
        if not cells_ok:
            raise ValueError(f"Cells mismatch for {name}")
        if not (is_strict_int(w_den) and w_den == W_DEN):
            raise ValueError(f"Invalid w_den for {name}")
        if not (len(w_num) == len(cells)):
            raise ValueError(f"Weight count mismatch for {name}")
        if not all(is_strict_int(w) for w in w_num):
            raise ValueError(f"Non-integer weight in {name}")
        weights_positive = all(w > 0 for w in w_num)
        if not weights_positive:
            raise ValueError(f"Non-positive weight in {name}")
        sum_ok = sum(w_num) == w_den
        if not sum_ok:
            raise ValueError(f"Weight sum mismatch in {name}")
        parsed[name] = {
            "cells": cells,
            "w_den": w_den,
            "w_num": w_num,
            "cells_ok": cells_ok,
            "weights_strictly_positive": weights_positive,
            "sum_ok": sum_ok,
        }
    return parsed


def load_weights(path: Path) -> tuple:
    """Load and SHA-256 verify frozen weights_only_zero7k.json."""
    raw_bytes = path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if not (digest == EXPECTED_WEIGHTS_SHA256):
        raise ValueError(f"Weights SHA-256 mismatch: {digest}")
    raw_data = strict_json_loads(raw_bytes.decode("utf-8"))
    parsed = validate_weights_data(raw_data)
    return raw_data, parsed, digest


def run_task0(schedule_data: dict, primes: list, suffix_primes: list, middle_primes: list) -> dict:
    """Execute Task 0: middle-prime Horner recursion and Proposition B.4 suffix recursion."""
    pi_1e5 = sum(1 for p in primes if p <= P_STAR)
    pi_1e7 = len(primes)
    if not (pi_1e5 == 9592 and pi_1e7 == 664579):
        raise ValueError("Prime count assertion failed")
    if not (len(middle_primes) == 654987 and len(suffix_primes) == 9581):
        raise ValueError("Partition prime count assertion failed")

    g_after = ceil_div(1792 * W_SCALE, 621 * (10 ** 14))
    if not (g_after == 28856682770):
        raise ValueError(f"Unexpected G_after: {g_after}")

    k_int = g_after
    w32 = 32 * W_SCALE
    for q in reversed(middle_primes):
        qm1 = q - 1
        qm1_2 = qm1 * qm1
        qm1_3 = qm1_2 * qm1
        num = w32 + 27 * (qm1_3 + 14 * qm1_2 + 24 * qm1 + 12) * k_int
        den = 27 * qm1_3
        k_int = ceil_div(num, den)

    k_top_int = k_int
    if not (k_top_int == 13875070128289):
        raise ValueError(f"Unexpected K_top_int: {k_top_int}")

    ts288 = build_ts288()
    num_states = len(ts288)
    idx_of = {n: i for i, n in enumerate(ts288)}
    n3_list = [n * n * n for n in ts288]

    children_list = []
    for n in ts288:
        max_t = min(8, H_CUTOFF // n - 1)
        children_list.append(tuple(idx_of[n * (1 + t)] for t in range(1, max_t + 1)))

    a_map = schedule_data["a"]
    a_next_int = 0
    k_next_int = k_top_int
    u_next = [k_top_int * n3 for n3 in n3_list]

    target_threshold = 10 ** 12
    for p in reversed(suffix_primes):
        a_p = a_map[str(p)]
        m = p - 1
        d = m - a_p
        a_p_int = ceil_div(W_SCALE + a_next_int * (p - a_p), d)
        m2 = m * m
        m2_d = m2 * d
        k_p_int = ceil_div(k_next_int * (m2_d + 7 * p * p - 2 * p + 1), m2_d)

        j = 1
        p_pow = p
        while p_pow < target_threshold and j < 15:
            p_pow *= p
            j += 1
        if j < 2:
            j = 2

        ap = j + 2
        m3 = m2 * m
        m4 = m3 * m
        s1_num = ap * m + 1
        s3_num = (
            (ap ** 3) * m3
            + 3 * (ap ** 2) * m2
            + 3 * ap * (p + 1) * m
            + (p * p + 4 * p + 1)
        )

        tail1 = [0] * (j + 1)
        tail3 = [0] * (j + 1)
        p_pow_step = 1
        for k in range(j - 1, -1, -1):
            kp2 = k + 2
            tail1[k] = tail1[k + 1] + kp2 * p_pow_step
            tail3[k] = tail3[k + 1] + (kp2 ** 3) * p_pow_step
            p_pow_step *= p

        inside_scale = [0] * (j + 1)
        linear = [0] * (j + 1)
        cubic = [0] * (j + 1)
        p_j_minus_k = 1
        for k in range(j, -1, -1):
            inside_scale[k] = m4 * p_j_minus_k
            linear[k] = a_next_int * (m4 * tail1[k] + m2 * s1_num)
            cubic[k] = k_next_int * (m4 * tail3[k] + s3_num)
            p_j_minus_k *= p

        p_j = p ** j
        zero_scale = m3 * p_j
        common = m2 * p_j * p
        scale_common = W_SCALE * common
        den_a = common * d
        thr = W_SCALE * den_a

        u_cur = [0] * num_states
        for i in range(num_states):
            n = ts288[i]
            n3 = n3_list[i]
            h0 = u_next[i]
            ch = children_list[i]
            ch_len = len(ch)
            k = j if j < ch_len else ch_len
            if k == 0:
                wi = 0
            else:
                wi = 0
                for c_idx in ch[:k]:
                    wi = wi * p + u_next[c_idx]

            tv = (
                inside_scale[k] * wi
                - zero_scale * h0
                + linear[k] * n
                + cubic[k] * n3
            )
            if n >= a_p:
                den = den_a
                num = h0 * den + tv + (n - a_p) * scale_common
            else:
                bden = m - n
                if tv > thr:
                    den = den_a * bden
                    num = h0 * den + tv * bden - (a_p - n) * thr
                else:
                    den = common * bden
                    num = h0 * den + tv
            q_ceil = -((-num) // den)
            env_val = a_p_int * n + k_p_int * n3
            u_cur[i] = q_ceil if q_ceil < env_val else env_val

        u_next = u_cur
        a_next_int = a_p_int
        k_next_int = k_p_int

    a37_exact = Fraction(a_next_int, W_SCALE)
    k37_exact = Fraction(k_next_int, W_SCALE)
    u37 = {ts288[i]: Fraction(u_next[i], W_SCALE) for i in range(num_states)}

    digest_payload = "".join(
        f"{n}:{u37[n].numerator}/{u37[n].denominator}\n" for n in ts288
    ).encode("utf-8")
    u37_table_digest = hashlib.sha256(digest_payload).hexdigest()

    return {
        "pi_1e5": pi_1e5,
        "pi_1e7": pi_1e7,
        "middle_count": len(middle_primes),
        "suffix_count": len(suffix_primes),
        "g_after_int": str(g_after),
        "k_top_int": str(k_top_int),
        "ts288": ts288,
        "ts288_len": num_states,
        "A37": a37_exact,
        "K37": k37_exact,
        "u37": u37,
        "u37_table_digest": u37_table_digest,
    }


def run_task1_geometry() -> dict:
    """Verify |G| = 1728 coset-preserving maps and 6075 placements containment."""
    l45 = [x for x in range(45) if not (x % 3 == 0) and not (x % 5 == 0)]
    bit_of = {x: i for i, x in enumerate(l45)}

    crt_l45 = {}
    for x in l45:
        crt_l45[(x % 9, x % 5)] = x

    fibre1 = (1, 4, 7)
    fibre2 = (2, 5, 8)
    cols = (1, 2, 3, 4)

    cosets_by_e = {}
    for e in (3, 5, 9, 15, 45):
        groups = {}
        for x in l45:
            groups.setdefault(x % e, []).append(x)
        cosets_by_e[e] = list(groups.values())

    g_maps = []
    coset_preserving_maps = 0

    perms_f1 = list(itertools.permutations(fibre1))
    perms_f2 = list(itertools.permutations(fibre2))
    perms_col = list(itertools.permutations(cols))

    for swap in (False, True):
        for p1 in perms_f1:
            for p2 in perms_f2:
                row_map = {}
                if not swap:
                    for idx in range(3):
                        row_map[fibre1[idx]] = p1[idx]
                        row_map[fibre2[idx]] = p2[idx]
                else:
                    for idx in range(3):
                        row_map[fibre1[idx]] = p2[idx]
                        row_map[fibre2[idx]] = p1[idx]
                for pc in perms_col:
                    col_map = {cols[idx]: pc[idx] for idx in range(4)}
                    pi_map = {
                        x: crt_l45[(row_map[x % 9], col_map[x % 5])] for x in l45
                    }
                    g_maps.append(pi_map)

                    preserves = True
                    for e in (3, 5, 9, 15, 45):
                        seen_images = set()
                        for coset in cosets_by_e[e]:
                            imgs = {pi_map[x] % e for x in coset}
                            if not (len(imgs) == 1):
                                preserves = False
                                break
                            img_val = next(iter(imgs))
                            if img_val in seen_images:
                                preserves = False
                                break
                            seen_images.add(img_val)
                        if not preserves:
                            break
                    if preserves:
                        coset_preserving_maps += 1

    unique_support_masks = set()
    for sup_name in SUPPORT_NAMES:
        sup_cells = FROZEN_SUPPORTS[sup_name]
        for pi_map in g_maps:
            mask = 0
            for c in sup_cells:
                mask |= 1 << bit_of[pi_map[c]]
            unique_support_masks.add(mask)
    unique_masks_list = list(unique_support_masks)

    full_mask = (1 << len(l45)) - 1
    not_mod9 = []
    for a9 in range(9):
        m = full_mask
        for x in l45:
            if x % 9 == a9:
                m ^= 1 << bit_of[x]
        not_mod9.append(m)

    not_mod15 = []
    for a15 in range(15):
        m = full_mask
        for x in l45:
            if x % 15 == a15:
                m ^= 1 << bit_of[x]
        not_mod15.append(m)

    not_mod45 = []
    for a45 in range(45):
        m = full_mask
        for x in l45:
            if x % 45 == a45:
                m ^= 1 << bit_of[x]
        not_mod45.append(m)

    placements_total = 0
    placements_covered = 0
    for a9 in range(9):
        m9 = not_mod9[a9]
        for a15 in range(15):
            m9_15 = m9 & not_mod15[a15]
            for a45 in range(45):
                placements_total += 1
                s_mask = m9_15 & not_mod45[a45]
                for sup_mask in unique_masks_list:
                    if (sup_mask & s_mask) == sup_mask:
                        placements_covered += 1
                        break

    return {
        "G_size": len(g_maps),
        "coset_preserving_maps": coset_preserving_maps,
        "placements_total": placements_total,
        "placements_covered": placements_covered,
    }


def scalar_s_operator(a: Fraction, delta: Fraction, v_fn) -> Fraction:
    """Evaluate exact scalar one-stage operator S(a, delta; V)."""
    c = Fraction(1, 1) / (Fraction(1, 1) - delta)
    g_val = c * (a - delta) if a > delta else Fraction(0, 1)
    min_a_delta = a if a < delta else delta
    kappa = Fraction(1, 1) / (Fraction(1, 1) - min_a_delta)
    if kappa == c:
        return g_val + v_fn(c)
    v_kap = v_fn(kappa)
    v_c_adj = v_fn(c) - (c - kappa) / c
    return g_val + (v_kap if v_kap > v_c_adj else v_c_adj)


def run_task2(u37: dict, a37: Fraction, k37: Fraction, ts288_set: set) -> dict:
    """Compute exact rational f7(1..6) and beta_1..5 from stage-37 table."""
    queries_reached = set()

    def f37_fn(n: int) -> Fraction:
        queries_reached.add(n)
        if n in u37:
            return u37[n]
        return a37 * n + k37 * (n ** 3)

    a_cur = a37
    k_cur = k37
    f_cur = f37_fn

    for p, delta_p in CAP_DELTAS:
        c_p = Fraction(1, 1) / (Fraction(1, 1) - delta_p)
        a_next = c_p / p + a_cur * (Fraction(1, 1) + c_p / p)
        k_next = k_cur * (Fraction(1, 1) + Fraction(7, 1) * c_p / p)

        def make_stage(prime_val: int, d_val: Fraction, a_env: Fraction, k_env: Fraction, f_prev):
            memo = {}

            def f_stage(n: int) -> Fraction:
                if n in memo:
                    return memo[n]
                v_n = f_prev(n)
                v_2n = f_prev(2 * n)

                def v_fn(rho: Fraction) -> Fraction:
                    w = rho / prime_val
                    return (Fraction(1, 1) - w) * v_n + w * v_2n

                s_val = scalar_s_operator(Fraction(n, prime_val), d_val, v_fn)
                env_val = a_env * n + k_env * (n ** 3)
                res = s_val if s_val < env_val else env_val
                memo[n] = res
                return res

            return f_stage

        f_cur = make_stage(p, delta_p, a_next, k_next, f_cur)
        a_cur = a_next
        k_cur = k_next

    a11 = a_cur
    k11 = k_cur
    f11 = f_cur

    delta_7 = Fraction(1, 3)
    c_7 = Fraction(3, 2)
    j_7 = 16
    s_7 = Fraction(1, 6)
    b_7 = j_7 + 2
    e1 = s_7
    e2 = 2 * (s_7 ** 2) + s_7
    e3 = 6 * (s_7 ** 3) + 6 * (s_7 ** 2) + s_7
    tail_coeff_lin = b_7 + e1
    tail_coeff_cub = (b_7 ** 3) + 3 * (b_7 ** 2) * e1 + 3 * b_7 * e2 + e3
    inv_7_17 = Fraction(1, 7 ** 17)

    a_7 = c_7 / 6 + a11 * (Fraction(1, 1) + c_7 / 6)
    k_7 = k11 * (Fraction(1, 1) + c_7 * Fraction(7 * 49 - 2 * 7 + 1, 216))

    pow_7_inv = [Fraction(6, 7 ** (t + 1)) for t in range(1, j_7 + 1)]

    f7_vals = {}
    for k in range(1, 7):
        f11_vals = [f11(k * (1 + t)) for t in range(j_7 + 1)]
        tail_7 = inv_7_17 * (
            a11 * k * tail_coeff_lin + k11 * (k ** 3) * tail_coeff_cub
        )
        sum_mid = sum(pow_7_inv[t - 1] * f11_vals[t] for t in range(1, j_7 + 1))

        def v7_fn(rho: Fraction, f0=f11_vals[0], sm=sum_mid, tl=tail_7) -> Fraction:
            return (Fraction(1, 1) - rho / 7) * f0 + rho * sm + rho * tl

        s7_val = scalar_s_operator(Fraction(k, 6), delta_7, v7_fn)
        env7_val = a_7 * k + k_7 * (k ** 3)
        f7_vals[k] = s7_val if s7_val < env7_val else env7_val

    betas = {1: f7_vals[2] - f7_vals[1]}
    for t in range(2, 6):
        betas[t] = f7_vals[t + 1] - 2 * f7_vals[t] + f7_vals[t - 1]

    all_queries_in_ts288 = all(q in ts288_set for q in queries_reached)
    max_query = max(queries_reached) if queries_reached else 0
    strictly_increasing = all(f7_vals[k] < f7_vals[k + 1] for k in range(1, 6))
    all_betas_positive = all(betas[t] > 0 for t in range(1, 6))

    return {
        "all_queries_in_ts288": all_queries_in_ts288,
        "max_query": max_query,
        "f7": f7_vals,
        "betas": betas,
        "f7_exact": {str(k): frac_str(f7_vals[k]) for k in range(1, 7)},
        "betas_exact": {str(t): frac_str(betas[t]) for t in range(1, 6)},
        "strictly_increasing": strictly_increasing,
        "all_betas_positive": all_betas_positive,
    }


def evaluate_support_maxima(cells: list, w_num: list) -> tuple:
    """Exhaustive pure-integer evaluation of all 91,125 mod-45 tuples."""
    m_cells = len(cells)
    cell_pos = {x: i for i, x in enumerate(cells)}
    r3 = [x % 3 for x in cells]
    r5 = [x % 5 for x in cells]
    r9 = [x % 9 for x in cells]
    r15 = [x % 15 for x in cells]

    max_num_0 = 0
    max_num = [0, 0, 0, 0, 0]

    for a3 in range(3):
        b3 = [1 + (1 if r3[i] == a3 else 0) for i in range(m_cells)]
        for a5 in range(5):
            b5 = [b3[i] + (1 if r5[i] == a5 else 0) for i in range(m_cells)]
            for a9 in range(9):
                b9 = [b5[i] + (1 if r9[i] == a9 else 0) for i in range(m_cells)]
                for a15 in range(15):
                    k_base = [
                        b9[i] + (1 if r15[i] == a15 else 0) for i in range(m_cells)
                    ]
                    s0 = 0
                    s1 = 0
                    s2 = 0
                    s3 = 0
                    s4 = 0
                    s5 = 0
                    for i in range(m_cells):
                        kb = k_base[i]
                        wi = w_num[i]
                        s0 += wi * kb
                        if kb > 1:
                            s1 += wi * (kb - 1)
                            if kb > 2:
                                s2 += wi * (kb - 2)
                                if kb > 3:
                                    s3 += wi * (kb - 3)
                                    if kb > 4:
                                        s4 += wi * (kb - 4)

                    if s0 > max_num_0:
                        max_num_0 = s0
                    if s1 > max_num[0]:
                        max_num[0] = s1
                    if s2 > max_num[1]:
                        max_num[1] = s2
                    if s3 > max_num[2]:
                        max_num[2] = s3
                    if s4 > max_num[3]:
                        max_num[3] = s4
                    if s5 > max_num[4]:
                        max_num[4] = s5

                    for a45 in range(45):
                        idx = cell_pos.get(a45)
                        if idx is not None:
                            kb = k_base[idx]
                            wj = w_num[idx]
                            v0 = s0 + wj
                            if v0 > max_num_0:
                                max_num_0 = v0
                            v1 = s1 + wj
                            if v1 > max_num[0]:
                                max_num[0] = v1
                            if kb >= 2:
                                v2 = s2 + wj
                                if v2 > max_num[1]:
                                    max_num[1] = v2
                            if kb >= 3:
                                v3 = s3 + wj
                                if v3 > max_num[2]:
                                    max_num[2] = v3
                            if kb >= 4:
                                v4 = s4 + wj
                                if v4 > max_num[3]:
                                    max_num[3] = v4
                            if kb >= 5:
                                v5 = s5 + wj
                                if v5 > max_num[4]:
                                    max_num[4] = v5

    return max_num_0, max_num


def compute_ub_from_max_num(
    f7: dict, betas: dict, max_num: list, w_den: int
) -> Fraction:
    """Compute exact rational f7(1) + sum_{t=1}^5 beta_t * S_w(t)."""
    ub = f7[1]
    for t in range(1, 6):
        ub += betas[t] * Fraction(max_num[t - 1], w_den)
    return ub


def run_task3(parsed_weights: dict, f7: dict, betas: dict) -> tuple:
    """Evaluate all 6 supports exhaustively over 91,125 tuples."""
    task3_out = {}
    sup0_max0 = 0
    sup0_max = []

    for name in SUPPORT_NAMES:
        sup = parsed_weights[name]
        max0, max_num = evaluate_support_maxima(sup["cells"], sup["w_num"])
        ub = compute_ub_from_max_num(f7, betas, max_num, sup["w_den"])
        margin = Fraction(1, 1) - ub
        under_1 = ub < Fraction(1, 1)
        if name == "SUP0":
            sup0_max0 = max0
            sup0_max = max_num
        task3_out[name] = {
            "cells_ok": sup["cells_ok"],
            "weights_strictly_positive": sup["weights_strictly_positive"],
            "sum_ok": sup["sum_ok"],
            "max_num": max_num,
            "ub_exact": frac_str(ub),
            "margin_exact": frac_str(margin),
            "under_1": under_1,
        }

    return task3_out, sup0_max0, sup0_max


def avoids_forbidden_powers(m: int) -> bool:
    """Check m is odd, > 1, and divisible by no element of FORBIDDEN_POWERS."""
    if m <= 1 or m % 2 == 0:
        return False
    for fp in FORBIDDEN_POWERS:
        if m % fp == 0:
            return False
    return True


def crt_two(r1: int, m1: int, r2: int, m2: int) -> int:
    """Solve x = r1 mod m1, x = r2 mod m2 for coprime m1, m2."""
    inv = pow(m1, -1, m2)
    t = ((r2 - r1) * inv) % m2
    return (r1 + m1 * t) % (m1 * m2)


def verify_prop_a1_box(
    sup0_cells: list,
    sup0_w_num: list,
    sup0_w_den: int,
    stage7_classes: list,
    full_108045_check: bool,
) -> bool:
    """Verify Proposition A.1 on Z/45Z x Z/2401Z with delta_7 = 1/3."""
    pos_map = {x: i for i, x in enumerate(sup0_cells)}
    by_e = {1: [], 3: [], 5: [], 9: [], 15: [], 45: []}
    for a_m, m in stage7_classes:
        if not avoids_forbidden_powers(m):
            return False
        rem = m
        e = 1
        for p in (3, 5):
            while rem % p == 0:
                e *= p
                rem //= p
        if not (rem in (7, 49, 343, 2401)):
            return False
        by_e[e].append((a_m % e, a_m % rem, rem))

    if full_108045_check:
        b1_full = bytearray(108045)
        for n in range(108045):
            x = n % 45
            y = n % 2401
            hit = False
            for a_m, m in stage7_classes:
                if (n - a_m) % m == 0:
                    hit = True
                    break
            if hit:
                b1_full[n] = 1
        mu1_b1_num = 0
        mu1_b1_den = 1
        e_g7_num = 0
        e_g7_den = 1
        total_mass = Fraction(0, 1)
        for x in range(45):
            ix = pos_map.get(x)
            mu0_x = Fraction(sup0_w_num[ix], sup0_w_den) if ix is not None else Fraction(0, 1)
            cov_y = [b1_full[crt_two(x, 45, y, 2401)] for y in range(2401)]
            k = sum(cov_y)
            if 3 * k <= 2401:
                cond_den = 2401 - k
                w_in = 0
                w_out = 1
                kap_num = 2401
                kap_den = 2401 - k
            else:
                cond_den = 2 * k * 2401
                w_in = 3 * k - 2401
                w_out = 3 * k
                kap_num = 3
                kap_den = 2

            mass_y = [w_in if c else w_out for c in cov_y]
            if not (sum(mass_y) == cond_den):
                return False
            total_mass += mu0_x * Fraction(sum(mass_y), cond_den)

            b1_fibre = Fraction(k * w_in, cond_den)
            g7_alpha = (
                Fraction(3, 2) * Fraction(3 * k - 2401, 3 * 2401)
                if 3 * k > 2401
                else Fraction(0, 1)
            )
            if not (b1_fibre == g7_alpha):
                return False

            if ix is not None:
                mu1_b1_frac = Fraction(mu1_b1_num, mu1_b1_den) + mu0_x * b1_fibre
                mu1_b1_num, mu1_b1_den = mu1_b1_frac.numerator, mu1_b1_frac.denominator
                e_g7_frac = Fraction(e_g7_num, e_g7_den) + mu0_x * g7_alpha
                e_g7_num, e_g7_den = e_g7_frac.numerator, e_g7_frac.denominator
                for e_pow, pow7 in ((1, 7), (2, 49), (3, 343), (4, 2401)):
                    kap_bound_num = kap_num * (7 ** (4 - e_pow))
                    for r in range(pow7):
                        cm = sum(mass_y[r::pow7])
                        if cm * kap_den > kap_bound_num * cond_den:
                            return False
                        if 2 * pow7 * cm > 3 * cond_den:
                            return False
        if not (total_mass == Fraction(1, 1)):
            return False
        if not (Fraction(mu1_b1_num, mu1_b1_den) == Fraction(e_g7_num, e_g7_den)):
            return False
        return True

    total_b1 = Fraction(0, 1)
    total_g7 = Fraction(0, 1)
    for ix, x in enumerate(sup0_cells):
        cov_y = bytearray(2401)
        for e, cls_list in by_e.items():
            x_rem = x % e
            for a_e, a_u, step in cls_list:
                if x_rem == a_e:
                    cov_y[a_u::step] = b"\x01" * ((2401 - 1 - a_u) // step + 1)

        k = sum(cov_y)
        if 3 * k <= 2401:
            cond_den = 2401 - k
            w_in = 0
            w_out = 1
            kap_num = 2401
            kap_den = 2401 - k
        else:
            cond_den = 2 * k * 2401
            w_in = 3 * k - 2401
            w_out = 3 * k
            kap_num = 3
            kap_den = 2

        if not (k * w_in + (2401 - k) * w_out == cond_den):
            return False

        mass_y = [w_in if c else w_out for c in cov_y]
        for e_pow, pow7 in ((1, 7), (2, 49), (3, 343), (4, 2401)):
            kap_bound_num = kap_num * (7 ** (4 - e_pow))
            for r in range(pow7):
                cm = sum(mass_y[r::pow7])
                if cm * kap_den > kap_bound_num * cond_den:
                    return False
                if 2 * pow7 * cm > 3 * cond_den:
                    return False

        mu0_x = Fraction(sup0_w_num[ix], sup0_w_den)
        total_b1 += mu0_x * Fraction(k * w_in, cond_den)
        g7_val = (
            Fraction(3 * k - 2401, 2 * 2401) if 3 * k > 2401 else Fraction(0, 1)
        )
        total_g7 += mu0_x * g7_val

    return total_b1 == total_g7


def run_task4(parsed_weights: dict, sup0_max0: int, sup0_max: list) -> dict:
    """Execute Task 4.1 - 4.4 physical high-7-power and assumption controls."""
    sup0 = parsed_weights["SUP0"]
    sup0_cells = sup0["cells"]
    sup0_w_num = sup0["w_num"]
    sup0_w_den = sup0["w_den"]

    s_w = {0: Fraction(sup0_max0, sup0_w_den)}
    for t in range(1, 6):
        s_w[t] = Fraction(sup0_max[t - 1], sup0_w_den)
    s_w[6] = Fraction(0, 1)

    # Task 4.1 part A: stacked high-7-exponent family
    pure_classes = [(0, 3), (0, 5), (1, 9), (1, 15), (22, 45)]
    for a_m, m in pure_classes:
        for x in sup0_cells:
            if x % m == a_m:
                raise ValueError("Pure class hits SUP0")

    stacked_u = (343, 2401, 539, 26411)
    divisors_45 = (1, 3, 5, 9, 15, 45)
    stacked_family = list(pure_classes)
    u_to_classes = {}
    for idx_u, u in enumerate(stacked_u):
        target_x0 = 2 if idx_u % 2 == 0 else 4
        cls_u = []
        for e in divisors_45:
            m = u * e
            a_m = crt_two(target_x0 % e, e, 0, u)
            stacked_family.append((a_m, m))
            cls_u.append((a_m, e, m))
        u_to_classes[u] = cls_u

    all_moduli = [m for _, m in stacked_family]
    stacked_ok = (
        len(all_moduli) == len(set(all_moduli))
        and all(avoids_forbidden_powers(m) for m in all_moduli)
    )
    if stacked_ok:
        for u in stacked_u:
            z_u = []
            for x in sup0_cells:
                cnt = 0
                for a_m, e, _ in u_to_classes[u]:
                    if (x - a_m) % e == 0:
                        cnt += 1
                z_u.append(cnt)
            for t in range(7):
                lhs = Fraction(
                    sum(sup0_w_num[i] * max(z_u[i] - t, 0) for i in range(len(sup0_cells))),
                    sup0_w_den,
                )
                if lhs > s_w[t]:
                    stacked_ok = False
                    break
            if not stacked_ok:
                break

    # Task 4.1 part B: Proposition A.1 across Z/45Z x Z/2401Z
    det_boxes = [
        [(0, 7), (1, 21), (2, 35), (3, 63), (4, 105), (5, 315)],
        [(crt_two(2 % e, e, 0, u), u * e) for u in (7, 49, 343, 2401) for e in divisors_45],
        [(crt_two(4 % e, e, e % u, u), u * e) for u in (49, 2401) for e in divisors_45],
    ]
    box_ok = True
    for det_cls in det_boxes:
        if not verify_prop_a1_box(sup0_cells, sup0_w_num, sup0_w_den, det_cls, True):
            box_ok = False
            break

    if box_ok:
        stage7_pool = [u * e for u in (7, 49, 343, 2401) for e in divisors_45]
        rng_state = 20261206050541
        for fam_idx in range(250):
            rng_state = (rng_state * 6364136223846793005 + 1442695040888963407) & (
                (1 << 64) - 1
            )
            num_pick = 4 + ((rng_state >> 32) % 15)
            chosen = []
            avail = list(stage7_pool)
            for step in range(num_pick):
                rng_state = (rng_state * 6364136223846793005 + 1442695040888963407) & (
                    (1 << 64) - 1
                )
                pick_i = (rng_state >> 32) % len(avail)
                m = avail.pop(pick_i)
                rng_state = (rng_state * 6364136223846793005 + 1442695040888963407) & (
                    (1 << 64) - 1
                )
                a_m = (rng_state >> 32) % m
                chosen.append((a_m, m))
            if not verify_prop_a1_box(sup0_cells, sup0_w_num, sup0_w_den, chosen, False):
                box_ok = False
                break

    # Task 4.2: repeated modulus 11 control
    rep11_classes = [(r, 11) for r in range(7)]
    z11_vals = [
        sum(1 for r, _ in rep11_classes if (x - r) % 1 == 0) for x in sup0_cells
    ]
    z11_uniform = z11_vals[0] if len(set(z11_vals)) == 1 else -1
    e_rep11 = Fraction(
        sum(sup0_w_num[i] * max(z11_vals[i] - 6, 0) for i in range(len(sup0_cells))),
        sup0_w_den,
    )
    if not (z11_uniform == 7 and e_rep11 == Fraction(1, 1) and s_w[6] == Fraction(0, 1)):
        raise ValueError("Task 4.2 control invariant failed")

    # Task 4.3: even distinct covering on Z/12Z
    even_cov = [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]
    even_moduli = [m for _, m in even_cov]
    if not (len(even_moduli) == len(set(even_moduli))):
        raise ValueError("Even covering moduli not distinct")
    for m in even_moduli:
        for fp in FORBIDDEN_POWERS:
            if m % fp == 0:
                raise ValueError("Even covering hits forbidden odd power")
    uncovered_12 = 0
    for n in range(12):
        if not any((n - a) % m == 0 for a, m in even_cov):
            uncovered_12 += 1

    # Task 4.4: mixed-prime residual-word regression 7^i * 11 (i = 1..4)
    mixed_classes = [(crt_two(0, 7 ** i, i, 11), (7 ** i) * 11) for i in range(1, 5)]
    mixed_moduli = [m for _, m in mixed_classes]
    mixed_ok = (
        len(mixed_moduli) == len(set(mixed_moduli))
        and all(avoids_forbidden_powers(m) for m in mixed_moduli)
    )
    y7_prefix = 0  # mod 2401
    covered_mod11 = set()
    z11_prop_a5 = 0
    z11_broken_two_part = 0
    for a_m, m in mixed_classes:
        q7 = 1
        tmp = m
        while tmp % 7 == 0:
            q7 *= 7
            tmp //= 7
        if y7_prefix % q7 == a_m % q7:
            covered_mod11.add(a_m % 11)
            z11_prop_a5 += 1
        if m == 11:
            z11_broken_two_part += 1
    alpha_11 = Fraction(len(covered_mod11), 11)
    delta_11 = Fraction(3, 11)
    c_11 = Fraction(1, 1) / (Fraction(1, 1) - delta_11)
    g_11 = c_11 * (alpha_11 - delta_11)
    reg_ok = (
        mixed_ok
        and alpha_11 == Fraction(4, 11)
        and g_11 == Fraction(1, 8)
        and z11_prop_a5 == 4
        and z11_broken_two_part == 0
    )

    return {
        "task4_1_stacked_ok": stacked_ok,
        "task4_1_box_ok": box_ok,
        "task4_2_repeated11_z11": z11_uniform,
        "task4_3_even12_uncovered": uncovered_12,
        "task4_4_7pow_11_regression_ok": reg_ok,
    }


def run_mutation_controls(
    schedule_data: dict,
    weights_raw: dict,
    suffix_primes: list,
    task0_res: dict,
    sup0_max: list,
) -> dict:
    """Run scaling, weight-perturbation, and schedule-corruption mutation controls."""
    u37_2x = {n: 2 * val for n, val in task0_res["u37"].items()}
    a37_2x = 2 * task0_res["A37"]
    k37_2x = 2 * task0_res["K37"]
    ts288_set = set(task0_res["ts288"])
    t2_2x = run_task2(u37_2x, a37_2x, k37_2x, ts288_set)
    ub_2x = compute_ub_from_max_num(t2_2x["f7"], t2_2x["betas"], sup0_max, W_DEN)
    exceeds_1 = ub_2x > Fraction(1, 1)

    perturbed_weights = {
        "schema": weights_raw["schema"],
        "mod": weights_raw["mod"],
        "supports": {
            name: {
                "cells": list(weights_raw["supports"][name]["cells"]),
                "w_den": weights_raw["supports"][name]["w_den"],
                "w_num": list(weights_raw["supports"][name]["w_num"]),
            }
            for name in SUPPORT_NAMES
        },
    }
    perturbed_weights["supports"]["SUP0"]["w_num"][0] += 1
    perturbed_w_sum_rejected = False
    try:
        validate_weights_data(perturbed_weights)
    except ValueError:
        perturbed_w_sum_rejected = True

    corrupted_schedule = {
        "a": dict(schedule_data["a"]),
    }
    corrupted_schedule["a"]["37"] = (37 - 1) // 2
    corrupted_schedule_rejected = False
    try:
        validate_schedule_data(corrupted_schedule, suffix_primes)
    except ValueError:
        corrupted_schedule_rejected = True

    return {
        "scaled_u37_2x_sup0_ub_exact": frac_str(ub_2x),
        "scaled_u37_2x_exceeds_1": exceeds_1,
        "perturbed_w_sum_rejected": perturbed_w_sum_rejected,
        "corrupted_schedule_rejected": corrupted_schedule_rejected,
    }


def run_self_test() -> int:
    """Fast smoke test verifying core exact helpers, JSON guards, and geometry."""
    for bad_json in (
        '{"x": 1.5}',
        '{"x": NaN}',
        '{"x": Infinity}',
        '{"x": 1, "x": 2}',
    ):
        rejected = False
        try:
            strict_json_loads(bad_json)
        except ValueError:
            rejected = True
        if not rejected:
            raise AssertionError(f"Failed to reject bad JSON: {bad_json}")

    if not (ceil_div(7, 3) == 3 and ceil_div(-5, 3) == -1 and ceil_div(0, 5) == 0):
        raise AssertionError("ceil_div check failed")
    if not (len(sieve_primes(1000)) == 168):
        raise AssertionError("sieve_primes(1000) check failed")
    ts288 = build_ts288()
    if not (len(ts288) == 7120 and ts288[-1] <= H_CUTOFF):
        raise AssertionError("TS_288 check failed")
    geom = run_task1_geometry()
    if not (
        geom["G_size"] == 1728
        and geom["coset_preserving_maps"] == 1728
        and geom["placements_total"] == 6075
        and geom["placements_covered"] == 6075
    ):
        raise AssertionError(f"Geometry smoke test failed: {geom}")
    print("SELF_TEST_OK")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Blind Arm 2 exact-arithmetic evaluator for ZERO-7K (v4)"
    )
    parser.add_argument("--schedule", type=Path, help="Path to schedule.json")
    parser.add_argument("--weights", type=Path, help="Path to weights_only_zero7k.json")
    parser.add_argument("--out", type=Path, help="Path to output JSON")
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run fast smoke self-test and exit",
    )
    args = parser.parse_args()

    if args.self_test:
        return run_self_test()

    if args.schedule is None or args.weights is None or args.out is None:
        parser.error("--schedule, --weights, and --out are required")

    t_start = time.monotonic()

    primes = sieve_primes(N_MID)
    suffix_primes = [p for p in primes if 37 <= p <= 99991]
    middle_primes = [q for q in primes if P_STAR < q <= N_MID]

    schedule_data, schedule_sha256, schedule_all_valid = load_schedule(
        args.schedule, suffix_primes
    )
    weights_raw, parsed_weights, weights_sha256 = load_weights(args.weights)

    t0_res = run_task0(schedule_data, primes, suffix_primes, middle_primes)
    t1_res = run_task1_geometry()
    t2_res = run_task2(
        t0_res["u37"], t0_res["A37"], t0_res["K37"], set(t0_res["ts288"])
    )
    t3_out, sup0_max0, sup0_max = run_task3(
        parsed_weights, t2_res["f7"], t2_res["betas"]
    )
    t4_out = run_task4(parsed_weights, sup0_max0, sup0_max)
    mut_out = run_mutation_controls(
        schedule_data, weights_raw, suffix_primes, t0_res, sup0_max
    )

    elapsed = round(time.monotonic() - t_start, 3)

    output = {
        "schema": "zero7k_blind_eval_v1",
        "arm": "blind_arm2_gemini",
        "input_digests": {
            "schedule_sha256": schedule_sha256,
            "weights_sha256": weights_sha256,
        },
        "task0": {
            "pi_1e5": t0_res["pi_1e5"],
            "pi_1e7": t0_res["pi_1e7"],
            "middle_count": t0_res["middle_count"],
            "suffix_count": t0_res["suffix_count"],
            "schedule_all_valid": schedule_all_valid,
            "g_after_int": t0_res["g_after_int"],
            "k_top_int": t0_res["k_top_int"],
            "ts288_len": t0_res["ts288_len"],
            "A37_exact": frac_str(t0_res["A37"]),
            "K37_exact": frac_str(t0_res["K37"]),
            "u37_table_digest": t0_res["u37_table_digest"],
        },
        "task1_geometry": t1_res,
        "task2": {
            "all_queries_in_ts288": t2_res["all_queries_in_ts288"],
            "max_query": t2_res["max_query"],
            "f7_exact": t2_res["f7_exact"],
            "betas_exact": t2_res["betas_exact"],
            "strictly_increasing": t2_res["strictly_increasing"],
            "all_betas_positive": t2_res["all_betas_positive"],
        },
        "task3_supports": t3_out,
        "task4_controls": t4_out,
        "mutation_controls": mut_out,
        "elapsed_seconds": elapsed,
    }

    out_text = json.dumps(output, indent=2)
    if chr(33) in out_text:
        raise ValueError("Exclamation mark detected in output JSON")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(out_text + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
