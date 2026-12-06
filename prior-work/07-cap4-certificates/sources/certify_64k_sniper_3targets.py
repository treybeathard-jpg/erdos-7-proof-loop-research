"""Focused 64k sniper pass (PREFIX = 64_000, LIMIT = 300_000, 100% ZERO-FLOAT Fraction)
on the 3 razor-thin 32k near-misses (#531):
  1. ((4,), (1,1,1,1), (1,1,1,1), (1,1,1,1)) + p in [23, 31] balanced  -> shrinks >= 2 clustering primes S8 -> S7 = {11..31}
  2. ((1,1,1,1), (3,1), (4,), ord19)                                   -> proves 121=(1,1,1,1) => 169=(4,) unconditionally
  3. ((1,1,1,1), (4,), (4,), ord19) + p in {23, 29} balanced           -> shrinks {11, 23, 29, 31} -> 3 primes {11, 23, 29}
Uses exact zero-rho-inflation 64k -> 300k custom scalar suffix and asserts all 4 monotonicity checks on every kill."""

from fractions import Fraction as F
import hashlib
import json
from math import ceil, lcm
from pathlib import Path
import runpy
import sys
import time

sys.path.insert(0, r"C:\Users\researcher\.gemini\antigravity-cli\brain\8ca7f15a-3763-41ef-9194-38a957e69db4\scratch")
import certify_16k_two_cluster_primes as c16

UNIT = c16.UNIT
UNIT24 = c16.UNIT24
PREFIX = 64_000
LIMIT = 300_000

CORE_PATH = c16.CORE_PATH
SCHEDULE_PATH = c16.SCHEDULE_PATH
HELPERS_PATH = c16.HELPERS_PATH
HOSTED_RB_PATH = c16.HOSTED_RB_PATH


def exact_scalar_suffix_64k(primes_all, stage_params_map, p11_ug):
    """Exact 64k -> 300k scalar suffix + analytic tail (identical to c16.exact_scalar_suffix_custom with PREFIX=64_000)."""
    f11, g11 = p11_ug
    stages = [(p, *stage_params_map[p]) for p in primes_all if p >= 13]
    thresholds = {p: 1 + d_p / (4 * (u_p + g_p / (p * (p - 1)))) for p, d_p, u_p, g_p in stages}
    boundary = max(thresholds.values())
    seed = {1: 1 - f11, 2: f11 - g11 / 121}
    seed.update({d: g11 * F(10, 11**d) for d in range(3, 21)})
    states = {n for n in seed if n < boundary}
    for factor in (2, 3, 5, 7):
        expanded = set()
        for n in states:
            while n < boundary:
                expanded.add(n)
                n *= factor
        states = expanded
    grid = sorted(states)
    index = {n: i for i, n in enumerate(grid)}
    moves = [[index[n * d] for n in grid if n * d < boundary] for d in range(2, 9)]
    masses = [ceil(seed.get(n, F(0)) * UNIT) for n in grid]
    omitted = ceil((1 - sum(seed.values())) * UNIT)
    mean = ceil((1 + f11 + g11 / 110) * UNIT)
    third = ceil(c16.cube_val(11, f11, g11) * UNIT)
    charge = 0
    for p, delta, f, g in stages:
        W = f + g / (p * (p - 1))
        c = 1 / (1 - delta)
        w, d = W.as_integer_ratio()
        a, b = delta.as_integer_ratio()
        if p > PREFIX:
            threshold = 4 * w * b + d * a
            put = threshold * omitted
            for n, mass in zip(grid, masses):
                if 4 * w * b * n >= threshold:
                    break
                put += (threshold - 4 * w * b * n) * mass
            charge += ceil(F(4 * w * b * mean - threshold * UNIT + put, d * (b - a)))
        law = [1 - c * f, c * (f - g / (p * p)), *(c * g * F(p - 1, p**k) for k in range(3, 9))]
        assert min(law) >= 0
        omitted += ceil((1 - sum(law)) * UNIT)
        radix = lcm(*(x.denominator for x in law))
        weights = [int(radix * x) for x in law]
        new = [weights[0] * m for m in masses]
        for k, targets in enumerate(moves, 1):
            for m, i in zip(masses, targets):
                new[i] += weights[k] * m
        masses = [-(-m // radix) for m in new]
        mean = ceil(mean * (1 + c * W))
        third = ceil(third * (1 + c * (c16.cube_val(p, f, g) - 1)))
    rank = len(primes_all) - 1
    ell = 8
    while 11 ** (ell + 1) < rank * 4 ** (ell + 1):
        ell += 1
    assert 11**ell < rank * 4**ell
    assert 14 * (LIMIT + 1) ** 2 < 15 * (LIMIT - 4) * LIMIT
    coefficient = F(2048, 27) * F(LIMIT, LIMIT - 4) ** 3 / (rank**2 * ell**2 * (2 * ell - 12))
    return F(charge, UNIT), F(ceil(third * coefficient), UNIT)


def mask_4edge(w_a, p_a, w_b, p_b):
    if w_a is not None and w_b is not None:
        return c16.exact_4edge_mask_wf_vs_wf(w_a, w_b)
    if w_a is not None:
        return c16.exact_4edge_mask_wf_vs_ord(w_a, p_b, 4)
    if w_b is not None:
        return c16.exact_4edge_mask_wf_vs_ord(w_b, p_a, 4)
    return c16.exact_4edge_mask_ord_vs_ord(p_a, 4, p_b, 4)


def main():
    t0 = time.perf_counter()
    schedule = json.loads(SCHEDULE_PATH.read_text(encoding="utf-8"))
    core = runpy.run_path(str(CORE_PATH))
    helpers = runpy.run_path(str(HELPERS_PATH))
    hrb = runpy.run_path(str(HOSTED_RB_PATH))
    stage_fn, pos_fn, ceil_fn = hrb["stage"], hrb["positive"], hrb["ceil"]

    primes_all = [p for p in core["primes_through"](LIMIT) if p >= 11]
    primes_64k_ge19 = [p for p in primes_all if 19 <= p <= PREFIX]
    primes_19_31 = [p for p in primes_64k_ge19 if p <= 31]
    primes_gt31 = [p for p in primes_64k_ge19 if p > 31]
    primes_19_31_rev = list(reversed(primes_19_31))
    base_deltas = {p: F(schedule["stages"].get(str(p), schedule["default"])) for p in primes_all if p >= 13}

    # Verify closed-form balanced (1,1,1,1) params at p in {19, 23, 29, 31}
    for p in primes_19_31:
        u_b, g_b = c16.balanced_p_params_closed_form(p, 4)
        g_chk, _ = c16.exact_global_dhi_gamma_and_min_w(p, 4, (1, 1, 1, 1), u_b)
        assert g_b == g_chk
        assert F(p - 1, p * (p - 4)) < u_b and F(p - 1, p - 4) < g_b

    stages_gt31 = [(p, base_deltas[p]) for p in primes_gt31]
    baselines_gt31 = c16.compute_lower_baselines_ord(core, stages_gt31)
    late_gt31 = helpers["capture_tables"](core["centered_backward"], stages_gt31)
    print(f"64k ordinary tail p > 31 ({len(primes_gt31)} primes) done in {time.perf_counter()-t0:.1f}s", flush=True)

    # Exact (11, 13, 17) parameters
    u11_ord, g11_ord = F(5, 33), F(5, 3)
    u13_ord, g13_ord = F(3, 26), F(3, 2)
    u17_ord, g17_ord = F(4, 51), F(4, 3)

    u11_bal = F(166, 1155)
    g11_bal, w11_bal = c16.exact_global_dhi_gamma_and_min_w(11, 4, (1, 1, 1, 1), u11_bal)
    u13_bal = F(29, 260)
    g13_bal, w13_bal = c16.exact_global_dhi_gamma_and_min_w(13, 4, (1, 1, 1, 1), u13_bal)
    u13_31 = F(133, 1170)
    g13_31, w13_31 = c16.exact_global_dhi_gamma_and_min_w(13, 4, (3, 1), u13_31)
    u17_bal = F(1021, 13260)
    g17_bal, w17_bal = c16.exact_global_dhi_gamma_and_min_w(17, 4, (1, 1, 1, 1), u17_bal)

    targets = [
        (
            "T1_S7_two_clusters",
            "((4,), (1,1,1,1), (1,1,1,1), (1,1,1,1)) + p in [23,31] balanced",
            (u11_ord, g11_ord, None),
            (u13_bal, g13_bal, w13_bal),
            (u17_bal, g17_bal, w17_bal),
            {19, 23, 29, 31},
        ),
        (
            "T2_121bal_forces_169_4",
            "((1,1,1,1), (3,1), (4,), ord19)",
            (u11_bal, g11_bal, w11_bal),
            (u13_31, g13_31, w13_31),
            (u17_ord, g17_ord, None),
            set(),
        ),
        (
            "T3_three_prime_11_23_29",
            "((1,1,1,1), (4,), (4,), ord19) + p in {23,29} balanced",
            (u11_bal, g11_bal, w11_bal),
            (u13_ord, g13_ord, None),
            (u17_ord, g17_ord, None),
            {23, 29},
        ),
    ]

    print("\n=== 64k Exact Zero-Float Sniper Pass (3 Targets) ===", flush=True)
    results = {}
    for key, desc, p11_p, p13_p, p17_p, bal_set in targets:
        u11, g11, w11 = p11_p
        u13, g13, w13 = p13_p
        u17, g17, w17 = p17_p

        smap = {}
        for p in primes_all:
            if p < 13:
                continue
            d0 = base_deltas[p]
            if p in bal_set:
                u_p, g_p = c16.balanced_p_params_closed_form(p, 4)
                W_p = u_p + g_p / (p * (p - 1))
                d_p = min(d0, d0 * (p - 5) * W_p)
                smap[p] = (d_p, u_p, g_p)
            else:
                g_p = F(p - 1, p - 5)
                u_p = g_p / p
                smap[p] = (d0, u_p, g_p)

        st = late_gt31
        bl = dict(baselines_gt31)
        for p in primes_19_31_rev:
            d_p, u_p, g_p = smap[p]
            st, beta_p = stage_fn(st, p, d_p, u_p, g_p)
            bl[p] = 1 - beta_p
        late_19 = st
        beta_17 = 1 - F(max(0, min(UNIT, late_19["low"][1])), UNIT)
        S = {d_a: c16.forward_kappa_min_custom(primes_64k_ge19, smap, bl, d_a) for d_a in (2, 3, 4, 5)}

        # Exact zero-rho-inflation 64k -> 300k custom scalar suffix
        smap_ex = dict(smap)
        smap_ex[13] = (F(0), u13, g13)
        smap_ex[17] = (F(0), u17, g17)
        fin_ex, ana_ex = exact_scalar_suffix_64k(primes_all, smap_ex, (u11, g11))

        st17 = stage_fn(late_19, 17, F(0), u17, g17)[0]
        st13 = stage_fn(st17, 13, F(0), u13, g13)[0]
        t, s, a = st13["upper"], st13["high_slope"], st13["high_intercept"]
        pref = F(ceil_fn((1 - u11) * t[1] + pos_fn(t, s, a, 1, 11, u11, g11)), UNIT)
        u_roll = pref + fin_ex + ana_ex

        slot17 = beta_17 * (u17 - g17 / 289)
        w_187 = u11 * slot17
        w_221 = u13 * slot17
        m187 = mask_4edge(w11, 11, w17, 17)
        m221 = mask_4edge(w13, 13, w17, 17)
        p11_wf = c16.wf_anchor_probs_5state(11, u11, g11)
        p13_wf = c16.wf_anchor_probs_5state(13, u13, g13)
        sav11 = m221 * sum(p11_wf[d] * S[d] for d in p11_wf)
        sav13 = m187 * sum(p13_wf[d] * S[d] for d in p13_wf)
        b44 = u_roll - (sav11 + sav13)
        b43 = u_roll - (w_221 + sav13)
        b34 = u_roll - (w_187 + sav11)
        b33 = u_roll - (w_187 + w_221)
        u_eff = max(b44, b43, b34, b33)

        mono_ok = False
        if u_eff < 1:
            g11_44 = [F(st13["upper"][d], UNIT) - (F(0) if d == 1 else m221 * S[d]) for d in range(1, 6)]
            g11_le34 = [F(st13["upper"][d], UNIT) - (F(0) if d == 1 else slot17 + m221 * S[d]) for d in range(1, 6)]
            g13_44 = [F(st17["upper"][d], UNIT) - (F(0) if d == 1 else m187 * S[d]) for d in range(1, 6)]
            g13_4le3 = [F(st17["upper"][d], UNIT) - (F(0) if d == 1 else slot17 + m187 * S[d]) for d in range(1, 6)]
            assert all(g11_44[i] <= g11_44[i + 1] for i in range(4))
            assert all(g11_le34[i] <= g11_le34[i + 1] for i in range(4))
            assert all(g13_44[i] <= g13_44[i + 1] for i in range(4))
            assert all(g13_4le3[i] <= g13_4le3[i + 1] for i in range(4))
            mono_ok = True

        tag = f"KILL!! (mono_ok={mono_ok})" if u_eff < 1 else f"open (gap +{float(u_eff - 1):.9f})"
        print(
            f"  {key:24s} | {desc}\n"
            f"    roll={float(u_roll):.6f} | 44:{float(b44):.6f} 43:{float(b43):.6f} 34:{float(b34):.6f} 33:{float(b33):.6f} -> EFF={float(u_eff):.9f} ({tag})",
            flush=True,
        )
        results[key] = {
            "description": desc,
            "balanced_primes_ge19": sorted(bal_set),
            "u_roll_exact": str(u_roll),
            "u_roll_float": float(u_roll),
            "b44_float": float(b44),
            "b43_float": float(b43),
            "b34_float": float(b34),
            "b33_float": float(b33),
            "u_eff_exact": str(u_eff),
            "u_eff_float": float(u_eff),
            "killed": u_eff < 1,
            "mono_ok": mono_ok,
        }

    out_path = Path(__file__).with_name("certify_64k_sniper_3targets_receipt.json")
    script_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    receipt = {
        "script_path": str(Path(__file__).resolve()),
        "script_sha256": script_sha,
        "prefix": PREFIX,
        "limit": LIMIT,
        "results": results,
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
    }
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    out_sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"\nelapsed = {time.perf_counter() - t0:.2f}s", flush=True)
    print(f"script_sha256 = {script_sha}", flush=True)
    print(f"receipt_path = {out_path}", flush=True)
    print(f"receipt_sha256 = {out_sha}", flush=True)


if __name__ == "__main__":
    main()
