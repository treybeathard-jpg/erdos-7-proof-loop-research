"""Part 2 (#516): 100% ZERO-FLOAT exact-rational 32k certification of the Unconditional >= 3-Cluster Theorem
for P_max in {23, 29, 31} (shrinking S8 = {11..37} down to 5, 6, or 7 primes!).
Tests ALL 81 profiles in {(1,1,1,1), (2,1,1), (2,2)}^4 (via the exact p=19 universal no-3-cluster envelope
covering all 3 p=19 states, x 27 triples for (11, 13, 17)) with exact 32k->300k custom suffix on all near-1
profiles and asserts mono_ok = True on every killed profile."""

from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import ceil, lcm
from pathlib import Path
import runpy
import sys
import time

sys.path.insert(0, r"C:\Users\researcher\.gemini\antigravity-cli\brain\8ca7f15a-3763-41ef-9194-38a957e69db4\scratch")
import certify_16k_no3cluster_theorem as cno3

UNIT = cno3.UNIT
UNIT24 = cno3.UNIT24
PREFIX = 32_000
LIMIT = 300_000
NO3_PARTS = cno3.NO3_PARTS

CORE_PATH = cno3.CORE_PATH
SCHEDULE_PATH = cno3.SCHEDULE_PATH
HELPERS_PATH = cno3.HELPERS_PATH
HOSTED_RB_PATH = cno3.HOSTED_RB_PATH


def exact_scalar_suffix_32k(primes_all, stage_params_map, p11_ug):
    """Exact 32k -> 300k scalar suffix + analytic tail (identical to cno3.exact_scalar_suffix_custom with PREFIX=32_000)."""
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
    third = ceil(cno3.cube_val(11, f11, g11) * UNIT)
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
        third = ceil(third * (1 + c * (cno3.cube_val(p, f, g) - 1)))
    rank = len(primes_all) - 1
    ell = 8
    while 11 ** (ell + 1) < rank * 4 ** (ell + 1):
        ell += 1
    assert 11**ell < rank * 4**ell
    assert 14 * (LIMIT + 1) ** 2 < 15 * (LIMIT - 4) * LIMIT
    coefficient = F(2048, 27) * F(LIMIT, LIMIT - 4) ** 3 / (rank**2 * ell**2 * (2 * ell - 12))
    return F(charge, UNIT), F(ceil(third * coefficient), UNIT)


def main():
    t0 = time.perf_counter()
    schedule = json.loads(SCHEDULE_PATH.read_text(encoding="utf-8"))
    core = runpy.run_path(str(CORE_PATH))
    helpers = runpy.run_path(str(HELPERS_PATH))
    hrb = runpy.run_path(str(HOSTED_RB_PATH))
    stage_fn, pos_fn, ceil_fn = hrb["stage"], hrb["positive"], hrb["ceil"]

    primes_all = [p for p in core["primes_through"](LIMIT) if p >= 11]
    primes_32k_ge19 = [p for p in primes_all if 19 <= p <= PREFIX]
    primes_23_31 = [p for p in primes_32k_ge19 if 23 <= p <= 31]
    primes_gt31 = [p for p in primes_32k_ge19 if p > 31]
    primes_23_31_rev = list(reversed(primes_23_31))
    base_deltas = {p: F(schedule["stages"].get(str(p), schedule["default"])) for p in primes_all if p >= 13}

    # Verify universal no-3-cluster envelope for p in {19, 23, 29, 31}
    for p in [19] + primes_23_31:
        u_env, g_env = cno3.no3_envelope_params(p, 4)
        for part in NO3_PARTS:
            g_chk, _ = cno3.exact_global_dhi_gamma_and_min_w(p, 4, part, u_env)
            assert g_chk <= g_env
        assert F(p - 1, p * (p - 4)) < u_env and F(p - 1, p - 4) < g_env

    stages_gt31 = [(p, base_deltas[p]) for p in primes_gt31]
    baselines_gt31 = cno3.compute_lower_baselines_ord(core, stages_gt31)
    late_gt31 = helpers["capture_tables"](core["centered_backward"], stages_gt31)
    print(f"32k ordinary tail p > 31 done in {time.perf_counter()-t0:.1f}s", flush=True)

    u11_0, g11_0 = F(5, 33), F(5, 3)
    u13_0, g13_0 = F(3, 26), F(3, 2)
    u17_0, g17_0 = F(4, 51), F(4, 3)
    c11_0, c13_0, c17_0 = cno3.cube_val(11, u11_0, g11_0), cno3.cube_val(13, u13_0, g13_0), cno3.cube_val(17, u17_0, g17_0)

    u_choices = {
        11: {(1, 1, 1, 1): F(166, 1155), (2, 1, 1): F(337, 2310), (2, 2): F(166, 1155)},
        13: {(1, 1, 1, 1): F(29, 260), (2, 1, 1): F(527, 4680), (2, 2): F(29, 260)},
        17: {(1, 1, 1, 1): F(1021, 13260), (2, 1, 1): F(171, 2210), (2, 2): F(1021, 13260)},
    }
    params = {p: {} for p in (11, 13, 17)}
    for p in (11, 13, 17):
        for part in NO3_PARTS:
            u1 = u_choices[p][part]
            g, w_lb = cno3.exact_global_dhi_gamma_and_min_w(p, 4, part, u1)
            params[p][part] = (u1, g, w_lb)

    u19_env, g19_env = cno3.no3_envelope_params(19, 4)
    W19_env = u19_env + g19_env / (19 * 18)
    d19_env = min(F(2, 7), 4 * W19_env)

    print("\n=== Exact 32k certification of ALL 81 profiles in {(1,1,1,1),(2,1,1),(2,2)}^4 + p in [23, P_max] no-3-cluster ===", flush=True)
    results = {}
    for pmax in (23, 29, 31):
        smap = {}
        for p in primes_all:
            if p < 13:
                continue
            d0 = base_deltas[p]
            if p == 19:
                smap[p] = (d19_env, u19_env, g19_env)
            elif 23 <= p <= pmax:
                u_p, g_p = cno3.no3_envelope_params(p, 4)
                W_p = u_p + g_p / (p * (p - 1))
                d_p = min(d0, d0 * (p - 5) * W_p)
                smap[p] = (d_p, u_p, g_p)
            else:
                g_p = F(p - 1, p - 5)
                u_p = g_p / p
                smap[p] = (d0, u_p, g_p)

        st = late_gt31
        bl = dict(baselines_gt31)
        for p in primes_23_31_rev:
            d_p, u_p, g_p = smap[p]
            st, beta_p = stage_fn(st, p, d_p, u_p, g_p)
            bl[p] = 1 - beta_p
        late_19, beta19 = stage_fn(st, 19, d19_env, u19_env, g19_env)
        bl[19] = 1 - beta19
        beta_17 = 1 - F(max(0, min(UNIT, late_19["low"][1])), UNIT)
        S = {d_a: cno3.forward_kappa_min_custom(primes_32k_ge19, smap, bl, d_a) for d_a in (2, 3, 4, 5)}
        fin_base, ana_base = exact_scalar_suffix_32k(primes_all, smap, (u11_0, g11_0))

        st17_cache = {p17: stage_fn(late_19, 17, F(0), params[17][p17][0], params[17][p17][1])[0] for p17 in NO3_PARTS}
        st13_cache = {
            (p13, p17): stage_fn(st17_cache[p17], 13, F(0), params[13][p13][0], params[13][p13][1])[0]
            for p13, p17 in product(NO3_PARTS, repeat=2)
        }

        worst_eff = F(0)
        worst_trip = None
        killed_27 = 0
        mono_27 = 0
        exact_calls = 0
        open_list = []
        for p11, p13, p17 in product(NO3_PARTS, repeat=3):
            u11, g11, w11 = params[11][p11]
            u13, g13, w13 = params[13][p13]
            u17, g17, w17 = params[17][p17]
            st17 = st17_cache[p17]
            st13 = st13_cache[(p13, p17)]
            t, s, a = st13["upper"], st13["high_slope"], st13["high_intercept"]
            pref = F(ceil_fn((1 - u11) * t[1] + pos_fn(t, s, a, 1, 11, u11, g11)), UNIT)
            rho = (
                cno3.pointwise_rho(11, u11, g11, u11_0, g11_0)
                * cno3.pointwise_rho(13, u13, g13, u13_0, g13_0)
                * cno3.pointwise_rho(17, u17, g17, u17_0, g17_0)
            )
            cr = (cno3.cube_val(11, u11, g11) / c11_0) * (cno3.cube_val(13, u13, g13) / c13_0) * (cno3.cube_val(17, u17, g17) / c17_0)
            u_roll = pref + fin_base * rho + ana_base * cr

            slot17 = beta_17 * (u17 - g17 / 289)
            w_187 = u11 * slot17
            w_221 = u13 * slot17
            m187 = cno3.exact_4edge_mask_wf_vs_wf(w11, w17)
            m221 = cno3.exact_4edge_mask_wf_vs_wf(w13, w17)
            p11_wf = cno3.wf_anchor_probs_5state(11, u11, g11)
            p13_wf = cno3.wf_anchor_probs_5state(13, u13, g13)
            sav11 = m221 * sum(p11_wf[d] * S[d] for d in p11_wf)
            sav13 = m187 * sum(p13_wf[d] * S[d] for d in p13_wf)
            b44 = u_roll - (sav11 + sav13)
            b43 = u_roll - (w_221 + sav13)
            b34 = u_roll - (w_187 + sav11)
            b33 = u_roll - (w_187 + w_221)
            u_eff = max(b44, b43, b34, b33)
            if u_eff >= 1:
                smap_ex = dict(smap)
                smap_ex[13] = (F(0), u13, g13)
                smap_ex[17] = (F(0), u17, g17)
                fin_ex, ana_ex = exact_scalar_suffix_32k(primes_all, smap_ex, (u11, g11))
                exact_calls += 1
                u_roll = pref + fin_ex + ana_ex
                b44 = u_roll - (sav11 + sav13)
                b43 = u_roll - (w_221 + sav13)
                b34 = u_roll - (w_187 + sav11)
                b33 = u_roll - (w_187 + w_221)
                u_eff = max(b44, b43, b34, b33)

            if u_eff > worst_eff:
                worst_eff = u_eff
                worst_trip = (p11, p13, p17)
            if u_eff < 1:
                g11_44 = [F(st13["upper"][d], UNIT) - (F(0) if d == 1 else m221 * S[d]) for d in range(1, 6)]
                g11_le34 = [F(st13["upper"][d], UNIT) - (F(0) if d == 1 else slot17 + m221 * S[d]) for d in range(1, 6)]
                g13_44 = [F(st17["upper"][d], UNIT) - (F(0) if d == 1 else m187 * S[d]) for d in range(1, 6)]
                g13_4le3 = [F(st17["upper"][d], UNIT) - (F(0) if d == 1 else slot17 + m187 * S[d]) for d in range(1, 6)]
                assert all(g11_44[i] <= g11_44[i + 1] for i in range(4))
                assert all(g11_le34[i] <= g11_le34[i + 1] for i in range(4))
                assert all(g13_44[i] <= g13_44[i + 1] for i in range(4))
                assert all(g13_4le3[i] <= g13_4le3[i + 1] for i in range(4))
                killed_27 += 1
                mono_27 += 1
            else:
                open_list.append((str((p11, p13, p17)), float(u_eff)))

        cnt_all = len([p for p in [11, 13, 17, 19] + primes_23_31 if p <= pmax])
        tag = f"ALL 81/81 KILLED!! (mono={mono_27}/27)" if killed_27 == 27 else f"{killed_27}/27 ({killed_27*3}/81)"
        print(
            f"  P_max={pmax:2d} ({cnt_all:2d} primes in [11,{pmax}]): {tag} | worst={worst_trip} -> EFF={float(worst_eff):.9f} (ex={exact_calls})",
            flush=True,
        )
        if open_list:
            for trip_s, val_f in open_list:
                print(f"    open: {trip_s} -> {val_f:.9f}", flush=True)
        results[str(pmax)] = {
            "num_primes": cnt_all,
            "killed_triples_of_27": killed_27,
            "killed_profiles_of_81": killed_27 * 3,
            "mono_checks": mono_27,
            "exact_suffix_calls": exact_calls,
            "worst_triple": str(worst_trip),
            "worst_eff_exact": str(worst_eff),
            "worst_eff_float": float(worst_eff),
            "all_killed": killed_27 == 27,
        }

    out_path = Path(__file__).with_name("certify_32k_no3cluster_receipt.json")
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
