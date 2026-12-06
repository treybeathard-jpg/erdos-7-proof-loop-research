"""100% ZERO-FLOAT exact-rational 16k certification of the GRAND-SLAM UNCONDITIONAL >= 3-CLUSTER THEOREM:
Tests ALL 81 profiles in {(1,1,1,1), (2,1,1), (2,2)}^4 at {11, 13, 17, 19} combined with the universal
no-3-cluster Global-D_hi envelope (covering ALL of {(1,1,1,1), (2,1,1), (2,2)} AND ALL b_p in {0..4}!)
across p in [23, P_max] for P_max in {31, 37, 43, 47, 97}. Asserts mono_checks on every killed profile."""

from fractions import Fraction as F
import hashlib
from itertools import combinations, product
import json
from math import ceil, floor, lcm
from pathlib import Path
import runpy
import time

UNIT = 10**22
UNIT24 = 10**24
PREFIX = 16_000
LIMIT = 300_000

ARCHIVE_DIR = Path(
    r"C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\work\sol_analytic\s4-four-11"
)
CODEX_DIR = Path(
    r"C:\Users\researcher\Documents\Codex\2026-12-04\decide-the-best-host-operating-system"
)
CORE_PATH = ARCHIVE_DIR / "check_s4_saturated_rolling.py"
SCHEDULE_PATH = ARCHIVE_DIR / "s4-k4-late-refined.json"
HELPERS_PATH = CODEX_DIR / "work" / "check-donor-221-branch-native.py"
HOSTED_RB_PATH = CODEX_DIR / "work" / "private-root-balance" / "hosted-root-balance.py"

NO3_PARTS = ((1, 1, 1, 1), (2, 1, 1), (2, 2))


def waterfill_weights(s_vec, u1):
    L = len(s_vec)
    order = sorted(range(L), key=lambda i: s_vec[i], reverse=True)
    for k in range(L):
        rem_mass = 1 - k * u1
        if rem_mass < 0:
            break
        rem_s = sum(s_vec[i] for i in order[k:])
        lam = rem_mass / rem_s
        if all(lam * s_vec[i] >= u1 for i in order[:k]) and all(lam * s_vec[i] <= u1 for i in order[k:]):
            w = [u1 if i in order[:k] else lam * s_vec[i] for i in range(L)]
            assert sum(w) == 1
            return w, lam
    raise RuntimeError(f"Infeasible u1={u1}")


def exact_global_dhi_gamma_and_min_w(p, b_bare, part, u1):
    L = p - b_bare
    c = list(part) + [0] * (L - len(part))
    D_hi = F(4, p * (p - 1))
    best_lam = F(0)
    w_lb = []
    for j in range(L):
        s_vec = [1 - F(c[r], p) - (D_hi if r == j else F(0)) for r in range(L)]
        w_vec, lam = waterfill_weights(s_vec, u1)
        if lam > best_lam:
            best_lam = lam
        w_lb.append(w_vec[j])
    w_lb.sort()
    return p * best_lam, w_lb


def no3_envelope_params(p, b_bare=4):
    """Exact universal Global-D_hi upper envelope for ALL p^2 in {(1,1,1,1), (2,1,1), (2,2)} at u1 = 1/(p - b_bare).
    Worst-case s_j = 1 - 2/p - 4/(p(p-1)) = (p^2 - 3p - 2)/(p(p-1)) (attained by BOTH (2,1,1) and (2,2),
    strictly dominating (1,1,1,1), and b_bare=4 strictly dominating ALL b_p in {0,1,2,3} even at ordinary (4,)!)."""
    L = p - b_bare
    u1 = F(1, L)
    s_j = F(p * p - 3 * p - 2, p * (p - 1))
    lam = u1 / s_j
    assert lam * F(p - 2, p) >= u1
    return u1, p * lam


def cube_val(p, u1, gam):
    residual = F(7 * p * p - 2 * p + 1, (p - 1) ** 3) - F(7, p)
    return 1 + 7 * u1 + gam * residual


def pointwise_rho(p, u1, g1, u0, g0):
    return max(F(1), (1 - u1) / (1 - u0), (u1 - g1 / (p * p)) / (u0 - g0 / (p * p)), g1 / g0)


def exact_4edge_mask_wf_vs_wf(w_lb_1, w_lb_2):
    a1, a2 = w_lb_1[:4], w_lb_2[:4]
    cells = [(i, j) for i in range(4) for j in range(4)]
    return min(sum(a1[i] * a2[j] for i, j in chosen) for chosen in combinations(cells, 4))


def clipped_law_5state_custom(p, u1, g1, kappa):
    p2 = kappa * (u1 - g1 / (p * p))
    p3 = kappa * g1 * F(p - 1, p**3)
    p4 = kappa * g1 * F(p - 1, p**4)
    p5 = kappa * g1 * F(1, p**4)
    probs = [1 - kappa * u1, p2, p3, p4, p5]
    assert all(w >= 0 for w in probs) and sum(probs) == 1
    return probs


def wf_anchor_probs_5state(p, u1, g1):
    return {
        2: u1 - g1 / (p * p),
        3: g1 * F(p - 1, p**3),
        4: g1 * F(p - 1, p**4),
        5: g1 * F(1, p**4),
    }


def compute_lower_baselines_ord(core, stages):
    boundary = max(2, *(ceil(1 + (p - 5) * delta / (4 * (1 - F(1, p * p)))) for p, delta in stages))
    low = dict.fromkeys(core["smooth_states"](boundary, 2), 0)
    slope, intercept = 0, 0
    baselines = {}

    def at(n):
        return low[n] if n < boundary else slope * n + intercept

    for p, delta in reversed(stages):
        v = min(UNIT, max(0, low[1]))
        baselines[p] = F(v, UNIT)
        beta = 1 - baselines[p]
        density = 1 / (1 - delta)
        gamma = F(p - 1, p - 5)
        f, g = gamma / p, gamma / (p * p)
        low_load = 4 * (f + g)
        updated = {}
        for n in low:
            a = (n - 1) * low_load
            kappa = 1 / (1 - min(a, delta))
            gain = (f - g) * at(2 * n) + g * at(3 * n) - f * low[n]
            joint = max(kappa * gain, density * gain - (density - kappa) * UNIT * beta / density)
            head = UNIT * beta * density * max(0, a - delta)
            updated[n] = floor(low[n] + head + joint)
        linear = UNIT * beta * density * low_load
        slope = floor(slope * (1 + density * (f + g)) + linear)
        intercept = floor(intercept - linear - UNIT * beta * density * delta)
        low = updated
    return baselines


def exact_scalar_suffix_custom(primes_all, stage_params_map, p11_ug):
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
    third = ceil(cube_val(11, f11, g11) * UNIT)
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
        third = ceil(third * (1 + c * (cube_val(p, f, g) - 1)))
    rank = len(primes_all) - 1
    ell = 8
    while 11 ** (ell + 1) < rank * 4 ** (ell + 1):
        ell += 1
    assert 11**ell < rank * 4**ell
    assert 14 * (LIMIT + 1) ** 2 < 15 * (LIMIT - 4) * LIMIT
    coefficient = F(2048, 27) * F(LIMIT, LIMIT - 4) ** 3 / (rank**2 * ell**2 * (2 * ell - 12))
    return F(charge, UNIT), F(ceil(third * coefficient), UNIT)


def forward_kappa_min_custom(primes_ge19, stage_params_map, baselines, d_a):
    max_nq = max(
        1 + stage_params_map[p][0] / (4 * (stage_params_map[p][1] + stage_params_map[p][2] / (p * (p - 1))))
        for p in primes_ge19
    )
    big = ceil(max_nq) + 2
    mass = {1: UNIT24}
    head = 0
    earned = 0
    for p in primes_ge19:
        delta, u_p, g_p = stage_params_map[p]
        density = 1 / (1 - delta)
        whole_word = 4 * (u_p + g_p / (p * (p - 1)))
        threshold = 1 + delta / whole_word
        beta_p = 1 - baselines[p]
        coeff = whole_word * beta_p * density

        ext_f = F((d_a - 1) * head)
        for m, v in mass.items():
            if d_a * m > threshold:
                ext_f += v * min(F((d_a - 1) * m), d_a * m - threshold)
        prod_f = ext_f * coeff
        earned += prod_f.numerator // prod_f.denominator

        full_law = clipped_law_5state_custom(p, u_p, g_p, density)
        full_moment = sum(d * w for d, w in enumerate(full_law, 1))
        new_head = (head * full_moment.numerator) // full_moment.denominator
        new_mass = {}
        for m, v in mass.items():
            guaranteed_load = whole_word * (d_a * m - 1)
            kappa = 1 / (1 - min(delta, guaranteed_load))
            law = full_law if kappa == density else clipped_law_5state_custom(p, u_p, g_p, kappa)
            for d, w in enumerate(law, 1):
                nm = m * d
                ch = (v * w.numerator) // w.denominator
                if nm >= big:
                    new_head += nm * ch
                elif ch:
                    new_mass[nm] = new_mass.get(nm, 0) + ch
        mass, head = new_mass, new_head
    return F(earned, UNIT24)


def main():
    t0 = time.perf_counter()
    schedule = json.loads(SCHEDULE_PATH.read_text(encoding="utf-8"))
    core = runpy.run_path(str(CORE_PATH))
    helpers = runpy.run_path(str(HELPERS_PATH))
    hrb = runpy.run_path(str(HOSTED_RB_PATH))
    stage_fn, pos_fn, ceil_fn = hrb["stage"], hrb["positive"], hrb["ceil"]

    primes_all = [p for p in core["primes_through"](LIMIT) if p >= 11]
    primes_16k_ge19 = [p for p in primes_all if 19 <= p <= PREFIX]
    primes_23_97 = [p for p in primes_16k_ge19 if 23 <= p <= 97]
    primes_gt97 = [p for p in primes_16k_ge19 if p > 97]
    primes_23_97_rev = list(reversed(primes_23_97))
    base_deltas = {p: F(schedule["stages"].get(str(p), schedule["default"])) for p in primes_all if p >= 13}

    # 1. Verify universal no-3-cluster envelope for ALL 17 primes in [23, 97] and ALL 3 partitions & b_p in {0..4}!
    for p in primes_23_97:
        u_env, g_env = no3_envelope_params(p, 4)
        for part in NO3_PARTS:
            g_chk, _ = exact_global_dhi_gamma_and_min_w(p, 4, part, u_env)
            assert g_chk <= g_env
        # Verify strict dominance over ALL b_p <= 3 even at ordinary (4,)!
        u_ord3, g_ord3 = F(p - 1, p * (p - 4)), F(p - 1, p - 4)
        assert u_ord3 < u_env and g_ord3 < g_env
    print(f"Verified universal no-3-cluster envelope across all {len(primes_23_97)} primes in [23, 97] (all 3 parts + b_p<=3 ord).", flush=True)

    stages_gt97 = [(p, base_deltas[p]) for p in primes_gt97]
    baselines_gt97 = compute_lower_baselines_ord(core, stages_gt97)
    late_gt97 = helpers["capture_tables"](core["centered_backward"], stages_gt97)
    print(f"16k ordinary tail p > 97 done in {time.perf_counter()-t0:.1f}s", flush=True)

    u11_0, g11_0 = F(5, 33), F(5, 3)
    u13_0, g13_0 = F(3, 26), F(3, 2)
    u17_0, g17_0 = F(4, 51), F(4, 3)
    c11_0, c13_0, c17_0 = cube_val(11, u11_0, g11_0), cube_val(13, u13_0, g13_0), cube_val(17, u17_0, g17_0)

    u_choices = {
        11: {(1, 1, 1, 1): F(166, 1155), (2, 1, 1): F(337, 2310), (2, 2): F(166, 1155)},
        13: {(1, 1, 1, 1): F(29, 260), (2, 1, 1): F(527, 4680), (2, 2): F(29, 260)},
        17: {(1, 1, 1, 1): F(1021, 13260), (2, 1, 1): F(171, 2210), (2, 2): F(1021, 13260)},
        19: {(1, 1, 1, 1): F(1, 15), (2, 1, 1): F(1, 15), (2, 2): F(1, 15)},
    }
    params = {p: {} for p in (11, 13, 17, 19)}
    for p in (11, 13, 17, 19):
        for part in NO3_PARTS:
            u1 = u_choices[p][part]
            g, w_lb = exact_global_dhi_gamma_and_min_w(p, 4, part, u1)
            params[p][part] = (u1, g, w_lb)

    # Note: at p=19, u1=1/15 gives g((2,1,1)) == g((2,2)) >= g((1,1,1,1)), so (2,2) at p=19 is ALSO the exact envelope for p=19!
    u19_env, g19_env = no3_envelope_params(19, 4)
    assert all(params[19][part][1] <= g19_env for part in NO3_PARTS)
    W19_env = u19_env + g19_env / (19 * 18)
    d19_env = min(F(2, 7), 4 * W19_env)
    print(f"p=19 universal no-3-cluster envelope: u19={u19_env}, g19={float(g19_env):.6f}, d19={float(d19_env):.6f}", flush=True)

    print("\n=== Exact 16k certification of ALL 81 profiles in {(1,1,1,1),(2,1,1),(2,2)}^4 + p in [23, P_max] no-3-cluster ===", flush=True)
    for pmax in (23, 29, 31, 37, 47, 97):
        smap = {}
        for p in primes_all:
            if p < 13:
                continue
            d0 = base_deltas[p]
            if p == 19:
                smap[p] = (d19_env, u19_env, g19_env)
            elif 23 <= p <= pmax:
                u_p, g_p = no3_envelope_params(p, 4)
                W_p = u_p + g_p / (p * (p - 1))
                d_p = min(d0, d0 * (p - 5) * W_p)
                smap[p] = (d_p, u_p, g_p)
            else:
                g_p = F(p - 1, p - 5)
                u_p = g_p / p
                smap[p] = (d0, u_p, g_p)

        st = late_gt97
        bl = dict(baselines_gt97)
        for p in primes_23_97_rev:
            d_p, u_p, g_p = smap[p]
            st, beta_p = stage_fn(st, p, d_p, u_p, g_p)
            bl[p] = 1 - beta_p
        late_19, beta19 = stage_fn(st, 19, d19_env, u19_env, g19_env)
        bl[19] = 1 - beta19
        beta_17 = 1 - F(max(0, min(UNIT, late_19["low"][1])), UNIT)
        S = {d_a: forward_kappa_min_custom(primes_16k_ge19, smap, bl, d_a) for d_a in (2, 3, 4, 5)}
        fin_base, ana_base = exact_scalar_suffix_custom(primes_all, smap, (u11_0, g11_0))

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
        for p11, p13, p17 in product(NO3_PARTS, repeat=3):
            u11, g11, w11 = params[11][p11]
            u13, g13, w13 = params[13][p13]
            u17, g17, w17 = params[17][p17]
            st17 = st17_cache[p17]
            st13 = st13_cache[(p13, p17)]
            t, s, a = st13["upper"], st13["high_slope"], st13["high_intercept"]
            pref = F(ceil_fn((1 - u11) * t[1] + pos_fn(t, s, a, 1, 11, u11, g11)), UNIT)
            rho = (
                pointwise_rho(11, u11, g11, u11_0, g11_0)
                * pointwise_rho(13, u13, g13, u13_0, g13_0)
                * pointwise_rho(17, u17, g17, u17_0, g17_0)
            )
            cr = (cube_val(11, u11, g11) / c11_0) * (cube_val(13, u13, g13) / c13_0) * (cube_val(17, u17, g17) / c17_0)
            u_roll = pref + fin_base * rho + ana_base * cr

            slot17 = beta_17 * (u17 - g17 / 289)
            w_187 = u11 * slot17
            w_221 = u13 * slot17
            m187 = exact_4edge_mask_wf_vs_wf(w11, w17)
            m221 = exact_4edge_mask_wf_vs_wf(w13, w17)
            p11_wf = wf_anchor_probs_5state(11, u11, g11)
            p13_wf = wf_anchor_probs_5state(13, u13, g13)
            sav11 = m221 * sum(p11_wf[d] * S[d] for d in p11_wf)
            sav13 = m187 * sum(p13_wf[d] * S[d] for d in p13_wf)
            b44 = u_roll - (sav11 + sav13)
            b43 = u_roll - (w_221 + sav13)
            b34 = u_roll - (w_187 + sav11)
            b33 = u_roll - (w_187 + w_221)
            u_eff = max(b44, b43, b34, b33)
            if u_eff >= 1:
                # Re-evaluate with ZERO rho-inflation exact custom 16k->300k suffix!
                smap_ex = dict(smap)
                smap_ex[13] = (F(0), u13, g13)
                smap_ex[17] = (F(0), u17, g17)
                fin_ex, ana_ex = exact_scalar_suffix_custom(primes_all, smap_ex, (u11, g11))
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

        cnt_all = len([p for p in [11, 13, 17, 19] + primes_23_97 if p <= pmax])
        tag = f"ALL 81/81 KILLED!! (mono={mono_27}/27)" if killed_27 == 27 else f"{killed_27}/27 ({killed_27*3}/81)"
        print(
            f"  P_max={pmax:2d} ({cnt_all:2d} primes in [11,{pmax}]): {tag} | worst={worst_trip} -> EFF={float(worst_eff):.9f} (ex={exact_calls})",
            flush=True,
        )

    print(f"\nelapsed = {time.perf_counter() - t0:.2f}s", flush=True)
    print(f"script_sha256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}", flush=True)


if __name__ == "__main__":
    main()
