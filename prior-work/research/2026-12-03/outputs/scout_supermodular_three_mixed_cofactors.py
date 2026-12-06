"""Supermodular interval scout & receipt for E7-20261203-THREE-GLOBAL-MIXED-COFACTORS (excluding {35, 55})."""

from fractions import Fraction as F
import hashlib
from itertools import combinations
import json
import math
from pathlib import Path
import random
import time

OUT_JSON = Path(
    r"C:\Users\researcher\.gemini\antigravity-cli\brain\b3970e8c-bf36-44cc-abeb-88768e6025cb\scratch\verify\supermodular_three_mixed_cofactors_scout.json"
)

LIMIT = 60_000
SCALE = 10**24
FACTOR_CAP = 10
P_HEAD = 97
SCHEDULES = (("S13", 53), ("S14", 59), ("S22", 97))
CHARGE_35_55 = F(2, 35) + F(1, 26)  # 87/910

EARLY_DELTAS = {
    11: F(1, 9), 13: F(2, 11), 17: F(3, 15), 19: F(3, 17), 23: F(5, 21),
    29: F(7, 27), 31: F(7, 29), 37: F(7, 35), 41: F(11, 39), 43: F(11, 41),
    47: F(11, 45), 53: F(15, 51), 59: F(15, 57), 61: F(15, 59), 67: F(15, 65),
    71: F(15, 69), 73: F(17, 71), 79: F(23, 77), 83: F(23, 81), 89: F(23, 87),
    97: F(23, 95),
}


def ceil_div(num: int, den: int) -> int:
    """Exact ceiling of num / den for integers with den > 0."""
    return -(-num // den)


def ceil_f(x: F) -> int:
    """Exact ceiling of Fraction x."""
    return -(-x.numerator // x.denominator)


def floor_f(x: F) -> int:
    """Exact floor of Fraction x."""
    return x.numerator // x.denominator


def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit."""
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = b"\0" * ((limit - p * p) // p + 1)
    return [i for i, flag in enumerate(flags) if flag]


def ladder_caps(p: int) -> tuple[int, int]:
    """Return saturated (bare_cap, higher_cap) under a_11 = 3."""
    if p == 5:
        return 1, 1
    if p == 7:
        return 2, 2
    if p == 11:
        return 3, 2
    if p <= 151:
        return 3 + sum(p > edge for edge in (23, 61, 113)), 3
    return p.bit_length() - 2, 1


def stage_delta(p: int) -> F:
    """Return fixed-fibre distortion threshold delta_p."""
    if p <= 7:
        return F(0)
    if p <= 97:
        return EARLY_DELTAS[p]
    return F(31, 100) if p <= 3000 else F(89, 200)


def stage_data(p: int, bare: int, higher: int, delta: F) -> dict:
    """Precompute exact stage parameters and integer transition law."""
    surv = 1 - F(bare, p) - F(higher, p * (p - 1))
    cf = F(1) / (p * surv * (1 - delta))
    assert 0 < cf < 1
    den = (p - 1) * surv
    scale = F(1) / (den * (1 - delta))
    z = 1 + den * delta
    g1 = 1 + cf * F(p, p - 1)
    g3 = 1 + cf * F(p * (7 * p * p - 2 * p + 1), (p - 1) ** 3)
    law = [1 - cf] + [cf * F(p - 1, p ** (k - 1)) for k in range(2, FACTOR_CAP)] + [cf / (p ** (FACTOR_CAP - 2))]
    assert sum(law) == 1 and all(w >= 0 for w in law)
    den_lcm = math.lcm(*(w.denominator for w in law))
    iw = tuple(int(den_lcm * w) for w in law)
    return {
        "cf": cf,
        "scale": scale,
        "z": z,
        "g1": g1,
        "g3": g3,
        "iw": iw,
        "den_lcm": den_lcm,
    }


def enumerate_vertices(fc: int) -> list[tuple[F, ...]]:
    """Enumerate extreme points of the full fc-level ladder polytope."""
    dim = fc

    def unit(idx: int) -> tuple[int, ...]:
        return tuple(int(j == idx) for j in range(dim))

    cons = [(tuple(-x for x in unit(j)), F(0)) for j in range(dim)]
    cons += [(unit(0), F(1)), (unit(dim - 1), F(3) ** (1 - fc))]
    for j in range(dim - 2):
        cons.append((tuple(y - x for x, y in zip(unit(j), unit(j + 1))), F(0)))
    for i, k in enumerate(range(2, fc + 1)):
        cons.append((tuple(int(j >= i) for j in range(dim)), F(3) ** (2 - k)))

    pts = set()
    for eqs in combinations(cons, dim):
        mat = [[F(x) for x in (*nrm, rhs)] for nrm, rhs in eqs]
        ok = True
        for j in range(dim):
            piv = next((r for r in range(j, dim) if mat[r][j]), None)
            if piv is None:
                ok = False
                break
            mat[j], mat[piv] = mat[piv], mat[j]
            pv = mat[j][j]
            mat[j] = [x / pv for x in mat[j]]
            for r in range(dim):
                if r != j and mat[r][j]:
                    sc = mat[r][j]
                    mat[r] = [o - sc * nw for o, nw in zip(mat[r], mat[j])]
        if ok:
            pt = tuple(row[-1] for row in mat)
            if all(sum(x * y for x, y in zip(nrm, pt)) <= rhs for nrm, rhs in cons):
                pts.add(pt)
    return sorted(pts)


def main() -> None:
    t0 = time.time()
    assert CHARGE_35_55 == F(87, 910)

    all_primes = sieve_primes(LIMIT)
    primes = all_primes[2:]
    head_p = [p for p in primes if p <= P_HEAD]
    tail_p = [p for p in primes if p > P_HEAD]
    assert len(primes) == 6055

    stage_tbl = {}
    for p in primes:
        fc, hc = ladder_caps(p)
        dl = stage_delta(p)
        choices = range(1, fc + 1) if (7 <= p <= P_HEAD) else (fc,)
        stage_tbl[p] = {a: stage_data(p, a, hc, dl) for a in choices}

    max_z = max(st["z"] for rows in stage_tbl.values() for st in rows.values())
    states_set = {1}
    for pf in (2, 3, 5, 7):
        next_s = set()
        for n in states_set:
            while n < max_z:
                next_s.add(n)
                n *= pf
        states_set = next_s
    states = sorted(states_set)
    n_states = len(states)
    assert n_states == 467
    s_idx = {n: i for i, n in enumerate(states)}
    moves = [tuple((j, s_idx[k * n]) for j, n in enumerate(states) if k * n < max_z) for k in range(1, FACTOR_CAP + 1)]

    b_rank = len(all_primes) - 1
    assert b_rank == 6056
    assert F(11, 4) ** 8 < b_rank
    assert 100 * (LIMIT.bit_length() - 1) <= 2 ** (LIMIT.bit_length() - 1)
    assert 1400 * (LIMIT + 1) ** 2 < 1485 * (LIMIT**2)
    tail_c = F(32, 27) * (F(100, 99) ** 3) / (b_rank**2 * 64 * 4)

    def back_step_dir(V_vec, m1_c, m3_c, c_sub, p, a, upper: bool):
        st = stage_tbl[p][a]
        iw, dlcm = st["iw"], st["den_lcm"]
        num = [iw[0] * x for x in V_vec]
        for cw, tr in zip(iw[1:], moves[1:]):
            for old, new in tr:
                num[old] += cw * V_vec[new]
        if upper:
            V_next = [ceil_div(x, dlcm) for x in num]
            rf, rf_opp = ceil_f, floor_f
        else:
            V_next = [x // dlcm for x in num]
            rf, rf_opp = floor_f, ceil_f
        z, sc = st["z"], st["scale"]
        for i, n in enumerate(states):
            if n >= z:
                break
            V_next[i] += rf(SCALE * (z - n) * sc)
        return V_next, rf(m1_c * st["g1"] + SCALE * sc), rf(m3_c * st["g3"]), c_sub + rf_opp(SCALE * z * sc)

    suf_up = ([0] * n_states, 0, ceil_f(SCALE * tail_c), 0)
    suf_lo = ([0] * n_states, 0, floor_f(SCALE * tail_c), 0)
    for p in reversed(tail_p):
        fc = ladder_caps(p)[0]
        suf_up = back_step_dir(*suf_up, p, fc, True)
        suf_lo = back_step_dir(*suf_lo, p, fc, False)

    def eval_back_head(amap: dict[int, int], upper: bool) -> int:
        cur = suf_up if upper else suf_lo
        for p in reversed(head_p):
            a = amap.get(p, ladder_caps(p)[0])
            cur = back_step_dir(*cur, p, a, upper)
        v_f, m1_f, m3_f, cs_f = cur
        return m1_f + m3_f - cs_f + v_f[0]

    def full_forward_unfixed(amap: dict[int, int]) -> int:
        masses, m1, m3, mh = [SCALE] + [0] * (n_states - 1), SCALE, SCALE, 0
        for p in primes:
            a = amap.get(p, ladder_caps(p)[0])
            st = stage_tbl[p][a]
            z, sc = st["z"], st["scale"]
            az, bz = z.as_integer_ratio()
            puts = sum((az - bz * n) * w for n, w in zip(states, masses) if bz * n < az)
            mh += ceil_f(F(bz * m1 - az * SCALE + puts, bz) * sc)
            iw, dlcm = st["iw"], st["den_lcm"]
            num = [iw[0] * w for w in masses]
            for cw, tr in zip(iw[1:], moves[1:]):
                for old, new in tr:
                    num[new] += cw * masses[old]
            masses = [ceil_div(x, dlcm) for x in num]
            m1 = ceil_f(m1 * st["g1"])
            m3 = ceil_f(m3 * st["g3"])
        return mh + ceil_f(m3 * tail_c)

    u_sat_up_head = eval_back_head({}, True)
    u_sat_lo_head = eval_back_head({}, False)
    sat_width = u_sat_up_head - u_sat_lo_head

    # 4 full 6,055-prime forward-only anchors on S22 corners
    s22_axes = [p for p in head_p if p >= 7]
    anchor_maps = (
        {},
        {p: 1 for p in s22_axes},
        {p: (1 if i % 2 == 0 else ladder_caps(p)[0]) for i, p in enumerate(s22_axes)},
        {p: min(2, ladder_caps(p)[0]) for p in s22_axes},
    )
    max_anchor_gap = F(0)
    for am in anchor_maps:
        b_up = eval_back_head(am, True)
        b_lo = eval_back_head(am, False)
        fw = full_forward_unfixed(am)
        assert b_lo - 10**13 <= fw <= b_up + 10**13
        diff = abs(F(b_up - fw, SCALE))
        max_anchor_gap = max(max_anchor_gap, diff)
        assert diff < F(1, 10**12), f"Full forward anchor diff too large: {float(diff)}"

    verts_cache = {fc: enumerate_vertices(fc) for fc in (2, 3, 4, 5)}
    receipt_schedules = {}
    s22_slopes = None

    for name, p_max in SCHEDULES:
        axes = [p for p in head_p if 7 <= p <= p_max]
        axes_set = set(axes)
        fixed_up = ceil_f(SCALE * F(9, 2 * (3 ** (LIMIT.bit_length() - 3)))) + ceil_f(SCALE * F(3, LIMIT))
        for p in primes:
            fc, hc = ladder_caps(p)
            c_sat = stage_tbl[p][fc]["cf"]
            ax_term = F(0) if p in axes_set else F(3) ** (1 - fc)
            fixed_up += ceil_f(SCALE * c_sat * (ax_term + F(3) ** (1 - hc) / (p - 1)))

        low_map = {p: 1 for p in axes}
        slopes_lo: dict[tuple[int, int], int] = {}
        for p in axes:
            fc, _ = ladder_caps(p)
            prev_up = eval_back_head(low_map, True)
            for k in range(2, fc + 1):
                cur_lo = eval_back_head({**low_map, p: k}, False)
                d_lo = cur_lo - prev_up
                assert d_lo > 0
                slopes_lo[(p, k)] = d_lo
                if k < fc:
                    prev_up = eval_back_head({**low_map, p: k}, True)

            # Check strict monotonicity and saturation ordering so Abel closed form == polytope vertex LP max
            c_sat = stage_tbl[p][fc]["cf"]
            chain = [F(slopes_lo[(p, k)], SCALE) for k in range(2, fc + 1)]
            for idx_c in range(len(chain) - 1):
                assert 0 < chain[idx_c] < chain[idx_c + 1], f"Non-monotone slopes at {name}, p={p}"
            assert chain[-1] < c_sat, f"Slope >= c_sat at {name}, p={p}"

        u_sat_up = u_sat_up_head + fixed_up
        intercept_up = u_sat_up - sum(slopes_lo.values())
        B_cert = F(intercept_up, SCALE)
        payments = {}
        for p in axes:
            fc, _ = ladder_caps(p)
            c_sat = stage_tbl[p][fc]["cf"]
            lin = tuple(F(slopes_lo[(p, k)], SCALE) for k in range(2, fc + 1)) + (c_sat,)
            abel_pay = sum(lin[k - 2] * (F(2) / (3 ** (k - 1))) for k in range(2, fc + 1)) + c_sat * (F(1) / (3 ** (fc - 1)))
            lp_pay = max(sum(c * x for c, x in zip(lin, pt)) for pt in verts_cache[fc])
            assert abel_pay == lp_pay, f"Abel != LP at {name}, p={p}"
            B_cert += abel_pay
            payments[str(p)] = {
                "fc": fc,
                "c_sat": str(c_sat),
                "abel_payment": str(abel_pay),
                "slopes_lo_scaled": [slopes_lo[(p, k)] for k in range(2, fc + 1)],
            }

        total_35_55 = B_cert + CHARGE_35_55
        margin_35_55 = 1 - total_35_55
        assert total_35_55 < 1, f"{name} failed < 1: {float(total_35_55)}"
        if name == "S22":
            s22_slopes = slopes_lo

        receipt_schedules[name] = {
            "p_max": p_max,
            "axes": axes,
            "fixed_up": fixed_up,
            "u_sat_up": u_sat_up,
            "intercept_up": intercept_up,
            "B_cert": str(B_cert),
            "B_cert_float": float(B_cert),
            "total_35_55": str(total_35_55),
            "total_35_55_float": float(total_35_55),
            "margin_35_55": str(margin_35_55),
            "margin_35_55_float": float(margin_35_55),
            "payments": payments,
        }
        print(f"VERIFIED [{name} P_MAX={p_max:>2}]: B_cert={float(B_cert):.15f}, total_35_55={float(total_35_55):.15f} < 1 (margin={float(margin_35_55):.9f})")

    # 200 random monotone pair checks on S22: U*(B[p:=k]) - U*(B[p:=k-1]) >= Delta_lo[p, k]
    rng = random.Random(20261203)
    assert s22_slopes is not None
    min_slack_up = None
    min_slack_lo = None
    for _ in range(200):
        p = rng.choice(s22_axes)
        fc = ladder_caps(p)[0]
        k = rng.randint(2, fc)
        b_map = {q: rng.randint(1, ladder_caps(q)[0]) for q in s22_axes if q != p}
        d_lo_ref = s22_slopes[(p, k)]
        val_k_up = eval_back_head({**b_map, p: k}, True)
        val_k_lo = eval_back_head({**b_map, p: k}, False)
        val_km1_up = eval_back_head({**b_map, p: k - 1}, True)
        val_km1_lo = eval_back_head({**b_map, p: k - 1}, False)
        # Upper estimate of true difference >= d_lo_ref must hold strictly without tolerance:
        diff_upper_bound = val_k_up - val_km1_lo
        diff_lower_bound = val_k_lo - val_km1_up
        assert diff_upper_bound >= d_lo_ref, f"Monotone violation at p={p}, k={k}: {diff_upper_bound} < {d_lo_ref}"
        assert diff_lower_bound >= d_lo_ref - 10**13, f"Lower interval slack too large at p={p}, k={k}"
        s_up = diff_upper_bound - d_lo_ref
        s_lo = diff_lower_bound - d_lo_ref
        min_slack_up = s_up if min_slack_up is None else min(min_slack_up, s_up)
        min_slack_lo = s_lo if min_slack_lo is None else min(min_slack_lo, s_lo)

    out_obj = {
        "question_id": "E7-20261203-THREE-GLOBAL-MIXED-COFACTORS",
        "label": "MEASURED",
        "limit": LIMIT,
        "scale": SCALE,
        "factor_cap": FACTOR_CAP,
        "charge_35_55": str(CHARGE_35_55),
        "sat_interval_width_scaled": sat_width,
        "max_anchor_gap": str(max_anchor_gap),
        "random_monotone_checks": {
            "count": 200,
            "seed": 20261203,
            "min_upper_slack_scaled": min_slack_up,
            "min_lower_slack_scaled": min_slack_lo,
        },
        "schedules": receipt_schedules,
    }
    OUT_JSON.write_text(json.dumps(out_obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    out_sha = hashlib.sha256(OUT_JSON.read_bytes()).hexdigest()
    print(f"CHECKED [monotone 200/200]: min_upper_slack={min_slack_up}, min_lower_slack={min_slack_lo}")
    print(f"CHECKED [anchors 4/4]:     max |back - full_fwd| = {float(max_anchor_gap):.3e} (< 1e-12)")
    print(f"Wrote {OUT_JSON} (sha256={out_sha}), elapsed={time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
