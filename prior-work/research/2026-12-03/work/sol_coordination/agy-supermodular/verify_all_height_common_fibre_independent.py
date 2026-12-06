"""Independent cross-family verification of L432 (All-height-common-fibre-ladder, 486 corners + 6 full forward anchors)."""

from fractions import Fraction as F
import hashlib
from itertools import product
import json
import math
from pathlib import Path
import time

COLAB_JSON = Path(
    r"C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\outputs\All-height-common-fibre-ladder-Colab.json"
)
COLAB_JSON_SHA256 = "831b592532759db8796e1d347a2fc7d56ea411d47e3409d0f770a3908a358ff8"

LIMIT = 60_000
SCALE = 10**24
FACTOR_CAP = 10
AXES = (7, 11, 13, 17, 19, 23)
LEVELS = (2, 3, 3, 3, 3, 3)

EARLY_DELTAS = {
    11: F(1, 9), 13: F(2, 11), 17: F(3, 15), 19: F(3, 17), 23: F(5, 21),
    29: F(7, 27), 31: F(7, 29), 37: F(7, 35), 41: F(11, 39), 43: F(11, 41),
    47: F(11, 45), 53: F(15, 51), 59: F(15, 57), 61: F(15, 59), 67: F(15, 65),
    71: F(15, 69), 73: F(17, 71), 79: F(23, 77), 83: F(23, 81), 89: F(23, 87),
    97: F(23, 95),
}


def ceil_div(num: int, den: int) -> int:
    """Exact ceiling of num / den for integers (den > 0)."""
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
    return [i for i, f in enumerate(flags) if f]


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
    """Return distortion threshold delta_p."""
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


def explicit_vertices(a: int) -> tuple[tuple[F, ...], ...]:
    """Explicit closed-form vertices of the a-level ladder polytope (no Gaussian elimination)."""
    if a == 2:
        # 0 <= q2 <= 1, 0 <= e <= 1/3, q2 + e <= 1
        return ((F(0), F(0)), (F(1), F(0)), (F(2, 3), F(1, 3)), (F(0), F(1, 3)))
    if a == 3:
        # 0 <= q3 <= q2 <= 1, 0 <= e <= 1/9, q3 + e <= 1/3, q2 + q3 + e <= 1
        return (
            (F(0), F(0), F(0)),
            (F(1), F(0), F(0)),
            (F(1, 3), F(1, 3), F(0)),
            (F(2, 3), F(1, 3), F(0)),
            (F(0), F(0), F(1, 9)),
            (F(8, 9), F(0), F(1, 9)),
            (F(2, 9), F(2, 9), F(1, 9)),
            (F(2, 3), F(2, 9), F(1, 9)),
        )
    raise ValueError(f"Unsupported level count {a}")


def optimize_corners(corner_vals: dict[tuple[int, ...], int], scale_int: int, label: str) -> tuple[F, int]:
    """Optimize linearized ladder bound over exact closed-form polytope vertices."""
    slopes: dict[tuple[int, int], int] = {}
    for idx, lvl in enumerate(LEVELS):
        for k in range(2, lvl + 1):
            slopes[(idx, k)] = min(
                v - corner_vals[key[:idx] + (k - 1,) + key[idx + 1 :]]
                for key, v in corner_vals.items()
                if key[idx] == k
            )
    intercept = corner_vals[LEVELS] - sum(slopes.values())
    for key, val in corner_vals.items():
        bound = intercept + sum(delta for (idx, k), delta in slopes.items() if key[idx] >= k)
        assert val <= bound, f"{label} linearization failed at {key}"

    total = F(intercept, scale_int)
    for idx, p in enumerate(AXES):
        lvl = LEVELS[idx]
        fc, hc = ladder_caps(p)
        c_sat = stage_data(p, fc, hc, stage_delta(p))["cf"]
        lin = tuple(F(slopes[(idx, k)], scale_int) for k in range(2, lvl + 1)) + (c_sat,)
        best_p = max(sum(c * x for c, x in zip(lin, pt)) for pt in explicit_vertices(lvl))
        total += best_p
    return total, intercept


def main() -> None:
    t0 = time.time()
    raw = COLAB_JSON.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    assert actual_sha == COLAB_JSON_SHA256, f"JSON SHA mismatch: {actual_sha}"
    rec = json.loads(raw.decode("utf-8"))

    all_primes = sieve_primes(LIMIT)
    primes = all_primes[2:]  # primes >= 5
    head_primes = [p for p in primes if p <= AXES[-1]]
    tail_primes = [p for p in primes if p > AXES[-1]]
    assert len(primes) == 6055

    # Precompute stage tables
    stage_tbl = {}
    for p in primes:
        fc, hc = ladder_caps(p)
        dl = stage_delta(p)
        choices = range(1, fc + 1) if p in AXES else (fc,)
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

    # Tail & fixed overflow
    b_rank = len(all_primes) - 1
    assert b_rank == 6056
    assert F(11, 4) ** 8 < b_rank
    assert 100 * (LIMIT.bit_length() - 1) <= 2 ** (LIMIT.bit_length() - 1)
    assert 1400 * (LIMIT + 1) ** 2 < 1485 * (LIMIT**2)
    tail_c = F(32, 27) * (F(100, 99) ** 3) / (b_rank**2 * 64 * 4)

    fixed_ov = ceil_f(SCALE * F(9, 2 * (3 ** (LIMIT.bit_length() - 3)))) + ceil_f(SCALE * F(3, LIMIT))
    for p in primes:
        fc, hc = ladder_caps(p)
        c_sat = stage_tbl[p][fc]["cf"]
        ax_term = F(0) if p in AXES else F(3) ** (1 - fc)
        fixed_ov += ceil_f(SCALE * c_sat * (ax_term + F(3) ** (1 - hc) / (p - 1)))
    assert fixed_ov == rec["summary"]["fixed"]

    # Compiled suffix backward functional for p > 23
    def back_step(V_vec, m1_c, m3_c, c_sub, p, a):
        st = stage_tbl[p][a]
        iw, dlcm = st["iw"], st["den_lcm"]
        num = [iw[0] * v for v in V_vec]
        for cw, tr in zip(iw[1:], moves[1:]):
            for old, new in tr:
                num[old] += cw * V_vec[new]
        V_next = [ceil_div(v, dlcm) for v in num]
        z, sc = st["z"], st["scale"]
        for i, n in enumerate(states):
            if n >= z:
                break
            V_next[i] += ceil_f(SCALE * (z - n) * sc)
        m1_next = ceil_f(m1_c * st["g1"] + SCALE * sc)
        m3_next = ceil_f(m3_c * st["g3"])
        c_next = c_sub + floor_f(SCALE * z * sc)
        return V_next, m1_next, m3_next, c_next

    V_suf = [0] * n_states
    M1_suf = 0
    M3_suf = ceil_f(SCALE * tail_c)
    CSUB_suf = 0
    for p in reversed(tail_primes):
        V_suf, M1_suf, M3_suf, CSUB_suf = back_step(V_suf, M1_suf, M3_suf, CSUB_suf, p, ladder_caps(p)[0])

    # 1. Cross-check ALL 486 corners via backward DP against Colab JSON (0-ulp)
    codex_corners = {tuple(int(ch) for ch in k): v for k, v in rec["corner_uppers_scaled"].items()}
    assert len(codex_corners) == 486
    back_corners: dict[tuple[int, ...], int] = {}

    def walk_back(depth: int, rev_sig: tuple[int, ...], payoff) -> None:
        if depth < 0:
            V_f, m1_f, m3_f, cs_f = back_step(*payoff, 5, 1)
            sig = tuple(reversed(rev_sig))
            val = m1_f + m3_f - cs_f + V_f[0] + fixed_ov
            assert val == codex_corners[sig], f"Backward corner mismatch at {sig}"
            back_corners[sig] = val
            return
        p = AXES[depth]
        for k in range(1, LEVELS[depth] + 1):
            walk_back(depth - 1, rev_sig + (k,), back_step(*payoff, p, k))

    walk_back(len(AXES) - 1, (), (V_suf, M1_suf, M3_suf, CSUB_suf))

    # 2. Independent AGY FORWARD-HEAD + COMPILED-SUFFIX pass over all 486 corners!
    def fwd_step(masses, m1, m3, mh, p, a):
        st = stage_tbl[p][a]
        z, sc = st["z"], st["scale"]
        az, bz = z.as_integer_ratio()
        puts = sum((az - bz * n) * w for n, w in zip(states, masses) if bz * n < az)
        mh_next = mh + ceil_f(F(bz * m1 - az * SCALE + puts, bz) * sc)
        iw, dlcm = st["iw"], st["den_lcm"]
        num = [iw[0] * w for w in masses]
        for cw, tr in zip(iw[1:], moves[1:]):
            for old, new in tr:
                num[new] += cw * masses[old]
        masses_next = [ceil_div(v, dlcm) for v in num]
        m1_next = ceil_f(m1 * st["g1"])
        m3_next = ceil_f(m3 * st["g3"])
        return masses_next, m1_next, m3_next, mh_next

    # Stage 5 is shared by all 486 corners
    init_5 = fwd_step([SCALE] + [0] * (n_states - 1), SCALE, SCALE, 0, 5, 1)
    fwd_head_corners: dict[tuple[int, ...], int] = {}
    max_bf_gap = 0

    def walk_fwd_head(depth: int, prefix_sig: tuple[int, ...], state) -> None:
        nonlocal max_bf_gap
        if depth == len(AXES):
            masses, m1, m3, mh = state
            tail_v = ceil_div(sum(v * w for v, w in zip(V_suf, masses)) + M1_suf * m1 + M3_suf * m3, SCALE) - CSUB_suf
            val = mh + tail_v + fixed_ov
            fwd_head_corners[prefix_sig] = val
            gap = abs(val - codex_corners[prefix_sig])
            if gap > max_bf_gap:
                max_bf_gap = gap
            return
        p = AXES[depth]
        for k in range(1, LEVELS[depth] + 1):
            walk_fwd_head(depth + 1, prefix_sig + (k,), fwd_step(*state, p, k))

    walk_fwd_head(0, (), init_5)
    assert len(fwd_head_corners) == 486 and max_bf_gap <= 10**7  # <= 1e-17 absolute diff!

    # 3. Full 6,055-prime FORWARD-ONLY anchor checks on 6 representative corners
    def full_forward(sig: tuple[int, ...]) -> int:
        smap = dict(zip(AXES, sig))
        masses, m1, m3, mh = [SCALE] + [0] * (n_states - 1), SCALE, SCALE, 0
        for p in primes:
            a = smap[p] if p in smap else ladder_caps(p)[0]
            masses, m1, m3, mh = fwd_step(masses, m1, m3, mh, p, a)
        return mh + ceil_f(m3 * tail_c) + fixed_ov

    anchors = (
        (1, 1, 1, 1, 1, 1),
        (2, 3, 3, 3, 3, 3),
        (1, 3, 1, 3, 1, 3),
        (2, 1, 2, 1, 2, 1),
        (2, 2, 2, 2, 2, 2),
        (1, 2, 3, 1, 2, 3),
    )
    max_anchor_diff = F(0)
    for sig in anchors:
        full_v = full_forward(sig)
        diff = abs(F(fwd_head_corners[sig] - full_v, SCALE))
        if diff > max_anchor_diff:
            max_anchor_diff = diff
        assert diff < F(1, 10**12), f"Anchor gap too large at {sig}: {float(diff)}"

    # 4. Optimize ladder bound on both Codex corners and AGY forward-head corners
    b_codex, int_codex = optimize_corners(back_corners, SCALE, "codex_back")
    b_agy, _ = optimize_corners(fwd_head_corners, SCALE, "agy_fwd_head")
    assert b_codex == F(30085200326468407090413838806007, 32855495400000000000000000000000)
    assert int_codex == rec["summary"]["intercept"]
    tot_codex = b_codex + F(113, 1365)
    tot_agy = b_agy + F(113, 1365)
    assert tot_codex == F(32805105806468407090413838806007, 32855495400000000000000000000000) < 1
    assert tot_agy < 1
    assert abs(tot_codex - tot_agy) < F(1, 10**16)

    print(f"CHECKED [L432 backward]: All 486 corners match Colab JSON (0-ulp), B_ladder={b_codex}")
    print(f"CHECKED [L432 total]:    B_ladder + 113/1365 = {tot_codex} ({float(tot_codex):.15f}) < 1")
    print(f"CHECKED [L432 fwd-head]: 486 corners max |fwd_head - codex| = {max_bf_gap} ulp ({max_bf_gap / SCALE:.3e}), tot_agy={float(tot_agy):.15f} < 1")
    print(f"CHECKED [L432 anchors]:  6 full 6055-prime forward passes max |head_suffix - full| = {float(max_anchor_diff):.3e} (< 1e-12)")
    print(f"Elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
