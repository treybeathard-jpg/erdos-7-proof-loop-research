"""100% ZERO-FLOAT exact-rational verification of the 4-line Full-Tail Coprime Independence Identity:
  On any live height-2 cell c with discarded bare-{5,7} survival u = (1-t)(1-s) >= u_min = a5*a7,
  fixed coprime head event E_fixed (using primes in S_fixed <= {5,7,11,13}) with excess <= X_fixed,
  and ALL remaining live onsets Z (strictly disjoint from S_fixed by the no-shared-prime-repeat
  matching hypothesis, so Z is independent of A ∪ B ∪ E_fixed!), with P(Z) <= T_rem:
    P(A ∪ B ∪ E_fixed ∪ Z) - (1 - u_min)
      = (1 - z) * [ (1 - u) - (1 - u_min) + x_fixed ] + u_min * z
      <= (1 - z) * X_fixed + u_min * z
      = X_fixed + (u_min - X_fixed) * z
      <= X_fixed + (u_min - X_fixed) * T_rem  (since 0 <= z <= T_rem <= 1 and u_min >= X_fixed)!

Tests ALL 78,775 assignments x ALL 25 (c_45, c_63) pairs at BOTH 60k AND 600k sieves,
with ambient 100% UNTOUCHED (ZERO ambient 11/10647, ZERO t*s double-counting),
against:
  - 29/54 = 0.537037037 (UNCONDITIONAL 27-FORCING!)
  - 2351/4374 = 0.537494284 (2187-forcing)
  - 785/1458 = 0.538408779 (729-forcing)"""

from fractions import Fraction as F
import hashlib
from itertools import combinations, product
from math import lcm
from pathlib import Path
import runpy
import time

MIDNIGHT_DIR = Path(__file__).resolve().parent


def sieve_primes(limit):
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0] = bs[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if bs[i]:
            bs[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [p for p in range(5, limit + 1) if bs[p]]


def build_full_tail_caps(core, a5, a7, limit=60000):
    """Exact matching caps with:
      - bare-5/7 discount (a5, a7)
      - exact 11/10647 coprime overlap when fixed has 2 disjoint edges in {5,7,11,13}
      - exact full-tail coprime independence: for ANY fixed mask f on {5,7,11,13}:
          E_fixed uses primes in used(f), and EVERY remaining edge in mask \ f + tail
          uses primes disjoint from used(f) (and from 5,7 if not in used(f))!
        Specifically:
          - If fixed has 2 edges (covers ALL of {5,7,11,13}):
              X_fixed = fixed_union_cap(f, a5, a7) (with -11/10647)
              Z = tail rest[4] (100% coprime to {5,7,11,13}!)
              Total = X_fixed + (a5 * a7 - X_fixed) * rest[4]
          - If fixed has 1 edge (p, q) == (5, 7) (i.e. 35):
              X_fixed = c_5 * c_7 (mod 35)
              Z = ALL remaining matching edges (100% {5,7}-free, coprime to 35!)
              Total = X_fixed + (a5 * a7 - X_fixed) * Z_cap
          - Otherwise (fixed empty or 1 edge not (5,7)):
              fall back to standard conservative (a5, a7) matching cap (NO extra saving!)."""
    s = runpy.run_path(str(core["SOURCE"]))
    primes = s["sieve"]() if limit == 60000 else sieve_primes(limit)
    cs = {p: s["first_cap"](p) for p in primes}
    order = sorted(cs, key=cs.get, reverse=True)
    h = order[:4]
    assert h == [5, 7, 11, 13] and cs[11] < F(1, 5)
    OV = cs[5] * cs[7] * cs[11] * cs[13]
    assert OV == F(11, 10647)
    thresh = F(3, limit)
    m = sum(v > thresh for v in cs.values()) // 2 * 2
    rest = {m: F(9, 2 * limit) + sum(core["up"](cs[p] ** 2 / 2) for p in order[m:])}
    for i in range(m - 2, 3, -2):
        rest[i] = rest[i + 2] + core["up"](cs[order[i]] * cs[order[i + 1]])
    edges = list(combinations(h, 2))

    def pair_fac(p, q):
        f = F(1)
        if p != 5 and q != 5:
            f *= a5
        if p != 7 and q != 7:
            f *= a7
        return f

    b0 = {5: a7, 7: a5, 11: a5 * a7, 13: a5 * a7}
    packs = {}
    for mask in range(64):
        used = [p for i, edge in enumerate(edges) if mask >> i & 1 for p in edge]
        if len(set(used)) != len(used):
            continue
        free = sorted((p for p in h if p not in used), key=lambda p: b0[p] * cs[p], reverse=True)
        r = len(free)
        packs[mask] = (a5 * a7) * rest[4 + r] + sum(b0[p] * cs[p] * cs[q] for p, q in zip(free, order[4 : 4 + r]))

    # Standard (a5, a7) cap table (fallback)
    std = {}
    for fixed in packs:
        for allowed in range(64):
            if fixed & allowed != fixed:
                continue
            std[fixed, allowed] = max(
                completion
                + sum(
                    cs[p] * cs[q] * pair_fac(p, q) * (1 if allowed >> i & 1 else F(1, 5))
                    for i, (p, q) in enumerate(edges)
                    if mask >> i & 1
                )
                for mask, completion in packs.items()
                if mask & fixed == fixed
            )

    # Full-tail coprime cap table
    # Edge indices: (5,7)=0, (5,11)=1, (5,13)=2, (7,11)=3, (7,13)=4, (11,13)=5
    assert edges == [(5, 7), (5, 11), (5, 13), (7, 11), (7, 13), (11, 13)]
    u_min = a5 * a7
    res = {}
    for fixed in packs:
        f_edges = [edges[i] for i in range(6) if fixed >> i & 1]
        for allowed in range(64):
            if fixed & allowed != fixed:
                continue
            if len(f_edges) == 2:
                # All 4 primes {5,7,11,13} fixed-matched!
                # Unique matching is mask == fixed; Z = rest[4] (100% coprime to {5,7,11,13}).
                (p1, q1), (p2, q2) = f_edges
                X_fixed = cs[p1] * cs[q1] * pair_fac(p1, q1) + cs[p2] * cs[q2] * pair_fac(p2, q2) - OV
                assert u_min > X_fixed > 0
                assert rest[4] < 1
                res[fixed, allowed] = X_fixed + (u_min - X_fixed) * rest[4]
            elif f_edges == [(5, 7)]:
                # 35 = 5*7 is fixed! Every remaining onset is 100% {5,7}-free (coprime to 35)!
                X_fixed = cs[5] * cs[7]
                assert u_min > X_fixed > 0
                # Maximize Z_cap over the 2 matchings extending fixed={(5,7)}:
                #   (a) add (11,13) with factor 1 if allowed>>5&1 else 1/5, plus rest[4]
                #   (b) leave 11,13 free: c_11*c_17 + c_13*c_19 + rest[6]
                z_add143 = cs[11] * cs[13] * (F(1) if allowed >> 5 & 1 else F(1, 5)) + rest[4]
                z_free = cs[11] * cs[order[4]] + cs[13] * cs[order[5]] + rest[6]
                Z_cap = max(z_add143, z_free)
                assert Z_cap < 1
                res[fixed, allowed] = X_fixed + (u_min - X_fixed) * Z_cap
            else:
                res[fixed, allowed] = std[fixed, allowed]
    return res, std


def run_limit(core, B, T, packs, labels, limit):
    tables_live = {}
    normal = None
    for a5 in (F(1), F(11, 15), F(7, 15)):
        for a7 in (F(1), F(11, 14)):
            live_tbl, std_tbl = build_full_tail_caps(core, a5, a7, limit=limit)
            tables_live[(a5, a7)] = live_tbl
            if a5 == F(1) and a7 == F(1):
                normal = std_tbl  # 100% UNTOUCHED ambient!

    unit = lcm(
        *(v.denominator for v in normal.values()),
        *(v.denominator for tbl in tables_live.values() for v in tbl.values()),
    )
    normal_i = {k: int(v * unit) for k, v in normal.items()}
    tbl_i = {pair: {k: int(v * unit) for k, v in tbl.items()} for pair, tbl in tables_live.items()}

    thr_27 = F(29, 54)
    thr_2187 = F(2351, 4374)
    thr_729 = F(785, 1458)

    cand = {}
    for loc in product(range(7), repeat=6):
        st = [0] * 7
        for i, site in enumerate(loc):
            st[site] |= 1 << i
        f1, f2 = st[:2]
        if f1 not in packs or f2 not in packs:
            continue
        keys = [(f1, f1 | t) for t in st[2:4]] + [(f2, f2 | t) for t in st[4:7]]
        amb_sum = sum(normal_i[k] for k in keys) + normal_i[f1, f1]

        for idx_45 in range(5):
            for idx_63 in range(5):
                live = []
                for i in range(5):
                    a5 = F(1) if i < 2 else F(11, 15)
                    if i == idx_45:
                        a5 = F(11, 15) if i < 2 else F(7, 15)
                    a7 = F(11, 14) if i == idx_63 else F(1)
                    live.append(tbl_i[(a5, a7)][keys[i]])
                low = min(live)
                const = 2 * sum(live) + amb_sum - 10 * low
                key = (f1, f2, low)
                if key not in cand or cand[key] < const:
                    cand[key] = const

    res = {}
    for (f1, f2, low), const in cand.items():
        den = 1 - B + T - F(low, unit)
        assert den > 0
        upper = (T / 2 + F(const, 18 * unit)) / den
        k = (f1, f2)
        if k not in res or upper > res[k]:
            res[k] = upper

    to_labels = lambda mask: [d for i, d in enumerate(labels) if mask >> i & 1]
    mx_k, mx_v = max(res.items(), key=lambda kv: kv[1])
    no27 = [(k, v) for k, v in res.items() if v >= thr_27]
    no2187 = [(k, v) for k, v in res.items() if v >= thr_2187]
    no729 = [(k, v) for k, v in res.items() if v >= thr_729]
    print(f"\n=== SIEVE LIMIT = {limit} (c_45 + c_63 + Full-Tail Coprime Independence, ambient 100% UNTOUCHED) ===")
    print(f"  Global lambda_upper       = {float(mx_v):.9f} at D1={to_labels(mx_k[0])}, D2={to_labels(mx_k[1])}")
    print(f"  Exact fraction            = {mx_v}")
    print(f"  27 FORCED (< 29/54)?      : {mx_v < thr_27} (margin = {float(thr_27 - mx_v):+.9f})")
    print(f"  2187 FORCED (< 2351/4374)?: {mx_v < thr_2187} (margin = {float(thr_2187 - mx_v):+.9f})")
    print(f"  729 FORCED (< 785/1458)?  : {mx_v < thr_729} (margin = {float(thr_729 - mx_v):+.9f})")
    print(f"  Surviving >= 29/54 (27)   : {len(no27)} | >= 2187: {len(no2187)} | >= 729: {len(no729)}")
    for k, v in sorted(res.items(), key=lambda kv: kv[1], reverse=True)[:8]:
        print(f"    D1={str(to_labels(k[0])):10s} D2={str(to_labels(k[1])):10s} -> {float(v):.9f} (vs 27 = {float(thr_27 - v):+.6f})")


def main():
    t0 = time.perf_counter()
    core = runpy.run_path(str(MIDNIGHT_DIR / "check_early_labels.py"))
    owner = runpy.run_path(str(MIDNIGHT_DIR / "check_five_cell_owners.py"))
    B, T, _z, _normal, packs, labels = owner["table"]()

    for limit in (60000, 600000):
        run_limit(core, B, T, packs, labels, limit)

    print(f"\nelapsed = {time.perf_counter()-t0:.2f}s")
    print(f"script_sha256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
