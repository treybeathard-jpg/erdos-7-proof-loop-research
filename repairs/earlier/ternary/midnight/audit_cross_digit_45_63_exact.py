"""<10s 100% ZERO-FLOAT exact-rational audit of cross-digit separation for c_{63} and c_{45} (#892)
with ZERO C_{27} assumption (600k sieve, ambient 100% UNTOUCHED, strictly true e = 1 slopes, ZERO t*s):
  - Crucial physics check on c_{45} not<= D_{15} (15 in D_2, c_{45} in D_1):
      Since S13 has bare = 1 for p = 5, BOTH 15 and 45 are extra phases at identical slope c_5 = 4/15,
      so moving c_{45} from D_2 to D_1 preserves integral e_5 = 4/9 (ZERO e_5 saving; tested explicitly!).
  - Exact bare-7 (bare = 2) cross-digit savings (with a_7 = 1 on ALL 5 cells — ZERO c_{63} 11/14 discount!):
      1. 21 in D_1 AND c_{63} <= D_2: c_9 deletes 1/9 of 21 AND e_7 = 0 on all L_2
         -> delta_T2 = edge7_lo/9 + (c_7 - edge7_lo)/9 = c_7/9 = 1/42 = 0.023809524!
      1b. 21 in D_1 AND c_{63} = c_9: c_9 deletes 1/9 of 21 AND 1/9 of 63
         -> delta_T2 = 2*edge7_lo/9 + (c_7 - edge7_lo)/9 = (edge7_lo + c_7)/9 = 0.028708339!
      2. 21 in D_2 AND c_{63} <= D_1: e_7 = 0 on all L_2
         -> delta_T2 = (c_7 - edge7_lo)/9 = 0.018910708!
      3. 15 in D_2 AND c_{45} <= D_1 (c_{63} <= D_{21} normal): delta_T2 = 0 (only idx_45 in {0, 1}).
      4. BOTH c_{45} <= D_1 AND c_{63} not<= D_{21} (tested for both 21 in D_1 and 21 in D_2!)."""

from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import lcm
from pathlib import Path
import runpy
import time

MIDNIGHT_DIR = Path(__file__).resolve().parent
S13_JSON = Path(
    r"C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\outputs\S13-forward-interval-Colab.json"
)
FT_SCRIPT = Path(
    r"C:\Users\researcher\.gemini\antigravity-cli\brain\8ca7f15a-3763-41ef-9194-38a957e69db4\scratch\audit_27_full_tail_coprime_kill.py"
)


def main():
    t0 = time.perf_counter()
    core = runpy.run_path(str(MIDNIGHT_DIR / "check_early_labels.py"))
    owner = runpy.run_path(str(MIDNIGHT_DIR / "check_five_cell_owners.py"))
    ft = runpy.run_path(str(FT_SCRIPT))
    B, T, _z, _normal, packs, labels = owner["table"]()

    s13_data = json.loads(S13_JSON.read_bytes())["summary"]
    edge7_lo = F(int(s13_data["edges_and_vertices"]["7"]["edges_scaled"][0][0]), int(s13_data["scale"]))
    assert edge7_lo == F(44089340242448969908321, 10**24)
    c7 = F(3, 14)

    thr_half = F(1, 2)            # 0.500000000 (TOTAL KILL at all lambda > 1/2!)
    thr_729 = F(731, 1458)        # 0.501371742 (with 27 eff, 729 ineff)
    thr_243 = F(245, 486)         # 0.504115226 (with 27 eff, 243 ineff)
    thr_81 = F(83, 162)           # 0.512345679 (with 27 eff, 81 ineff)
    thr_27 = F(29, 54)            # 0.537037037 (27 ineff)

    limit = 600000
    tables_live = {}
    normal = None
    for a5 in (F(1), F(11, 15), F(7, 15)):
        for a7 in (F(1), F(11, 14)):
            live_tbl, std_tbl = ft["build_full_tail_caps"](core, a5, a7, limit=limit)
            tables_live[(a5, a7)] = live_tbl
            if a5 == F(1) and a7 == F(1):
                normal = std_tbl

    unit = lcm(
        *(v.denominator for v in normal.values()),
        *(v.denominator for tbl in tables_live.values() for v in tbl.values()),
    )
    normal_i = {k: int(v * unit) for k, v in normal.items()}
    tbl_i = {pair: {k: int(v * unit) for k, v in tbl.items()} for pair, tbl in tables_live.items()}

    # Two candidate pools with a_7 = 1 on ALL 5 cells (NO c_63 11/14 discount when c_63 not<= D_21!):
    #   - pool_all45: idx_45 in {0..4}, a_7 = 1 everywhere
    #   - pool_d1_45: idx_45 in {0, 1} (c_45 <= D_1), a_7 = 1 everywhere
    # Plus Case 3 (c_45 <= D_1 with normal c_63 <= D_21, so idx_63 in {0..4} with a_7 = 11/14 on idx_63):
    #   - pool_case3: idx_45 in {0, 1}, idx_63 in {0..4}
    pool_all45 = {}
    pool_d1_45 = {}
    pool_case3 = {}

    def upd(d, low, const):
        if low not in d or d[low] < const:
            d[low] = const

    for loc in product(range(7), repeat=6):
        st = [0] * 7
        for i, site in enumerate(loc):
            st[site] |= 1 << i
        f1, f2 = st[:2]
        if f1 not in packs or f2 not in packs:
            continue
        keys = [(f1, f1 | t) for t in st[2:4]] + [(f2, f2 | t) for t in st[4:7]]
        amb_sum = sum(normal_i[k] for k in keys) + normal_i[f1, f1]

        # Pools with a_7 = 1 everywhere (zero bare-7 discount on live)
        for idx_45 in range(5):
            live = []
            for i in range(5):
                a5 = F(1) if i < 2 else F(11, 15)
                if i == idx_45:
                    a5 = F(11, 15) if i < 2 else F(7, 15)
                live.append(tbl_i[(a5, F(1))][keys[i]])
            low = min(live)
            const = 2 * sum(live) + amb_sum - 10 * low
            upd(pool_all45, low, const)
            if idx_45 < 2:
                upd(pool_d1_45, low, const)

        # Case 3: c_45 <= D_1 (idx_45 in {0, 1}), c_63 normal (idx_63 in {0..4})
        for idx_45 in (0, 1):
            for idx_63 in range(5):
                live = []
                for i in range(5):
                    a5 = F(1) if i < 2 else F(11, 15)
                    if i == idx_45:
                        a5 = F(11, 15)
                    a7 = F(11, 14) if i == idx_63 else F(1)
                    live.append(tbl_i[(a5, a7)][keys[i]])
                low = min(live)
                const = 2 * sum(live) + amb_sum - 10 * low
                upd(pool_case3, low, const)

    def eval_pool(pool, delta_T2):
        worst = F(0)
        for low, const in pool.items():
            den = 1 - B + T - F(low, unit)
            assert den > 0
            upper = (T / 2 - delta_T2 + F(const, 18 * unit)) / den
            if upper > worst:
                worst = upper
        return worst

    cases = [
        ("1.  21 in D_1 AND c_63 <= D_2 (c_63 not<= D_21, a_7=1)",       pool_all45, c7 / 9),
        ("1b. 21 in D_1 AND c_63 = c_9  (c_9 deletes 21 & 63, a_7=1)",   pool_all45, (edge7_lo + c7) / 9),
        ("2.  21 in D_2 AND c_63 <= D_1 (c_63 not<= D_21, a_7=1)",       pool_all45, (c7 - edge7_lo) / 9),
        ("3.  15 in D_2 AND c_45 <= D_1 (normal c_63, delta_T2=0)",      pool_case3, F(0)),
        ("4a. BOTH c_45 <= D_1 AND (21 in D_1, c_63 <= D_2, a_7=1)",     pool_d1_45, c7 / 9),
        ("4b. BOTH c_45 <= D_1 AND (21 in D_2, c_63 <= D_1, a_7=1)",     pool_d1_45, (c7 - edge7_lo) / 9),
    ]

    print(f"=== 600k SIEVE (ambient 100% UNTOUCHED, ZERO C_27 ASSUMPTION, TRUE e=1 SLOPES) ===")
    print(f"  Thresholds: 1/2=0.500000 | 729={float(thr_729):.6f} | 243={float(thr_243):.6f} | 81={float(thr_81):.6f} | 27={float(thr_27):.6f}")
    for name, pool, delta in cases:
        u = eval_pool(pool, delta)
        print(f"\n  [{name}]")
        print(f"    delta_T2     = {float(delta):.9f}")
        print(f"    lambda_upper = {float(u):.9f}")
        print(f"    exact        = {u}")
        print(
            f"    < 1/2? {u < thr_half} ({float(thr_half - u):+.6f}) | "
            f"< 729? {u < thr_729} ({float(thr_729 - u):+.6f}) | "
            f"< 243? {u < thr_243} ({float(thr_243 - u):+.6f}) | "
            f"< 81? {u < thr_81} ({float(thr_81 - u):+.6f})"
        )

    print(f"\nelapsed = {time.perf_counter()-t0:.2f}s")
    print(f"script_sha256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
