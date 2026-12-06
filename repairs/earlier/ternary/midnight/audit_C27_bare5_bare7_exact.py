"""<15s 100% ZERO-FLOAT exact-rational verification of the 4 C_{27} bare-5 + bare-7 exclusion cases (#871)
using STRICTLY TRUE e = 1 marginal slopes (first_cap(5) = 4/15, edge7_lo from S13 JSON, first_cap(7) = 3/14;
ZERO 1/3 overclaim, ZERO ambient 11/10647, ZERO t*s double-counting, ambient 100% UNTOUCHED, 600k sieve):
  1. C_{27} <= c_{45} <= D_2 WITH 21 in D_2 (c_{63} in D_2): delta = 8/405 + edge7_lo/27
  2. C_{27} <= c_{63} <= D_2 (21 in D_2, c_{63} in D_2):    delta = 4/405 + (edge7_lo + 3/14)/27
     (plus bonus subcase C_{27} <= c_{45} = c_{63} <= D_2: delta = 8/405 + (edge7_lo + 3/14)/27)
  3. C_{27} <= c_{45} <= D_2 WITH 21 in D_1 (c_{63} in D_1): delta = 8/405, idx_63 restricted to {0, 1}
  4. C_{27} <= D_2 general WITH 21 in D_2 (c_{63} in D_2): delta = 4/405 + edge7_lo/27"""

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

    s13_src = runpy.run_path(str(core["SOURCE"]))
    c5 = s13_src["first_cap"](5)
    c7 = s13_src["first_cap"](7)
    assert c5 == F(4, 15) and c7 == F(3, 14)

    # Exact thresholds when 27 IS effective:
    thr_half = F(1, 2)            # 0.500000000 (IMPOSSIBLE for any finite odd cover!)
    thr_729_ineff = F(731, 1458)  # 0.501371742 (27, 81, 243 eff, 729 ineff: 1/2 + 1/729 = 731/1458? Wait: 1/2 + 1/(2*729) = 730/1458? Check!)
    # Exact geometric lower bound after deleting 3, 9, 27, 81, 243:
    # 1 - 1/3 - 1/9 - 1/27 - 1/81 - 1/243 = 122/243. If 729 ineff, deeper >= 2187 delete <= 1/2187 + 1/6561 + ... = 1/1458.
    # So lambda >= 122/243 - 1/1458 = 731/1458 = 0.501371742! EXACT!
    thr_243_ineff = F(245, 486)   # 0.504115226 (27, 81 eff, 243 ineff: 41/81 - 1/486)
    thr_81_ineff = F(83, 162)     # 0.512345679 (27 eff, 81 ineff: 14/27 - 1/162)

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

    cand1 = {}  # C_27 <= c_45 <= D_2, 21 in D_2 (c_63 in D_2)
    cand2 = {}  # C_27 <= c_63 <= D_2, 21 in D_2 (c_63 in D_2, c_45 anywhere)
    cand2b = {} # C_27 <= c_45 = c_63 <= D_2
    cand3 = {}  # C_27 <= c_45 <= D_2, 21 in D_1 (c_63 in D_1)
    cand4 = {}  # C_27 <= D_2 general, 21 in D_2 (c_63 in D_2)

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
                base54 = 6 * sum(live) + 3 * amb_sum - 30 * low

                if idx_63 >= 2:
                    # 21 in D_2 (c_63 in D_2)
                    # Case 4: C_27 in any cell k of D_2
                    c4 = base54 - 2 * (min(live[2], live[3], live[4]) - low)
                    if low not in cand4 or cand4[low] < c4:
                        cand4[low] = c4

                    # Case 2: C_27 in c_63 <= D_2
                    c2 = base54 - 2 * (live[idx_63] - low)
                    if low not in cand2 or cand2[low] < c2:
                        cand2[low] = c2

                    # Case 1: C_27 in c_45 <= D_2 (with c_63 in D_2)
                    if idx_45 >= 2:
                        c1 = base54 - 2 * (live[idx_45] - low)
                        if low not in cand1 or cand1[low] < c1:
                            cand1[low] = c1
                        if idx_45 == idx_63:
                            if low not in cand2b or cand2b[low] < c1:
                                cand2b[low] = c1
                else:
                    # 21 in D_1 (c_63 in D_1)
                    # Case 3: C_27 in c_45 <= D_2
                    if idx_45 >= 2:
                        c3 = base54 - 2 * (live[idx_45] - low)
                        if low not in cand3 or cand3[low] < c3:
                            cand3[low] = c3

    def eval_cand(cand, delta_T2):
        worst = F(0)
        for low, c54 in cand.items():
            den = 1 - B + T - F(low, unit)
            assert den > 0
            upper = (T / 2 - delta_T2 + F(c54, 54 * unit)) / den
            if upper > worst:
                worst = upper
        return worst

    cases = [
        ("Case 1: C_27 <= c_45 <= D_2, 21 in D_2 (c_63 in D_2)", cand1, 2 * c5 / 27 + edge7_lo / 27),
        ("Case 2: C_27 <= c_63 <= D_2, 21 in D_2",               cand2, c5 / 27 + (edge7_lo + c7) / 27),
        ("Case 2b: C_27 <= c_45 = c_63 <= D_2",                  cand2b, 2 * c5 / 27 + (edge7_lo + c7) / 27),
        ("Case 3: C_27 <= c_45 <= D_2, 21 in D_1 (c_63 in D_1)", cand3, 2 * c5 / 27),
        ("Case 4: C_27 <= D_2 general, 21 in D_2 (c_63 in D_2)", cand4, c5 / 27 + edge7_lo / 27),
    ]

    print(f"=== 600k SIEVE (ambient 100% UNTOUCHED, TRUE e=1 SLOPES: c5=4/15, c7=3/14, edge7_lo={float(edge7_lo):.9f}) ===")
    print(f"  Thresholds: 1/2=0.500000 | 729(731/1458)={float(thr_729_ineff):.6f} | 243(245/486)={float(thr_243_ineff):.6f} | 81(83/162)={float(thr_81_ineff):.6f}")
    for name, cand, delta in cases:
        u = eval_cand(cand, delta)
        print(f"\n  [{name}]")
        print(f"    delta_T2     = {float(delta):.9f}")
        print(f"    lambda_upper = {float(u):.9f}")
        print(f"    exact        = {u}")
        print(
            f"    < 1/2? {u < thr_half} ({float(thr_half - u):+.6f}) | "
            f"< 729? {u < thr_729_ineff} ({float(thr_729_ineff - u):+.6f}) | "
            f"< 243? {u < thr_243_ineff} ({float(thr_243_ineff - u):+.6f}) | "
            f"< 81? {u < thr_81_ineff} ({float(thr_81_ineff - u):+.6f})"
        )

    print(f"\nelapsed = {time.perf_counter()-t0:.2f}s")
    print(f"script_sha256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
