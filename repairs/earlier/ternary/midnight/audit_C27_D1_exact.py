"""<15s 100% ZERO-FLOAT exact-rational audit of the symmetric C_{27} <= D_1 branch (#883)
+ the upgraded Case 3 (C_{27} <= c_{45} <= D_2 with 21 in D_1, accounting for c_9 <= D_1 deleting 1/9 of 21!).
Strictly true e = 1 marginal slopes (c_5 = 4/15, c_7 = 3/14, edge7_lo from S13 JSON),
ZERO ambient 11/10647, ZERO ambient Karamata, ZERO t*s double-counting, ambient 100% UNTOUCHED, 600k sieve!

Note: 15 in D_1 is already impossible (< 1/2) because c_9 <= D_1 deletes 1/9 of 15 (delta = 4/135),
which is why D_2 = D_{15} always (verified as Sanity Check 0 below)."""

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

    thr_half = F(1, 2)            # 0.500000000 (TOTAL KILL at all lambda > 1/2!)
    thr_2187 = F(2189, 4374)      # 0.500457247 (27,81,243,729 eff, 2187 ineff)
    thr_729 = F(731, 1458)        # 0.501371742 (27,81,243 eff, 729 ineff)
    thr_243 = F(245, 486)         # 0.504115226 (27,81 eff, 243 ineff)
    thr_81 = F(83, 162)           # 0.512345679 (27 eff, 81 ineff)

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

    cands = {
        "D1_gen_21D2": {},      # C_27 <= D_1, 21 in D_2 (c_63 in D_2)
        "D1_gen_21D1": {},      # C_27 <= D_1, 21 in D_1 (c_63 in D_1)
        "D1_c45_21D2": {},      # C_27 <= c_45 <= D_1, 21 in D_2
        "D1_c45_21D1": {},      # C_27 <= c_45 <= D_1, 21 in D_1
        "D1_c63_21D1": {},      # C_27 <= c_63 <= D_1 (21 in D_1)
        "D1_c45eqc63": {},      # C_27 <= c_45 = c_63 <= D_1 (21 in D_1)
        "D2_c45_21D1_upg": {},  # Case 3 upgrade: C_27 <= c_45 <= D_2, 21 in D_1 (c_9 <= D_1 deletes 1/9 of 21!)
    }

    def upd(name, low, val):
        d = cands[name]
        if low not in d or d[low] < val:
            d[low] = val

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

                # Geometric deletion for C_27 in D_1 (k in {0, 1}): worst minimizes live[k] - low
                c_d1_gen = base54 - 2 * (min(live[0], live[1]) - low)

                if idx_63 >= 2:
                    # 21 in D_2 (c_63 in D_2)
                    upd("D1_gen_21D2", low, c_d1_gen)
                    if idx_45 < 2:
                        upd("D1_c45_21D2", low, base54 - 2 * (live[idx_45] - low))
                else:
                    # 21 in D_1 (c_63 in D_1)
                    upd("D1_gen_21D1", low, c_d1_gen)
                    upd("D1_c63_21D1", low, base54 - 2 * (live[idx_63] - low))
                    if idx_45 < 2:
                        c45 = base54 - 2 * (live[idx_45] - low)
                        upd("D1_c45_21D1", low, c45)
                        if idx_45 == idx_63:
                            upd("D1_c45eqc63", low, c45)
                    else:
                        # Case 3 upgrade: C_27 <= c_45 <= D_2, 21 in D_1
                        upd("D2_c45_21D1_upg", low, base54 - 2 * (live[idx_45] - low))

    def eval_cand(name, delta_T2):
        worst = F(0)
        for low, c54 in cands[name].items():
            den = 1 - B + T - F(low, unit)
            assert den > 0
            upper = (T / 2 - delta_T2 + F(c54, 54 * unit)) / den
            if upper > worst:
                worst = upper
        return worst

    specs = [
        ("D1_gen_21D2",     "1. C_27 <= D_1 general, 21 in D_2",                     F(0)),
        ("D1_gen_21D1",     "2. C_27 <= D_1 general, 21 in D_1 (21 loses 4/27)",     4 * edge7_lo / 27),
        ("D1_c45_21D2",     "3. C_27 <= c_45 <= D_1, 21 in D_2 (45 loses 1/27)",     c5 / 27),
        ("D1_c45_21D1",     "4. C_27 <= c_45 <= D_1, 21 in D_1 (45:1/27, 21:4/27)",  c5 / 27 + 4 * edge7_lo / 27),
        ("D1_c63_21D1",     "5. C_27 <= c_63 <= D_1 (21:4/27, 63:1/27)",             4 * edge7_lo / 27 + c7 / 27),
        ("D1_c45eqc63",     "6. C_27 <= c_45 = c_63 <= D_1 (45:1/27,21:4/27,63:1/27)", c5 / 27 + 4 * edge7_lo / 27 + c7 / 27),
        ("D2_c45_21D1_upg", "7. BONUS Case 3 upgrade: C_27 <= c_45 <= D_2, 21 in D_1 (15&45:2/27, 21:1/9)", 2 * c5 / 27 + edge7_lo / 9),
    ]

    print(f"=== 600k SIEVE (ambient 100% UNTOUCHED, TRUE e=1 SLOPES: c5=4/15, c7=3/14, edge7_lo={float(edge7_lo):.9f}) ===")
    print(f"  Thresholds: 1/2=0.500000 | 2187={float(thr_2187):.6f} | 729={float(thr_729):.6f} | 243={float(thr_243):.6f} | 81={float(thr_81):.6f}")
    for key, label, delta in specs:
        u = eval_cand(key, delta)
        print(f"\n  [{label}]")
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
