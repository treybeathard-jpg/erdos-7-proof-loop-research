"""<15s 100% ZERO-FLOAT exact-rational TOTAL KILL (< 1/2 = 0.500000) of Case 1:
  C_{27} <= c_{45} <= D_2 WITH 21 in D_2 (c_{63} in D_2),
using STRICTLY TRUE e = 1 slopes (c_5 = 4/15, edge7_lo from S13 JSON; ZERO 1/3 overclaim,
ZERO ambient 11/10647, ZERO ambient Karamata, ZERO t*s double-counting, 600k sieve):
  Step 1: Verify across ALL 78,775 assignments (ambient 100% untouched) which configs survive >= 1/2.
  Step 2: Kill the sole surviving config D1=[55, 91], D2=[35, 143] strictly < 1/2 via the
          #845-audited head-8 {17, 19, 23, 29} + Karamata tail union (W = c_{17}*c_{19})!"""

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
KAR_SCRIPT = Path(
    r"C:\Users\researcher\.gemini\antigravity-cli\brain\8ca7f15a-3763-41ef-9194-38a957e69db4\scratch\audit_27_unconditional_kill.py"
)


def main():
    t0 = time.perf_counter()
    core = runpy.run_path(str(MIDNIGHT_DIR / "check_early_labels.py"))
    owner = runpy.run_path(str(MIDNIGHT_DIR / "check_five_cell_owners.py"))
    ft = runpy.run_path(str(FT_SCRIPT))
    kar = runpy.run_path(str(KAR_SCRIPT))
    B, T_bg, _z, _normal, packs, labels = owner["table"]()

    s13_data = json.loads(S13_JSON.read_bytes())["summary"]
    edge7_lo = F(int(s13_data["edges_and_vertices"]["7"]["edges_scaled"][0][0]), int(s13_data["scale"]))
    assert edge7_lo == F(44089340242448969908321, 10**24)
    c5 = F(4, 15)
    delta_T2 = 2 * c5 / 27 + edge7_lo / 27
    thr_half = F(1, 2)
    limit = 600000

    # --- STEP 1: All 78,775 assignments (ambient 100% untouched) for Case 1 ---
    tables_live = {}
    normal = None
    for a5 in (F(1), F(11, 15), F(7, 15)):
        for a7 in (F(1), F(11, 14)):
            live_tbl, std_tbl = ft["build_full_tail_caps"](core, a5, a7, limit=limit)
            tables_live[(a5, a7)] = live_tbl
            if a5 == F(1) and a7 == F(1):
                normal = std_tbl

    unit1 = lcm(
        *(v.denominator for v in normal.values()),
        *(v.denominator for tbl in tables_live.values() for v in tbl.values()),
    )
    normal_i = {k: int(v * unit1) for k, v in normal.items()}
    tbl_i = {pair: {k: int(v * unit1) for k, v in tbl.items()} for pair, tbl in tables_live.items()}

    cand1 = {}
    for loc in product(range(7), repeat=6):
        st = [0] * 7
        for i, site in enumerate(loc):
            st[site] |= 1 << i
        f1, f2 = st[:2]
        if f1 not in packs or f2 not in packs:
            continue
        keys = [(f1, f1 | t) for t in st[2:4]] + [(f2, f2 | t) for t in st[4:7]]
        amb_sum = sum(normal_i[k] for k in keys) + normal_i[f1, f1]

        # Case 1: C_27 <= c_45 <= D_2 (idx_45 in {2,3,4}), 21 in D_2 (idx_63 in {2,3,4})
        for idx_45 in (2, 3, 4):
            for idx_63 in (2, 3, 4):
                live = []
                for i in range(5):
                    a5 = F(1) if i < 2 else F(11, 15)
                    if i == idx_45:
                        a5 = F(7, 15)
                    a7 = F(11, 14) if i == idx_63 else F(1)
                    live.append(tbl_i[(a5, a7)][keys[i]])
                low = min(live)
                c54 = 6 * sum(live) + 3 * amb_sum - 30 * low - 2 * (live[idx_45] - low)
                key = (f1, f2, low)
                if key not in cand1 or cand1[key] < c54:
                    cand1[key] = c54

    res1 = {}
    for (f1, f2, low), c54 in cand1.items():
        den = 1 - B + T_bg - F(low, unit1)
        upper = (T_bg / 2 - delta_T2 + F(c54, 54 * unit1)) / den
        k = (f1, f2)
        if k not in res1 or upper > res1[k]:
            res1[k] = upper

    to_labels = lambda mask: [d for i, d in enumerate(labels) if mask >> i & 1]
    surv_half = [(k, v) for k, v in sorted(res1.items(), key=lambda kv: kv[1], reverse=True) if v >= thr_half]
    print(f"=== STEP 1 (All 78,775 assignments, 600k, ambient 100% untouched) ===")
    print(f"  Survivors >= 1/2: {len(surv_half)}")
    for k, v in sorted(res1.items(), key=lambda kv: kv[1], reverse=True)[:4]:
        print(f"    D1={str(to_labels(k[0])):10s} D2={str(to_labels(k[1])):10s} -> {float(v):.9f} (vs 1/2 = {float(thr_half - v):+.6f})")
    assert len(surv_half) == 1 and to_labels(surv_half[0][0][0]) == [55, 91] and to_labels(surv_half[0][0][1]) == [35, 143]

    # --- STEP 2: Sole survivor D1=[55, 91], D2=[35, 143] + head-8 {17,19,23,29} + Karamata ---
    cs, packs_hi, cap_r0 = kar["build_hi_r0"](core, limit)
    OV = F(11, 10647)
    W_max = cs[17] * cs[19]
    cap_r0_kar = {k: kar["karamata_union_cap"](v, W_max) for k, v in cap_r0.items()}

    unique_states = set()
    for loc in product(range(7), repeat=6):
        st = [0] * 7
        for i, site in enumerate(loc):
            st[site] |= 1 << i
        f1, f2 = st[:2]
        if f1 not in packs_hi or f2 not in packs_hi:
            continue
        unique_states.add((f1, f2, tuple(sorted(st[2:4])), tuple(sorted(st[4:7]))))

    a_pairs = [(a5, a7) for a5 in (F(1), F(11, 15), F(7, 15)) for a7 in (F(1), F(11, 14))]
    X_d1 = {ap: ap[1] * cs[5] * cs[11] + ap[0] * cs[7] * cs[13] - OV for ap in a_pairs}
    X_d2 = {ap: cs[5] * cs[7] + (ap[0] * ap[1]) * cs[11] * cs[13] - OV for ap in a_pairs}
    W_d1 = {ap: ap[0] * ap[1] - X_d1[ap] for ap in a_pairs}
    W_d2 = {ap: ap[0] * ap[1] - X_d2[ap] for ap in a_pairs}
    amb_d1_lo = cs[5] * cs[11] + cs[7] * cs[13]
    amb_d2_lo = cs[5] * cs[7] + cs[11] * cs[13]

    live_d1_f = {ap: {k: X_d1[ap] + W_d1[ap] * v for k, v in cap_r0_kar.items()} for ap in a_pairs}
    live_d2_f = {ap: {k: X_d2[ap] + W_d2[ap] * v for k, v in cap_r0_kar.items()} for ap in a_pairs}
    amb_d1_f = {k: amb_d1_lo + v for k, v in cap_r0.items()}
    amb_d2_f = {k: amb_d2_lo + v for k, v in cap_r0.items()}

    unit2 = lcm(
        *(v.denominator for d in live_d1_f.values() for v in d.values()),
        *(v.denominator for d in live_d2_f.values() for v in d.values()),
        *(v.denominator for v in amb_d1_f.values()),
        *(v.denominator for v in amb_d2_f.values()),
    )
    live_d1 = {ap: {k: int(v * unit2) for k, v in d.items()} for ap, d in live_d1_f.items()}
    live_d2 = {ap: {k: int(v * unit2) for k, v in d.items()} for ap, d in live_d2_f.items()}
    amb_d1 = {k: int(v * unit2) for k, v in amb_d1_f.items()}
    amb_d2 = {k: int(v * unit2) for k, v in amb_d2_f.items()}
    amb_untouched_sum = 3 * amb_d1[(0, 63)] + 3 * amb_d2[(0, 63)]

    ap_table = []
    for idx_45 in (2, 3, 4):
        for idx_63 in (2, 3, 4):
            row = []
            for i in range(5):
                a5 = F(1) if i < 2 else F(11, 15)
                if i == idx_45:
                    a5 = F(7, 15)
                a7 = F(11, 14) if i == idx_63 else F(1)
                row.append((a5, a7))
            ap_table.append((idx_45, row))

    print(f"\n=== STEP 2 (Sole survivor D1=[55,91], D2=[35,143] + head-8 + Karamata, 600k) ===")
    for use_amb_hi in (False, True):
        cand2 = {}
        for f1_hi, f2_hi, d1_deep, d2_deep in unique_states:
            k0 = (f1_hi, f1_hi | d1_deep[0])
            k1 = (f1_hi, f1_hi | d1_deep[1])
            k2 = (f2_hi, f2_hi | d2_deep[0])
            k3 = (f2_hi, f2_hi | d2_deep[1])
            k4 = (f2_hi, f2_hi | d2_deep[2])
            if use_amb_hi:
                amb_sum = amb_d1[k0] + amb_d1[k1] + amb_d1[(f1_hi, f1_hi)] + amb_d2[k2] + amb_d2[k3] + amb_d2[k4]
            else:
                amb_sum = amb_untouched_sum

            for idx_45, row in ap_table:
                vs = (
                    live_d1[row[0]][k0],
                    live_d1[row[1]][k1],
                    live_d2[row[2]][k2],
                    live_d2[row[3]][k3],
                    live_d2[row[4]][k4],
                )
                low = min(vs)
                c54 = 6 * sum(vs) + 3 * amb_sum - 30 * low - 2 * (vs[idx_45] - low)
                if low not in cand2 or cand2[low] < c54:
                    cand2[low] = c54

        worst = F(0)
        for low, c54 in cand2.items():
            den = 1 - B + T_bg - F(low, unit2)
            upper = (T_bg / 2 - delta_T2 + F(c54, 54 * unit2)) / den
            if upper > worst:
                worst = upper

        tag = "head-8 + amb uses {17..29} owners (NO amb 11/10647, NO amb Karamata)" if use_amb_hi else "head-8 + ambient 100% UNTOUCHED"
        print(f"  [{tag}]")
        print(f"    lambda_upper       = {float(worst):.9f} | < 1/2 TOTAL KILL? : {worst < thr_half} (margin = {float(thr_half - worst):+.9f})")
        print(f"    exact              = {worst}")

    print(f"\nelapsed = {time.perf_counter()-t0:.2f}s")
    print(f"script_sha256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
