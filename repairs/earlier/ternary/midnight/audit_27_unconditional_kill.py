"""<4s 100% ZERO-FLOAT exact-rational verification of UNCONDITIONAL 27-FORCING (< 29/54 = 0.537037037)
on the SOLE remaining >= 29/54 survivor (D1=[55, 91], D2=[35, 143], from audit_27_full_tail_coprime_kill.py
which already killed all other 78,774 / 78,775 assignments strictly < 29/54 at BOTH 60k and 600k!).

Adds the 2-line pure-rational Karamata / Majorization Independent-Union Upper Bound on the
mutually-coprime p >= 17 tail Z:
  For ANY mutually independent events E_1,...,E_k with 0 <= w_i <= W < 1 and sum w_i <= T:
    prod (1 - w_i) >= (1 - W)^n * (1 - r)   where n = floor(T / W), r = T - n*W in [0, W)
  Proof (2-line induction):
    - if a + b <= W: (1-a)(1-b) - (1-(a+b)) = a*b >= 0
    - if a + b >= W: (1-a)(1-b) - (1-W)(1-(a+b-W)) = (W-a)(W-b) >= 0.
  Hence P(Z) = 1 - prod (1 - w_i) <= 1 - (1 - W)^n * (1 - r), with W = c_17 * c_19!

ZERO ambient 11/10647, ZERO t*s double-counting, tested BOTH with ambient 100% UNTOUCHED
and with head-8 ambient, at BOTH 60k and 600k sieves!"""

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


def karamata_union_cap(T, W):
    """Exact pure-rational upper bound on 1 - prod(1 - w_i) for 0 <= w_i <= W, sum w_i <= T."""
    assert 0 <= T and 0 < W < 1
    n = int(T // W)
    r = T - n * W
    assert 0 <= r < W
    return F(1) - ((F(1) - W) ** n) * (F(1) - r)


def build_hi_r0(core, limit):
    s = runpy.run_path(str(core["SOURCE"]))
    primes = s["sieve"]() if limit == 60000 else sieve_primes(limit)
    cs = {p: s["first_cap"](p) for p in primes}
    order = sorted(cs, key=cs.get, reverse=True)
    assert order[:8] == [5, 7, 11, 13, 17, 19, 23, 29]
    thresh = F(3, limit)
    m = sum(v > thresh for v in cs.values()) // 2 * 2
    rest = {m: F(9, 2 * limit) + sum(core["up"](cs[p] ** 2 / 2) for p in order[m:])}
    for i in range(m - 2, 7, -2):
        rest[i] = rest[i + 2] + core["up"](cs[order[i]] * cs[order[i + 1]])

    h_hi = [17, 19, 23, 29]
    edges_hi = list(combinations(h_hi, 2))
    non_allow_fac = cs[5]  # 4/15, strictly conservative

    packs_r0 = {}
    for mask in range(64):
        used = [p for i, edge in enumerate(edges_hi) if mask >> i & 1 for p in edge]
        if len(set(used)) != len(used):
            continue
        free = [p for p in h_hi if p not in used]
        r = len(free)
        packs_r0[mask] = rest[8 + r] + sum(core["up"](cs[p] * cs[q]) for p, q in zip(free, order[8 : 8 + r]))

    cap_r0 = {}
    for fixed in packs_r0:
        for allowed in range(64):
            if fixed & allowed != fixed:
                continue
            cap_r0[fixed, allowed] = max(
                completion
                + sum(
                    cs[p] * cs[q] * (F(1) if allowed >> i & 1 else non_allow_fac)
                    for i, (p, q) in enumerate(edges_hi)
                    if mask >> i & 1
                )
                for mask, completion in packs_r0.items()
                if mask & fixed == fixed
            )
    return cs, set(packs_r0), cap_r0


def main():
    t0 = time.perf_counter()
    core = runpy.run_path(str(MIDNIGHT_DIR / "check_early_labels.py"))
    owner = runpy.run_path(str(MIDNIGHT_DIR / "check_five_cell_owners.py"))
    B, T_bg, _z, _normal, _packs_lo, _labels_lo = owner["table"]()

    OV = F(11, 10647)
    thr_27 = F(29, 54)

    for limit in (60000, 600000):
        cs, packs_hi, cap_r0 = build_hi_r0(core, limit)
        assert cs[5] * cs[7] * cs[11] * cs[13] == OV
        W_max = cs[17] * cs[19]  # max cap of any single {5,7,11,13}-free onset!

        # Apply exact pure-rational Karamata independent-union cap to EVERY live tail cap_r0[k]
        cap_r0_kar = {k: karamata_union_cap(v, W_max) for k, v in cap_r0.items()}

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

        # Test BOTH:
        #   (1) NO head-8 split at all (just cap_r0_kar[(0,63)] + ambient 100% untouched!)
        #   (2) head-8 split with ambient 100% untouched
        #   (3) head-8 split with ambient using {17..29} owners (NO amb 11/10647, NO amb Karamata!)
        live_d1_f = {ap: {k: X_d1[ap] + W_d1[ap] * v for k, v in cap_r0_kar.items()} for ap in a_pairs}
        live_d2_f = {ap: {k: X_d2[ap] + W_d2[ap] * v for k, v in cap_r0_kar.items()} for ap in a_pairs}
        amb_d1_f = {k: amb_d1_lo + v for k, v in cap_r0.items()}
        amb_d2_f = {k: amb_d2_lo + v for k, v in cap_r0.items()}

        unit = lcm(
            *(v.denominator for d in live_d1_f.values() for v in d.values()),
            *(v.denominator for d in live_d2_f.values() for v in d.values()),
            *(v.denominator for v in amb_d1_f.values()),
            *(v.denominator for v in amb_d2_f.values()),
        )
        live_d1 = {ap: {k: int(v * unit) for k, v in d.items()} for ap, d in live_d1_f.items()}
        live_d2 = {ap: {k: int(v * unit) for k, v in d.items()} for ap, d in live_d2_f.items()}
        amb_d1 = {k: int(v * unit) for k, v in amb_d1_f.items()}
        amb_d2 = {k: int(v * unit) for k, v in amb_d2_f.items()}
        amb_untouched_sum = 3 * amb_d1[(0, 63)] + 3 * amb_d2[(0, 63)]

        ap_table = []
        for idx_45 in range(5):
            for idx_63 in range(5):
                row = []
                for i in range(5):
                    a5 = F(1) if i < 2 else F(11, 15)
                    if i == idx_45:
                        a5 = F(11, 15) if i < 2 else F(7, 15)
                    a7 = F(11, 14) if i == idx_63 else F(1)
                    row.append((a5, a7))
                ap_table.append(row)

        print(f"\n=== SIEVE LIMIT = {limit} | SOLE SURVIVOR D1=[55,91], D2=[35,143] + Karamata Tail Union (W = c17*c19) ===")
        # Mode 0: NO head-8 split, ambient 100% untouched!
        k_full = (0, 63)
        worst0 = F(0)
        for row in ap_table:
            v0 = live_d1[row[0]][k_full]
            v1 = live_d1[row[1]][k_full]
            v2 = live_d2[row[2]][k_full]
            v3 = live_d2[row[3]][k_full]
            v4 = live_d2[row[4]][k_full]
            low = min(v0, v1, v2, v3, v4)
            const = 2 * (v0 + v1 + v2 + v3 + v4) + amb_untouched_sum - 10 * low
            den = 1 - B + T_bg - F(low, unit)
            upper = (T_bg / 2 + F(const, 18 * unit)) / den
            if upper > worst0:
                worst0 = upper
        print(f"  [NO head-8 split, ambient 100% UNTOUCHED]")
        print(f"    lambda_upper         = {float(worst0):.9f} | 27 FORCED (< 29/54)? : {worst0 < thr_27} (margin = {float(thr_27 - worst0):+.9f})")
        print(f"    exact                = {worst0}")

        for use_amb_hi in (False, True):
            cand = {}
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

                for row in ap_table:
                    v0 = live_d1[row[0]][k0]
                    v1 = live_d1[row[1]][k1]
                    v2 = live_d2[row[2]][k2]
                    v3 = live_d2[row[3]][k3]
                    v4 = live_d2[row[4]][k4]
                    low = min(v0, v1, v2, v3, v4)
                    const = 2 * (v0 + v1 + v2 + v3 + v4) + amb_sum - 10 * low
                    if low not in cand or cand[low] < const:
                        cand[low] = const

            worst = F(0)
            for low, const in cand.items():
                den = 1 - B + T_bg - F(low, unit)
                assert den > 0
                upper = (T_bg / 2 + F(const, 18 * unit)) / den
                if upper > worst:
                    worst = upper

            tag = "head-8 + amb uses {17..29} owners (NO amb 11/10647, NO amb Karamata)" if use_amb_hi else "head-8 + ambient 100% UNTOUCHED"
            print(f"  [{tag}]")
            print(f"    lambda_upper         = {float(worst):.9f} | 27 FORCED (< 29/54)? : {worst < thr_27} (margin = {float(thr_27 - worst):+.9f})")
            print(f"    exact                = {worst}")

    print(f"\nelapsed = {time.perf_counter()-t0:.2f}s")
    print(f"script_sha256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
