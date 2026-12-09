"""How far is the stage-by-stage distortion bound from the unrestricted Erdos #7 statement?

EXPLORATORY, FLOATING POINT, NOT A PROOF. This re-implements the scalar ("diagonal") stage
recursion written out in prime-powers/zero7/FROZEN-STATEMENT-ZERO7K-v4.md (Propositions B.2-B.4,
C.1, C.2) with numpy doubles, checks it against the archived exact values of f_7(1..6), and then
removes exponent caps to measure the gap.

    f_p(n) = upper bound on the expected total distortion charge from prime p onward when
             every tail word has n active labels at the current prefix.
    f_p(n) < 1  certifies: no n-fold system of congruences on primes >= p covers the integers.

Run from the archive root (needs numpy; about six minutes):
    python -B -I -X utf8 followups/unrestricted-gap/diagnose.py
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
H = 24576          # table size for the suffix primes 37..99991 (same cutoff as the archive)
NS = 4096          # table size kept for the small-prime stages (envelope used beyond it)
SMALL = [31, 29, 23, 19, 17, 13, 11, 7, 5, 3]


def primes_upto(limit):
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    return np.nonzero(sieve)[0]


def tail_seed(primes):
    """Far tail above 1e7 (Prop. B.2) and Horner recursion over (1e5, 1e7] (Prop. B.3)."""
    k = 1792.0 / (621.0 * 1e14)
    for q in primes[primes > 10 ** 5][::-1]:
        m = float(q - 1)
        k = (32.0 / 27.0) / m ** 3 + (1 + 14 / m + 24 / m ** 2 + 12 / m ** 3) * k
    return k


def stage(p, delta, u_next, a_next, k_next, capped, nmax, depth=None):
    """One stage of the diagonal recursion. `capped` means the exponent of p is at most one."""
    n = np.arange(nmax + 1, dtype=np.float64)
    idx0 = np.arange(nmax + 1)
    c = 1.0 / (1.0 - delta)
    if capped:
        a = n / p
        a_p = c / p + a_next * (1 + c / p)
        k_p = k_next * (1 + 7 * c / p)
        idx = 2 * idx0
        f2 = np.where(idx <= nmax, u_next[np.minimum(idx, nmax)], a_next * 2 * n + k_next * 8 * n ** 3)

        def v(rho):
            return (1 - rho / p) * u_next + (rho / p) * f2
    else:
        m = p - 1.0
        a = n / m
        a_p = c / m + a_next * (1 + c / m)
        k_p = k_next * (1 + c * (7 * p * p - 2 * p + 1) / m ** 3)
        if depth is None:
            depth = max(4, int(math.ceil(40 / math.log10(p))))
        acc = np.zeros(nmax + 1)
        for t in range(1, depth + 1):
            idx = idx0 * (1 + t)
            ft = np.where(idx <= nmax, u_next[np.minimum(idx, nmax)],
                          a_next * (1 + t) * n + k_next * ((1 + t) * n) ** 3)
            acc += (m / p ** (t + 1)) * ft

        def v(rho):
            return (1 - rho / p) * u_next + rho * acc
    g = c * np.maximum(a - delta, 0.0)
    kappa = 1.0 / (1.0 - np.minimum(a, delta))
    u = g + np.maximum(v(kappa), v(np.full_like(a, c)) - (c - kappa) / c)
    u = np.minimum(u, a_p * n + k_p * n ** 3)
    u[0] = 0.0
    return u, a_p, k_p


def main():
    primes = primes_upto(10 ** 7)
    k_top = tail_seed(primes)
    small_primes = primes[primes <= 10 ** 5]
    schedule = json.loads((ROOT / "prime-powers/zero7/schedule.json").read_text())["a"]

    n = np.arange(H + 1, dtype=np.float64)
    u, a_env, k_env = k_top * n ** 3, 0.0, k_top
    kept = {}
    for p in small_primes[small_primes >= 37][::-1]:
        p = int(p)
        u, a_env, k_env = stage(p, schedule[str(p)] / (p - 1.0), u, a_env, k_env, False, H)
        if p in (37, 47, 61, 97, 199, 499, 997):
            kept[p] = u.copy()
    base = (u[:NS + 1].copy(), a_env, k_env)

    def run_from(start, deltas, capped=()):
        uu, aa, kk = base
        for p in SMALL:
            if p < start:
                break
            uu, aa, kk = stage(p, deltas[p], uu, aa, kk, p in capped, NS, depth=(60 if p <= 7 else 30))
        return uu

    def optimise(start, objective):
        deltas = {p: 0.3 for p in SMALL}
        best = objective(run_from(start, deltas))
        for _ in range(3):
            for p in SMALL:
                if p < start:
                    continue
                grid = np.linspace(0.02, 0.5, 25)
                values = [objective(run_from(start, {**deltas, p: float(x)})) for x in grid]
                i = int(np.argmin(values))
                if values[i] < best - 1e-12:
                    best, deltas[p] = values[i], float(grid[i])
        return best, deltas

    out = {"note": "exploratory floating point; not a proof", "k_top": k_top,
           "A37": a_env, "K37": k_env}

    # A. validation against the archived exact values (caps as in ZERO-7K)
    archived = {31: 10 / 31, 29: 8 / 29, 23: 8 / 23, 19: 6 / 19, 17: 6 / 17, 13: 4 / 13, 11: 3 / 11,
                7: 1 / 3, 5: 0.5, 3: 0.5}
    check = run_from(7, archived, capped={11, 13, 17, 19, 23, 29, 31})
    out["A_validation_f7"] = {"reproduced": [float(check[k]) for k in range(1, 7)],
                              "archived_exact_rounded": [0.020917, 0.300010, 1.214199, 2.596298, 4.375784, 6.333319]}
    print("A. f7(1..6) reproduced:", [round(float(check[k]), 6) for k in range(1, 7)], flush=True)

    # B. every exponent cap removed, recursion started at the prime 3
    best, deltas = optimise(3, lambda uu: float(uu[1]))
    out["B_unrestricted_f3_1"] = {"value": best, "thresholds": {str(p): deltas[p] for p in SMALL}}
    print("B. unrestricted bound f3(1):", round(best, 4), flush=True)

    # C. certification ladder: what an odd covering presents (even spreading) vs what is certified
    mean_field, k = {}, 1.0
    for p in [int(q) for q in primes[(primes >= 3) & (primes <= 1000)]]:
        mean_field[p] = k
        k = k * (p - k) / (p - 1 - k)
    ladder = []
    for start in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        certified, values = 0, {}
        for t in range(1, 16):
            b, _ = optimise(start, lambda uu, t=t: float(uu[t]))
            values[t] = b
            if b < 1:
                certified = t
            else:
                break
        ladder.append({"prime": start, "even_spreading_multiplicity": mean_field[start],
                       "certified_multiplicity": certified, "values": values})
        print(f"C. prime {start}: needs {mean_field[start]:.2f}, certified {certified},",
              {t: round(x, 3) for t, x in values.items()}, flush=True)
    for p in sorted(kept):
        cert = int(np.max(np.nonzero(kept[p][1:2000] < 1)[0]) + 1)
        ladder.append({"prime": p, "even_spreading_multiplicity": mean_field[p], "certified_multiplicity": cert})
        print(f"C. prime {p}: needs {mean_field[p]:.2f}, certified {cert}", flush=True)
    out["C_ladder"] = ladder

    # D. value of the bound along the even-spreading path
    def mix(uu, level):
        lo = math.floor(level)
        w = level - lo
        return (1 - w) * float(uu[lo]) + w * float(uu[lo + 1])

    path = []
    for start in [13, 17, 19, 23, 29, 31]:
        b, _ = optimise(start, lambda uu, s=start: mix(uu, mean_field[s]))
        path.append({"prime": start, "multiplicity": mean_field[start], "bound": b})
        print(f"D. even spreading reaching {start} at multiplicity {mean_field[start]:.3f}: bound {b:.4f}", flush=True)
    for p in sorted(kept):
        b = mix(kept[p], mean_field[p])
        path.append({"prime": p, "multiplicity": mean_field[p], "bound": b})
        print(f"D. even spreading reaching {p} at multiplicity {mean_field[p]:.3f}: bound {b:.6f}", flush=True)
    out["D_even_spreading_path"] = path

    (HERE / "results.json").write_text(json.dumps(out, indent=1) + "\n")
    print("wrote", HERE / "results.json")


if __name__ == "__main__":
    sys.exit(main())
