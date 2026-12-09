"""HEURISTIC ONLY, NOT A BOUND. What the recursion from the prime 3 would give if every branch were
charged at most one and each word's labels could be split freely among the uncovered digits
(a scalar knapsack worst case). It ignores arrangements that differ from word to word.

Run from the archive root after diagnose.py's dependencies are available:
    python -B -X utf8 followups/unrestricted-gap/capped_heuristic.py
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diagnose as dg  # noqa: E402


def main():
    primes = dg.primes_upto(10 ** 7)
    k_top = dg.tail_seed(primes)
    small = primes[primes <= 10 ** 5]
    schedule = json.loads((dg.ROOT / "prime-powers/zero7/schedule.json").read_text())["a"]
    n = np.arange(dg.H + 1, dtype=np.float64)
    u, a_env, k_env = k_top * n ** 3, 0.0, k_top
    for p in small[small >= 37][::-1]:
        p = int(p)
        u, a_env, k_env = dg.stage(p, schedule[str(p)] / (p - 1.0), u, a_env, k_env, False, dg.H)
    base = (u[:dg.NS + 1].copy(), a_env, k_env)

    def run13(deltas):
        uu, aa, kk = base
        for p in [31, 29, 23, 19, 17, 13]:
            uu, aa, kk = dg.stage(p, deltas[p], uu, aa, kk, False, dg.NS, depth=30)
        return uu

    deltas = {p: 0.3 for p in [31, 29, 23, 19, 17, 13]}

    def objective(uu):
        return float(uu[4]) / 3 + 2 * float(uu[5]) / 3

    best = objective(run13(deltas))
    for _ in range(3):
        for p in deltas:
            grid = np.linspace(0.02, 0.5, 25)
            values = [objective(run13({**deltas, p: float(x)})) for x in grid]
            i = int(np.argmin(values))
            if values[i] < best - 1e-12:
                best, deltas[p] = values[i], float(grid[i])
    capped = np.minimum(1.0, run13(deltas)[:200])
    print("capped f13(1..8):", [round(float(x), 3) for x in capped[1:9]])
    for p in [11, 7, 5, 3]:
        new = np.ones_like(capped)
        for m in range(1, len(capped) - 60):
            a = m / (p - 1.0)
            if a >= 1:
                continue
            extra = a / (1 - a)  # mean extra labels per word on an uncovered digit
            slope = max((capped[m + j] - capped[m]) / j for j in range(1, 60))
            new[m] = min(1.0, capped[m] + extra * slope)
        capped = new
        print(f"prime {p}: capped values at n=1..6:", [round(float(x), 3) for x in capped[1:7]])


if __name__ == "__main__":
    main()
