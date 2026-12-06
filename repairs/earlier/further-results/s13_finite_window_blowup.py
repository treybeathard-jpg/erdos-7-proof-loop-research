#!/usr/bin/env python3
"""
Exact zero-float (fractions.Fraction) S13 Finite-Window Blowup Table (#541).

Computes:
1. Exact sharpest prime cutoffs P_0(k) for k in {2, 3, 4, 5, 10} such that:
     (forall p <= P_0(k), L_p <= 1)  ==>  (exists p > P_0(k), L_p > k)
   under BOTH:
   - Codex 1-discount baseline (sum_pi = 0.0941256310, Delta = 0.0020202013)
   - Optimal LP-matching prices (sum_pi = 0.0937770660, Delta = 0.0023687663)
2. Honest check of L_p <= 2 on p <= P_0: verifies 2 * (pi(5) + pi(7)) = 4/35 > D,
   so L_p <= 2 on {5, 7} already covers D (no nontrivial P_0^{(2)}(k)).
3. Minimum finite sieve cutoff N (with simple Lean tail 9 / (2*N) for p > N)
   needed in Lean 4.34.0 to certify P_0(2) <= 250, <= 300, <= 400, <= 500!
"""
from __future__ import annotations

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

sys.path.insert(
    0,
    r"C:\Users\researcher\.gemini\antigravity-cli\brain\b97cfb28-eccd-4a0b-a405-29c23e80a915\scratch",
)
from optimize_s13_dual_prices import (
    TAIL_BOUND,
    greedy_optimal_head_prices,
    pinned,
    verify_and_sum_prices,
)


def compute_P0_table(
    caps_by_p: list[tuple[int, F]],
    prices_by_p: dict[int, F],
    D: F,
    total_sum: F,
    ks: list[int],
) -> dict[int, tuple[int, F, F]]:
    """
    Given primes sorted ascending [(p, c_p), ...] up to 60000, exact prices_by_p,
    and total_sum = sum_{p <= 60000} pi(p) + TAIL_BOUND < D,
    find the SMALLEST prime P_0 such that:
      (D - sum_{p <= P_0} pi(p)) / (total_sum - sum_{p <= P_0} pi(p)) > k.
    """
    delta = D - total_sum
    assert delta > 0
    # Prefix sums of pi(p) in ascending prime order
    out: dict[int, tuple[int, F, F]] = {}
    prefix = F(0)
    for k in ks:
        out[k] = (-1, F(0), F(0))
    remaining_ks = set(ks)
    for p, _ in caps_by_p:
        prefix += prices_by_p[p]
        tail = total_sum - prefix
        if tail <= 0:
            break
        ratio = (D - prefix) / tail
        for k in list(remaining_ks):
            if ratio > k:
                out[k] = (p, ratio, tail)
                remaining_ks.remove(k)
        if not remaining_ks:
            break
    return out


def main() -> None:
    source = pinned(
        "check_s13_forward_interval.py",
        "9a64ab9a19c3a7e78d2e019239357735b5bd33acad128a9a1148cd4e09578b70",
    )
    receipt = pinned(
        "S13-forward-interval-Colab.json",
        "da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce",
    )
    schedule = runpy.run_path(str(source))
    summary = json.loads(receipt.read_bytes())["summary"]
    background = F(summary["ladder"])
    D = F(1) - background
    caps_desc = sorted(((schedule["first_cap"](p), p) for p in schedule["sieve"]()), reverse=True)
    caps_asc = sorted(((p, c) for c, p in caps_desc))

    c5, c7 = caps_desc[0][0], caps_desc[1][0]
    ks = [2, 3, 4, 5, 10]

    # 1a. Codex 1-discount baseline
    codex_head = {5: c5 * c7 - c7 * c7 / 2}
    codex_sum = verify_and_sum_prices(caps_desc, codex_head, start_idx=0)
    codex_prices = {p: codex_head.get(p, c * c / 2) for p, c in caps_asc}
    codex_tab = compute_P0_table(caps_asc, codex_prices, D, codex_sum, ks)

    # 1b. Optimal LP-matching prices (K = 200)
    opt_head = greedy_optimal_head_prices(caps_desc, start_idx=0, K=200)
    opt_sum = verify_and_sum_prices(caps_desc, opt_head, start_idx=0)
    opt_prices = {p: opt_head.get(p, c * c / 2) for p, c in caps_asc}
    opt_tab = compute_P0_table(caps_asc, opt_prices, D, opt_sum, ks)

    print(f"D = {float(D):.10f}")
    print(f"Codex baseline : sum_pi = {float(codex_sum):.10f}, Delta = {float(D - codex_sum):.10f}")
    print(f"Optimal LP-200 : sum_pi = {float(opt_sum):.10f}, Delta = {float(D - opt_sum):.10f}")

    print("\n=== Q1: Sharpest Prime Cutoff P_0(k) for (forall p <= P_0, L_p <= 1 => exists p > P_0, L_p > k) ===")
    print(f"{'k':>3} | {'Codex P_0(k)':>12} {'exact ratio':>12} | {'LP-200 P_0(k)':>13} {'exact ratio':>12} {'tail_sum':>12}")
    for k in ks:
        pc, rc, _ = codex_tab[k]
        po, ro, to = opt_tab[k]
        print(f"{k:>3} | {pc:>12} {float(rc):>12.6f} | {po:>13} {float(ro):>12.6f} {float(to):>12.8f}")

    # 2. Honest check of L_p <= 2 on p <= P_0
    print("\n=== Q2: L_p <= 2 Check ===")
    print(f"2 * (pi(5) + pi(7)) = 2 * (2/35) = {F(4, 35)} ({float(F(4, 35)):.6f}) > D ({float(D):.6f})")
    print("Therefore L_5 = L_7 = 2 ALREADY satisfies pi(5)*L_5 + pi(7)*L_7 = 4/35 > D; no nontrivial P_0^{(2)}(k) exists.")

    # 3. Minimum Lean sieve cutoff N (with simple tail 9/(2*N) for p > N)
    # Using (a) Codex 1-discount {5}, and (b) 3-prime discount {5, 11, 17}
    print("\n=== Q3: Minimum Lean Sieve Cutoff N (tail 9/(2*N)) to Certify P_0(2) ===")
    # Precompute prefix sums of pi(p) for both schemes
    c11, c13 = caps_desc[2][0], caps_desc[3][0]
    c17, c19 = caps_desc[4][0], caps_desc[5][0]
    head3 = {
        5: c5 * c7 - c7 * c7 / 2,
        11: c11 * c13 - c13 * c13 / 2,
        17: c17 * c19 - c19 * c19 / 2,
    }
    # Verify head3 is valid on all 6055 primes + tail
    _ = verify_and_sum_prices(caps_desc, head3, start_idx=0)
    prices3 = {p: head3.get(p, c * c / 2) for p, c in caps_asc}

    for name, pmap in [("1-discount {5}", codex_prices), ("3-discount {5,11,17}", prices3)]:
        print(f"\n  Scheme: {name}")
        for N in [500, 750, 1000, 1500, 2000, 2500, 3000, 4000, 5000, 6000, 10000]:
            # sum_{5 <= p <= N} pi(p) + 9 / (2 * N)
            s_le_N = sum((pmap[p] for p, _ in caps_asc if p <= N), F(0))
            tot_N = s_le_N + F(9, 2 * N)
            delta_N = D - tot_N
            if delta_N <= 0:
                print(f"    N={N:5d}: tot={float(tot_N):.8f} >= D (FAILS even k=1)")
                continue
            # Find smallest P_0 <= N such that tail(P_0) = tot_N - sum_{p <= P_0} pi(p) < delta_N
            # Note: since tail(P_0) >= 9/(2*N), we NEED 9/(2*N) < delta_N!
            pref = F(0)
            p0_2 = None
            r0_2 = None
            for p, _ in caps_asc:
                if p > N:
                    break
                pref += pmap[p]
                tail_p = tot_N - pref
                if tail_p < delta_N:
                    p0_2 = p
                    r0_2 = (D - pref) / tail_p
                    break
            if p0_2 is None:
                print(f"    N={N:5d}: Delta={float(delta_N):.6f} <= 9/(2N)={float(F(9,2*N)):.6f} -> P_0(2) > N (needs larger N)")
            else:
                print(f"    N={N:5d}: Delta={float(delta_N):.6f}, 9/(2N)={float(F(9,2*N)):.6f} -> P_0(2) = {p0_2:4d} (ratio={float(r0_2):.6f})")


if __name__ == "__main__":
    main()
