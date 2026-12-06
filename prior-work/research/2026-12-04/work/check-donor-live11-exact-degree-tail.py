"""Exact high-degree coefficient tail for the fixed live-11 localization."""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import isqrt
from pathlib import Path
import platform


SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
LOCAL_SHA = "619da70f515a11a367dcc4464d8189b821dbe4039f12b3c3966b9e1be9c63e30"
DEGREE = 6
CUTOFF = 997


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return json.loads(data)


def truncated_product(factors, degree):
    coefficients = [F(1)] + [F(0)] * degree
    for factor in factors:
        coefficients = [
            sum(coefficients[i] * factor[j-i] for i in range(j+1))
            for j in range(degree+1)
        ]
    return coefficients


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("localization", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    source = pin(args.localization, LOCAL_SHA)
    schedule = pin(args.schedule, SCHEDULE_SHA)
    base = F(next(row["upper"] for row in source["results"] if row["cutoff"] == CUTOFF))
    root = [F(0), F(1), *(F(55, 3) / 11**e for e in range(2, DEGREE + 1))]
    root_total = F(7, 6)
    gamma = {}
    for p in range(13, CUTOFF + 1):
        if all(p % d for d in range(2, isqrt(p) + 1)):
            delta = F(schedule["stages"].get(str(p), schedule["default"]))
            gamma[p] = F(p - 1, p - 5) / (1 - delta)
    tails = [[F(1), *(g / p**e for e in range(1, DEGREE+1))] for p, g in gamma.items()]
    tiny = [root, *tails[:2]]
    direct = [F(0)] * (DEGREE+1)
    for i, j, k in product(range(DEGREE+1), repeat=3):
        if i + j + k <= DEGREE:
            direct[i+j+k] += tiny[0][i] * tiny[1][j] * tiny[2][k]
    assert direct == truncated_product(tiny, DEGREE)
    low = truncated_product([root, *tails], DEGREE)
    total = root_total
    for p, g in gamma.items():
        total *= 1 + g / (p - 1)
    # Remove the purely 11-adic rows from both the product and low coefficients.
    mixed_total = total - root_total
    mixed_low = [all_terms - pure for all_terms, pure in zip(low, root)]
    tail = 4 * (mixed_total - sum(mixed_low))
    previous = 4 * (mixed_total - sum(mixed_low[:-1]))
    assert 0 <= tail < previous and base + tail < 1 < base + previous
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "localization_sha256": LOCAL_SHA, "schedule_sha256": SCHEDULE_SHA,
        "degree_cap": DEGREE, "greatest_prime_cap": CUTOFF,
        "modulus_upper_with_factor_11": 11*CUTOFF**(DEGREE-1),
        "splice_base": str(base), "exact_high_degree_upper": str(tail),
        "strict_total": str(base+tail), "decimal_total": float(base+tail),
        "degree_5_total_above_one": str(base+previous),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
