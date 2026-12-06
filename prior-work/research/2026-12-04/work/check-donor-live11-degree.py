"""Exact generating-function tail for all high-degree early mixed 11 classes."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from math import isqrt, prod
from pathlib import Path
import platform


LOCALIZATION_SHA = "619da70f515a11a367dcc4464d8189b821dbe4039f12b3c3966b9e1be9c63e30"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
CUTOFF = 997
DEGREE = 12


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("localization", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    localization = pin(args.localization, LOCALIZATION_SHA)
    schedule = pin(args.schedule, SCHEDULE_SHA)
    assert localization["schedule_sha256"] == SCHEDULE_SHA
    entry = next(row for row in localization["results"] if row["cutoff"] == CUTOFF)
    assert entry["strict"]
    primes = [p for p in range(13, CUTOFF + 1) if all(p % d for d in range(2, isqrt(p) + 1))]
    thresholds = schedule["stages"]
    parameter = 2
    gamma11 = F(55, 3)
    early11 = parameter + gamma11 * F(parameter**2, 11 * (11 - parameter))
    factors = []
    for p in primes:
        delta = F(thresholds.get(str(p), schedule["default"]))
        gamma = F(p - 1, p - 5) / (1 - delta)
        factors.append(1 + gamma * F(parameter, p - parameter))
    high_degree = 4 * early11 * prod(factors) / parameter**(DEGREE + 1)
    base = F(entry["upper"])
    total = base + high_degree
    assert total < 1
    derived_degree = min(
        degree for degree in range(DEGREE + 1)
        if base + high_degree * parameter**(DEGREE - degree) < 1
    )
    derived_bound = base + high_degree * parameter**(DEGREE - derived_degree)
    assert derived_degree == 10 and derived_bound < 1
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "schedule_sha256": SCHEDULE_SHA, "localization_sha256": LOCALIZATION_SHA,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "cutoff": CUTOFF, "degree": DEGREE, "generating_parameter": parameter,
        "primes_in_product": len(primes),
        "strongest_degree_from_same_weighted_product": derived_degree,
        "modulus_upper_with_factor_11": 11 * CUTOFF**(derived_degree - 1),
        "high_degree_upper": str(high_degree), "high_degree_decimal": float(high_degree),
        "total_approx": float(total), "strict_upper": str(total),
        "derived_total_approx": float(derived_bound), "derived_strict_upper": str(derived_bound),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
