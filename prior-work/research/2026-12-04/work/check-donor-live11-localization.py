"""Exact scalar splice with a physical first digit fixed at 11."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from math import lcm
from pathlib import Path
import platform
import runpy


UNIT = 10**22
LIMIT = 300_000
TESTS = (31, 97, 157, 997, 3001)
CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def ceil(x):
    return -(-x.numerator // x.denominator)


def cubemoment(p, gamma):
    return 1 + gamma * F(7 * p * p - 2 * p + 1, (p - 1)**3)


def starter_control():
    gamma = F(55, 3)
    assert gamma / 11 > 1 and gamma / 11**2 < 1
    seed = {2: 1 - gamma / 11**2}
    seed.update({j: 10 * gamma / 11**j for j in range(3, 22)})
    omitted = gamma / 11**21
    assert sum(seed.values()) + omitted == 1
    mean = 2 + gamma / (11 * 10)
    cubic = cubemoment(11, gamma) + 7 * (1 - gamma / 11)
    assert mean == F(13, 6) and cubic == F(3443, 300)
    assert sum(j * w for j, w in seed.items()) < mean
    return seed, mean, cubic


def propagate(stages, seed, mean, cubic):
    z_max = max(1 + (p - 5) * delta / 4 for p, delta in stages)
    states = {n for n in seed if n < z_max}
    for factor in (2, 3, 5, 7):
        expanded = set()
        for n in states:
            while n < z_max:
                expanded.add(n)
                n *= factor
        states = expanded
    grid = sorted(states)
    index = {n: i for i, n in enumerate(grid)}
    moves = [[index[n*d] for n in grid if n*d < z_max] for d in range(2, 9)]
    probabilities = [ceil(seed.get(n, F(0)) * UNIT) for n in grid]
    omitted = ceil((1 - sum(seed.values())) * UNIT)
    full_mean, full_cube = ceil(mean * UNIT), ceil(cubic * UNIT)
    charges = []
    for p, delta in stages:
        d = p - 5
        a, b = delta.as_integer_ratio()
        threshold = 4 * b + d * a
        credit = threshold * omitted
        for n, mass in zip(grid, probabilities):
            if 4 * b * n >= threshold:
                break
            credit += (threshold - 4 * b * n) * mass
        charge = F(4 * b * full_mean - threshold * UNIT + credit, d * (b - a))
        charges.append(ceil(charge))
        c = F(b, b - a)
        gamma = c * F(p - 1, d)
        first = gamma / p
        law = [1 - first] + [first * F(p - 1, p**j) for j in range(1, 8)]
        omitted += ceil((1 - sum(law)) * UNIT)
        radix = lcm(*(w.denominator for w in law))
        weights = [int(radix*w) for w in law]
        next_probabilities = [weights[0] * mass for mass in probabilities]
        for weight, destinations in zip(weights[1:], moves):
            for mass, destination in zip(probabilities, destinations):
                next_probabilities[destination] += weight * mass
        probabilities = [-(-w // radix) for w in next_probabilities]
        full_mean = ceil(full_mean * (1 + c/d))
        full_cube = ceil(full_cube * cubemoment(p, gamma))
    return charges, full_cube


def tail_bound(primes, cube):
    rank = len(primes) - 1
    ell = 8
    while 11**(ell + 1) < rank * 4**(ell + 1):
        ell += 1
    assert 11**ell < rank * 4**ell
    assert 14*(LIMIT + 1)**2 < 15*(LIMIT - 4)*LIMIT
    coefficient = F(2048, 27) * F(LIMIT, LIMIT - 4)**3 / (rank**2 * ell**2 * (2*ell - 12))
    return F(ceil(cube * coefficient), UNIT)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    pin(args.core, CORE_SHA)
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    default = F(schedule["default"])
    overrides = {int(p): F(d) for p, d in schedule["stages"].items()}
    assert default == F(1, 2) and overrides[13] == overrides[17] == 0
    core = runpy.run_path(str(args.core))
    primes = core["primes_through"](LIMIT)
    stages = [(p, overrides.get(p, default)) for p in primes if p >= 13]
    tiny = stages[:15]
    eta = F(5, 3)
    old_seed = {1: 1 - eta/11} | {d: 10*eta/11**d for d in range(2, 21)}
    check, _ = propagate(tiny, old_seed, 1 + eta/10, cubemoment(11, eta))
    old_upper, old_tail, _ = core["scalar_remainders"](primes, tiny, 4, [])
    assert F(sum(check), UNIT) == old_upper - old_tail
    conditional, cube = propagate(stages, *starter_control())
    short = [(p, d) for p, d in stages if p <= max(TESTS)]
    no11, _ = propagate(short, {1: F(1)}, F(1), F(1))
    tail = tail_bound(primes, cube)
    results = []
    for stop in TESTS:
        early = F(sum(cost for (p, _), cost in zip(short, no11) if p <= stop), UNIT)
        late = F(sum(cost for (p, _), cost in zip(stages, conditional) if p > stop), UNIT)
        total = early + late + tail
        results.append({
            "cutoff": stop, "early_no11": str(early), "late_conditional11": str(late),
            "analytic_tail": str(tail), "upper": str(total), "strict": total < 1, "decimal": float(total),
        })
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "archived_core_sha256": CORE_SHA, "schedule_sha256": SCHEDULE_SHA,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "conditional_starter_mean": "13/6", "conditional_starter_third_moment": "3443/300",
        "tiny_saturated_regression_matches": True, "results": results,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
