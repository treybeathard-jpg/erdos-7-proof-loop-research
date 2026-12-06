"""Exact forward replay of all occupancy corners for the mixed separation bound.

Run with python -I -B -X utf8 check_mixed_separation_forward64.py.
The two pre-existing checker sources must be in the same directory.
"""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
from itertools import product
from json import dumps
from math import lcm
from pathlib import Path
from runpy import run_path
from subprocess import check_output
from sys import executable
from typing import NamedTuple


F = Fraction
ROOT = Path(__file__).resolve().parent
CAPPED = ROOT / "check_odd_mixed_cofactor_repeat_capped.py"
PRIMARY = ROOT / "check_odd_bare_prime_multiplicity.py"
OUTPUT = ROOT / "Mixed-separation-forward64.json"
LIMIT = 60_000
SCALE = 10**24
FACTOR_CAP = 10
VARIABLE_PRIMES = (7, 11, 13, 17, 19, 23)


def divide_up(numerator, denominator):
    return -(-numerator // denominator)


def ceil(ratio):
    return divide_up(ratio.numerator, ratio.denominator)


class Stage(NamedTuple):
    threshold: F
    charge_scale: F
    law: tuple[int, ...]
    law_denominator: int
    mean_multiplier: F
    cubic_multiplier: F


def make_stage(p, bare, higher, delta):
    survivor = 1 - F(bare, p) - F(higher, p * (p - 1))
    assert survivor > 0
    den = (p - 1) * survivor
    first = F(1, p) / (survivor * (1 - delta))
    law = [1 - first]
    law.extend(first * F(p - 1, p**(k - 1)) for k in range(2, FACTOR_CAP))
    law.append(first / p**(FACTOR_CAP - 2))
    assert sum(law) == 1 and min(law) >= 0
    common = lcm(*(weight.denominator for weight in law))
    stage = Stage(
        1 + den * delta,
        1 / (den * (1 - delta)),
        tuple(int(common * weight) for weight in law),
        common,
        1 + first * F(p, p - 1),
        1 + first * F(p * (7 * p * p - 2 * p + 1), (p - 1)**3),
    )
    return stage, first


class Replay(NamedTuple):
    stages: dict
    targets: list
    state_count: int
    tail: F
    fixed_overflow: int
    saturated_overflow: int
    payment: dict


def prepare():
    old = run_path(str(CAPPED))
    assert (old["LIMIT"], old["SCALE"], old["FACTOR_CAP"]) == (LIMIT, SCALE, FACTOR_CAP)
    primes = old["PRIMARY"]["sieve"](LIMIT)
    stages = {}
    payment = {}
    fixed_overflow = saturated_overflow = 0
    for p in primes[2:]:
        bare, higher = old["caps"](p)
        delta = F(0) if p <= 7 else old["PRIMARY"]["threshold"](p)
        full, full_first = make_stage(p, bare, higher, delta)
        stages[p] = (full, full)
        bare_excess = F(3)**(1 - bare)
        higher_excess = F(3)**(1 - higher) / (p - 1)
        both = ceil(SCALE * full_first * (bare_excess + higher_excess))
        saturated_overflow += both
        if p in VARIABLE_PRIMES:
            assert bare >= 2
            stages[p] = (make_stage(p, bare - 1, higher, delta)[0], full)
            payment[p] = (full_first, bare_excess)
            # Use the saturated cylinder for the fixed higher-power overflow.
            fixed_overflow += ceil(SCALE * full_first * higher_excess)
        else:
            fixed_overflow += both

    cutoff = max(stage.threshold for choices in stages.values() for stage in choices)
    states = {1}
    for factor in (2, 3, 5, 7):
        extended = set()
        for n in states:
            while n < cutoff:
                extended.add(n)
                n *= factor
        states = extended
    states = sorted(states)
    index = {n: i for i, n in enumerate(states)}
    targets = [
        [index[k * n] for n in states if k * n < cutoff]
        for k in range(2, FACTOR_CAP + 1)
    ]
    stage_rows = {}
    for p, choices in stages.items():
        rows = []
        for stage in choices:
            z, d = stage.threshold.as_integer_ratio()
            partial = tuple(z - d * n for n in states if d * n < z)
            charge = stage.charge_scale / d
            rows.append((stage, z, d, partial, charge.numerator, charge.denominator))
        stage_rows[p] = tuple(rows)

    # Beyond LIMIT the occupancy choices have the same law as the capped checker.
    rank = len(primes) - 1
    ell = 8
    assert F(11, 4)**ell < rank
    assert 100 * (LIMIT.bit_length() - 1) <= 2**(LIMIT.bit_length() - 1)
    assert 1400 * (LIMIT + 1)**2 < 1485 * LIMIT**2
    tail = F(32, 27) * F(100, 99)**3 / (rank**2 * ell**2 * (2 * ell - 12))
    pure_tail = (
        ceil(SCALE * F(9, 2 * 3**(LIMIT.bit_length() - 3)))
        + ceil(SCALE * F(3, LIMIT))
    )
    return Replay(
        stage_rows, targets, len(states), tail,
        fixed_overflow + pure_tail, saturated_overflow + pure_tail, payment,
    )


REPLAY = None


def init_worker():
    global REPLAY
    REPLAY = prepare()


def forward(bits):
    replay = REPLAY
    selection = dict(zip(VARIABLE_PRIMES, bits, strict=True))
    masses = [SCALE] + [0] * (replay.state_count - 1)
    mean = cubic = SCALE
    charge = 0
    for p, rows in replay.stages.items():
        stage, z, d, partial, numerator, denominator = rows[selection.get(p, 1)]
        puts = sum(weight * mass for weight, mass in zip(partial, masses))
        charge += divide_up((d * mean - z * SCALE + puts) * numerator, denominator)

        updated = [stage.law[0] * mass for mass in masses]
        for weight, targets in zip(stage.law[1:], replay.targets):
            for mass, index in zip(masses, targets):
                updated[index] += weight * mass
        masses = [divide_up(mass, stage.law_denominator) for mass in updated]
        mean = ceil(mean * stage.mean_multiplier)
        cubic = ceil(cubic * stage.cubic_multiplier)

    charge += ceil(cubic * replay.tail)
    return bits, charge


def ratio(value):
    fraction = F(value)
    return str(fraction)


def main():
    input_hashes = {path.name: sha256(path.read_bytes()).hexdigest()
                    for path in (CAPPED, PRIMARY)}
    replay = prepare()
    patterns = list(product((0, 1), repeat=len(VARIABLE_PRIMES)))
    bounds = {}
    with ProcessPoolExecutor(max_workers=4, initializer=init_worker) as executor:
        for count, (bits, mixed) in enumerate(executor.map(forward, patterns), 1):
            bounds[bits] = F(mixed + replay.fixed_overflow, SCALE)
            if count % 8 == 0:
                print(f"{count}/{len(patterns)} corners complete", flush=True)
    ones = patterns[-1]
    slopes = [
        min(bounds[bits] - bounds[bits[:i] + (0,) + bits[i + 1:]]
            for bits in patterns if bits[i])
        for i in range(len(VARIABLE_PRIMES))
    ]
    intercept = bounds[ones] - sum(slopes)
    assert all(value <= intercept + sum(slope * bit for slope, bit in zip(slopes, bits))
               for bits, value in bounds.items())

    payments = {}
    for p, slope in zip(VARIABLE_PRIMES, slopes):
        first, excess = replay.payment[p]
        vertices = (first * excess, (2 * slope + first) * excess, 3 * slope * excess)
        payments[p] = {
            "slope": ratio(slope),
            "bare_excess_coefficient": ratio(first),
            "bare_excess_upper": ratio(excess),
            "vertex_values": list(map(ratio, vertices)),
            "maximum": ratio(max(vertices)),
        }
    exceptional = F(2, 35)
    optimized = intercept + sum(F(item["maximum"]) for item in payments.values()) + exceptional
    restored = bounds[ones] + F(replay.saturated_overflow - replay.fixed_overflow, SCALE)
    old_output = check_output([executable, "-I", "-B", "-X", "utf8", str(CAPPED)], text=True)
    old_total = F(next(line.split()[1] for line in old_output.splitlines()
                       if line.startswith("Total: ")))
    assert restored == old_total
    assert input_hashes == {path.name: sha256(path.read_bytes()).hexdigest()
                            for path in (CAPPED, PRIMARY)}
    result = {
        "variable_primes_in_bit_order": VARIABLE_PRIMES,
        "prime_limit": LIMIT,
        "ceiling_scale": SCALE,
        "factor_cutoff": FACTOR_CAP,
        "retained_state_count": replay.state_count,
        "input_sha256": input_hashes,
        "fixed_pure_overflow": ratio(F(replay.fixed_overflow, SCALE)),
        "corner_bounds": {"".join(map(str, bits)): ratio(value)
                          for bits, value in bounds.items()},
        "affine_intercept": ratio(intercept),
        "prime_payments": payments,
        "exceptional_mixed_charge": ratio(exceptional),
        "optimized_total": ratio(optimized),
        "margin_below_one": ratio(1 - optimized),
        "strictly_below_one": optimized < 1,
        "restored_all_ones_baseline": ratio(restored),
        "preexisting_baseline": ratio(old_total),
    }
    OUTPUT.write_text(dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"Optimized total: {optimized} ({float(optimized):.16f})")
    print(f"Margin below one: {1 - optimized} ({float(1 - optimized):.16f})")
    print(f"Restored all-ones baseline: {restored}")


if __name__ == "__main__":
    main()
