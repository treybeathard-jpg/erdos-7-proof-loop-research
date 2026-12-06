"""Recompute the conditional two-repeat screen at a larger prime cutoff."""

from fractions import Fraction as F
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import runpy
import sys
from time import perf_counter

REPLAY_DRIVER = Path(__file__).resolve().with_name("replay_scalar_corners.py")
PINNED_ARCHIVE = runpy.run_path(str(REPLAY_DRIVER))
ARCHIVE, PINS = PINNED_ARCHIVE["ARCHIVE"], PINNED_ARCHIVE["PINS"]
LIMIT = 120_000
DISPLAY_SCALE = 10**18
OLD_BOUND = F(846935029196585294745611823716591, 903526123500000000000000000000000)
OLD_CASES_SHA = "c0f0d5abbb288842b7be4b03f8b21a65072c65851ddc4eee37ca7f514cdcd51c"


def remaining_tail(height, start):
    if start > height:
        return F(0)
    return F(3 ** (height - start) - 1, 3**height + 1)


def new_budget(height, certificate, parameters, occupancy_primes):
    occupancy = certificate.alpha_0
    for prime in occupancy_primes:
        cap = parameters[prime].bare_cap
        first = parameters[prime].cylinder_at_first
        slope = certificate.alpha_slopes[prime]
        assert 0 <= slope <= first
        total = remaining_tail(height, cap - 2)
        excess = min(total, remaining_tail(height, cap - 1))
        occupied = min(F(1), total - excess)
        occupancy += slope * occupied + first * excess
    fixed_pure_gain = F(0)
    for prime, stage in parameters.items():
        # The six occupancy primes have already paid their bare excess.
        if prime not in occupancy_primes:
            fixed_pure_gain += stage.cylinder_at_first * (
                F(3) ** (1 - stage.bare_cap)
                - remaining_tail(height, stage.bare_cap - 1)
            )
        fixed_pure_gain += stage.cylinder_at_first / (prime - 1) * (
            F(3) ** (1 - stage.higher_cap)
            - remaining_tail(height, stage.higher_cap - 1)
        )
    return 1 - occupancy + fixed_pure_gain


def main():
    driver = Path(__file__).resolve()
    driver_sha = sha256(driver.read_bytes()).hexdigest()
    for name, expected in PINS.items():
        assert sha256(ARCHIVE.with_name(name).read_bytes()).hexdigest() == expected, name
    old_path = driver.with_name("weighted-repeat-pairs.json")
    old_bytes = old_path.read_bytes()
    assert sha256(old_bytes).hexdigest() == OLD_CASES_SHA
    old_cases = json.loads(old_bytes)["surviving_cases"]
    spec = importlib.util.spec_from_file_location("frozen_separation_certificate", ARCHIVE)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    cofactor_cap = runpy.run_path(str(ARCHIVE.with_name("schedule_and_caps.py")))["mixed_cofactor_cap"]
    started = perf_counter()
    certificate = module.certify_mixed_separation(limit=LIMIT)
    assert certificate.envelope_verified_64_corners and certificate.b_occ < OLD_BOUND
    assert len(certificate.anchor_forward_checks) == 3
    primes = [p for p in module.sieve_primes(LIMIT) if p >= 5]
    parameters = {p: module.stage_parameters(p) for p in primes}

    # The new bound can only shrink the previous exhausted candidate list.
    whole_budget = 1 - certificate.b_occ
    candidates = []
    budgets = {}
    for row in old_cases:
        starts = row["minimum_ternary_levels"]
        caps = [cofactor_cap(d) for d in row["cofactors"]]
        total = sum(cap / (3**start) for cap, start in zip(caps, starts))
        assert total == F(row["cap_sum_at_unbounded_height"])
        if total <= whole_budget:
            continue
        height = row["first_possible_ternary_height"]
        while True:
            if height not in budgets:
                budgets[height] = new_budget(height, certificate, parameters, module.S_PRIMES)
            mass = sum(cap * remaining_tail(height, start) for cap, start in zip(caps, starts))
            if mass >= budgets[height]:
                break
            height += 1
        mandatory = []
        for d, cap, start in zip(row["cofactors"], caps, starts):
            mandatory.append(3**start * d)
            for level in range(start + 1, height + 1):
                max_row_charge = cap * F(2 * 3 ** (height - level), 3**height + 1)
                if mass - max_row_charge < budgets[height]:
                    mandatory.append(3**level * d)
        candidates.append({
            **row,
            "first_height_at_new_cutoff": height,
            "first_height_slack_floor_1e18": (mass - budgets[height]) * DISPLAY_SCALE // 1,
            "necessary_actual_moduli_at_first_height": sorted(mandatory),
        })
    report = {
        "path": str(driver),
        "sha256": driver_sha,
        "command": [sys.executable, "-B", "-I", "-X", "utf8", str(driver)],
        "exit_code": 0,
        "prior_cases_sha256": OLD_CASES_SHA,
        "archive_pins_driver_sha256": sha256(REPLAY_DRIVER.read_bytes()).hexdigest(),
        "pinned_sources": PINS,
        "scope": "Conditional on the archived leaf-sensitive numerical and tail comparison",
        "cutoff": LIMIT,
        "old_occupancy": str(OLD_BOUND),
        "new_occupancy": str(certificate.b_occ),
        "remaining": len(candidates),
        "height_counts": {
            str(h): sum(row["first_height_at_new_cutoff"] <= h for row in candidates)
            for h in range(10)
        },
        "height_budget_floor_1e18": {
            str(h): budget * DISPLAY_SCALE // 1 for h, budget in sorted(budgets.items())
        },
        "candidates": candidates,
        "elapsed_seconds": perf_counter() - started,
    }
    driver.with_name("repeat-cutoff-120000.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps({k: report[k] for k in ("new_occupancy", "remaining", "height_counts")}))


if __name__ == "__main__":
    main()
