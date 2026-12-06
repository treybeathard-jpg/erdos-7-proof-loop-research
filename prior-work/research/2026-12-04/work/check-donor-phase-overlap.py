"""Exact audit of a placement-sensitive consequence of the cap-four rolling bound."""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from pathlib import Path
import platform


MODULI = (143, 187, 221, 2431)
P, Q, R = 11, 13, 17
DEEP_TWO_AXIS_MASS = F(4, P * Q) * (F(P * Q, (P - 1) * (Q - 1)) - 1)


def check_rolling_inequality():
    # Weights on two early parental states, split by the independent 17 coordinate.
    weights = (F(1, 3), F(2, 3))
    child_weights = (F(2, 5), F(3, 5))
    beta17 = F(4, 5)
    continuations = ((F(1, 5), F(3, 5)), (F(4, 5), F(2, 5)))
    hit_vectors = ((0, 0), (1, 0), (0, 1), (1, 1))
    cases = 0
    invalid_unmasked = 0
    for head, a_first, a_second, b_first, b_second in product(hit_vectors, repeat=5):
        aa_hits, bb_hits = (a_first, a_second), (b_first, b_second)
        padded = [
            sum(wc * (future + beta17 * (aa + bb)) for wc, future, aa, bb in zip(child_weights, cont, oa, ob))
            for cont, oa, ob in zip(continuations, aa_hits, bb_hits)
        ]
        beta13 = 1 - min(F(1), *padded)
        exact = comparison = correction = raw_correction = F(0)
        for w, h, aa, bb, cont, local in zip(weights, head, aa_hits, bb_hits, continuations, padded):
            exact += w * h
            comparison += w * (local + beta13 * h)
            for wc, oa, ob, future in zip(child_weights, aa, bb, cont):
                physical_union = int(oa + ob > 0)
                h_mass = w * wc
                exact += h_mass * (1 - h) * (physical_union + (1 - physical_union) * future)
                raw_correction += h_mass * beta17 * oa * ob
                correction += h_mass * beta17 * (1 - h) * oa * ob
        assert exact <= comparison - correction
        invalid_unmasked += int(exact > comparison - raw_correction)
        cases += 1
    assert invalid_unmasked > 0
    return {"enumerated_rational_cases": cases, "unmasked_failures_in_grid": invalid_unmasked}


def pure_strip_floor(count, p):
    if not count:
        return F(0)
    return F(count, p) - F(4, p * (p - 1))


def overlap_floor(a, b, painted):
    if not a or not b:
        return F(0)
    assert 0 <= painted <= a * b
    raw_base = pure_strip_floor(a, P) * pure_strip_floor(b, Q)
    after_head = max(F(0), raw_base - F(painted, P * Q) - DEEP_TWO_AXIS_MASS)
    base_mass_upper = F(7, P) * F(9, Q)
    return after_head / base_mass_upper * pure_strip_floor(1, R)


def match_control():
    # Literal phase boxes modulo p^2 and q^2 at the worst allowed deletion
    # counts. Pure and head deletions are evaluated by set union on the CRT grid.
    left, right = {0, 1, 2, 3}, {0, 1, 2, 3}
    bare11, bare13 = {4, 5, 6, 7}, {4, 5, 6, 7}
    pure11 = {0, 11, 22, 33}
    pure13 = {0, 13, 26, 39}
    bare_head = {(0, 0), (1, 1)}
    head21 = {(0, 0), (11, 1), (22, 0), (33, 1)}
    head12 = {(0, 0), (1, 13), (0, 26), (1, 39)}
    head22 = {(0, 0), (11, 13), (22, 26), (33, 39)}
    live11 = [x for x in range(P**2) if x % P not in bare11 and x not in pure11]
    live13 = [y for y in range(Q**2) if y % Q not in bare13 and y not in pure13]
    live17 = [z for z in range(R**2) if z not in {0, 17, 34, 51}]
    points = [(x, y) for x, y in product(live11, live13) if x % P in left and y % Q in right]
    surviving = [
        (x, y) for x, y in points
        if (x % P, y % Q) not in bare_head
        and (x, y % Q) not in head21
        and (x % P, y) not in head12
        and (x, y) not in head22
    ]
    mass = F(len(surviving), len(live11) * len(live13))
    mass *= F(sum(z % R == 0 for z in live17), len(live17))
    assert mass >= overlap_floor(4, 4, 2) > 0
    assert overlap_floor(0, 4, 0) == overlap_floor(4, 0, 0) == 0
    assert overlap_floor(1, 1, 1) == 0
    assert overlap_floor(4, 4, 0) > overlap_floor(4, 4, 2)
    return {"literal_overlap": str(mass), "surviving_11_13_points": len(surviving)}


def group_profiles(total_a, total_b, minimum_pair=(0, 1)):
    if not total_a and not total_b:
        yield ()
        return
    for aa, bb in product(range(total_a + 1), range(total_b + 1)):
        if aa + bb == 0 or (aa, bb) < minimum_pair:
            continue
        for rest in group_profiles(total_a - aa, total_b - bb, (aa, bb)):
            yield ((aa, bb),) + rest


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    controls = check_rolling_inequality() | match_control()
    data = args.archive.read_bytes()
    receipt_hash = hashlib.sha256(data).hexdigest()
    assert receipt_hash == "7076fb9d495f20015a5090e268cda3a380b0001e1f39015e23b346f65ee7606b"
    archive = json.loads(data)
    schedule_data = args.schedule.read_bytes()
    schedule_hash = hashlib.sha256(schedule_data).hexdigest()
    assert schedule_hash == "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
    thresholds = json.loads(schedule_data)["stages"]
    assert F(thresholds["13"]) == F(thresholds["17"]) == 0
    frontier = archive["k4_mixed_inventory_frontier"]
    assert tuple(frontier["labels"]) == MODULI and frontier["retained_relaxation_profiles"] == 73
    prefix = next(entry for entry in frontier["per_prefix"] if entry["prefix"] == 16_000)
    base_upper = 1 + F(prefix["budget"])
    assert base_upper == F(2586034510858107796779, 2500000000000000000000)
    w143, w187, w221, w2431 = map(F, prefix["weights"])
    beta17 = w187 * F(187) / (F(5, 3) * F(4, 3))
    assert beta17 == w221 * F(221) / (F(3, 2) * F(4, 3))
    assert beta17 == w2431 * F(2431) / (F(5, 3) * F(3, 2) * F(4, 3))
    main_profile = ((4, 4),)
    primary_old_upper = base_upper - 2 * w143
    primary_new_upper = primary_old_upper - beta17 * overlap_floor(4, 4, 2)
    assert primary_new_upper < 1 < primary_old_upper
    profiles = list(group_profiles(4, 4))
    assert len(profiles) == len(set(profiles))
    excluded_by_count = {}
    for b2431 in range(5):
        count_upper = primary_old_upper - (4 - b2431) * w2431
        assert count_upper >= 1  # These counts pass the old count-only test.
        excluded = []
        for profile in profiles:
            floor = sum(overlap_floor(aa, bb, min(2, aa * bb)) for aa, bb in profile)
            upper = count_upper - beta17 * floor
            if upper < 1:
                excluded.append({"group_counts": profile, "overlap_lower": str(floor), "upper": str(upper)})
        assert any(entry["group_counts"] == main_profile for entry in excluded)
        excluded_by_count[b2431] = excluded
    print(json.dumps({
        "status": "exact arithmetic conditional on archived rolling comparison",
        "archive": str(args.archive.resolve()),
        "archive_sha256": receipt_hash,
        "schedule": str(args.schedule.resolve()),
        "schedule_sha256": schedule_hash,
        "delta_13": str(F(thresholds["13"])),
        "delta_17": str(F(thresholds["17"])),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "system": platform.system(),
        "python": platform.python_version(),
        "controls": controls,
        "beta17": str(beta17),
        "full_deep_11_13_haar_allowance": str(DEEP_TWO_AXIS_MASS),
        "primary_target": {
            "b143": 2, "b187": 4, "b221": 4, "b2431_cap": 4,
            "group_counts": main_profile,
            "old_upper": str(primary_old_upper),
            "overlap_lower": str(overlap_floor(4, 4, 2)),
            "new_upper": str(primary_new_upper),
            "margin": str(1 - primary_new_upper),
        },
        "group_profiles_tested_per_fixed_b2431": len(profiles),
        "excluded_by_b2431": excluded_by_count,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
