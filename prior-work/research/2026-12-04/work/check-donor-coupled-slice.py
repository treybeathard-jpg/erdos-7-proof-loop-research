"""Native exact audit of the blind reviewer's coupled 17-slice calculation."""

import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import platform


ARCHIVE_SHA = "7076fb9d495f20015a5090e268cda3a380b0001e1f39015e23b346f65ee7606b"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"


def union_capacity(x, y, z):
    return (x + y - x * y) * z


def probability_controls():
    rationals = (F(0), F(1, 17), F(4, 51), F(1, 3), F(13, 17), F(1))
    ordered_pairs = tuple(combinations_with_replacement(rationals, 2))
    valid = 0
    for (x, X), (y, Y), (z, Z) in product(ordered_pairs, repeat=3):
        difference = (X + Y - X * Y) * (Z - z) + z * ((X - x) * (1 - Y) + (Y - y) * (1 - x))
        assert union_capacity(X, Y, Z) - union_capacity(x, y, z) == difference >= 0
        valid += 1
    # The upper tail of a nested test is not a lower bound on a physical cylinder.
    physical_reward = F(1, 2) * F(1, 13)
    compared_reward = F(1, 2) * F(4, 51)
    assert physical_reward < compared_reward
    return valid, physical_reward, compared_reward


def labeled_partitions(size):
    if size == 0:
        yield ()
        return
    for smaller in labeled_partitions(size - 1):
        yield smaller + ((size - 1,),)
        for i in range(len(smaller)):
            yield smaller[:i] + (smaller[i] + (size - 1,),) + smaller[i + 1 :]


def collapse_phase_profiles():
    profiles = set()
    labeled_count = 0
    for partition in labeled_partitions(8):
        pairs = tuple(sorted((sum(i < 4 for i in block), sum(i >= 4 for i in block)) for block in partition))
        profiles.add(pairs)
        labeled_count += 1
    assert labeled_count == 4140 and len(profiles) == 109
    return profiles, labeled_count


def pinned(path, sha):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    return json.loads(raw)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    controls, physical_reward, compared = probability_controls()
    archive = pinned(args.archive, ARCHIVE_SHA)
    schedule = pinned(args.schedule, SCHEDULE_SHA)
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    profiles, labeled_count = collapse_phase_profiles()
    crossing_counts = Counter(sum(a * b for a, b in profile) for profile in profiles)
    table = archive["k4_mixed_inventory_frontier"]["per_prefix"]
    saturation = next(row for row in table if row["prefix"] == 16_000)
    w143, _, _, w2431 = map(F, saturation["weights"])
    upper = 1 + F(saturation["budget"]) - 2 * w143
    assert upper == F(130781226504295195534543, 130000000000000000000000)
    classes = []
    for b2431 in range(5):
        first_excluded = b2431 + 1
        assert upper - (first_excluded + 4 - b2431) * w2431 < 1
        assert upper - (first_excluded - 1 + 4 - b2431) * w2431 > 1
        remaining = sum(count for crossing, count in crossing_counts.items() if crossing < first_excluded)
        classes.append({
            "b2431": b2431, "largest_unexcluded_K": first_excluded - 1,
            "remaining_profiles": remaining, "excluded_profiles": 109 - remaining,
        })
    all_shared = upper - 16 * w2431
    assert all_shared == F(71914785103114504669906783, 72930000000000000000000000) < 1
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "archive_sha256": ARCHIVE_SHA, "schedule_sha256": SCHEDULE_SHA,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "positive_monotone_union_controls": controls,
        "physical_expectation_lower_bound_counterexample": {
            "physical_expected_reward": str(physical_reward),
            "compared_expected_reward": str(compared),
        },
        "labeled_partitions_enumerated": labeled_count,
        "distinct_phase_profiles": len(profiles), "crossing_count_histogram": crossing_counts,
        "open_profile_counts": classes,
        "upper_if_K_is_16_with_all_b2431": str(all_shared),
        "upper_if_K_is_5_with_all_b2431": str(upper - 5 * w2431),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
