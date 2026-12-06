"""Check inventory and pairwise-disjointness consequences at three bare 17 classes."""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from pathlib import Path
import platform


INPUT_HASH = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"


def full_deficit_control():
    masses = (F(1, 5), F(1, 3), F(7, 15))
    outcomes = tuple(product([0, 1], repeat=len(masses)))
    beta = F(4, 5)
    passed = 0
    for head, a, b in product(outcomes, repeat=3):
        next_reward = (F(3, 5), F(2, 5), F(3, 4))
        floor = min(next_reward)
        true_upper = F(0)
        baseline_upper = F(0)
        full_signed_debit = F(0)
        for mass, early, aa, bb, future in zip(masses, head, a, b, next_reward):
            cover = int(aa + bb > 0)
            true_upper += mass * (early + (1 - early) * (future + beta * cover))
            baseline_upper += mass * (future + (1 - floor) * early + beta * (aa + bb))
            full_signed_debit += mass * beta * (aa + bb - (1 - early) * cover)
        assert 0 <= full_signed_debit and true_upper <= baseline_upper - full_signed_debit
        passed += 1
    # One earlier hit can contradict the amended bound without a lower floor
    # on the continuation-only quantity.
    early, future, floor = 1, F(1, 6), F(2, 3)
    assert future < floor and early > future + (1 - floor) * early
    return passed


def literal_crt_control():
    # A pair crossing within stage 17 and another crossing the earlier head.
    # Each pair agrees in all common CRT coordinates and has union support
    # {11,13,17}. The first-digit cell (2,3,4) records both effects.
    stage13 = [(143, next(i for i in range(143) if i % 11 == 2 and i % 13 == 3))]
    stage17 = [
        (187, next(i for i in range(187) if i % 11 == 2 and i % 17 == 4)),
        (221, next(i for i in range(221) if i % 13 == 3 and i % 17 == 4)),
    ]
    overlap_points = 0
    for x in range(2431):
        early = any(x % d == residue for d, residue in stage13)
        hits = sum(x % d == residue for d, residue in stage17)
        deficit = hits - (1 - early) * int(hits > 0)
        assert deficit >= 0
        if hits >= 2:
            assert early and deficit == 2
            overlap_points += 1
    assert overlap_points == 1
    return overlap_points


def live_strip_floor(strips, prime, bare):
    assert 1 <= strips <= prime - bare
    high_cap = F(4, prime * (prime - 1))
    return (F(strips, prime) - high_cap) / (F(prime - bare, prime) - high_cap)


def inventory_weights(case):
    eta11, eta13 = F(5, 3), F(3, 2)
    eta17 = 1 / (1 - F(case["pure_union_cap"]))
    beta13, beta17 = F(case["beta_13"]), F(case["beta_17"])
    return (
        beta13 * eta11 * eta13 / 143,
        beta17 * eta11 * eta17 / 187,
        beta17 * eta13 * eta17 / 221,
        beta17 * eta11 * eta13 * eta17 / 2431,
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    control_count = full_deficit_control()
    crt_count = literal_crt_control()
    data = args.input.read_bytes()
    input_hash = hashlib.sha256(data).hexdigest()
    assert input_hash == INPUT_HASH
    records = [json.loads(line) for line in data.splitlines()]
    assert records[-1]["complete"]
    cases = {record["case"]: record for record in records if "case" in record}
    case = cases["bare17_at_most_3"]
    full_bound = F(case["total_upper"])
    w143, w187, w221, w2431 = inventory_weights(case)
    assert full_bound - w143 < 1 and full_bound - w187 < 1
    assert full_bound - 2 * w221 < 1 and full_bound - w221 - w2431 < 1
    near_upper = full_bound - w221
    assert near_upper >= 1
    beta = F(case["beta_17"])
    box_floor = live_strip_floor(1, 11, 4) * live_strip_floor(1, 13, 4) * live_strip_floor(1, 17, 3)
    assert box_floor == F(3, 7865)
    intersect_upper = near_upper - beta * box_floor
    assert intersect_upper < 1

    all_shared_floor = live_strip_floor(4, 11, 4) * live_strip_floor(4, 13, 4) * live_strip_floor(1, 17, 3)
    assert all_shared_floor == F(9, 715)
    all_shared_upper = full_bound - beta * all_shared_floor
    assert all_shared_upper < 1

    subcase = cases["physical_union_at_most_3_over_16"]
    pure_cap = F(subcase["pure_union_cap"])
    pure3_missing221 = F(subcase["total_upper"]) - inventory_weights(subcase)[2]
    two_squares_cap = F(3, 17) + F(2, 17**2) + F(4, 17**2 * 16)
    assert pure3_missing221 < 1 and two_squares_cap < pure_cap
    print(json.dumps({
        "status": "exact arithmetic conditional on continued rolling-law hypotheses",
        "system": platform.system(), "python": platform.python_version(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "input": str(args.input.resolve()), "input_sha256": input_hash,
        "algebra_controls": control_count, "crt_overlap_cells": crt_count,
        "bare17_equals_3": {
            "weights_143_187_221_2431": [str(value) for value in (w143, w187, w221, w2431)],
            "upper_if_143_at_most_3": str(full_bound - w143),
            "upper_if_187_at_most_3": str(full_bound - w187),
            "upper_if_221_at_most_2": str(full_bound - 2 * w221),
            "upper_if_221_at_most_3_and_2431_at_most_3": str(full_bound - w221 - w2431),
            "if_221_equals_3": {
                "count_only_upper": str(near_upper), "single_box_floor": str(box_floor),
                "upper_with_any_selected_pair_intersection": str(intersect_upper),
                "upper_when_pure17_union_at_most_3_over_16": str(pure3_missing221),
                "pure17_union_upper_with_at_most_two_effective_289": str(two_squares_cap),
            },
            "if_221_equals_4": {
                "all_8_share_a_17_digit_overlap_floor": str(all_shared_floor),
                "upper_with_same_first_digit_for_187_and_221_rows": str(all_shared_upper),
            },
        },
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
