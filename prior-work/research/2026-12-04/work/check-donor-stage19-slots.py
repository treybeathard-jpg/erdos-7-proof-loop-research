"""Exact six-label inventory debit at the fixed positive threshold at 19."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import platform


PURE_RECEIPT_HASH = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
SCHEDULE_HASH = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
AXES = (11, 13, 17)
SUPPORTS = ((11,), (13,), (11, 13), (11, 17), (13, 17), (11, 13, 17))
MODULI = tuple(19 * prod(support) for support in SUPPORTS)


def read_pinned(path, digest):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest
    return data


def factor_law(p, eta):
    # The state is D_p in {1,2,3,4,>=5}. One atom conserves the entire terminal tail.
    masses = (1 - eta / p, *(eta * F(p - 1, p**j) for j in range(2, 5)), eta / p**4)
    assert len(masses) == 5 and sum(masses) == 1 and min(masses) > 0
    assert sum(masses[1:]) == eta / p
    return masses


def gain_terms(eta17):
    laws = [factor_law(p, eta) for p, eta in zip(AXES, (F(5, 3), F(3, 2), eta17))]
    weights = defaultdict(F)
    for state in product(range(1, 6), repeat=3):
        divisor_count = prod(state)
        live_axes = {p for p, d in zip(AXES, state) if d >= 2}
        live = tuple(i for i, support in enumerate(SUPPORTS) if set(support) <= live_axes)
        mass = prod(law[d - 1] for law, d in zip(laws, state))
        # 133 is the denominator for both 9/133 per slot and (2/7)(N-2).
        capacity = min(max(0, 38 * (divisor_count - 2)), 36 * len(live))
        if 5 in state:
            assert capacity == 36 * len(live)
        if live and capacity:
            weights[(live, capacity)] += mass
    return tuple((live, capacity, mass) for (live, capacity), mass in sorted(weights.items()))


def gain(removed, kernel, beta19):
    units_times_probability = sum(
        mass * min(capacity, 9 * sum(removed[i] for i in live))
        for live, capacity, mass in kernel
    )
    return beta19 * F(7, 5 * 133) * units_times_probability


def evaluate(case, b143, b221, label):
    eta17 = 1 / (1 - F(case["pure_union_cap"]))
    beta13, beta17 = F(case["beta_13"]), F(case["beta_17"])
    beta19 = 1 - F(dict(case["directed_trace"]["first_axes"])[19])
    w143 = beta13 * F(5, 3) * F(3, 2) / 143
    w221 = beta17 * F(3, 2) * eta17 / 221
    upper = F(case["total_upper"]) - (4 - b143) * w143 - (4 - b221) * w221
    assert upper >= 1
    kernel = gain_terms(eta17)
    assert gain((0,) * len(MODULI), kernel, beta19) == 0
    single = []
    for i in range(len(MODULI)):
        unit = tuple(int(k == i) for k in range(len(MODULI)))
        single.append(gain(unit, kernel, beta19))
        # One label alone does not hit the positive clipping ceiling.
        assert gain(tuple(4 * entry for entry in unit), kernel, beta19) == 4 * single[-1]
    profile_lower = [4] * len(MODULI)
    retained = excludable = 0
    for removed in product(range(5), repeat=len(MODULI)):
        debit = gain(removed, kernel, beta19)
        assert debit <= sum(weight * count for weight, count in zip(single, removed))
        if upper - debit < 1:
            excludable += 1
        else:
            retained += 1
            profile_lower = [min(lower, 4 - count) for lower, count in zip(profile_lower, removed)]
    assert retained + excludable == 5**len(MODULI)
    return {
        "case": label, "b143": b143, "b221": b221, "available_slack": str(upper - 1),
        "beta19": str(beta19), "eta17": str(eta17), "gain_terms": len(kernel),
        "single_missing_slot_lower_debits": [str(weight) for weight in single],
        "coordinatewise_minimum_usable_counts": profile_lower,
        "excluded": excludable, "retained": retained,
        "joint_deletion_strictly_clipped": gain((4,) * len(MODULI), kernel, beta19) < 4 * sum(single),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    receipt = [json.loads(line) for line in read_pinned(args.input, PURE_RECEIPT_HASH).splitlines()]
    assert receipt[0]["schedule_sha256"] == SCHEDULE_HASH and receipt[-1]["complete"]
    thresholds = json.loads(read_pinned(args.schedule, SCHEDULE_HASH))["stages"]
    assert F(thresholds["13"]) == F(thresholds["17"]) == 0 and F(thresholds["19"]) == F(2, 7)
    cases = {row["case"]: row for row in receipt if "case" in row}
    saturation, bare_cap_three = cases["saturated_control"], cases["bare17_at_most_3"]
    outputs = [
        evaluate(bare_cap_three, 4, 3, "bare17=3 effective221=3"),
        evaluate(bare_cap_three, 4, 4, "bare17=3 effective221=4"),
        evaluate(saturation, 2, 4, "bare17=4 effective143=2"),
        evaluate(saturation, 3, 4, "bare17=4 effective143=3"),
        evaluate(saturation, 4, 4, "bare17=4 effective143=4"),
    ]
    assert outputs[0]["coordinatewise_minimum_usable_counts"][:2] == [4, 4]
    assert all(row["joint_deletion_strictly_clipped"] for row in outputs)
    print(json.dumps({
        "status": "exact arithmetic conditional on the archived comparison and slot deletion",
        "system": platform.system(), "python": platform.python_version(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "pure17_receipt_sha256": PURE_RECEIPT_HASH, "schedule_sha256": SCHEDULE_HASH,
        "moduli": MODULI, "profiles_per_case": 5**len(MODULI),
        "phase_independent": outputs,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
