"""Combine the verified arithmetic of the 17-slice and eight later-slot budgets."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


PURE_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
LATER_SHA = "db70563a5173eb553f380001c0ecf92c48dc29d0812ce8da61db99c95bf3cee6"


def pin(p, sha):
    data = p.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def branch(case, later, effective143, effective221):
    gamma17 = 1 / (1 - F(case["pure_union_cap"]))
    beta13, beta17 = F(case["beta_13"]), F(case["beta_17"])
    w143 = beta13 * F(5, 3) * F(3, 2) / 143
    w221 = beta17 * F(3, 2) * gamma17 / 221
    w2431 = beta17 * F(5, 3) * F(3, 2) * gamma17 / 2431
    upper = F(case["total_upper"]) - (4 - effective143) * w143 - (4 - effective221) * w221
    ordered = sorted(F(value) for value in later["weights_by_modulus"].values() for _ in range(4))
    max_crossing_debit = int((upper - 1) // w2431)
    assert upper - max_crossing_debit * w2431 >= 1 > upper - (max_crossing_debit + 1) * w2431
    results = []
    for crossing_debit in range(max_crossing_debit + 1):
        remaining = upper - crossing_debit * w2431
        max_missing = max(i for i in range(1 + len(ordered)) if remaining - sum(ordered[:i]) >= 1)
        results.append({
            "K_plus_missing_2431": crossing_debit,
            "remaining_slack": str(remaining - 1),
            "minimum_usable_slots_of_32": len(ordered) - max_missing,
            "strict_upper_for_one_fewer_slot": str(remaining - sum(ordered[:max_missing + 1])),
        })
    return {"maximum_K_plus_missing_2431": max_crossing_debit, "frontier": results}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("pure17", type=Path)
    parser.add_argument("later", type=Path)
    args = parser.parse_args()
    pure = [json.loads(row) for row in pin(args.pure17, PURE_SHA).splitlines()]
    later = json.loads(pin(args.later, LATER_SHA))
    assert later["input_sha256"] == PURE_SHA and pure[-1]["complete"]
    by_source = {entry["case"]: entry for entry in pure if "case" in entry}
    cap_four = branch(by_source["saturated_control"], later["saturated"], 2, 4)
    assert [rec["minimum_usable_slots_of_32"] for rec in cap_four["frontier"]] == [30, 30, 31, 31, 32]
    cap_three = branch(by_source["bare17_at_most_3"], later["up_to_three_bare_17"], 4, 4)
    print(json.dumps({
        "status": "exact arithmetic conditional on the combined comparison",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "pure17_receipt_sha256": PURE_SHA, "later_receipt_sha256": LATER_SHA,
        "two_effective_143_four_187_four_221": cap_four,
        "three_bare_17_four_effective_143_four_187_four_221": cap_three,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
