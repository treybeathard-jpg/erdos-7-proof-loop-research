"""Exact joint inventory necessity for eight anchor labels at four positive thresholds."""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import platform


RECEIPT_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
PRIMES = (19, 23, 29, 31)
ANCHORS = (11, 13)


def pin(path, sha):
    content = path.read_bytes()
    assert hashlib.sha256(content).hexdigest() == sha
    return content


def active_mass(axes, anchor):
    closed = axes[anchor] / anchor - axes[anchor] * F(anchor - 1, anchor**2) * prod(
        1 - gamma / p for p, gamma in axes.items() if p != anchor
    )
    # Only N=1 and N=2 may contribute zero. Collapse D_p>=3 into one atom.
    laws = tuple((1 - g / p, g * F(p - 1, p**2), g / p**2) for p, g in axes.items())
    explicit = sum(
        prod(law[d - 1] for law, d in zip(laws, state))
        for state in product((1, 2, 3), repeat=len(axes))
        if state[tuple(axes).index(anchor)] >= 2 and prod(state) >= 3
    )
    assert explicit == closed > 0
    return closed


def stage_charge_controls(q):
    reference = F(q - 1, q * (q - 5))
    for n11, n13, exterior, m11, m13 in product(range(1, 5), range(1, 5), range(1, 5), range(5), range(5)):
        n = n11 * n13 * exterior
        missing = reference * (m11 * (n11 >= 2) + m13 * (n13 >= 2))
        before = F(4 * (n - 1), q - 5)
        cutoff = F(4, q - 5)
        assert 0 <= missing <= before
        improvement = max(F(0), before - cutoff) - max(F(0), before - missing - cutoff)
        assert improvement == (missing if n >= 3 else 0)


def weights_and_budget(case, schedule, missing_221=0):
    gammas = {11: F(5, 3), 13: F(3, 2), 17: 1 / (1 - F(case["pure_union_cap"]))}
    betas = {p: 1 - F(v) for p, v in case["directed_trace"]["first_axes"]}
    weights = {}
    for q in PRIMES:
        eta = F(q - 1, q - 5)
        delta = F(schedule["stages"][str(q)])
        assert 1 + F(q - 5, 4) * delta == 2
        c = 1 / (1 - delta)
        stage_charge_controls(q)
        for anchor in ANCHORS:
            weights[anchor * q] = betas[q] * c * eta / q * active_mass(gammas, anchor)
        gammas[q] = c * eta
    upper = F(case["total_upper"]) - missing_221 * betas[17] * F(3, 2) * gammas[17] / 221
    row_costs = sorted(weight for weight in weights.values() for _ in range(4))
    allowed_missing_rows = max(i for i in range(len(row_costs) + 1) if upper - sum(row_costs[:i]) >= 1)
    label_costs = sorted(4 * weight for weight in weights.values())
    allowed_missing_labels = max(i for i in range(len(label_costs) + 1) if upper - sum(label_costs[:i]) >= 1)
    return {
        "available_slack": str(upper - 1),
        "weights_by_modulus": {d: str(w) for d, w in weights.items()},
        "minimum_usable_rows": len(row_costs) - allowed_missing_rows,
        "minimum_usable_labels": len(label_costs) - allowed_missing_labels,
        "upper_with_one_fewer_usable_row": str(upper - sum(row_costs[:allowed_missing_rows + 1])),
        "upper_with_one_fewer_usable_label": str(upper - sum(label_costs[:allowed_missing_labels + 1])),
        "upper_with_all_eight_labels_empty": str(upper - sum(row_costs)),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    entries = [json.loads(row) for row in pin(args.input, RECEIPT_SHA).splitlines()]
    assert entries[0]["schedule_sha256"] == SCHEDULE_SHA and entries[-1]["complete"]
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    cases = {entry["case"]: entry for entry in entries if "case" in entry}
    general = weights_and_budget(cases["saturated_control"], schedule)
    assert general["minimum_usable_rows"] == 18
    assert general["minimum_usable_labels"] == 5
    restricted = weights_and_budget(cases["bare17_at_most_3"], schedule)
    restrictive_inventory = weights_and_budget(cases["bare17_at_most_3"], schedule, missing_221=1)
    assert restricted["minimum_usable_rows"] == 29 and restricted["minimum_usable_labels"] == 8
    assert restrictive_inventory["minimum_usable_rows"] == 32
    print(json.dumps({
        "status": "exact arithmetic conditional on the archived comparison and later-first debit",
        "system": platform.system(), "python": platform.python_version(),
        "input_sha256": RECEIPT_SHA, "schedule_sha256": SCHEDULE_SHA,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "fixed_exterior_primes": PRIMES, "anchors": ANCHORS,
        "saturated": general, "up_to_three_bare_17": restricted,
        "up_to_three_bare_17_and_three_effective_221": restrictive_inventory,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
