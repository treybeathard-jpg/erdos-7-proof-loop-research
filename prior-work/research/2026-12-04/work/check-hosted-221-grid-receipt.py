"""Check a returned hosted arithmetic grid against the pinned native marginal identities."""

import argparse
from fractions import Fraction as F
import hashlib
from itertools import product
import json
from pathlib import Path
import runpy


DRIVER_SHA = "517d97acb9d1e2c7acaccc577842a961fceac3d20b5a190db91b4d692b972fff"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--driver", type=Path, default=Path(__file__).with_name("hosted-221-grid.py"))
    args = parser.parse_args()
    assert hashlib.sha256(args.driver.read_bytes()).hexdigest() == DRIVER_SHA
    config = runpy.run_path(str(args.driver))
    data = args.receipt.read_bytes()
    report = json.loads(data)
    assert report["driver_sha256"] == DRIVER_SHA
    for name in ("core_sha256", "schedule_sha256", "branch_helpers_sha256"):
        field = {"core_sha256": "CORE_SHA", "schedule_sha256": "SCHEDULE_SHA", "branch_helpers_sha256": "BRANCH_SHA"}[name]
        assert report[name] == config[field]
    assert report["rolling_prefix"] == 16_000 and report["scalar_limit"] == 300_000
    assert set(report["low19_le_upper19_samples"]) == {"1", "2", "3"}
    assert all(F(lo) <= F(hi) for lo, hi in report["low19_le_upper19_samples"].values())
    assert report["upper19_monotone"] and F(report["upper19_affine_slope"]) >= 0
    assert report["all_lower_samples_below_upper"] == 40
    returned = {r["case"]: r for r in report["cases"]}
    assert len(returned) == len(report["cases"]) == 3
    required_grid = set(product(range(5), repeat=2))
    summary = []
    for name, cap, raw, native221 in config["CAPS"]:
        r = returned[name]
        assert F(r["pure_17_union_cap"]) == cap and F(r["D17"]) == 16 * (1-cap)
        assert F(r["beta17"]) == F(4542134268109687578037, 5000000000000000000000)
        assert r["bare_17_cap"] == 3 and r["effective_143_cap"] == r["effective_187_cap"] == 4
        weight221 = F(r["beta17"]) / (1-cap) / 17 * F(3, 26)
        weight2431 = weight221 * F(5, 33)
        suffix = F(r["finite_suffix"]) + F(r["analytic_tail"])
        scores = {}
        for entry in r["rows"]:
            a, b = entry["effective_221_cap"], entry["effective_2431_cap"]
            assert (a, b) not in scores and (a, b) in required_grid
            score = F(entry["directed_total"])
            assert score == F(entry["directed_prefix"]) + suffix
            marginal = raw - weight221 * (4-a) - weight2431 * (4-b)
            residual = score - marginal
            assert residual == F(entry["native_minus_exact_marginal"]) and abs(residual) <= F(20, 10**22)
            assert (score < 1) == entry["strict"]
            scores[a, b] = score
        assert set(scores) == required_grid and scores[4, 4] == raw
        if native221 is not None:
            assert scores[3, 4] == native221
        negative = r["negative_control"]
        assert F(negative["wrong_dropped_11_trigger"]) == scores[3, 4] < scores[4, 3]
        assert F(negative["correct_one_2431_slot_missing"]) == scores[4, 3]
        expected = sorted(key for key, value in scores.items() if value >= 1)
        assert r["strict_count"] == 25 - len(expected)
        summary.append({"cap": str(cap), "strict": 25 - len(expected), "unexcluded": expected})
    assert [r["strict"] for r in summary] == [19, 20, 20]
    print(json.dumps({
        "status": "hosted arithmetic grid internally bound and all 75 exact values checked",
        "receipt": str(args.receipt.resolve()),
        "receipt_sha256": hashlib.sha256(data).hexdigest(),
        "reported_runner": report["system"],
        "cases": summary,
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
