"""Exact cross-increment and diagonal interpolation check for the pure-square disjunction."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy


CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
BRANCH_SHA = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
LOW_SHA = "c444fd72b844cd4364935fea510ea9d993dcc87d8d1c5ac90e84f006aed482bd"
HIGH_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
UNIT = 10**22


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def audit_table(table):
    cost = table["upper"]
    boundary = len(cost)
    slope, intercept = table["high_slope"], table["high_intercept"]
    assert table["boundary"] == boundary
    assert all(cost[n] <= cost[n+1] for n in range(1, boundary-1))
    assert slope >= 0 and cost[-1] <= slope*boundary + intercept

    def value(n):
        return cost[n] if n < boundary else slope*n + intercept

    checked = 0
    least = None
    for i in range(2, boundary+1):
        for j in range(i, boundary+1):
            change = value(i*j) - value(i) - value(j) + value(1)
            assert change >= 0
            least = change if least is None else min(least, change)
            checked += 1
    return {
        "affine_boundary": boundary,
        "affine_slope": str(F(slope, UNIT)),
        "cross_increments_checked": checked,
        "least_cross_increment": str(F(least, UNIT)),
    }


def main():
    parser = argparse.ArgumentParser()
    for name in ("core", "schedule", "branch_helpers", "low", "high"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    pin(args.core, CORE_SHA)
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    pin(args.branch_helpers, BRANCH_SHA)
    low = json.loads(pin(args.low, LOW_SHA))
    high = next(
        row for row in (json.loads(line) for line in pin(args.high, HIGH_SHA).splitlines())
        if row.get("case") == "saturated_control"
    )
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    helpers = runpy.run_path(str(args.branch_helpers))
    core = runpy.run_path(str(args.core))
    stages = [
        (p, F(schedule["stages"].get(str(p), schedule["default"])))
        for p in core["primes_through"](16_000) if p >= 17
    ]
    table = helpers["capture_tables"](core["centered_backward"], stages)
    audit = audit_table(table)
    baseline = str(F(table["low"][1], UNIT))
    assert baseline == dict(low["directed_trace"]["first_axes"])[13]
    assert baseline == dict(high["directed_trace"]["first_axes"])[13]
    multipliers = {}
    for p, u_hi in ((11, F(2, 5)), (13, F(1, 3))):
        u_lo = u_hi - F(4, p**2)
        a, b = 1/(1-u_lo), 1/(1-u_hi)
        a_single = 1/(1-u_lo-F(1,p**2))
        diagonal = (3*a+b)/4
        assert a <= a_single < diagonal < b
        multipliers[p] = {
            "low": str(a), "high": str(b), "one_effective_square_bound": str(a_single),
            "quarter_diagonal": str(diagonal),
        }
    upper = (3*F(low["upper"]) + F(high["total_upper"]))/4
    assert upper < 1
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "core_sha256": CORE_SHA, "schedule_sha256": SCHEDULE_SHA, "branch_helpers_sha256": BRANCH_SHA,
        "low_endpoint_sha256": LOW_SHA, "high_endpoint_sha256": HIGH_SHA,
        "shared_13_baseline": baseline, "late_upper_cross_audit": audit,
        "multipliers": multipliers, "strict_interpolated_upper": str(upper), "decimal": float(upper),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
