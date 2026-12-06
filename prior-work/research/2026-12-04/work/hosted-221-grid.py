"""Directed 3-cap by 5-by-5 effective 221/2431 inventory replay."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy
import time


UNIT = 10**22
PREFIX = 16_000
LIMIT = 300_000
CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
BRANCH_SHA = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
CAPS = (
    ("three_bare_17", F(13, 68), F(2519714990590309611491, 2500000000000000000000), None),
    ("at_most_three_effective_289", F(217, 1156), F(2516112971917617900323, 2500000000000000000000),
     F(9988544998943153155653, UNIT)),
    ("no_new_4913", F(3741, 19652), F(5037729373785151707587, 5000000000000000000000),
     F(9999303781524537319533, UNIT)),
)


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha, f"unexpected bytes for {path}"
    return data


def make_17_palette(late, helpers, eta17, d17, beta17):
    t = late["upper"]
    affine_slope, affine_intercept = late["high_slope"], late["high_intercept"]
    ceil, full_geom = helpers["ceil"], helpers["full_geom"]
    continuation = [
        F(0),
        *(full_geom(t, affine_slope, affine_intercept, n, 17, eta17) for n in range(1, len(t))),
    ]
    head_slope = UNIT * beta17 * 4 / d17
    single_debit = UNIT * beta17 * eta17 / 17
    slope = ceil(affine_slope * (1 + eta17 / 16) + head_slope)

    def table(missing, minimum):
        values = [0] * len(t)
        for n in range(1, len(t)):
            cost = head_slope * (n - 1) - (missing * single_debit if n >= minimum else 0)
            assert cost >= 0
            values[n] = ceil(continuation[n] + cost)
        return values, slope, ceil(affine_intercept - head_slope - missing * single_debit)

    raw = table(0, 2)
    only_13 = [table(missing, 2) for missing in range(5)]
    both = [table(missing, 4) for missing in range(9)]
    assert raw == helpers["build_upper17"](late, eta17, d17, beta17, 0, False)
    assert only_13[1] == helpers["build_upper17"](late, eta17, d17, beta17, 1, True)
    return raw, only_13, both


def integrate_early(raw, only_13, both, beta13, helpers):
    ceil, positive_geom, full_geom = helpers["ceil"], helpers["positive_geom"], helpers["full_geom"]
    r, sr, ir = raw
    a, sa, ia = only_13
    b, sb, ib = both
    eta13 = F(3, 2)
    zero13 = 1 - eta13 / 13
    mean13 = 1 + eta13 / 12
    head_slope = UNIT * beta13 / 2
    values = [0] * len(r)
    for n in range(1, len(r)):
        # n is D11 before stage 13. The 2431 debit is valid only with
        # D11>=2 and positive D13. Stage-13 state n=1 uses the other table.
        positive = positive_geom(a, sa, ia, n, 13, eta13) if n == 1 else positive_geom(b, sb, ib, n, 13, eta13)
        values[n] = ceil(head_slope * (n - 1) + zero13 * r[n] + positive)
    slope = ceil(head_slope + zero13 * sr + (mean13 - zero13) * sb)
    intercept = ceil(-head_slope + zero13 * ir + (1 - zero13) * ib)
    return F(ceil(full_geom(values, slope, intercept, 1, 11, F(5, 3))), UNIT)


def evaluate_cap(case, core, helpers, late, primes, stages):
    name, cap, pinned_raw, pinned_one_221_missing = case
    d17 = 16 * (1 - cap)
    eta17 = 1 / (1 - cap)
    low19 = late["low"]
    u1, u2 = eta17 / 17, eta17 / 17**2
    v17 = F(min(UNIT, max(0, low19[1])), UNIT)
    baseline13 = helpers["floor"]((1 - u1)*low19[1] + (u1 - u2)*low19[2] + u2*low19[3])
    v13 = F(min(UNIT, max(0, baseline13)), UNIT)
    beta13, beta17 = 1 - v13, 1 - v17
    assert beta17 == F(4542134268109687578037, 5000000000000000000000)
    raw, only_13, both = make_17_palette(late, helpers, eta17, d17, beta17)
    shared = core["centered_backward"].__globals__
    shared["denominator"] = lambda p, k: d17 if p == 17 else F(p - 5)
    _, analytic, finite = core["scalar_remainders"](primes, stages, 4, [PREFIX])
    suffix = analytic + finite[PREFIX]
    w221 = beta17 * eta17 / 17 * F(3, 26)
    w2431 = w221 * F(5, 33)
    rows = []
    by_pair = {}
    for n221 in range(5):
        for n2431 in range(5):
            missing221, missing2431 = 4 - n221, 4 - n2431
            prefix = integrate_early(raw, only_13[missing221], both[missing221 + missing2431], beta13, helpers)
            total = prefix + suffix
            marginal = pinned_raw - w221 * missing221 - w2431 * missing2431
            assert abs(total - marginal) <= F(20, UNIT)
            by_pair[n221, n2431] = total
            rows.append({
                "effective_221_cap": n221,
                "effective_2431_cap": n2431,
                "directed_prefix": str(prefix),
                "directed_total": str(total),
                "approx": float(total),
                "strict": total < 1,
                "native_minus_exact_marginal": str(total - marginal),
            })
    assert by_pair[4, 4] == pinned_raw
    if pinned_one_221_missing is not None:
        assert by_pair[3, 4] == pinned_one_221_missing
    for (n221, n2431), v in by_pair.items():
        assert n221 == 4 or v <= by_pair[n221 + 1, n2431]
        assert n2431 == 4 or v <= by_pair[n221, n2431 + 1]

    # The wrong computation below acts as though a 2431 slot were a 221 slot.
    # Compare the exact native result for one missing of each kind, with the other full.
    wrong_no_11_trigger = by_pair[3, 4]
    correct_both_triggers = by_pair[4, 3]
    assert wrong_no_11_trigger < correct_both_triggers
    assert abs(correct_both_triggers - wrong_no_11_trigger - (w221 - w2431)) <= F(20, UNIT)
    assert F(4, d17) > eta17 / 17  # at D11=1,D13=2, the false debit would be positive and admits no clipping excuse
    return {
        "case": name,
        "pure_17_union_cap": str(cap),
        "D17": str(d17),
        "bare_17_cap": 3,
        "effective_143_cap": 4,
        "effective_187_cap": 4,
        "beta13": str(beta13),
        "beta17": str(beta17),
        "finite_suffix": str(finite[PREFIX]),
        "analytic_tail": str(analytic),
        "raw_no_deletion_match": True,
        "separate_branch_native_one_221_match": pinned_one_221_missing is not None,
        "negative_control": {
            "wrong_dropped_11_trigger": str(wrong_no_11_trigger),
            "correct_one_2431_slot_missing": str(correct_both_triggers),
            "wrong_trigger_is_strictly_smaller": True,
        },
        "strict_count": sum(row["strict"] for row in rows),
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--core", type=Path, default=Path("check_s4_saturated_rolling.py"))
    parser.add_argument("--schedule", type=Path, default=Path("s4-k4-late-refined.json"))
    parser.add_argument("--branch-helpers", type=Path, default=Path("check-donor-221-branch-native.py"))
    parser.add_argument("--output", type=Path, default=Path("hosted-221-grid-result.json"))
    args = parser.parse_args()
    pin(args.core, CORE_SHA)
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    pin(args.branch_helpers, BRANCH_SHA)
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    assert F(schedule["default"]) == F(1, 2)
    core = runpy.run_path(str(args.core))
    helpers = runpy.run_path(str(args.branch_helpers))
    primes = core["primes_through"](LIMIT)
    stages = [(p, F(schedule["stages"].get(str(p), schedule["default"]))) for p in primes if p >= 13]
    print("Computing common stage-19 continuation.", flush=True)
    late = helpers["capture_tables"](core["centered_backward"], [(p, d) for p, d in stages if 19 <= p <= PREFIX])
    low, upp = late["low"], late["upper"]
    slope, intercept = late["high_slope"], late["high_intercept"]
    assert all(0 <= low[n] <= upp[n] for n in (1, 2, 3))
    assert all(low[n] <= upp[n] for n in low)
    assert all(upp[i] <= upp[i+1] for i in range(1, len(upp) - 1))
    assert slope >= 0 and upp[-1] <= slope * len(upp) + intercept
    records = []
    for case in CAPS:
        started = time.monotonic()
        result = evaluate_cap(case, core, helpers, late, primes, stages)
        records.append(result)
        print(f"{case[0]}: {result['strict_count']}/25 strict in {time.monotonic() - started:.2f}s", flush=True)
    assert sum(len(record["rows"]) for record in records) == 75
    args.output.write_text(json.dumps({
        "status": "directed source-conditional arithmetic",
        "system": platform.system(),
        "machine": platform.machine(),
        "python": platform.python_version(),
        "driver_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "core_sha256": CORE_SHA,
        "schedule_sha256": SCHEDULE_SHA,
        "branch_helpers_sha256": BRANCH_SHA,
        "rolling_prefix": PREFIX,
        "scalar_limit": LIMIT,
        "low19_le_upper19_samples": {n: [str(F(low[n], UNIT)), str(F(upp[n], UNIT))] for n in (1, 2, 3)},
        "all_lower_samples_below_upper": len(low),
        "upper19_monotone": True,
        "upper19_affine_slope": str(F(slope, UNIT)),
        "cases": records,
    }, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("Complete: 75 branch-native directed bounds.", flush=True)


if __name__ == "__main__":
    main()
