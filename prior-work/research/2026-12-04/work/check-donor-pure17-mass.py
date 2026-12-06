"""Replay the archived rolling arithmetic with one physically justified pure-mass cap."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy
import time


PINNED_SOURCE = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
PINNED_SCHEDULE = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
PREFIX = 16_000
CASES = {
    "saturated_control": F(1, 4),
    "bare17_at_most_2": F(9, 68),
    "no_high_pure17_with_bare17_at_most_3": F(3, 17),
    "physical_union_at_most_3_over_16": F(3, 16),
    "bare17_at_most_3": F(13, 68),
}


def pinned_bytes(path, expected):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    parser.add_argument("schedule", type=Path)
    parser.add_argument("--cases", nargs="+", choices=tuple(CASES), default=tuple(CASES))
    args = parser.parse_args()

    for bare, pure_limit in ((2, F(9, 68)), (3, F(13, 68)), (4, F(1, 4))):
        assert pure_limit == F(bare, 17) + F(4, 17 * 16)
        assert 0 < pure_limit < 1
    assert CASES["bare17_at_most_2"] < F(3, 17) < F(3, 16) < CASES["bare17_at_most_3"]
    pinned_bytes(args.core, PINNED_SOURCE)
    frozen = json.loads(pinned_bytes(args.schedule, PINNED_SCHEDULE))
    core = runpy.run_path(str(args.core))
    common = core["centered_backward"].__globals__
    original_denominator = common["denominator"]
    assert core["scalar_remainders"].__globals__ is common
    assert original_denominator(17, 4) == 12
    default = F(frozen["default"])
    overrides = {int(p): F(delta) for p, delta in frozen["stages"].items()}
    assert default == F(1, 2) and overrides[13] == overrides[17] == F(0)
    primes = core["primes_through"](core["LIMIT"])
    stages = [(p, overrides.get(p, default)) for p in primes if p >= 13]
    prefix_stages = [(p, delta) for p, delta in stages if p <= PREFIX]
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "source": str(args.core.resolve()), "source_sha256": PINNED_SOURCE,
        "schedule": str(args.schedule.resolve()), "schedule_sha256": PINNED_SCHEDULE,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "prefix_limit": PREFIX, "scalar_limit": core["LIMIT"], "lower_depth": 2,
        "only_replaced_input": "D_17 = 16 * surviving Haar mass lower bound",
    }, sort_keys=True), flush=True)
    for case in args.cases:
        started = time.monotonic()
        physical_cap = CASES[case]
        divisor17 = 16 * (1 - physical_cap)
        assert F(16, 17) / divisor17 <= 1

        def changed_denominator(p, k, replacement=divisor17):
            return replacement if p == 17 else original_denominator(p, k)

        common["denominator"] = changed_denominator
        core["audit_orientation"]()
        tiny = [(13, F(0)), (17, F(0)), (19, F(1, 4)), (23, F(1, 2))]
        absolute, _ = core["centered_backward"](tiny, 2, centered=False)
        assert absolute == core["backward"](tiny, 4, joint=True)
        scalar, tail, suffixes = core["scalar_remainders"](primes, stages, 4, [PREFIX])
        bound, trace = core["centered_backward"](prefix_stages, 2)
        result = bound + suffixes[PREFIX] + tail
        if case == "saturated_control":
            assert result == F(2586034510858107796779, 2500000000000000000000)
            assert dict(trace["first_axes"])[17] == str(F(1) - F(4542134268109687578037, 5 * 10**21))
        print(json.dumps({
            "case": case, "pure_union_cap": str(physical_cap), "D_17": str(divisor17),
            "rolling_prefix": str(bound), "finite_suffix": str(suffixes[PREFIX]),
            "analytic_tail": str(tail), "scalar_control": str(scalar),
            "total_upper": str(result), "approx_total": float(result), "strict": result < 1,
            "beta_13": str(1 - F(dict(trace["first_axes"])[13])),
            "beta_17": str(1 - F(dict(trace["first_axes"])[17])),
            "elapsed_seconds": round(time.monotonic() - started, 3),
            "directed_trace": trace,
        }, sort_keys=True), flush=True)
    print(json.dumps({"complete": True, "cases": args.cases}), flush=True)


if __name__ == "__main__":
    main()
