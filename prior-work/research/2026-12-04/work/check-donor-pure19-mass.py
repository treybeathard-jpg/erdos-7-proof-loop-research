"""Replay the three prespecified pure-mass cases at the fixed 19 threshold."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy
import time


CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
PREFIX = 16_000
CASES = ((4, 0, 4), (3, 2, 4), (3, 3, 3))


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def pure_cap(p, bare):
    return F(bare, p) + F(4, p * (p - 1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    pin(args.core, CORE_SHA)
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    default = F(schedule["default"])
    overrides = {int(p): F(d) for p, d in schedule["stages"].items()}
    assert default == F(1, 2) and overrides[13] == overrides[17] == 0 and overrides[19] == F(2, 7)
    core = runpy.run_path(str(args.core))
    shared = core["centered_backward"].__globals__
    old_denominator = shared["denominator"]
    assert 16 * (1 - pure_cap(17, 4)) == old_denominator(17, 4)
    assert 18 * (1 - pure_cap(19, 4)) == old_denominator(19, 4)
    assert F(7, 5) / ((1 - pure_cap(19, 4)) * 19) < 1
    primes = core["primes_through"](core["LIMIT"])
    stages = [(p, overrides.get(p, default)) for p in primes if p >= 13]
    shorter = [(p, d) for p, d in stages if p <= PREFIX]
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(), "core_sha256": CORE_SHA,
        "schedule_sha256": SCHEDULE_SHA, "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "prefix_limit": PREFIX, "scalar_limit": core["LIMIT"], "lower_depth": 2,
    }, sort_keys=True), flush=True)
    for b17, b19, b221 in CASES:
        start = time.monotonic()
        u17, u19 = pure_cap(17, b17), pure_cap(19, b19)
        modified = {17: 16 * (1 - u17), 19: 18 * (1 - u19)}

        def denominator(p, k, values=modified):
            return values[p] if p in values else old_denominator(p, k)

        shared["denominator"] = denominator
        core["audit_orientation"]()
        tiny = [(13, F(0)), (17, F(0)), (19, F(2, 7)), (23, F(1, 2))]
        plain, _ = core["centered_backward"](tiny, 2, centered=False)
        assert plain == core["backward"](tiny, 4, joint=True)
        _, tail, suffixes = core["scalar_remainders"](primes, stages, 4, [PREFIX])
        prefix, trace = core["centered_backward"](shorter, 2)
        full = prefix + suffixes[PREFIX] + tail
        beta17 = 1 - F(dict(trace["first_axes"])[17])
        missing221 = (4 - b221) * beta17 * F(3, 2) / (1 - u17) / 221
        upper = full - missing221
        print(json.dumps({
            "bare17_cap": b17, "bare19_cap": b19, "effective221_cap": b221,
            "pure17_union_cap": str(u17), "pure19_union_cap": str(u19),
            "rolling_prefix": str(prefix), "finite_suffix": str(suffixes[PREFIX]), "analytic_tail": str(tail),
            "before_inventory_debit": str(full), "missing221_debit": str(missing221),
            "upper": str(upper), "decimal": float(upper), "strict": upper < 1,
            "directed_trace": trace, "seconds": round(time.monotonic() - start, 3),
        }, sort_keys=True), flush=True)
    print(json.dumps({"complete": True, "caps": CASES}), flush=True)


if __name__ == "__main__":
    main()
