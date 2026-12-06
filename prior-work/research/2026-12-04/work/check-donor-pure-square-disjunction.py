"""One physical cap on pure square classes at 11 and 13, with all higher powers retained."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy


CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    pin(args.core, CORE_SHA)
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    default = F(schedule["default"])
    overrides = {int(p): F(d) for p, d in schedule["stages"].items()}
    assert default == F(1, 2) and overrides[13] == overrides[17] == 0
    core = runpy.run_path(str(args.core))
    shared = core["centered_backward"].__globals__
    old_denominator = shared["denominator"]
    pure11 = F(4, 11) + F(4, 11**2 * 10)
    pure13 = F(4, 13) + F(4, 13**2 * 12)
    assert pure11 == F(2, 5) - F(4, 121)
    assert pure13 == F(1, 3) - F(4, 169)
    eta11 = 1 / (1 - pure11)
    denominator13 = 12 * (1 - pure13)
    assert eta11 / 11 < 1 and F(12, 13) / denominator13 < 1
    shared["ETA11"] = eta11

    def denominator(p, k):
        return denominator13 if p == 13 else old_denominator(p, k)

    shared["denominator"] = denominator
    tiny = [(13, F(0)), (17, F(0)), (19, F(2, 7)), (23, F(1, 2))]
    ordinary, _ = core["centered_backward"](tiny, 2, centered=False)
    assert ordinary == core["backward"](tiny, 4, joint=True)
    prefix_limit = 16_000
    primes = core["primes_through"](core["LIMIT"])
    all_stages = [(p, overrides.get(p, default)) for p in primes if p >= 13]
    stages = [(p, d) for p, d in all_stages if p <= prefix_limit]
    scalar, tail, suffix = core["scalar_remainders"](primes, all_stages, 4, [prefix_limit])
    prefix, trace = core["centered_backward"](stages, 2)
    total = prefix + suffix[prefix_limit] + tail
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "path_to_core": str(args.core.resolve()), "source_sha256": CORE_SHA, "schedule_sha256": SCHEDULE_SHA,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "pure11_union_cap": str(pure11), "pure13_union_cap": str(pure13),
        "eta11": str(eta11), "D13": str(denominator13),
        "scalar_control": str(scalar), "rolling_prefix": str(prefix), "finite_suffix": str(suffix[prefix_limit]),
        "analytic_tail": str(tail), "directed_trace": trace, "upper": str(total),
        "strict": total < 1, "decimal": float(total),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
