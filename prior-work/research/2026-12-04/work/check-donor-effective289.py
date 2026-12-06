"""One prescribed pure-17 cutoff coming from at most three effective square rows."""

import argparse
from contextlib import redirect_stdout
from fractions import Fraction as F
import hashlib
import io
import json
from pathlib import Path
import runpy
import sys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("driver", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("schedule", type=Path)
    args = parser.parse_args()
    source_hash = hashlib.sha256(args.driver.read_bytes()).hexdigest()
    assert source_hash == "1e23efdb952fd24aad19f8eb48ce85e48f5cf7e1effaade6df630dd2596144a4"
    cap = F(3, 17) + F(3, 17**2) + F(4, 17**2 * 16)
    assert cap == F(217, 1156)
    driver = runpy.run_path(str(args.driver))["main"]
    case_name = "bare17_3_and_effective289_at_most_3"
    driver.__globals__["CASES"][case_name] = cap
    sys.argv = [str(args.driver), str(args.core), str(args.schedule), "--cases", case_name]
    buffer = io.StringIO()
    with redirect_stdout(buffer):
        driver()
    replay = [json.loads(line) for line in buffer.getvalue().splitlines()]
    assert replay[-1]["complete"]
    case = replay[1]
    beta17 = F(case["beta_17"])
    missing_221 = beta17 * F(3, 2) / (1 - cap) / 221
    upper = F(case["total_upper"]) - missing_221
    assert upper < 1
    print(json.dumps({
        "driver_sha256": source_hash,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "replay": replay,
        "missing_effective_221_credit": str(missing_221),
        "upper_with_3_bare_17_3_effective_221_and_at_most_3_effective_289": str(upper),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
