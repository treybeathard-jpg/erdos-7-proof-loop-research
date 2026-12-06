"""Replay each maximal strict later-prime inventory case with the forward law."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import platform
import runpy
import sys
from types import FunctionType


root = Path(__file__).resolve().parent
archive = (root / "later-bare-primes.json").read_bytes()
archive_hash = sha256(archive).hexdigest()
assert archive_hash == "f366b9b1b4a59690d3a4c7cf1205a7bcbc563742904698ea75009d98fe37d397"
cases = {}
for item in json.loads(archive)["results"]:
    if item["strict"]:
        key = item["prime"], item["bare17_at_most"]
        if key not in cases or item["bare_at_most"] > cases[key]["bare_at_most"]:
            cases[key] = item
assert len(cases) == 8

comparison = runpy.run_path(str(root / "compare.py"))
for filename, wanted in comparison["PINS"].items():
    assert sha256((root / filename).read_bytes()).hexdigest() == wanted
core = runpy.run_path(str(root / "check_s4_saturated_rolling.py"))
helper = runpy.run_path(str(root / "check-donor-221-branch-native.py"))
rolling = runpy.run_path(str(root / "hosted-root-balance.py"))
schedule = json.loads((root / "s4-k4-late-refined.json").read_bytes())
primes = core["primes_through"](rolling["LIMIT"])
stages = [(p, F(schedule["stages"].get(str(p), schedule["default"]))) for p in primes if p >= 13]
cutoff = max(p for p, _ in cases)
later = helper["capture_tables"](core["centered_backward"], [(p, d) for p, d in stages if cutoff < p <= rolling["PREFIX"]])
ordinary = comparison["ordinary"]
output = root / "replay-later-bare-primes.json"
record = {
    "system": platform.system(),
    "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__))],
    "driver_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "source_sha256": archive_hash,
    "cases": [],
}

for q, bound17 in sorted(cases, key=lambda key: (key[0] != 29, key)):
    case = cases[q, bound17]
    gamma = F(case["gamma"])
    stage_threshold = F(case["threshold"])
    caps = {q: (gamma/q, gamma)}
    if bound17 == 3:
        caps[17] = F(4, 55), F(68, 55)

    changed = [(p, stage_threshold if p == q else d) for p, d in stages]
    state = later
    for p, delta in reversed([(p, delta) for p, delta in changed if p <= cutoff]):
        state = rolling["stage"](state, p, delta, *caps.get(p, ordinary(p)))[0]
    table, slope, intercept = (state[k] for k in ("upper", "high_slope", "high_intercept"))
    f, g = ordinary(11)
    prefix = F(rolling["ceil"]((1-f)*table[1]+rolling["positive"](table, slope, intercept, 1, 11, f, g)), rolling["UNIT"])
    assert prefix == F(case["components"][0])

    scalar = rolling["scalar_suffix"]
    env = dict(scalar.__globals__, caps=lambda p, _: caps.get(p, ordinary(p)))
    finite, tail = FunctionType(scalar.__code__, env)(primes, changed, ())
    upper = prefix + finite + tail
    assert upper < 1
    record["cases"].append({
        "prime": q, "bare17_at_most": bound17, "bare_at_most": case["bare_at_most"],
        "prefix": str(prefix), "finite_suffix": str(finite), "analytic_tail": str(tail),
        "upper": str(upper),
    })
    if len(record["cases"]) == len(cases):
        record["exit_code"] = 0
    output.write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8")
    print(q, bound17, case["bare_at_most"], str(upper), flush=True)
    print("Later bare-prime forward SHA256", sha256(output.read_bytes()).hexdigest(), flush=True)
