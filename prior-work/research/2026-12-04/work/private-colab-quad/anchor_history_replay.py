"""Test retaining below-hinge histories in the existing anchor expectation."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import sys


root = Path(__file__).resolve().parent
source = root / "exact_anchor_thresholds.py"
code = source.read_text(encoding="utf-8")
change_from = "def saving(d_a, first, gamma, delta, exact_hinge, all_betas):"
change_to = "def saving(d_a, first, gamma, delta, exact_hinge, all_betas, keep_history, depth):"
assert code.count(change_from) == 1
prelude = code.split("\nrows=[]", 1)[0].replace(change_from, change_to)
deletion = "        mass={n:x for n,x in mass.items() if d_a*n>=start}"
assert prelude.count(deletion) == 1
prelude = prelude.replace(deletion, "        if not keep_history:\n    " + deletion)
depth_call = "d_q[p],5)"
assert prelude.count(depth_call) == 1
prelude = prelude.replace(depth_call, "d_q[p],depth)")
env = {"__file__": str(source)}
exec(compile(prelude, source, "exec"), env)

rows = []
for reference in json.loads(env["immutable"])["results"]:
    shape = tuple(reference["shape"])
    if shape not in ((2, 2), (3, 1), (4,)):
        continue
    f, g, d = (F(reference[key]) for key in ("first", "gamma", "delta"))
    probabilities = env["agy"]["anchor_probs_ord_5state"]
    a11, a13 = probabilities(11, F(5, 3)), probabilities(13, F(3, 2))
    raw = sum(F(reference[key]) for key in ("prefix", "finite_suffix", "analytic_tail"))
    results = []
    for exact, beta, retain, depth in ((False, False, False, 5), (True, True, False, 5),
                                      (True, True, True, 5), (True, True, True, 12)):
        score = {j: env["saving"](j, f, g, d, exact, beta, retain, depth) for j in (2, 3, 4, 5)}
        saving = F(3, 143)*sum(a11[j]*score[j] for j in a11) + F(3, 121)*sum(a13[j]*score[j] for j in a13)
        upper = raw - saving
        if not retain and not exact:
            assert saving == F(reference["agy_saving"])
        if results:
            assert upper <= F(results[-1]["upper"])
        results.append({"retain_history": retain, "depth": depth, "exact_hinge": exact,
                        "stage_betas": beta, "saving": str(saving), "upper": str(upper), "strict": upper < 1})
        print(shape, retain, depth, f"{float(upper):.12f}", upper < 1, flush=True)
    rows.append({"shape": shape, "results": results})

record = {"path": str(Path(__file__)), "sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
          "command": [sys.executable, "-B", "-I", "-X", "utf8", str(Path(__file__))],
          "exit_code": 0, "base_sha256": sha256(source.read_bytes()).hexdigest(), "cases": rows}
(root / "anchor-history-replay.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
