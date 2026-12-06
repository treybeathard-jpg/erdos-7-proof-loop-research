"""Exact packing of clean 11-fibres subject to two pruned rolling bounds."""

from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent
OUT = ROOT.parents[1] / "outputs"
AGY = Path(r"C:\Users\researcher\.gemini\antigravity-cli\brain")
MSG = AGY / "75f2e150-f736-46bd-aeb7-c93e9bfe4b12/.system_generated/steps/338/output.txt"
AGY_CHECK = AGY / "8ca7f15a-3763-41ef-9194-38a957e69db4/scratch/test_p11_pullback_b11_zero.py"
SCHED = ROOT.parent / "private-root-balance/s4-k4-late-refined.json"
INPUT = {MSG: "bf0dd26120b2363e295379084e99db23d3c750d417b9c79b855db023324e9333",
         AGY_CHECK: "a35e10383fe3b0af0d3d47caeba2c49bb2f86abb4271d9c26c43f85e704bd6f3",
         SCHED: "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a",
         OUT / "S4-pure17-mass-native.jsonl": "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"}
PRIMES = (13,17,19,23)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def available_le(a, b):
    return all(x <= y for x,y in zip(a,b))


def packing(dim, deficits, caps, both, sequential):
    eligible = []
    states = tuple(product(range(5), repeat=dim))
    for state in states:
        for mode in range(1+both):
            removed = tuple(max(0,e-1) if mode and q == 17 else e for e,q in zip(state, PRIMES))
            masses = [e*cap for e,cap in zip(removed, caps[mode])]
            upper = 1-prod(1-m for m in masses) if sequential else sum(masses)
            if upper < deficits[mode]:
                break
        else:
            eligible.append(state)
    patterns = [s for s in eligible if not any(t != s and available_le(t,s) for t in eligible)]

    @cache
    def best(budget):
        choices = [(s,)+best(tuple(x-y for x,y in zip(budget,s))) for s in patterns if available_le(s,budget)]
        return max(choices, key=len, default=())

    path = best((4,)*dim)
    reached = {(0,)*dim}
    depth = 0
    while reached:
        new = {tuple(x+y for x,y in zip(a,s)) for a in reached for s in eligible if all(x+y<=4 for x,y in zip(a,s))}
        if not new:
            break
        depth += 1
        reached = new
    assert depth == len(path)
    return {"max_clean_fibres": depth, "feasible_allocation_in_the_relaxation": path,
            "minimal_patterns": patterns, "integer_patterns": len(states)}


def main():
    for path, expected in INPUT.items():
        assert digest(path) == expected, path
    message = next(m["text"] for m in json.loads(MSG.read_bytes())["messages"] if m["seq"]==224)
    upper = tuple(F(int(a),int(b)) for a,b in re.findall(r"U = (\d+) / (\d+)",message))
    assert upper == (F(2100706559824782834466148997,2645230000000000000000000000),
                     F(1079660531831097690477936207,1322615000000000000000000000))
    deficits = tuple(1-u for u in upper)
    stages = json.loads(SCHED.read_bytes())["stages"]
    pure17 = [json.loads(l) for l in (OUT / "S4-pure17-mass-native.jsonl").read_text().splitlines()]
    caps = []
    for key in ("bare17_at_most_3", "saturated_control"):
        denom17 = F(next(r["D_17"] for r in pure17 if r.get("case")==key))
        denominators = [denom17 if p==17 else F(p-5) for p in PRIMES]
        caps.append(tuple(F(p-1,p)/(den*(1-F(stages[str(p)]))) for p,den in zip(PRIMES,denominators)))
    assert caps == [(F(3,26),F(4,55),F(9,95),F(11,161)), (F(3,26),F(4,51),F(9,95),F(11,161))]
    simultaneous_pair = 1-(1-caps[0][0])*(1-caps[0][2])
    assert simultaneous_pair == F(246,1235) < F(1,5) < deficits[0]
    tests = {}
    for dim in (3,4):
        tests[f"{dim}_primes_additive_one_core"] = packing(dim, deficits, caps, False, False)
        tests[f"{dim}_primes_conditional_one_core"] = packing(dim, deficits, caps, False, True)
        tests[f"{dim}_primes_conditional_two_cores"] = packing(dim, deficits, caps, True, True)
    assert [r["max_clean_fibres"] for r in tests.values()] == [5,4,4,6,6,5]
    report = {"path": str(Path(__file__).resolve()), "command": [sys.executable,"-B","-I","-X","utf8",str(Path(__file__).resolve())],
              "exit_code": 0, "script_sha256": digest(Path(__file__)), "input_sha256": {str(p):s for p,s in INPUT.items()},
              "prime_order": PRIMES, "upper": [str(u) for u in upper], "deficits": [str(d) for d in deficits],
              "conditional_caps": [[str(c) for c in r] for r in caps], "two_prime_union": str(simultaneous_pair), "tests": tests}
    output = ROOT / "astra-pullback.json"
    output.write_text(json.dumps(report, indent=2)+"\n",encoding="utf-8")
    print({name:r["max_clean_fibres"] for name,r in tests.items()})
    print("Result SHA256",digest(output))


if __name__ == "__main__":
    main()
