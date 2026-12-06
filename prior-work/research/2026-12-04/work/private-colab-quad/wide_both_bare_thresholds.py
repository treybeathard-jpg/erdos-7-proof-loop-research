"""Replay the bare-17 and bare-19 thresholds with the absolute lower kernel."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path
import platform
import runpy
import sys
from types import FunctionType


root = Path(__file__).resolve().parent
source = runpy.run_path(str(root / "compare.py"))
for name, wanted in source["PINS"].items():
    assert sha256((root / name).read_bytes()).hexdigest() == wanted
original_hash = "4fa0c554317178dece37f7d71ff7c5b371c2be77e9320d9d7277fc27d7634da6"
proof_19_hash = "8ad950f30399cf3ead3d955d176771ca34eb7aa4a2a89d7847ffdbee251343e1"
refs = {}
for name, wanted in (("wide-prefix-32000.json", original_hash), ("three-bare-19.json", proof_19_hash)):
    data = (root / name).read_bytes()
    assert sha256(data).hexdigest() == wanted
    refs[name] = json.loads(data)
reference = refs["wide-prefix-32000.json"]
original = next(case for case in reference["cases"] if case["shape"] == [4])
receipt19 = refs["three-bare-19.json"]
assert all(F(value) < 1 for value in receipt19["missing_slot_uppers"].values())
cutoff = reference["cutoff"]
assert cutoff == 32000

core = runpy.run_path(str(root / "check_s4_saturated_rolling.py"))
rb = runpy.run_path(str(root / "hosted-root-balance.py"))
schedule = json.loads((root / "s4-k4-late-refined.json").read_bytes())
primes = core["primes_through"](rb["LIMIT"])
all_stages = {p: F(schedule["stages"].get(str(p), schedule["default"])) for p in primes if p >= 13}
unit, scale = rb["UNIT"], 10**24
ordinary = source["ordinary"]
tags = ("low", "low_slope", "low_intercept", "upper", "high_slope", "high_intercept", "baselines")
capture = {}
engine = core["centered_backward"]


def collect(frame, event, _result):
    if frame.f_code is engine.__code__ and event == "return":
        capture.update({name: frame.f_locals[name] for name in tags})


prior = sys.getprofile()
try:
    sys.setprofile(collect)
    engine([(p, d) for p, d in all_stages.items() if 23 <= p <= cutoff], 2)
finally:
    sys.setprofile(prior)
baselines = {p: F(value, unit) for p, value in capture["baselines"]}
baselines[19] = F(max(0, min(unit, capture["low"][1])), unit)
assert len(baselines) == reference["baseline_count"]
assert all(0 <= v < 1 for v in baselines.values())
print("Same-cutoff baselines", len(baselines), flush=True)


def prefix(caps19, delta19, caps17):
    stage19 = rb["stage"](capture, 19, delta19, *caps19)[0]
    stage17 = rb["stage"](stage19, 17, F(0), *caps17)[0]
    stage13 = rb["stage"](stage17, 13, F(0), *ordinary(13))[0]
    table, slope, intercept = (stage13[name] for name in ("upper", "high_slope", "high_intercept"))
    first, gamma = ordinary(11)
    return F(ceil((1-first)*table[1]+rb["positive"](table,slope,intercept,1,11,first,gamma)), unit)


assert prefix(ordinary(19), F(2,7), (F(4,55),F(68,55))) == F(original["prefix"])


def law(p, density, caps):
    first, gamma = caps
    weights = (1-density*first, density*(first-gamma/p**2),
               *(density*gamma*F(p-1,p**d) for d in (3,4)), density*gamma/p**4)
    assert min(weights) > 0 and sum(weights) == 1
    return weights


def saving(anchor, caps19, delta19, exact, discard):
    stages = [(p, delta19 if p == 19 else all_stages[p]) for p in sorted(baselines)]
    stages = [(p, delta, caps19 if p == 19 else ordinary(p)) for p,delta in stages]
    boundary = ceil(max(1+delta/(4*rb["cylinder_sum"](p,*caps)) for p,delta,caps in stages))+2
    mass, high_moment, earned = {1: scale}, 0, 0
    for p,delta,caps in stages:
        whole = 4*rb["cylinder_sum"](p,*caps)
        exact_break = 1+delta/whole
        cut = exact_break if exact else ceil(exact_break)
        active_density = 1/(1-delta)
        coeff = (1-baselines[p])*active_density*whole
        positive = lambda m: max(0,min((anchor-1)*m,anchor*m-cut))
        earned += floor(coeff*((anchor-1)*high_moment+sum(v*positive(m) for m,v in mass.items())))
        full = law(p,active_density,caps)
        minimum = law(p,F(1),caps)
        next_high = floor(high_moment*sum(d*w for d,w in enumerate(full,1)))
        next_mass = {}
        for m,v in mass.items():
            crossed = anchor*m >= exact_break
            if discard and not crossed:
                continue
            for d,w in enumerate(full if crossed else minimum,1):
                nm = d*m
                part = v*w.numerator//w.denominator
                if nm >= boundary:
                    next_high += nm*part
                elif part:
                    next_mass[nm] = next_mass.get(nm,0)+part
        mass,high_moment = next_mass,next_high
    return F(earned,scale)


def sum_saving(caps,delta,masks,exact,discard=False):
    score = {d: saving(d,caps,delta,exact,discard) for d in (2,3,4,5)}
    return sum(mask*sum(score[d]*w for d,w in enumerate(law(p,F(1),ordinary(p))[1:],2))
               for p,mask in zip((11,13),masks))


out = root / "wide-both-bare-thresholds.json"
result = {"system": platform.system(), "command": [sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
          "sha256": sha256(Path(__file__).read_bytes()).hexdigest(), "cutoff": cutoff,
          "sources": [original_hash,proof_19_hash], "records": []}
for key, caps19, delta19, masks in (("b17_at_most_3",ordinary(19),F(2,7),(F(3,143),F(3,121))),
                                 ("b19_at_most_3",(F(9,142),F(171,142)),F(19,71),
                                  (F(receipt19["mask_221"]),F(receipt19["mask_187"])))):
    if key == "b17_at_most_3":
        assert sum_saving(caps19,delta19,masks,False,True) == F(original["saving"])
        base, finite, tail = (F(original[name]) for name in ("prefix","finite_suffix","analytic_tail"))
    else:
        base = prefix(caps19,delta19,ordinary(17))
        stages = sorted({**all_stages,19:delta19}.items())
        scalar = rb["scalar_suffix"]
        env = dict(scalar.__globals__,PREFIX=cutoff,caps=lambda p,_: caps19 if p==19 else ordinary(p))
        finite,tail = FunctionType(scalar.__code__,env)(primes,stages,())
    for exact in (False,True):
        gain = sum_saving(caps19,delta19,masks,exact)
        total = base+finite+tail-gain
        result["records"].append({"case":key,"exact_hinge":exact,"prefix":str(base),"finite_suffix":str(finite),
                                  "tail":str(tail),"saving":str(gain),"upper":str(total),"strict":total<1})
        print(key,"exact hinge",exact,str(total),total<1,flush=True)
    if key == "b19_at_most_3":
        result["exit_code"] = 0
    out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("Minimum-density SHA256",sha256(out.read_bytes()).hexdigest(),flush=True)
