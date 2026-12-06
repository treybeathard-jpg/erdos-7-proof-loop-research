"""Directed 32,000-cutoff threshold search for an absent bare 31 class."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor, prod
from pathlib import Path
import runpy
import sys
from types import FunctionType


root = Path(__file__).resolve().parent
comparison = runpy.run_path(str(root / "compare.py"))
for name, wanted in comparison["PINS"].items():
    assert sha256((root / name).read_bytes()).hexdigest() == wanted
reference_hash = "f87b74f582ce0f6c105789f5b5f4b739b0575de989d5c9a16b88d8f593972926"
reference_data = (root / "wide-both-bare-thresholds.json").read_bytes()
assert sha256(reference_data).hexdigest() == reference_hash
reference = next(row for row in json.loads(reference_data)["records"] if row["case"]=="b19_at_most_3")
core = runpy.run_path(str(root / "check_s4_saturated_rolling.py"))
rb = runpy.run_path(str(root / "hosted-root-balance.py"))
schedule = json.loads((root / "s4-k4-late-refined.json").read_bytes())
primes = core["primes_through"](rb["LIMIT"])
all_stages = {p:F(schedule["stages"].get(str(p),schedule["default"])) for p in primes if p>=13}
unit,scale = rb["UNIT"],10**24
ordinary = comparison["ordinary"]
cutoff = 32000
gamma31 = 1/(1-F(4,31*30))
caps31 = gamma31/31,gamma31
ordinary31 = ordinary(31)
mask = (F(5,221),F(5,187))
stage_set = tuple((p,d) for p,d in all_stages.items() if 37<p<=cutoff)
engine = core["centered_backward"]
capture = {}
fields = ("low","low_slope","low_intercept","upper","high_slope","high_intercept","baselines")


def local(frame,event,_value):
    if event=="return":
        capture.update({field:frame.f_locals[field] for field in fields})
    return local


def receive(frame,event,_value):
    if event=="call" and frame.f_code is engine.__code__:
        frame.f_trace_lines = False
        return local
    return None


print("Starting shared cutoff of",cutoff,"through",len(stage_set),"later primes",flush=True)
past = sys.gettrace()
try:
    sys.settrace(receive)
    engine(stage_set,2)
finally:
    sys.settrace(past)
late_base = {p:F(v,unit) for p,v in capture["baselines"]}
assert len(late_base)==len(stage_set)


def peeled(mapping, caps):
    state = capture
    baseline = dict(late_base)
    for q in (37,31,29,23,19,17,13):
        state,beta = rb["stage"](state,q,mapping[q],*caps(q))
        baseline[q] = 1-beta
    table,slope,intercept = (state[k] for k in ("upper","high_slope","high_intercept"))
    f,g = ordinary(11)
    prefix = F(ceil((1-f)*table[1]+rb["positive"](table,slope,intercept,1,11,f,g)),unit)
    return prefix,baseline


def cylinder_law(p, pair, multiplier):
    f,g = pair
    weights = (1-multiplier*f,multiplier*(f-g/p**2),
               *(multiplier*g*F(p-1,p**d) for d in (3,4)),multiplier*g/p**4)
    assert min(weights)>0 and sum(weights)==1
    return weights


def savings(d,mapping,baseline,caps):
    schedule_items = [(p,mapping[p],caps(p)) for p in sorted(baseline) if p>=19]
    breaks = {p:1+delta/(4*rb["cylinder_sum"](p,*pair)) for p,delta,pair in schedule_items}
    boundary = ceil(max(breaks.values()))+2
    paths,head,earned = {1:scale},0,0
    for p,delta,pair in schedule_items:
        whole = 4*rb["cylinder_sum"](p,*pair)
        full = 1/(1-delta)
        cutoff_here = breaks[p]
        current = (d-1)*head+sum(mass*max(0,min((d-1)*m,d*m-cutoff_here)) for m,mass in paths.items())
        earned += floor(current*whole*full*(1-baseline[p]))
        law = cylinder_law(p,pair,full)
        new_head = floor(head*sum(k*w for k,w in enumerate(law,1)))
        updated = {}
        for m,mass in paths.items():
            h = whole*(d*m-1)
            use = law if h>=delta else cylinder_law(p,pair,1/(1-h))
            for k,w in enumerate(use,1):
                part = mass*w.numerator//w.denominator
                km = k*m
                if km>=boundary:
                    new_head += part*km
                elif part:
                    updated[km] = updated.get(km,0)+part
        paths,head = updated,new_head
    return F(earned,scale)


def stats(p,pair,d):
    f,g = pair
    c = 1/(1-d)
    W = rb["cylinder_sum"](p,f,g)
    return (1+c*W,c*W,c*g),(1+c*(comparison["cube"](p,pair)-1))


old19 = F(9,142),F(171,142)
original_stages = {**all_stages,19:F(19,71)}
reference_caps = lambda p: old19 if p==19 else ordinary(p)
prefix,_ = peeled(original_stages,reference_caps)
assert prefix == F(reference["prefix"])
ref_terms = F(reference["finite_suffix"]),F(reference["tail"])


def evaluate(mapping,caps):
    prefix,base = peeled(mapping,caps)
    relevant = [p for p in (19,23,29,31,37) if caps(p)!=reference_caps(p) or mapping[p]!=original_stages[p]]
    ratios = []
    cubes = []
    for p in relevant:
        new,cube = stats(p,caps(p),mapping[p])
        old,old_cube = stats(p,reference_caps(p),original_stages[p])
        ratios.append(max(n/o for n,o in zip(new,old)))
        cubes.append(cube/old_cube)
    raw = prefix+ref_terms[0]*prod(ratios)+ref_terms[1]*prod(cubes)
    step = {d:savings(d,mapping,base,caps) for d in (2,3,4,5)}
    reward = sum(mass*sum(step[d]*w for d,w in enumerate(cylinder_law(p,ordinary(p),F(1))[1:],2))
                 for p,mass in zip((11,13),mask))
    beta = 1-base[17]
    missing = [raw-beta*ordinary(17)[0]*ordinary(p)[0]+F(8,unit) for p in (11,13)]
    return max(raw-reward,*missing),prefix,reward,beta


caps = lambda p: caps31 if p==31 else ordinary(p)
base_map = dict(all_stages)
results = []


def try_schedule(mapping):
    upper,prefix,reward,beta = evaluate(mapping,caps)
    row = {"thresholds":{str(p):str(mapping[p]) for p in (19,23,29,31,37)},"upper":str(upper),
           "prefix":str(prefix),"saving":str(reward),"beta17":str(beta)}
    results.append(row)
    print("frontier",row["thresholds"],str(upper),upper<1,flush=True)
    return upper


curr = try_schedule(base_map)
for axis in (31,29,23,19,37):
    w = rb["cylinder_sum"](axis,*caps(axis))
    initial = base_map[axis]
    center = round(initial/(4*w))
    choices = {4*k*w for k in range(max(1,center-1),center+2) if 4*k*w<=F(1,2)}
    for d in sorted(choices-{initial}):
        pick = {**base_map,axis:d}
        score = try_schedule(pick)
        if score<curr:
            curr,base_map = score,pick

best = min(results,key=lambda row:F(row["upper"]))
scalar = rb["scalar_suffix"]
actual = FunctionType(scalar.__code__,dict(scalar.__globals__,PREFIX=cutoff,caps=lambda p,_:caps(p)))
finite,tail = actual(primes,sorted(base_map.items()),())
raw = F(best["prefix"])+finite+tail
upper = max(raw-F(best["saving"]),*(raw-F(best["beta17"])*ordinary(17)[0]*ordinary(p)[0]+F(8,unit) for p in (11,13)))
output = root/"optimize-bare31-wide.json"
data = {"driver_sha256":sha256(Path(__file__).read_bytes()).hexdigest(), "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
        "exit_code":0,"reference_sha256":reference_hash,"cutoff":cutoff,"trials":results,"best":best,
        "direct_finite":str(finite),"direct_tail":str(tail),"direct_upper":str(upper),"strict":upper<1}
output.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
print("Direct best",str(upper),upper<1,sha256(output.read_bytes()).hexdigest(),flush=True)
