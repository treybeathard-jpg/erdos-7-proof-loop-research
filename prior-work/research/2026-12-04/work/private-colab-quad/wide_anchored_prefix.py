"""Recompute both sides of the anchored comparison at a longer fixed cutoff."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import platform
import runpy
import sys
from types import FunctionType

root=Path(__file__).resolve().parent
agy_path=root/"agy-p19-reference.py"
assert sha256(agy_path.read_bytes()).hexdigest()=="40491c86e9aa049274b37b67b9c65ac2a6da5d9a397a79b20a5ec4fef0a1fe25"
agy=runpy.run_path(str(agy_path))
tool=runpy.run_path(str(root/"compare.py"))
for name,digest in tool["PINS"].items():
    assert sha256((root/name).read_bytes()).hexdigest()==digest
core=runpy.run_path(str(root/"check_s4_saturated_rolling.py"))
rb=runpy.run_path(str(root/"hosted-root-balance.py"))
schedule=json.loads((root/"s4-k4-late-refined.json").read_bytes())
original=(root/"agy-anchor-response.json").read_bytes()
assert sha256(original).hexdigest()=="f64462dc0591024166369524a1948571a4f4a5984b868eea3885be5e80a5a7a5"
P=32000
primes=core["primes_through"](rb["LIMIT"])
stages=[(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in primes if p>=13]
suffix_schedule=dict(stages)
late_primes=[(p,d) for p,d in stages if 23<=p<=P]
tags=("low","low_slope","low_intercept","upper","high_slope","high_intercept","baselines")
capture={}
engine=core["centered_backward"]


def finish(frame,event,arg):
    if event=="return":
        capture.update({tag:frame.f_locals[tag] for tag in tags})
    return finish


def enter(frame,event,arg):
    if event=="call" and frame.f_code is engine.__code__:
        frame.f_trace_lines=False
        return finish
    return None


print("Starting directed rolling cutoff",P,"later stages",len(late_primes),flush=True)
old_trace=sys.gettrace()
try:
    sys.settrace(enter)
    engine(late_primes,2)
finally:
    sys.settrace(old_trace)
observed={p:F(v,rb["UNIT"]) for p,v in capture["baselines"]}
assert set(observed)=={p for p,_ in late_primes}
assert capture["low"] and capture["upper"]
assert 0<=capture["low"][1]<=capture["upper"][1]
observed[19]=F(max(0,min(rb["UNIT"],capture["low"][1])),rb["UNIT"])
print("Extended same-law baselines",len(observed),flush=True)
a11=agy["anchor_probs_ord_5state"](11,F(5,3))
a13=agy["anchor_probs_ord_5state"](13,F(3,2))
fixed_caps={11:tool["ordinary"](11),13:tool["ordinary"](13),17:(F(4,55),F(68,55))}
results=[]
for previous in reversed(json.loads(original)["results"]):
    shape=tuple(previous["shape"])
    if shape not in ((4,),(3,1)):
        continue
    first,gamma,delta=(F(previous[name]) for name in ("first","gamma","delta"))
    settings={**fixed_caps,19:(first,gamma)}
    st19,_=rb["stage"](capture,19,delta,first,gamma)
    st17,_=rb["stage"](st19,17,F(0),*settings[17])
    st13,_=rb["stage"](st17,13,F(0),*settings[13])
    tab,slope,intercept=(st13[k] for k in ("upper","high_slope","high_intercept"))
    f,g=settings[11]
    prefix=F(rb["ceil"]((1-f)*tab[1]+rb["positive"](tab,slope,intercept,1,11,f,g)),rb["UNIT"])
    changed={**suffix_schedule,19:delta}
    local_primes=sorted(observed)
    anchors={d:agy["exact_lower_S_5state_custom19"](changed,local_primes,observed,1-observed[41],d,first,gamma)
             for d in range(2,6)}
    savings=F(3,143)*sum(a11[d]*anchors[d] for d in a11)+F(3,121)*sum(a13[d]*anchors[d] for d in a13)
    forward=rb["scalar_suffix"]
    env=dict(forward.__globals__,PREFIX=P,caps=lambda p,_:settings.get(p,tool["ordinary"](p)))
    scal=FunctionType(forward.__code__,env)
    finite,tail=scal(primes,sorted(changed.items()),())
    upper=prefix+finite+tail-savings
    results.append({"shape":shape,"prefix":str(prefix),"finite_suffix":str(finite),
                    "analytic_tail":str(tail),"saving":str(savings),"upper":str(upper),
                    "strict":upper<1,"prior_upper":previous["upper"],"delta19":str(delta)})
    out=root/"wide-prefix-32000.json"
    record={"system":platform.system(),"cutoff":P,"baseline_count":len(observed),
             "source_sha256":sha256(original).hexdigest(),"driver_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
             "cases":results}
    out.write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
    print(shape,str(upper),upper<1,flush=True)
    print("Wide-prefix SHA256",sha256(out.read_bytes()).hexdigest(),flush=True)
