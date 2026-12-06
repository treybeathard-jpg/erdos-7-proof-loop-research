"""Compare exact and integer-rounded hinge thresholds in Agy's extraction."""
from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, floor
from pathlib import Path
import runpy
import sys

root=Path(__file__).resolve().parent
module=runpy.run_path(str(root/"agy_anchor_response.py"))
base,agy=module["base"],module["agy"]
archive=root.parent/"private-root-balance"
immutable=(root/"agy-anchor-response.json").read_bytes()
assert sha256(immutable).hexdigest()=="f64462dc0591024166369524a1948571a4f4a5984b868eea3885be5e80a5a7a5"
core_path=archive/"check_s4_saturated_rolling.py"
assert sha256(core_path.read_bytes()).hexdigest()=="7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
core=runpy.run_path(str(core_path))
sched=(archive/"s4-k4-late-refined.json").read_bytes()
assert sha256(sched).hexdigest()=="1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
stage={int(p):F(d) for p,d in json.loads(sched)["stages"].items() if 19<=int(p)<=16000}
engine=core["centered_backward"]
captured=[]


def profile(frame,event,_arg):
    if frame.f_code is engine.__code__ and event=="return":
        captured.extend(frame.f_locals["baselines"])


previous=sys.getprofile()
try:
    sys.setprofile(profile)
    engine([(p,d) for p,d in sorted(stage.items()) if p>19],2)
finally:
    sys.setprofile(previous)
true_v={p:F(v,core["UNIT"]) for p,v in captured}
trace_file=root.parent.parent/"outputs/S4-pure17-mass-native.jsonl"
assert sha256(trace_file.read_bytes()).hexdigest()=="23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
element=next(r for r in map(json.loads,trace_file.read_bytes().splitlines()) if r.get("case")=="bare17_at_most_3")
first_axes={int(p):F(x) for p,x in element["directed_trace"]["first_axes"]}
assert all(true_v[p]==v for p,v in first_axes.items() if p>19)
true_v[19]=first_axes[19]
assert set(true_v)==set(stage) and max(true_v.values())<1
scale=10**24


def saving(d_a, first, gamma, delta, exact_hinge, all_betas):
    d_q={**stage,19:delta}
    W={p: F(1,p-5) if p>19 else first+gamma/(19*18) for p in d_q}
    breaks={p:1+d_q[p]/(4*W[p]) for p in W}
    boundary=ceil(max(breaks.values()))+2
    escaped,total=0,0
    mass={1:scale}
    for p in sorted(d_q):
        start=breaks[p]
        cut=start if exact_hinge else ceil(start)
        v=true_v[p] if all_betas else first_axes.get(p,first_axes[41])
        c=1/(1-d_q[p])
        coeff=4*(1-v)*c*W[p]
        laws=base["probabilities"](p,*((first,gamma) if p==19 else module["core"]["ordinary"](p)),
                                 d_q[p],5)
        mass={n:x for n,x in mass.items() if d_a*n>=start}
        ext=(d_a-1)*escaped+sum(x*min((d_a-1)*n,d_a*n-cut)
                                for n,x in mass.items() if d_a*n>cut)
        total+=floor(ext*coeff)
        moment=sum(d*w for d,w in enumerate(laws,1))
        new_escaped=floor(escaped*moment)
        next_mass={}
        for n,x in mass.items():
            for d,w in enumerate(laws,1):
                nd=n*d
                piece=floor(x*w)
                if nd>=boundary:
                    new_escaped+=nd*piece
                else:
                    next_mass[nd]=next_mass.get(nd,0)+piece
        mass,escaped=next_mass,new_escaped
    return F(total,scale)


rows=[]
for input_row in json.loads(immutable)["results"]:
    p19_shape=tuple(input_row["shape"])
    if p19_shape not in ((2,2),(3,1),(4,)):
        continue
    f,g,d=(F(input_row[key]) for key in ("first","gamma","delta"))
    a11=agy["anchor_probs_ord_5state"](11,F(5,3))
    a13=agy["anchor_probs_ord_5state"](13,F(3,2))
    raw=sum(F(input_row[k]) for k in ("prefix","finite_suffix","analytic_tail"))
    outcomes=[]
    for exact,complete in ((False,False),(False,True),(True,False),(True,True)):
        score={j:saving(j,f,g,d,exact,complete) for j in (2,3,4,5)}
        s=F(3,143)*sum(a11[j]*score[j] for j in a11)+F(3,121)*sum(a13[j]*score[j] for j in a13)
        if not exact and not complete:
            assert s==F(input_row["agy_saving"]), (p19_shape,s,input_row["agy_saving"])
        bound=raw-s
        outcomes.append({"exact_threshold":exact,"per_stage_beta":complete,
                         "saving":str(s),"bound":str(bound),"strict":bound<1})
        print(p19_shape,exact,complete,str(bound),bound<1,flush=True)
    rows.append({"shape":p19_shape,"variants":outcomes})
data={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
       "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
       "baseline_count":len(true_v),"source_sha256":sha256(immutable).hexdigest(),"results":rows}
(root/"exact-anchor-thresholds.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
