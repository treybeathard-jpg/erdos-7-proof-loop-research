"""Source-conditional one-prime bare-class inventory screen."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

root=Path(__file__).resolve().parent
archive=root.parent/"private-root-balance"
case_source=runpy.run_path(str(root/"compare.py"))
for name,wanted in case_source["PINS"].items():
    assert sha256((archive/name).read_bytes()).hexdigest()==wanted
core=runpy.run_path(str(archive/"check_s4_saturated_rolling.py"))
helpers=runpy.run_path(str(archive/"check-donor-221-branch-native.py"))
rb=runpy.run_path(str(archive/"hosted-root-balance.py"))
schedule=json.loads((archive/"s4-k4-late-refined.json").read_bytes())
archive_data=(root.parent.parent/"outputs/S4-pure17-mass-native.jsonl").read_bytes()
assert sha256(archive_data).hexdigest()=="23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
rows={r.get("case"):r for r in map(json.loads,archive_data.splitlines())}
reference={3:rows["bare17_at_most_3"],4:rows["saturated_control"]}
tested=(23,29,31,37,41,43,47)
stages=[(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in core["primes_through"](16000) if p>=13]
lower=[(p,d) for p,d in stages if p<=max(tested)]
late=helpers["capture_tables"](core["centered_backward"],[(p,d) for p,d in stages if p>max(tested)])
ordinary=case_source["ordinary"]


@cache
def early(settings):
    if not settings:
        return late
    p,d,first,gamma=settings[0]
    deeper=early(settings[1:])
    return rb["stage"](deeper,p,d,first,gamma)[0]


def stats(p,g,d):
    c=1/(1-d)
    f=g/p
    w=g/(p-1)
    mean=1+c*w
    decay=c*g
    cubic=1+c*(case_source["cube"](p,(f,g))-1)
    return mean,decay,cubic


def assess(bare17, q_change, γ, δ):
    early_params=[]
    delta={}
    for p,d in lower:
        f,g=ordinary(p)
        delta[p]=d
        if p==17 and bare17==3:
            f,g=F(4,55),F(68,55)
        if p==q_change:
            f,g,d=γ/p,γ,δ
        early_params.append((p,d,f,g))
    s=early(tuple(early_params))
    table,u,v=(s[k] for k in ("upper","high_slope","high_intercept"))
    f,g=ordinary(11)
    prefix=F(rb["ceil"]((1-f)*table[1]+rb["positive"](table,u,v,1,11,f,g)),10**22)
    reference_row=reference[bare17]
    base_g=ordinary(q_change)[1]
    old=stats(q_change,base_g,delta[q_change])
    new=stats(q_change,γ,δ)
    ratio=max(new[i]/old[i] for i in (0,1))
    finite=F(reference_row["finite_suffix"])*ratio
    tail=F(reference_row["analytic_tail"])*new[2]/old[2]
    return prefix+finite+tail,(prefix,finite,tail)


original=dict(lower)
results=[]
for q in tested:
    for b17 in (3,4):
        control,_=assess(b17,q,ordinary(q)[1],original[q])
        assert control==F(reference[b17]["total_upper"])
        for bq in range(4):
            gamma=1/(1-F(bq,q)-F(4,q*(q-1)))
            candidates={original[q], min(original[q],4*gamma/(q-1))}
            bound,delta,details=min((*assess(b17,q,gamma,d),d) for d in candidates)
            # The ordered tuple above sorts by bound; unpack its trace and schedule.
            upper=bound
            components=delta
            threshold=details
            results.append({"prime":q,"bare17_at_most":b17,"bare_at_most":bq,
                            "threshold":str(threshold),"gamma":str(gamma),
                            "components":tuple(map(str,components)),"bound":str(upper),"strict":upper<1})
            print(q,b17,bq,str(upper),upper<1,flush=True)
data={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
       "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
       "exit_code":0,"primes":tested,"results":results}
(root/"later-bare-primes.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
