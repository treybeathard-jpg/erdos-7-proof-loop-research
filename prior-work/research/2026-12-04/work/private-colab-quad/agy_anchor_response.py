"""Replay Agy's three-bare-17 anchor calculation with the shared exact suffix."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import runpy
import sys

root=Path(__file__).resolve().parent
base=runpy.run_path(str(root/"suffix_response.py"))
core=base["CORE"]
primes4=base["P"]
path=Path.home()/".gemini/antigravity-cli/brain/8ca7f15a-3763-41ef-9194-38a957e69db4/scratch/certify_p19_and_p13_pullback.py"
agy_hash="40491c86e9aa049274b37b67b9c65ac2a6da5d9a397a79b20a5ec4fef0a1fe25"
assert sha256(path.read_bytes()).hexdigest()==agy_hash
agy=runpy.run_path(str(path))
latest=(root/"suffix-optimized-result.json").read_bytes()
assert sha256(latest).hexdigest()=="6f3b9ac7a5efdfe0887bad64ab7553fb45f93392744b4f3caadfdf437205fa0c"
transfer=json.loads(latest)
A,B,C=map(F,transfer["response_coefficients"])
put_raw=(root/"suffix-response.tsv").read_bytes()
assert sha256(put_raw).hexdigest()==transfer["put_table_sha256"]
put_grid=dict(tuple(map(int,line.split())) for line in put_raw.decode("ascii").splitlines())
boundary=transfer["boundary"]


def suffix(caps,deltas):
    scale=base["SCALE"]
    weights=[base["integer_up"](base["probabilities"](p,*pair,d,20),scale)
             for p,pair,d in zip(primes4,caps,deltas)]

    @cache
    def put(i,n):
        if n>=boundary:
            return 0
        if i==len(weights):
            return put_grid[n]
        return (sum(w*put(i+1,n*k) for k,w in enumerate(weights[i],1))+scale-1)//scale

    stats=[base["MODULE"]["moments"](p,pair,d) for p,pair,d in zip(primes4,caps,deltas)]
    return A*prod(stops[0] for stops,_ in stats)-B+F(put(0,1),scale),C*prod(third for _,third in stats)


def run():
    archive=root.parent.parent/"outputs/S4-pure17-mass-native.jsonl"
    assert sha256(archive.read_bytes()).hexdigest()=="23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
    row=next(item for item in map(json.loads,archive.read_bytes().splitlines()) if item.get("case")=="bare17_at_most_3")
    first_axes={int(p):F(x) for p,x in row["directed_trace"]["first_axes"]}
    beta=1-first_axes[41]
    schedule_file=root.parent/"private-root-balance/s4-k4-late-refined.json"
    schedule=json.loads(schedule_file.read_bytes())
    stage_map={int(k):F(v) for k,v in schedule["stages"].items()}
    primes19=sorted(p for p in stage_map if 19<=p<=16000)
    s11=agy["anchor_probs_ord_5state"](11,F(5,3))
    s13=agy["anchor_probs_ord_5state"](13,F(3,2))
    setup=core["setup"]
    setup.__globals__["SOURCE"]=root.parent/"private-root-balance"
    rb, _, _, frozen, late=setup()
    control=F(9,133),F(9,7)
    prefix_caps=core["ordinary"](11),core["ordinary"](13),(F(4,55),F(68,55))
    dossier=[]
    first_choices=(F(1331,19950),F(668,9975),F(1331,19950),F(447,6650),F(9,133))
    for shape,first in zip(core["SHAPES"],first_choices):
        gamma=control[1] if shape==(4,) else agy["exact_global_dhi_gamma"](19,4,shape,first)
        delta=min(frozen[19],4*(first+gamma/(19*18)))
        caps=prefix_caps+((first,gamma),)
        updated={**stage_map,19:delta}
        Agy_S={d:agy["exact_lower_S_5state_custom19"](updated,primes19,first_axes,beta,d,first,gamma)
               for d in (2,3,4,5)}
        saving=F(3,143)*sum(p*Agy_S[d] for d,p in s11.items())+F(3,121)*sum(p*Agy_S[d] for d,p in s13.items())
        st19,_=rb["stage"](late,19,delta,first,gamma)
        st17,_=rb["stage"](st19,17,F(0),*caps[2])
        st13,_=rb["stage"](st17,13,F(0),*caps[1])
        lows,sl,intercept=(st13[k] for k in ("upper","high_slope","high_intercept"))
        u11,g11=caps[0]
        prefix=F(rb["ceil"]((1-u11)*lows[1]+rb["positive"](lows,sl,intercept,1,11,u11,g11)),10**22)
        finite,tail=suffix(caps,(F(0),F(0),F(0),delta))
        c=1/(1-delta)
        c0=F(7,5)
        u0,g0=control
        rho=max((1-c*first)/(1-c0*u0), c*(first-gamma/361)/(c0*(u0-g0/361)), c*gamma/(c0*g0))
        old_cube=agy["cube_val"](19,*control)
        new_cube=agy["cube_val"](19,first,gamma)
        ratio=(1+c*(new_cube-1))/(1+c0*(old_cube-1))
        old_upper=prefix+rho*F(row["finite_suffix"])+ratio*F(row["analytic_tail"])-saving
        candidate=prefix+finite+tail-saving
        dossier.append({"shape":shape,"first":str(first),"gamma":str(gamma),"delta":str(delta),
                        "prefix":str(prefix),"finite_suffix":str(finite),"analytic_tail":str(tail),
                        "agy_saving":str(saving),"old_upper":str(old_upper),
                        "upper":str(candidate),"strict":candidate<1})
        print(shape,"before",str(old_upper),"after",str(candidate),flush=True)
    result={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
            "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
            "agy_source_sha256":agy_hash,"put_table_sha256":transfer["put_table_sha256"],"results":dossier}
    (root/"agy-anchor-response.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    run()
