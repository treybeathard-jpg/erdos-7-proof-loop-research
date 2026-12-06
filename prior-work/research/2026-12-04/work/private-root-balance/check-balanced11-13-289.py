"""Private four-bare-17, balanced 11/13 comparison with effective 289 count caps."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy
import time


ROOT = "3594025c1ecd894b2134aa73cc595d630bb44b5a5664899463f058fd8b77daf3"
CORE = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
HELPER = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
UNIT = 10**22


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def pure17_cap(k):
    return F(4,17)+F(k,289)+F(4,289*16)


def literal_control(k):
    period=17**4
    bare={(17,t) for t in range(13,17)}
    squares={(289,j*17) for j in range(k)}
    # Depth-three and depth-four classes are disjoint in a separate live root.
    higher={(4913,1+j*289) for j in range(4)}
    higher|={(period,1+4*289+j*4913) for j in range(4)}
    rows=bare|squares|higher
    excluded=sum(any(n%m==a for m,a in rows) for n in range(period))
    finite=F(4,17)+F(k,289)+F(4,4913)+F(4,period)
    assert F(excluded,period)==finite<pure17_cap(k)
    # An inessential square inside a bare digit leaves Haar loss unchanged.
    shadow=(289,13)
    assert all(n%17==13 for n in range(13,period,shadow[0]))
    return str(finite)


def main():
    parser=argparse.ArgumentParser()
    folder=Path(__file__).resolve().parent
    parser.add_argument("--folder",type=Path,default=folder)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    root_path=args.folder/"hosted-root-balance.py"
    core_path=args.folder/"check_s4_saturated_rolling.py"
    helper_path=args.folder/"check-donor-221-branch-native.py"
    schedule_path=args.folder/"s4-k4-late-refined.json"
    pin(root_path,ROOT)
    pin(core_path,CORE)
    pin(helper_path,HELPER)
    schedule=json.loads(pin(schedule_path,SCHEDULE))
    assert F(schedule["stages"]["13"])==F(schedule["stages"]["17"])==0
    root=runpy.run_path(str(root_path))
    core=runpy.run_path(str(core_path))
    helpers=runpy.run_path(str(helper_path))
    common=root["prefix"].__globals__
    ordinary_caps=common["caps"]
    primes=core["primes_through"](300_000)
    stages=[(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in primes if p>=13]
    late=helpers["capture_tables"](core["centered_backward"],[(p,d) for p,d in stages if 23<=p<=16_000])
    delta=dict(stages)
    results=[]
    for k in (None,2,3):
        start=time.monotonic()
        balanced=() if k is None else (11,13)
        if k is None:
            cap=F(1,4)
            literal=None
        else:
            cap=pure17_cap(k)
            assert cap==F(1,4)-F(4-k,289)
            literal=literal_control(k)

        def capped(p,balanced,cap17=cap):
            if p==17:
                gamma=1/(1-cap17)
                return gamma/17,gamma
            return ordinary_caps(p,balanced)

        common["caps"]=capped
        prefix,betas=root["prefix"](late,delta,balanced)
        finite,tail=root["scalar_suffix"](primes,stages,balanced)
        total=prefix+finite+tail
        if k is None:
            assert prefix==F(2562230562167824380043,2500000000000000000000)
            assert finite==F(67779094374704670901,UNIT)
            assert tail==F(27436700386428996043,UNIT)
            assert total==F(2586034510858107796779,2500000000000000000000)
        results.append({
            "effective_289_cap":k,"balanced_axes":balanced,"bare17":4,
            "pure_17_union_cap":str(cap),"literal_finite_loss_control":literal,
            "early_betas":betas,"rolling_prefix":str(prefix),"finite_suffix":str(finite),
            "analytic_tail":str(tail),"upper":str(total),"strict":total<1,"approx":float(total),
        })
        print(f"effective289 cap {k}: {float(total):.12f}, {time.monotonic()-start:.1f}s",flush=True)
    args.output.write_text(json.dumps({
        "system":platform.system(),"python":platform.python_version(),
        "checker_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "root_balance_core_sha256":ROOT,"archived_rolling_core_sha256":CORE,
        "schedule_sha256":SCHEDULE,"branch_helper_sha256":HELPER,
        "results":results,
    },indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
