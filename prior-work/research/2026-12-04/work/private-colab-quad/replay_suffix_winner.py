"""Replay the Colab winning law using the original forward scalar checker."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import platform
import runpy
from types import FunctionType

ROOT=Path(__file__).resolve().parent
CORE=runpy.run_path(str(ROOT/"compare.py"))
PRIMES=CORE["PRIMES"]


def no_bare(p):
    gamma=1/(1-F(4,p*(p-1)))
    return gamma/p,gamma


def run():
    source=(ROOT/"suffix-optimized-result.json").read_bytes()
    best=json.loads(source)
    assert best["system"]=="Linux" and best["strict"] and F(best["bound"])<1
    rb,primes,stages,old,late=CORE["setup"]()
    input_caps=tuple(tuple(map(F,c)) for c in best["caps"])
    input_deltas=tuple(map(F,best["thresholds"]))
    defaults=tuple(old.get(p,F(0)) for p in PRIMES)
    three_at_17=(F(4,55),F(68,55))
    cases=[("two_pairs_frontier",input_caps,input_deltas),
           ("no_bare_11_13_four_at_17",(no_bare(11),no_bare(13),CORE["ordinary"](17),CORE["ordinary"](19)),defaults),
           ("no_bare_11_13_three_at_17",(no_bare(11),no_bare(13),three_at_17,CORE["ordinary"](19)),defaults)]
    result={"system":platform.system(),"source_sha256":sha256(source).hexdigest(),
            "driver_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),"cases":[]}
    path=ROOT/"replay-winner-result.json"
    for name,caps,deltas in cases:
        changed=dict(zip(PRIMES,deltas))
        reference=dict(zip(PRIMES,caps))
        state=late
        for p in (19,17,13):
            state=rb["stage"](state,p,changed[p],*reference[p])[0]
        table,slope,intercept=(state[k] for k in ("upper","high_slope","high_intercept"))
        f,gamma=caps[0]
        prefix=F(rb["ceil"]((1-f)*table[1]+rb["positive"](table,slope,intercept,1,11,f,gamma)),10**22)
        scalar=rb["scalar_suffix"]
        env=dict(scalar.__globals__,caps=lambda p,_:reference.get(p,CORE["ordinary"](p)))
        forward=FunctionType(scalar.__code__,env)
        suffix,tail=forward(primes,[(p,changed.get(p,d)) for p,d in stages],())
        total=prefix+suffix+tail
        result["cases"].append({"case":name,"caps":[tuple(map(str,c)) for c in caps],
          "thresholds":tuple(map(str,deltas)),"prefix":str(prefix),"finite_suffix":str(suffix),
          "analytic_tail":str(tail),"upper":str(total),"strict":total<1})
        path.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        print(name,str(total),total<1,flush=True)
        print("Replay-result SHA256",sha256(path.read_bytes()).hexdigest(),flush=True)


if __name__=="__main__":
    run()
