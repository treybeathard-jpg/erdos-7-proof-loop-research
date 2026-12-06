"""Independent forward replay of the two strict bare-19 thresholds."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import platform
import runpy
from types import FunctionType

root=Path(__file__).resolve().parent
source=runpy.run_path(str(root/"compare.py"))
current=(root/"bare-19-response.json").read_bytes()
digest=sha256(current).hexdigest()
assert digest=="7957465295e70ab6ad6359e521370efd92fc4bcdb25670c21726f52f8c62d6d7"
rb,primes,stages,_,late=source["setup"]()
p=source["PRIMES"]
limits={(2,4),(3,3)}
records=[]
for row in json.loads(current)["results"]:
    label=row["bare19_at_most"],row["bare17_at_most"]
    if label not in limits:
        continue
    caps=dict(zip(p,(tuple(map(F,c)) for c in row["caps"])))
    delta19=F(row["threshold19"])
    changed=[(q,delta19 if q==19 else d) for q,d in stages]
    state=late
    for q in (19,17,13):
        state=rb["stage"](state,q,delta19 if q==19 else F(0),*caps[q])[0]
    table,slope,intercept=(state[k] for k in ("upper","high_slope","high_intercept"))
    f,gamma=caps[11]
    prefix=F(rb["ceil"]((1-f)*table[1]+rb["positive"](table,slope,intercept,1,11,f,gamma)),10**22)
    assert prefix==F(row["prefix"])
    scalar=rb["scalar_suffix"]
    env=dict(scalar.__globals__,caps=lambda q,_: caps.get(q,source["ordinary"](q)))
    forward=FunctionType(scalar.__code__,env)
    suffix,tail=forward(primes,changed,())
    total=prefix+suffix+tail
    assert total<1
    records.append({"bare19_at_most":label[0],"bare17_at_most":label[1],"prefix":str(prefix),
                    "finite_suffix":str(suffix),"analytic_tail":str(tail),"upper":str(total)})
    print(label,str(total),flush=True)
assert {(r["bare19_at_most"],r["bare17_at_most"]) for r in records}==limits
output=root/"replay-bare-19.json"
data={"system":platform.system(),"driver_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
      "source_sha256":digest,"results":records}
output.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
print("Bare-19-forward SHA256",sha256(output.read_bytes()).hexdigest(),flush=True)
