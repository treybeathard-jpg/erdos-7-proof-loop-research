"""Test the affine pullback at a clean 19 digit on the archived suffix."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

root=Path(__file__).resolve().parent
response=runpy.run_path(str(root/"agy_anchor_response.py"))
source=response["core"]
setup=source["setup"]
setup.__globals__["SOURCE"]=root.parent/"private-root-balance"
rb,_,_,original,late=setup()
gamma=F(171,169)
first=gamma/19
thresholds=sorted({F(u,56) for u in range(29)} |
                  {4*(first+gamma/(19*18)),4*(first+gamma/19**2),original[19]})
assert min(thresholds)==0 and max(thresholds)==F(1,2)
comparisons=[]
for bound17,caps17 in ((3,(F(4,55),F(68,55))),(4,source["ordinary"](17))):
    caps=(source["ordinary"](11),source["ordinary"](13),caps17,(first,gamma))
    totals=[]
    for threshold in thresholds:
        state=late
        for index,p in ((3,19),(2,17),(1,13)):
            d=threshold if p==19 else F(0)
            state=rb["stage"](state,p,d,*caps[index])[0]
        table,slope,intercept=(state[x] for x in ("upper","high_slope","high_intercept"))
        u11,g11=caps[0]
        prefix=F(rb["ceil"]((1-u11)*table[1]+rb["positive"](table,slope,intercept,1,11,u11,g11)),10**22)
        suffix,tail=response["suffix"](caps,(F(0),F(0),F(0),threshold))
        totals.append((prefix+suffix+tail,threshold,prefix,suffix,tail))
    best,delta,prefix,suffix,tail=min(totals)
    comparisons.append({"bare17_bound":bound17,"first19":str(first),"gamma19":str(gamma),
                        "delta19":str(delta),"rolling_prefix":str(prefix),"finite_suffix":str(suffix),
                        "analytic_tail":str(tail),"trials":len(totals),"bound":str(best),"strict":best<1,
                        "unchanged_delta_result":str(next(x[0] for x in totals if x[1]==original[19]))})
    print(bound17,str(best),best<1,flush=True)
result={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
        "put_table_sha256":response["transfer"]["put_table_sha256"],"comparisons":comparisons}
(root/"clean-19-response.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
