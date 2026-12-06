"""Bound the minimum number of bare 19 classes in a cap-four donor."""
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
clean_control=(root/"clean-19-response.json").read_bytes()
assert sha256(clean_control).hexdigest()=="1764daaf5e5e23e3ec3e03d18b3467632541685d0074dfd2a1a9dffd2c7e25a9"
checks=json.loads(clean_control)
rb,_,_,original,late=setup()
results=[]
for bare19 in range(5):
    gamma=F(171,169-9*bare19)
    first=gamma/19
    threshold=4*gamma/18
    assert 0<threshold<=original[19] and gamma==1/(1-F(bare19,19)-F(4,19*18))
    q19,_=rb["stage"](late,19,threshold,first,gamma)
    for bare17,cap17 in ((3,(F(4,55),F(68,55))),(4,source["ordinary"](17))):
        caps=(source["ordinary"](11),source["ordinary"](13),cap17,(first,gamma))
        q17,_=rb["stage"](q19,17,F(0),*cap17)
        q13,_=rb["stage"](q17,13,F(0),*caps[1])
        table,slope,intercept=(q13[k] for k in ("upper","high_slope","high_intercept"))
        u11,g11=caps[0]
        prefix=F(rb["ceil"]((1-u11)*table[1]+rb["positive"](table,slope,intercept,1,11,u11,g11)),10**22)
        finite,tail=response["suffix"](caps,(F(0),F(0),F(0),threshold))
        bound=prefix+finite+tail
        if bare19==0:
            assert bound==F(next(x for x in checks["comparisons"] if x["bare17_bound"]==bare17)["bound"])
        results.append({"bare19_at_most":bare19,"bare17_at_most":bare17,
              "caps":[tuple(map(str,pair)) for pair in caps],"threshold19":str(threshold),
              "prefix":str(prefix),"finite_suffix":str(finite),"analytic_tail":str(tail),
              "upper":str(bound),"strict":bound<1})
        print(bare19,bare17,str(bound),bound<1,flush=True)
data={"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
      "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
      "exit_code":0,"source_table_sha256":response["transfer"]["put_table_sha256"],"results":results}
(root/"bare-19-response.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
