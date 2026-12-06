from fractions import Fraction as F
from pathlib import Path
import json

work = Path(__file__).resolve().parents[1]
out = work / "outputs"
def load_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

caps = [json.loads(x) for x in (out / "S4-pure17-mass-native.jsonl").read_text(encoding="utf-8-sig").splitlines() if x]
ordinary = next(r for r in caps if r.get("pure_union_cap") == "13/68")
square = load_json(out / "S4-effective289-native.json")["replay"][1]
cube = load_json(out / "S4-effective4913-native.json")["replay"][1]
def profile(name, row):
    u, beta, U = map(F, (row["pure_union_cap"],row["beta_17"],row["total_upper"]))
    d221 = beta / ((1-u)*17) * F(3,26)
    d2431 = d221 * F(5,33)
    for n221 in range(5):
        for n2431 in range(5):
            estimate = U - (4-n221)*d221 - (4-n2431)*d2431
            yield dict(cap=name,n221=n221,n2431=n2431,linear_estimate=str(estimate),below_one=estimate<1)
if __name__ == '__main__':
    for name, data in [('ordinary',ordinary),('square',square),('cube',cube)]:
        rows = list(profile(name,data))
        for r in rows:
            if r['n2431']==4:
                print(r['cap'],r['n221'],r['n2431'],str(float(F(r['linear_estimate']))),r['below_one'])
        print(name,'open',[(r['n221'],r['n2431']) for r in rows if not r['below_one']])
