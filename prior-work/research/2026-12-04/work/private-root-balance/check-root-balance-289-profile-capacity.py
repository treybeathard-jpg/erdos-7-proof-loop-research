"""Check which effective square profiles admit the same pinned capacity law."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys


PINNED = "af96b04de752dcb98b07b43cab8083505bb7a6c0f64df6f881d9f10d7a14d705"


def main():
    pinned, out = map(Path, sys.argv[1:])
    raw = pinned.read_bytes()
    assert sha256(raw).hexdigest() == PINNED
    point = next(row for row in json.loads(raw)["results"] if row["label"] == "split_2_1")
    assert F(point["first17_cap"]) == F(64,827) and F(point["deeper17_gamma"]) == F(1156,827)
    upper = F(point["upper"])
    assert upper == F(9998638420493350932519,10**22) < 1
    profiles = [t for k in range(5) for t in combinations_with_replacement(range(1,5),k) if sum(t)<=4]
    assert len(profiles)==12
    cases=[]
    tests=0
    # Exhaust the single-root and two-root split deletions on a common rational grid.
    for t in profiles:
        square_counts = t+(0,)*(13-len(t))
        before = [68-4*n for n in square_counts]
        extra = sum(max(0,n-1) for n in t)
        base_capacity = sum(min(64,s) for s in before)
        assert base_capacity==832-4*extra
        for x,y in combinations_with_replacement(range(13),2):
            for k in range(17):
                losses=[F(0)]*13
                losses[x]+=F(k,16)
                losses[y]+=F(16-k,16)
                capacity=sum(min(64,s-l) for s,l in zip(before,losses))
                assert capacity>=base_capacity-1
                if extra<=1:
                    assert capacity>=827
                tests+=1
        cases.append({"phase":t,"pure_capacity_before_higher_rows":base_capacity,
                      "same_comparison_excludes":extra<=1})
    assert [tuple(row["phase"]) for row in cases if not row["same_comparison_excludes"]]==[(3,),(4,),(1,3),(2,2)]
    out.write_text(json.dumps({"pinned_sha256":PINNED,"upper":str(upper),"profile_count":len(profiles),
                               "rational_capacity_controls":tests,"profiles":cases},indent=2,sort_keys=True)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
