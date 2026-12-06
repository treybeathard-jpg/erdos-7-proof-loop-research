"""Exact rational replay of the all-height common mixed-pair density."""
from fractions import Fraction as F
from hashlib import sha256
import json
import platform
from time import perf_counter

FROZEN = {'S13': {'background': '58307857305863286835576684949884945920829876231/64510248874430598864124500000000000000000000000', 'source_sha256': 'da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce'}, 'S22': {'background': '6438905367115699963789015456977529862157806474172941426512052965904561/7152856638037853456295153328630949307189658701000000000000000000000000', 'source_sha256': '3a0356761fa81844038c59dcb6b83340fbe2f30baaa74d3d6c02e67356042b1c'}}

def main():
    started=perf_counter()
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}",flush=True)
    c1,c2=F(2,35),F(1,26)
    assert c1+2*c2/3==F(113,1365)
    assert c2 < c1 < 1
    assert F(1,2)*F(2,3)/F(1,2)==F(2,3)
    assert F(1,2)/F(5,6)==F(3,5)<F(2,3)
    data={}
    for label,row in FROZEN.items():
        background=F(row["background"])
        gap=1-background-c1-2*c2/3
        density=gap/(1-c2)
        ambient=density/2
        assert 0<gap<density<1
        x=1-density
        assert x==background+c1-c2+c2*(x+F(2,3))
        data[label]={**row,"live_lower":str(density),"ambient_strict_lower":str(ambient),
                     "live_percent":f"{float(100*density):.13f}",
                     "ambient_percent_strict_lower":f"{float(100*ambient):.13f}"}
        print(f"VERIFIED {label} live {100*float(density):.13f}% "
              f"ambient threshold about {100*float(ambient):.13f}%",flush=True)
    assert F(data["S22"]["live_lower"])>F(data["S13"]["live_lower"])
    raw=json.dumps(data,sort_keys=True,separators=(",",":"))
    print("SUMMARY "+raw,flush=True)
    print("CHECKPOINT "+sha256(raw.encode()).hexdigest(),flush=True)
    print(f"FINISH {perf_counter()-started:.3f} s",flush=True)


if __name__=="__main__":
    main()
