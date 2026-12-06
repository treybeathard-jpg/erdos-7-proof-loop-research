"""Sensitivity of a fixed public integral X81 example when its 77 and 81 rows vary."""
from fractions import Fraction
from hashlib import sha256
import json
import platform
import struct

import numpy as np


def run():
    x = np.arange(6237)
    divisors = [d for d in range(2,6238) if 6237%d == 0]
    fixed = {3:1,7:0,9:2,11:0,21:8,27:5,33:23,63:44,99:71,189:23,
             231:20,297:212,567:527,693:125,891:311,2079:1070,6237:104}
    assert sorted(set(fixed)|{77,81}) == divisors
    cross = (x%7 == 1)|(x%11 == 1)
    exterior = (x%3 == 0)&cross&((x%9 == 0)|(x%27 == 3)|(x%81 == 12)|(x%9 == 6))
    keep = ~exterior
    for d,r in fixed.items():
        keep &= x%d != r
    phases = np.arange(81)[:,None]
    masks81 = (x%81 != phases)
    results = {}
    for label,weights in {"uniform":[1,1,1],"root_1_to_2":[1,1,2]}.items():
        hh, nn = [], []
        for a in range(77):
            base = keep*(x%77!=a)*np.asarray(weights)[x%3]
            grid = masks81*base
            mass = grid.sum(axis=1)
            caps = mass.copy()
            for d in divisors:
                caps += grid.reshape(81,6237//d,d).sum(axis=1).max(axis=1)
            hh.extend(map(int,mass)); nn.extend(map(int,caps))
        assert min(hh)>0
        baseline = 26*81+14
        if label == "uniform":
            assert (nn[baseline],hh[baseline]) == (4879,1682)
        ratios = [Fraction(n,h) for n,h in zip(nn,hh)]
        j = max(range(len(ratios)),key=ratios.__getitem__)
        packed = b"".join(struct.pack("<II",n,h) for n,h in zip(nn,hh))
        results[label] = dict(ratio=str(ratios[j]),witness=divmod(j,81),n=nn[j],h=hh[j],
                              sha256=sha256(packed).hexdigest(),cases=len(ratios),
                              original=str(ratios[baseline]))
    print(json.dumps(dict(runtime=platform.system(),models=results)))


if __name__ == "__main__":
    run()
