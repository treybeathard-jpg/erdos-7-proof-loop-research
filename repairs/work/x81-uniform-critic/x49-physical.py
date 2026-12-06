"""Check the layer envelope and weighted old-fibre bounds on physical X49 examples."""
from pathlib import Path
from random import Random
from fractions import Fraction
import json
import runpy
import numpy as np

module=runpy.run_path(str(Path(__file__).with_name("x49.py")))
rand=Random(1441662)
period=27*49*11
sites=np.arange(period)
outer=(1,7,49,11,77,539)
divs=[k*d for k in (1,3,9,27) for d in outer]
fixed={3,7,9,11,21,27,33,49,63,77,99}
base=[(3,0),(7,0),(9,1),(11,0),(49,1)]
live_tern=[y for y in range(27) if y%3 and y%9!=1]
live7=[x for x in range(49) if x%7 and x!=1]
live11=list(range(1,11))
checks=0
for k in range(48):
    selected=lambda v:rand.choice(v)
    old27=selected(live_tern)
    g=1+k%2
    old={3:0,7:0,9:1,11:0,27:old27,49:1}
    for d in (21,33,63,77,99):
        old[d]=rand.randrange(d)
    root=(sites%3==g)
    # Explicit old anchors may overlap or be entirely redundant.
    residual=np.logical_and.reduce([sites%d!=r for d,r in old.items()])
    t=lambda d:g+3*rand.randrange(d//3)
    pure9,pure27,deep63,deep99=t(9),t(27),t(9),t(9)
    cross7,cross11=rand.randrange(7),rand.randrange(11)
    # Frequently align exterior roles to exercise the large-layer cases.
    ext63=selected((cross7,rand.randrange(7)))
    ext99=selected((cross11,rand.randrange(11)))
    ext49=selected((cross7+7*rand.randrange(7),rand.randrange(49)))
    strip=(sites%7==cross7)|(sites%11==cross11)
    U=root&strip&((sites%9==pure9)|(sites%27==pure27)|(sites%49==ext49)|
        ((sites%9==deep63)&(sites%7==ext63))|((sites%9==deep99)&(sites%11==ext99)))
    tern=[x for x in live_tern if x!=old27 and x%3==g]
    S=[x for x in live7 if g!=old[21]%3 or x%7!=old[21]%7]
    E=[x for x in live11 if g!=old[33]%3 or x!=old[33]%11]
    cap=module["exterior"](len(S),len(E))[len(tern)]
    assert np.count_nonzero(U&residual)<=cap
    # The cost of every old row with arbitrary coordinate weights is measured
    # directly by weighted integer binning, including modulus 1 and old 77.
    weights=np.where(sites%3==1,12,rand.randrange(4,37))
    u=int(weights[U&residual].sum())
    rem=sites[residual]
    w=weights[residual]
    maxima=lambda a,b,d: max(np.bincount(a%d,weights=b,minlength=d),default=0)
    free=[d for d in divs if d!=1 and d not in fixed]
    loss=sum(int(maxima(rem,w,d)) for d in free)
    h0=int(w.sum())-u-loss
    free_cuts={d:rand.randrange(d) for d in free}
    holes=residual&~U&np.logical_and.reduce([sites%d!=r for d,r in free_cuts.items()])
    h=int(weights[holes].sum())
    assert h>=h0>0
    m3=max(int(weights[residual&(sites%3==i)].sum())-(u if i==g else 0) for i in (1,2))
    bound=h+m3+sum(int(maxima(rem,w,d)) for d in divs if d not in (1,3))
    actual=sum(int(maxima(sites[holes],weights[holes],d)) for d in divs)
    assert actual<=bound
    checks+=len(divs)
print(json.dumps(dict(physical_cases=48,weighted_old_marginals=checks,period=period),sort_keys=True))
