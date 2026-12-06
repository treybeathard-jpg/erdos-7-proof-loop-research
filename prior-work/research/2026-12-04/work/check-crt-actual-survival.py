from fractions import Fraction as F
from itertools import combinations

cases = 0
for p in (5,7,11):
    H = [F(1,p)]*p
    for cutoff in (0,1,2):
        surviving = [i >= cutoff for i in range(p)]
        s = sum(h for h,g in zip(H,surviving) if g)
        S = s - F(1,2*p)
        nu = [h/s if g else F(0) for h,g in zip(H,surviving)]
        for bad in [set(),{p-1},set(range(p-1)), set(range(p))]:
            a = sum(nu[i] for i in bad)
            for delta in (F(0), F(1,5), F(3,4)):
                cap = 1/(1-delta)
                loss = max(F(0),a-delta)*cap
                b = loss/a if a else F(0)
                g = (1-loss)/(1-a) if a < 1 else F(0)
                k = [z*(b if i in bad else g) for i,z in enumerate(nu)]
                assert sum(k) == 1 and sum(k[i] for i in bad) == loss
                for e in [*({i} for i in range(p)),set(),set(range(p)),bad]:
                    mk = sum(k[i] for i in e)
                    h = F(len(e),p)
                    assert mk <= h/(s*(1-delta)) <= h/(S*(1-delta))
                    cases += 1
print(f'{cases} exact tests of actual-survival and saturated domination on the same kernel.')

