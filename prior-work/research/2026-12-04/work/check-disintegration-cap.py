from fractions import Fraction as F
from itertools import combinations, product
from math import prod

omega = list(product((0,1),repeat=3))
w = {(0,0,0):F(1,4), (0,1,1):F(1,4), (1,1,1):F(1,2)}
def mass(test):
    return sum((w.get(x,F(0)) for x in omega if test(x)),F(0))

for target in product((0,1),repeat=3):
    caps = []
    for i in range(3):
        hist = list(product((0,1),repeat=i))
        hs = [mass(lambda x: x[:i] == y) for y in hist]
        es = [mass(lambda x: x[:i] == y and x[i] == target[i]) for y in hist]
        cap = max((e/h for e,h in zip(es,hs) if h),default=F(0))
        assert all(e <= cap*h for e,h in zip(es,hs))
        caps.append(cap)
    for count in range(4):
        for inds in combinations(range(3),count):
            joint = mass(lambda x: all(x[i]==target[i] for i in inds))
            assert joint <= prod(caps[i] for i in inds)
assert mass(lambda x: x[0]==x[2]==0) == F(1,4)
assert mass(lambda x: x[0]==0)*mass(lambda x:x[2]==0) == F(1,8)
for a in range(-35,35):
    hits = [x for x in range(1225) if x%5==a%5 and x%7==a%7]
    assert hits == [x for x in range(1225) if x%35==a%35]
    assert F(len(hits),1225) == F(1,5)*F(1,7)
print('64 correlated-subset controls with empty, skipped and zero-mass histories.')
print('70 signed CRT phases on exterior period 1225. Conditional product 1/35.')
print('Unconditional marginals underestimate one correlated joint: 1/8 versus 1/4.')

