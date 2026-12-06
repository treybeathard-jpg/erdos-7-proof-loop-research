from fractions import Fraction as F
from math import isqrt

def factors(m):
    return {p:e for p in range(2,m+1) if m%p==0
            and all(p%j for j in range(2,isqrt(p)+1))
            for e in [sum(m%p**k==0 for k in range(1,m.bit_length()+1))]}

seen = 0
for m in (1,5,25,35,245,1225):
    ex = factors(m)
    for cut in (0,2,5,6,7,8,11):
        to_axes = {}
        to_hist = {}
        for x in range(m):
            history = tuple(x % (j**ex.get(j,0)) for j in range(cut))
            prior_axes = tuple((p,x % p**ex[p]) for p in sorted(ex) if p < cut)
            assert to_axes.setdefault(history,prior_axes) == prior_axes
            assert to_hist.setdefault(prior_axes,history) == history
            seen += 1
m = 1225
w = {x:F(x+1,m*(m+1)//2) for x in range(m)}
for k in range(25):
    cell = lambda x: x%25==k
    hist = lambda x: tuple(x%(j**(2 if j in (5,7) else 0)) for j in range(7))
    h0 = hist(k)
    for a in range(-7,7):
        direct = sum(w[x] for x in range(m) if hist(x)==h0 and x%7==a%7)
        transported = sum(w[x] for x in range(m) if cell(x) and (x%49)%7==a%7)
        assert direct == transported
assert all(hist(x) != (1,)*7 for x in range(m))
print(f'{seen} exact residue/history restrictions; M=1 and zero cut included.')
print('350 signed CRT component/history mass equalities and one unrealized history.')

