from fractions import Fraction as F
from itertools import product

cases = 0
for h in range(4):
    mod = 3**h
    pure = [(3**i, 3**(i-1)-1) for i in range(1, h+1)]
    live = [t for t in range(mod) if all((t-a)%d for d,a in pure)]
    for pattern in product([None, -1, -5, 3], repeat=h+1):
        rows = [(i, a) for i,a in enumerate(pattern) if a is not None]
        for k in range(h+3):
            counts = []
            for t in live:
                active = [(i,a) for i,a in rows if (t-a)%3**i == 0]
                n = len({a%5 for _,a in active})
                tail = sum(i>=k for i,_ in active)
                assert max(0,n-k) <= tail
                if k:
                    assert (n>=k) + max(0,n-k) == max(0,n-(k-1))
                counts.append(tail)
            assert F(sum(counts),len(live)) <= F(3,3**k)
            cases += 1
assert cases == sum(4**(h+1) * (h+3) for h in range(4))
print(f'{cases} exact cofactor-retention controls, including coincident phases and out-of-range caps')

