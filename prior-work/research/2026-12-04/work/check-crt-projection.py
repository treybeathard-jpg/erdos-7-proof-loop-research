from fractions import Fraction as F
from itertools import product
from math import gcd

def covered(z, rows):
    return any(z % (3**i*d) == a % (3**i*d) for i, d, a in rows)

def validate(h, M, rows):
    T = 3**h
    assert gcd(T, M) == 1
    lifts = {(z % T, z % M): z for z in range(T*M)}
    assert len(lifts) == T*M
    live = [t for t in range(T) if not any(
        d == 1 and (t-a) % 3**i == 0 for i, d, a in rows)]
    comparisons = 0
    for (t, x), z in lifts.items():
        for i, d, a in rows:
            assert i <= h and M % d == 0
            projected = (t-a) % 3**i == 0 and (x-a) % d == 0
            assert projected == ((z-a) % (3**i*d) == 0)
            assert projected == ((z-T*M-a) % (3**i*d) == 0)
            comparisons += 2
    complete = all(covered(z, rows) for z in lifts.values())
    fibre_stats = []
    for t in live:
        active = [(d, a % d) for i, d, a in rows if (t-a) % 3**i == 0]
        dedup = sorted(set(active))
        hit = lambda phases, x: any(x % d == a for d, a in phases)
        points = [x for x in range(M) if hit(dedup, x)]
        assert points == [x for x in range(M) if hit(active, x)]
        assert points == [x for x in range(M) if covered(lifts[t, x], rows)]
        if complete:
            assert len(points) == M
        fibre_stats.append((t, len(active), len(dedup), len(points)))
    return complete, fibre_stats, comparisons

# Synthetic complete control (repeated moduli allowed). At t=2, a second
# level giving the same phase mod 5 is active. The 2-modulus rows supply
# one additional proper exterior divisor on a 90-point physical period.
rows = [(1,1,0),(1,1,-2)] + [(0,5,a-5) for a in range(5)]
rows += [(1,5,-13),(2,2,-7),(2,2,2),(2,10,11)]
complete, fibres, comparisons = validate(2,10,rows)
assert complete and fibres == [(2,9,8,10),(5,6,5,10),(8,6,5,10)]
print(f'complete synthetic cover: (t, active rows, unique phases, covered x) {fibres}')
print(f'original row/projected row comparisons at positive and negative lifts: {comparisons}')

# The same local law measures both the retained mixed and discarded unions.
def charges(t, support):
    phases = {(d,a % d) for i,d,a in rows if d > 1 and (t-a) % 3**i == 0}
    def union(phases):
        return {x for x in range(10) if any(x % d == a for d,a in phases)}
    pure_phases = {(5,0)}
    kept_phases = phases & {(10,1)}
    pure = union(pure_phases)
    kept = union(kept_phases)
    discarded = union(phases - pure_phases - kept_phases)
    points = sorted(support)
    w = {x:F(i+1, sum(range(1,len(points)+1))) for i,x in enumerate(points)}
    mass = lambda s: sum((w.get(x, F(0)) for x in s), F(0))
    assert mass(pure) == 0 and mass(kept | discarded) == 1
    assert mass(discarded) >= 1-mass(kept)
    return mass(kept), mass(discarded), mass(kept & discarded)

overlap = charges(2, set(range(10)) - {0,5})
sharp = charges(5, {2,4,6,8})
assert overlap == (F(1,36),F(1),F(1,36))
assert sharp == (F(0),F(1),F(0))
assert (sum(r[0]+r[1] for r in [overlap, sharp])/2) == F(73,72)
print(f'same-law (kept, discarded, overlap): {overlap}, {sharp}; mean load 73/72')

assert validate(0,5,[(0,5,a) for a in range(5)])[:2] == (True,[(0,5,5,5)])
assert validate(2,1,[(1,1,a) for a in range(3)])[:2] == (True,[])
assert validate(0,1,[])[:2] == (False,[(0,0,0,0)])
assert validate(1,5,[(1,1,0),(1,1,1),(0,5,0)])[:2] == (False,[(2,1,1,1)])
assert gcd(9,15) != 1 and not any(z % 9 == 0 and z % 15 == 1 for z in range(45))
print('edge controls: h=0, M=1, no rows, incomplete projection, noncoprime incompatible pair')

