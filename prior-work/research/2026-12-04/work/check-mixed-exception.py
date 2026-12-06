from fractions import Fraction as F
from math import lcm

def measure(rows):
    h = max((i for i,d,a in rows), default=0)
    assert len({3**i*d for i,d,a in rows}) == len(rows)
    live = [t for t in range(3**h) if not any(
        d == 1 and (t-a)%3**i == 0 for i,d,a in rows)]
    M = lcm(*(d for i,d,a in rows))
    repeats = set()
    caps = []
    counts = []
    for t in live:
        phases = {}
        for i,d,a in rows:
            if d in {35,55} and (t-a)%3**i == 0:
                phases.setdefault(d, set()).add(a%d)
        repeats.update(d for d,ph in phases.items() if len(ph) > 1)
        disc = {(d,r) for d,ph in phases.items() for r in ph - {min(ph)}}
        counts.append(len(disc))
        charge = F(sum(any(x%d == r for d,r in disc) for x in range(M)),M)
        assert charge <= F(2,35) * len(disc)
        caps.append(charge)
    if len(repeats) <= 1:
        assert F(sum(counts),len(live)) <= 1
        assert sum(caps)/len(live) <= F(2,35)
    return repeats,F(sum(counts),len(live)),sum(caps)/len(live)

base = [(1,1,0),(0,35,-2),(0,55,0),(1,55,55),(2,5,3)]
assert measure([]) == (set(),F(0),F(0))
assert measure(base) == (set(),F(0),F(0))
one = base+[(1,35,1),(2,35,4)]
assert measure(one) == ({35},F(2,3),F(2,105))
assert measure(one+[(2,55,13)])[0] == {35,55}
print('empty and no-repeat cases have zero discarded charge; coincident phases merge')
print('one repeat: mean discarded count 2/3 and uniform exterior charge 2/105')
print('two-repeat control falsifies the singleton-exception hypothesis')

