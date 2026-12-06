from fractions import Fraction as F

def next_stage(old, kernel):
    return {h + (x,): mass*k for h,mass in old.items() for x,k in kernel(h).items()}

base = {(): F(1)}
k1 = lambda _: {0:F(1,2), 1:F(1,2), 2:F(0)}
k2 = lambda h: {0:F(3,4),1:F(1,4)} if h == (0,) else {0:F(1,4),1:F(3,4)}
one = next_stage(base,k1)
two = next_stage(one,k2)
stages = [base,base,one,one,two,two]
for i,old in enumerate(stages):
    assert sum(old.values()) == 1
    for new in stages[i:]:
        for h,w in old.items():
            assert sum(m for z,m in new.items() if z[:len(h)] == h) == w
for h,w in one.items():
    for B in [set(),{0},{1},{0,1}]:
        assert sum(m for z,m in two.items() if z[:1] == h and z[1] in B) == w*sum(k2(h)[x] for x in B)
assert two[(0,0)] == F(3,8) > F(1,4)
assert all(w == 0 for z,w in two.items() if z[0] == 2)
assert sum(next_stage(one,lambda _: {0:F(3,4)}).values()) == F(3,4)
count = 0
for p in (5,7,11):
    for h in range(4):
        for e in range(h+1):
            for a in (-p**h-1,-1,0,1,p**h+1):
                hits = sum((x-a)%p**e == 0 for x in range(p**h))
                assert F(hits,p**h) == F(1,p**e)
                count += 1
print('Adaptive law: every earlier marginal preserved through absent and prime stages.')
print('12 joint checks, including zero histories, empty/full events, and failed normalization control.')
print(f'{count} exact Haar cylinder checks with signed residues and boundary depths.')

