from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

frozen = Path("C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/schedule_and_caps.py")
frozen_sha = "dd0040d6d50bda443b94b408c1f9d0d2367cb0f2ab43eb4aac6c0226861a3830"
assert sha256(frozen.read_bytes()).hexdigest() == frozen_sha
sys.path.insert(0, str(frozen.parent))
import schedule_and_caps as source

early_primes = (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
early_cuts = (1,2,3,3,5,7,7,7,11,11,11,15,15,15,15,15,17,23,23,23,23)
def is_prime(p):
    return 2 <= p and all(p % k for k in range(2, isqrt(p)+1))

def parameters(p):
    if p == 5:
        a = b = 1
    elif p <= 11:
        a = b = 2
    elif p <= 151:
        a = 3 + (p > 23) + (p > 61) + (p > 113)
        b = 3
    else:
        a, b = p.bit_length()-2, 1
    if p <= 7:
        delta = F(0)
    elif p <= 97:
        delta = F(early_cuts[early_primes.index(p)], p-2)
    elif p <= 3000:
        delta = F(31,100)
    else:
        delta = F(89,200)
    S = 1 - F(a,p) - F(b,p*(p-1))
    c = 1/(p*S*(1-delta))
    return a,b,delta,S,c

primes = [p for p in range(5,60001) if is_prime(p)]
assert primes == [p for p in source.sieve_primes(60000) if p >= 5]
table = ["prime,bare,higher,delta,survivor,first_cap"]
caps = {}
for p in primes:
    a,b,delta,S,c = parameters(p)
    got = source.stage_parameters(p)
    assert (a,b,delta,S,c) == (got.bare_cap,got.higher_cap,got.delta,got.survivor,got.cylinder_at_first)
    assert 0 < S and 0 <= delta < 1 and 0 < c <= F(4,15)
    if p != 5:
        assert c <= F(3,14)
    if p > 151:
        assert c < F(3,p)
    caps[p] = c
    table.append(','.join(str(v) for v in (p,a,b,delta,S,c)))
try:
    source.mixed_cofactor_cap(25)
except ValueError:
    pass
else:
    raise AssertionError("prime power classified as mixed")
stream = ('\n'.join(table)+'\n').encode('ascii')
Path('work/mixed-cap-schedule-rational.csv').write_bytes(stream)
top = sorted(caps, key=caps.get, reverse=True)
assert [(p,caps[p]) for p in top[:3]] == [(5,F(4,15)),(7,F(3,14)),(11,F(45,352))]
assert caps[5]*caps[7] == F(2,35) == source.mixed_cofactor_cap(35)
assert source.mixed_cofactor_cap(5**2*7) == F(2,175)
assert source.mixed_cofactor_cap(5*7*11) == (F(2,35) * caps[11])
tail_low = 1-F(1,100)-F(1,60000*59999)
tail_bound = 1/(60000*tail_low*(1-F(89,200)))
assert tail_bound == F(11999800,395597406489)
for p in (60013,65537,99991,104729,1_000_003):
    assert is_prime(p) and parameters(p)[-1] < tail_bound
frozen_result = source.certify_universal_mixed_cap_le_two_thirtyfifths(60000)
assert frozen_result['tail_c1_ub'] == tail_bound
assert frozen_result['max_cap'] == F(2,35)
print(f'Exact parameter agreement at {len(primes)} exterior primes through 60,000.')
print(f'Frozen source SHA-256: {frozen_sha}')
print(f'Independent table SHA-256: {sha256(stream).hexdigest()}')
print(f'Top factors: {[(p,str(caps[p])) for p in top[:6]]}')
print(f'Maximum mixed cap: {caps[5] * caps[7]} at 35; all-prime frozen tail upper bound: {tail_bound}.')

