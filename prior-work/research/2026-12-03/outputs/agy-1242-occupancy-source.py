import time
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
from runpy import run_path

t0 = time.time()
OUT = Path(r"C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\outputs")
PRIMARY = run_path(str(OUT / "check_odd_bare_prime_multiplicity.py"))

LIMIT = 60_000
SCALE = 10**24
FACTOR_CAP = 10

def ceil_div(num, den):
    return -(-num // den)

def ceil_f(x):
    return -(-x.numerator // x.denominator)

def caps(p):
    if p == 5:
        return 1, 1
    if p <= 11:
        return 2, 2
    if p <= 151:
        first = 3 + sum(p > edge for edge in (23, 61, 113))
        return first, 3
    return p.bit_length() - 2, 1

all_primes = PRIMARY["sieve"](LIMIT)
primes = all_primes[2:]
S_PRIMES = (7, 11, 13, 17, 19, 23)
HEAD_PRIMES = [p for p in primes if p <= S_PRIMES[-1]]
TAIL_PRIMES = [p for p in primes if p > S_PRIMES[-1]]

max_thresh = F(1)
for p in primes:
    first, higher = caps(p)
    delta = F(0) if p <= 7 else PRIMARY["threshold"](p)
    for a in ((first - 1, first) if p in S_PRIMES else (first,)):
        surv = 1 - F(a, p) - F(higher, p * (p - 1))
        max_thresh = max(max_thresh, 1 + (p - 1) * surv * delta)

states = {1}
for pf in (2, 3, 5, 7):
    states = {n * pf**e for n in states for e in range(max_thresh.numerator.bit_length())
              if n * pf**e < max_thresh}
states = sorted(states)
n_states = len(states)
index = {n: i for i, n in enumerate(states)}
moves = [[(j, index[k * n]) for j, n in enumerate(states) if k * n < max_thresh]
         for k in range(1, FACTOR_CAP + 1)]

overflow_fixed = 0
tail_stages = []
for p in primes:
    first, higher = caps(p)
    delta = F(0) if p <= 7 else PRIMARY["threshold"](p)
    surv = 1 - F(first, p) - F(higher, p * (p - 1))
    cf = F(1, p) / (surv * (1 - delta))
    if p not in S_PRIMES:
        overflow_fixed += ceil_f(SCALE * cf * (F(3)**(1 - first) + F(3)**(1 - higher) / (p - 1)))
    else:
        overflow_fixed += ceil_f(SCALE * cf * (F(3)**(1 - higher) / (p - 1)))
    if p > S_PRIMES[-1]:
        tail_stages.append((p, (p - 1) * surv, delta, cf))

overflow_fixed += ceil_f(SCALE * F(9, 2 * 3**(LIMIT.bit_length() - 3)))
overflow_fixed += ceil_f(SCALE * F(3, LIMIT))
b_rank = len(all_primes) - 1
ell = 8
tail_c = F(32, 27) * F(100, 99)**3 / (b_rank**2 * ell**2 * (2 * ell - 12))

# Fast integer backward pass!
V = [0] * n_states
M1_c = 0
M3_c = ceil_f(SCALE * tail_c)
CONST_SUB = 0

for p, den, delta, first in reversed(tail_stages):
    law = [1 - first] + [first * F(p - 1, p**(k - 1)) for k in range(2, FACTOR_CAP)]
    law.append(first / p**(FACTOR_CAP - 2))
    den_lcm = lcm(*(w.denominator for w in law))
    iw = [int(den_lcm * w) for w in law]
    V_prev = [iw[0] * v for v in V]
    for cw, tr in zip(iw[1:], moves[1:]):
        for old, new in tr:
            V_prev[old] += cw * V[new]
    V = [ceil_div(val, den_lcm) for val in V_prev]

    z = 1 + den * delta
    inv_d = F(1) / (den * (1 - delta))
    for i, n in enumerate(states):
        if n < z:
            sd = (z - n) * inv_d
            V[i] += ceil_div(SCALE * sd.numerator, sd.denominator)
        else:
            break
    g1 = 1 + first * F(p, p - 1)
    m1_next = F(M1_c) * g1 + SCALE * inv_d
    M1_c = ceil_div(m1_next.numerator, m1_next.denominator)
    g3 = 1 + first * F(p * (7 * p * p - 2 * p + 1), (p - 1)**3)
    m3_next = F(M3_c) * g3
    M3_c = ceil_div(m3_next.numerator, m3_next.denominator)
    sub_term = z * inv_d
    CONST_SUB += (SCALE * sub_term.numerator) // sub_term.denominator

print(f"Integer backward pass: {time.time() - t0:.2f}s", flush=True)

def eval_backward(sigma):
    smap = dict(zip(S_PRIMES, sigma))
    masses = [SCALE] + [0] * (n_states - 1)
    m1 = m3 = SCALE
    mixed_h = 0
    for p in HEAD_PRIMES:
        fc, hc = caps(p)
        a = (fc - 1 + smap[p]) if p in smap else fc
        delta = F(0) if p <= 7 else PRIMARY["threshold"](p)
        surv = 1 - F(a, p) - F(hc, p * (p - 1))
        den = (p - 1) * surv
        cf = F(1, p) / (surv * (1 - delta))
        z = 1 + den * delta
        a_z, b_z = z.as_integer_ratio()
        puts = sum((a_z - b_z * n) * w for n, w in zip(states, masses) if b_z * n < a_z)
        mixed_h += ceil_f(F(b_z * m1 - a_z * SCALE + puts, b_z) / (den * (1 - delta)))
        law = [1 - cf] + [cf * F(p - 1, p**(k - 1)) for k in range(2, FACTOR_CAP)]
        law.append(cf / p**(FACTOR_CAP - 2))
        den_lcm = lcm(*(w.denominator for w in law))
        iw = [int(den_lcm * w) for w in law]
        new_m = [iw[0] * w for w in masses]
        for cw, tr in zip(iw[1:], moves[1:]):
            for old, new in tr:
                new_m[new] += cw * masses[old]
        masses = [ceil_div(val, den_lcm) for val in new_m]
        m1 = ceil_f(m1 * (1 + cf * F(p, p - 1)))
        m3 = ceil_f(m3 * (1 + cf * F(p * (7 * p * p - 2 * p + 1), (p - 1)**3)))
    tail_v = ceil_div(sum(v * w for v, w in zip(V, masses)) + M1_c * m1 + M3_c * m3, SCALE) - CONST_SUB
    return F(mixed_h + tail_v + overflow_fixed, SCALE)

def eval_forward(sigma):
    smap = dict(zip(S_PRIMES, sigma))
    masses = [SCALE] + [0] * (n_states - 1)
    m1 = m3 = SCALE
    mixed = 0
    for p in primes:
        fc, hc = caps(p)
        a = (fc - 1 + smap[p]) if p in smap else fc
        delta = F(0) if p <= 7 else PRIMARY["threshold"](p)
        surv = 1 - F(a, p) - F(hc, p * (p - 1))
        den = (p - 1) * surv
        cf = F(1, p) / (surv * (1 - delta))
        z = 1 + den * delta
        a_z, b_z = z.as_integer_ratio()
        puts = sum((a_z - b_z * n) * w for n, w in zip(states, masses) if b_z * n < a_z)
        mixed += ceil_f(F(b_z * m1 - a_z * SCALE + puts, b_z) / (den * (1 - delta)))
        law = [1 - cf] + [cf * F(p - 1, p**(k - 1)) for k in range(2, FACTOR_CAP)]
        law.append(cf / p**(FACTOR_CAP - 2))
        den_lcm = lcm(*(w.denominator for w in law))
        iw = [int(den_lcm * w) for w in law]
        new_m = [iw[0] * w for w in masses]
        for cw, tr in zip(iw[1:], moves[1:]):
            for old, new in tr:
                new_m[new] += cw * masses[old]
        masses = [ceil_div(val, den_lcm) for val in new_m]
        m1 = ceil_f(m1 * (1 + cf * F(p, p - 1)))
        m3 = ceil_f(m3 * (1 + cf * F(p * (7 * p * p - 2 * p + 1), (p - 1)**3)))
    mixed += ceil_f(m3 * tail_c)
    return F(mixed + overflow_fixed, SCALE)

for sig in [(0,0,0,0,0,0), (0,1,0,1,0,1), (1,1,1,1,1,1)]:
    b_val = eval_backward(sig)
    f_val = eval_forward(sig)
    print(f"sig={sig}: backward={float(b_val):.15f}, forward={float(f_val):.15f}, b-f={float(b_val - f_val):.3e}")

J_b = {sig: eval_backward(sig) for sig in product((0, 1), repeat=6)}
all1 = J_b[(1,1,1,1,1,1)]
min_diffs = {p: min(J_b[sig[:i]+(1,)+sig[i+1:]] - J_b[sig] for sig in J_b if sig[i] == 0) for i, p in enumerate(S_PRIMES)}
for sig, val in J_b.items():
    assert val <= all1 - sum(min_diffs[p] for i, p in enumerate(S_PRIMES) if sig[i] == 0)

c_first_1 = {p: F(1, p) / ((1 - F(caps(p)[0], p) - F(caps(p)[1], p*(p-1))) * (1 - (F(0) if p <= 7 else PRIMARY["threshold"](p)))) for p in S_PRIMES}
B_occ = (all1 - sum(min_diffs.values())) + sum(
    max(c_first_1[p] * F(3)**(1 - caps(p)[0]),
        min_diffs[p] * 2 * F(3)**(1 - caps(p)[0]) + c_first_1[p] * F(3)**(1 - caps(p)[0]),
        min_diffs[p] * F(3)**(2 - caps(p)[0]))
    for p in S_PRIMES
)
print(f"EXACT B_occ = {B_occ}")
print(f"EXACT B_occ + 2/35 = {B_occ + F(2,35)} ≈ {float(B_occ + F(2,35)):.15f}")
print(f"Total time: {time.time() - t0:.2f}s")