import time
from itertools import product
from runpy import run_path

t0 = time.time()
PRIMARY = run_path(r'C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\outputs\check_odd_bare_prime_multiplicity.py')
all_primes = PRIMARY['sieve'](60_000)
primes = all_primes[2:]
states = {1}
for pf in (2, 3, 5, 7):
    states = {n * pf**e for n in states for e in range(20) if n * pf**e < 30000}
states = sorted(states)
idx = {n: i for i, n in enumerate(states)}
moves = [[(j, idx[k*n]) for j, n in enumerate(states) if k*n in idx] for k in range(1, 11)]
b_rank = len(all_primes) - 1
tail_c = (32/27) * (100/99)**3 / (b_rank**2 * 64 * 4)

# Note: if we add more primes to AXES with fixed per-prime 2-level {1, fc} or {fc-1, fc}, each extra prime in 43..79 saves ~0.001+!
# ALSO what if we check:
# (1) How much does each prime p in (29..113) save when moved into AXES (even just {fc-1, fc})?
# Wait: instead of evaluating 2^k full product in the head, notice we want B for S14 = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59):
# Look at WHY slopes are tiny at p=29..59: we only need a valid upper bound J(a) <= all1 - sum d_k!
# Test S12 = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47) where p<=19 uses full ladder, 23..47 uses {fc-1, fc}:
# Wait: 2*3^4 * 2^7 = 162 * 128 = 20,736 corners (~3s in DFS!)!
# ALSO test raising a_17, a_19, a_23 to 4 (still keep caps at 5,7,11,13 untouched!)!
S12 = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
HEAD = [p for p in primes if p <= 47]
TAIL = [p for p in primes if p > 47]

def run_test(a_13=3, b_13=3, a_mid=3, full_23=True):
    def caps(p):
        if p == 5: return 1, 1
        if p == 7: return 2, 2
        if p == 11: return 3, 2
        if p == 13: return a_13, b_13
        if p <= 23: return a_mid, 3
        if p <= 151: return 3 + sum(p > edge for edge in (23, 61, 113)), 3
        return p.bit_length() - 2, 1

    V = [0.0]*len(states); M1_c = 0.0; M3_c = tail_c; CONST_SUB = 0.0
    ov_f = 9/(2*3**(60000 .bit_length()-3)) + 3/60000 + (4/15)*(1+1/4)
    for p in TAIL:
        fc, hc = caps(p); dl = float(PRIMARY['threshold'](p))
        csat = 1.0/(p*(1 - fc/p - hc/(p*(p-1)))*(1 - dl))
        ov_f += csat * (3**(1-fc) + 3**(1-hc)/(p-1))
    for p in S12:
        fc, hc = caps(p); dl = 0.0 if p<=7 else float(PRIMARY['threshold'](p))
        csat = 1.0/(p*(1 - fc/p - hc/(p*(p-1)))*(1 - dl))
        ov_f += csat * (3**(1-hc)/(p-1))
    for p in reversed(TAIL):
        fc, hc = caps(p); dl = float(PRIMARY['threshold'](p))
        surv = 1 - fc/p - hc/(p*(p-1)); den = (p-1)*surv; cf = 1.0/(p*surv*(1-dl))
        law = [1.0-cf] + [cf*(p-1)/(p**(k-1)) for k in range(2,10)] + [cf/(p**8)]
        Vn = [law[0]*v for v in V]
        for lw, tr in zip(law[1:], moves[1:]):
            for old, new in tr: Vn[old] += lw * V[new]
        z = 1.0 + den*dl; inv_d = 1.0/(den*(1-dl))
        for i, n in enumerate(states):
            if n < z: Vn[i] += (z - n)*inv_d
            else: break
        V = Vn
        M1_c = M1_c*(1.0 + cf*p/(p-1)) + inv_d
        M3_c = M3_c*(1.0 + cf*p*(7*p*p - 2*p + 1)/((p-1)**3))
        CONST_SUB += z*inv_d

    ranges = [tuple(range(1, caps(p)[0]+1)) if (p<=19 or (p==23 and full_23)) else (caps(p)[0]-1, caps(p)[0]) for p in S12]
    J = {}
    def eval_step(mass, m1, m3, mh, p, ap):
        fc, hc = caps(p); dl = 0.0 if p<=7 else float(PRIMARY['threshold'](p))
        surv = 1 - ap/p - hc/(p*(p-1)); den = (p-1)*surv; cf = 1.0/(p*surv*(1-dl))
        if p > 5:
            z = 1.0 + den*dl; inv_d = 1.0/(den*(1-dl))
            mh += (m1-z)*inv_d + sum(mass[i]*(z-n)*inv_d for i,n in enumerate(states) if n<z)
        law = [1.0-cf] + [cf*(p-1)/(p**(k-1)) for k in range(2,10)] + [cf/(p**8)]
        nm = [0.0]*len(states)
        for lw, tr in zip(law, moves):
            for old, new in tr: nm[new] += lw * mass[old]
        return nm, m1*(1.0+cf*p/(p-1)), m3*(1.0+cf*p*(7*p*p-2*p+1)/((p-1)**3)), mh

    st5 = eval_step([1.0]+[0.0]*(len(states)-1), 1.0, 1.0, 0.0, 5, 1)
    def dfs(depth, tup, st):
        if depth == len(S12):
            mass, m1, m3, mh = st
            J[tup] = ov_f + mh + sum(m*v for m,v in zip(mass,V)) + M1_c*m1 + M3_c*m3 - CONST_SUB
            return
        p = S12[depth]
        for ap in ranges[depth]:
            dfs(depth+1, tup+(ap,), eval_step(*st, p, ap))
    dfs(0, (), st5)
    sat_tup = tuple(r[-1] for r in ranges)
    base = J[sat_tup]; opt = 0.0
    for i, p in enumerate(S12):
        fc, hc = caps(p); dl = 0.0 if p<=7 else float(PRIMARY['threshold'](p))
        csat = 1.0/(p*(1 - fc/p - hc/(p*(p-1)))*(1 - dl))
        rs = ranges[i]
        other = ranges[:i] + ranges[i+1:]
        ds = [min(J[ot[:i]+(rs[j],)+ot[i:]] - J[ot[:i]+(rs[j-1],)+ot[i:]] for ot in product(*other)) for j in range(1, len(rs))]
        for d in ds: base -= d
        if len(rs) == 2 and p >= 23:
            u = 3**(1 - fc)
            opt += max(0.0, ds[0]*(3*u), ds[0]*(2*u) + csat*u, csat*u)
        elif fc == 2:
            opt += max(0.0, ds[0], ds[0]*(2/3) + csat/3, csat/3)
        elif fc == 3:
            d2, d3 = ds
            opt += max(d2*q2 + d3*q3 + csat*e for q3, e in [(0,0),(1/3,0),(2/9,1/9),(0,1/9)] for q2 in (q3, min(1.0, 1.0-q3-e)))
    B = base + opt
    # recompute cap65 cleanly if a_13/b_13 changed:
    c13 = 1.0/(13*(1 - a_13/13 - b_13/156)*(1 - 2/11))
    cap65 = (4/15)*c13
    print(f"S12 (a13={a_13}, b13={b_13}, amid={a_mid}, f23={full_23}, {len(J)} corners): B={B:.6f} | +35,77={B+2/35+45/1456:.6f} | +35,65={B+2/35+cap65:.6f} | +35,55={B+2/35+1/26:.6f}")

run_test(3, 3, 3, True)
run_test(3, 2, 3, False)
print(f"Done in {time.time()-t0:.2f}s")