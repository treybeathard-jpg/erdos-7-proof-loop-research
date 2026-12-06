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

# Full ladder occupancy on S6 = (7, 11, 13, 17, 19, 23) with a_7=2, a_11=3, a_13..23=3:
# Each prime p in S6 has ap in {1, 2, ..., fc}!
S6 = (7, 11, 13, 17, 19, 23)
HEAD = [p for p in primes if p <= 23]
TAIL = [p for p in primes if p > 23]

for a11 in (2, 3):
    def caps(p):
        if p == 5: return 1, 1
        if p == 7: return 2, 2
        if p == 11: return a11, 2
        if p <= 151: return 3 + sum(p > edge for edge in (23, 61, 113)), 3
        return p.bit_length() - 2, 1

    V = [0.0]*len(states); M1_c = 0.0; M3_c = tail_c; CONST_SUB = 0.0
    ov_f = 9 / (2 * 3**(60000 .bit_length() - 3)) + 3 / 60000 + (4/15)*(1 + 1/4)
    for p in TAIL:
        fc, hc = caps(p)
        dl = float(PRIMARY['threshold'](p))
        csat = 1.0 / (p * (1 - fc/p - hc/(p*(p-1))) * (1 - dl))
        ov_f += csat * (3**(1 - fc) + 3**(1 - hc)/(p - 1))
    for p in S6:
        fc, hc = caps(p)
        dl = 0.0 if p <= 7 else float(PRIMARY['threshold'](p))
        csat = 1.0 / (p * (1 - fc/p - hc/(p*(p-1))) * (1 - dl))
        ov_f += csat * (3**(1 - hc)/(p - 1))

    for p in reversed(TAIL):
        fc, hc = caps(p)
        dl = float(PRIMARY['threshold'](p))
        surv = 1 - fc/p - hc/(p*(p - 1))
        den = (p - 1)*surv
        cf = 1.0 / (p * surv * (1 - dl))
        law = [1.0 - cf] + [cf*(p-1)/(p**(k-1)) for k in range(2, 10)] + [cf/(p**8)]
        Vn = [law[0]*v for v in V]
        for lw, tr in zip(law[1:], moves[1:]):
            for old, new in tr: Vn[old] += lw * V[new]
        z = 1.0 + den*dl; inv_d = 1.0/(den*(1 - dl))
        for i, n in enumerate(states):
            if n < z: Vn[i] += (z - n)*inv_d
            else: break
        V = Vn
        M1_c = M1_c * (1.0 + cf*p/(p-1)) + inv_d
        M3_c = M3_c * (1.0 + cf*p*(7*p*p - 2*p + 1)/((p-1)**3))
        CONST_SUB += z * inv_d

    # Evaluate all corners ap_tuple in prod_{p in S6} {1, ..., caps(p)[0]}
    ranges = [tuple(range(1, caps(p)[0] + 1)) for p in S6]
    J = {}
    for ap_tup in product(*ranges):
        amap = dict(zip(S6, ap_tup))
        mass = [0.0]*len(states); mass[0] = 1.0; m1 = m3 = 1.0; mh = 0.0
        for p in HEAD:
            fc, hc = caps(p)
            ap = amap[p] if p in amap else fc
            dl = 0.0 if p <= 7 else float(PRIMARY['threshold'](p))
            surv = 1 - ap/p - hc/(p*(p - 1))
            den = (p - 1)*surv
            cf = 1.0 / (p * surv * (1 - dl))
            if p > 5:
                z = 1.0 + den*dl; inv_d = 1.0/(den*(1 - dl))
                mh += (m1 - z)*inv_d + sum(mass[i]*(z - n)*inv_d for i, n in enumerate(states) if n < z)
            law = [1.0 - cf] + [cf*(p-1)/(p**(k-1)) for k in range(2, 10)] + [cf/(p**8)]
            nm = [0.0]*len(states)
            for lw, tr in zip(law, moves):
                for old, new in tr: nm[new] += lw * mass[old]
            mass = nm
            m1 *= (1.0 + cf*p/(p-1))
            m3 *= (1.0 + cf*p*(7*p*p - 2*p + 1)/((p-1)**3))
        J[ap_tup] = ov_f + mh + sum(m*v for m, v in zip(mass, V)) + M1_c*m1 + M3_c*m3 - CONST_SUB

    # Coordinatewise telescoping from top corner sat_tup = tuple(caps(p)[0] for p in S6):
    # Check supermodularity: min step down from k to k-1 occurs when other coords are MINIMAL (or check exact min over all other coords!)
    sat_tup = tuple(caps(p)[0] for p in S6)
    all_sat = J[sat_tup]
    # For each p, step d_{p, k} = min_{other} (J(..., k, ...) - J(..., k-1, ...)) for k = 2..fc!
    # Then J(a) <= all_sat - sum_p sum_{k > a_p} d_{p, k} = (all_sat - sum_{p,k} d_{p,k}) + sum_p sum_{k=2}^{fc} d_{p,k} * 1_{N_p >= k}!
    base = all_sat
    opt_sum = 0.0
    for i, p in enumerate(S6):
        fc, hc = caps(p)
        dl = 0.0 if p <= 7 else float(PRIMARY['threshold'](p))
        csat = 1.0 / (p * (1 - fc/p - hc/(p*(p-1))) * (1 - dl))
        d_steps = []
        for k in range(2, fc + 1):
            # min over all choices of other coordinates!
            other_ranges = ranges[:i] + ranges[i+1:]
            md = min(
                J[ot[:i] + (k,) + ot[i:]] - J[ot[:i] + (k-1,) + ot[i:]]
                for ot in product(*other_ranges)
            )
            d_steps.append(md)
            base -= md
        # Verify J(a) <= upper affine bound across ALL 486 corners!
        # Now maximize sum_{k=2}^{fc} d_{p,k} * q_k + csat * e over:
        #   For fc=2: 0 <= q_2 <= 1, 0 <= e <= 1/3, q_2 + e <= 1
        #   For fc=3: 0 <= q_3 <= q_2 <= 1, 0 <= e <= 1/9, q_3 + e <= 1/3, q_2 + q_3 + e <= 1!
        if fc == 2:
            d2 = d_steps[0]
            # vertices of {0<=q2<=1, 0<=e<=1/3, q2+e<=1}: (0,0), (1,0), (2/3, 1/3), (0, 1/3)
            best_p = max(0.0, d2, (2/3)*d2 + (1/3)*csat, (1/3)*csat)
        else:
            d2, d3 = d_steps
            # Extreme points of {0 <= q3 <= q2 <= 1, 0 <= e <= 1/9, q3 + e <= 1/3, q2 + q3 + e <= 1}:
            # Enumerate exact rational vertices by fixing (q3, e) at vertices of {0<=q3<=1/3, 0<=e<=1/9, q3+e<=1/3} and setting q2 = min(1, 1 - q3 - e) (since d2 > 0) or q2 = q3!
            verts_q3_e = [(0,0), (1/3, 0), (2/9, 1/9), (0, 1/9)]
            best_p = 0.0
            for q3, e in verts_q3_e:
                for q2 in (q3, min(1.0, 1.0 - q3 - e)):
                    if q2 >= q3 - 1e-12 and q2 + q3 + e <= 1.0 + 1e-12:
                        best_p = max(best_p, d2*q2 + d3*q3 + csat*e)
        opt_sum += best_p
    # Double check affine bound >= J[a] at every single corner!
    b_occ_ladder = base + opt_sum
    c7 = 3/14
    c11 = 1.0 / (11 * (1 - a11/11 - 2/110) * (1 - 1/9))
    cap35 = (4/15)*c7; cap55 = (4/15)*c11
    print(f'a11={a11} ({len(J)} corners): B_occ_ladder = {b_occ_ladder:.9f}, cap35={cap35:.6f}, cap55={cap55:.6f}, B_occ_ladder + cap35 + (2/3)*cap55 = {b_occ_ladder + cap35 + (2/3)*cap55:.9f}')
print(f'Elapsed: {time.time()-t0:.2f}s')