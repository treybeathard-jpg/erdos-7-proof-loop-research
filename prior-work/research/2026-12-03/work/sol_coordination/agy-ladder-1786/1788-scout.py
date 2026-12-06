import json
from fractions import Fraction as F
from pathlib import Path

out = Path(r'C:\Users\researcher\Documents\Codex\2026-12-03\x20-look-at-obsidian-think-deeply\outputs')
# Compute top caps when a_11 = 3 (only 11-multiples change: 55 becomes 1/26, 77 unchanged, 143 becomes (1/26)*(15/143)/(4/15)=..., wait let's compute exact top caps for a_11=3!)
EARLY = dict(zip(
    (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97),
    (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17, 23, 23, 23, 23),
))
def first_cap_a11_3(p):
    if p == 5: fc, hc = 1, 1
    elif p == 7: fc, hc = 2, 2
    elif p == 11: fc, hc = 3, 2
    elif p <= 151: fc, hc = 3 + sum(p > edge for edge in (23, 61, 113)), 3
    else: fc, hc = p.bit_length() - 2, 1
    dl = F(0) if p <= 7 else (F(EARLY[p], p-2) if p <= 97 else (F(31, 100) if p <= 3000 else F(89, 200)))
    surv = 1 - F(fc, p) - F(hc, p*(p-1))
    return 1 / (p * surv * (1 - dl))

ps = [p for p in range(5, 500, 2) if all(p % d for d in range(3, int(p**0.5)+1, 2))]
elig = [(p, first_cap_a11_3(p)) for p in ps if first_cap_a11_3(p) >= F(1, 500)]
labels = []
def ext(st, lab, w, dist):
    if dist >= 2: labels.append((lab, w))
    for i in range(st, len(elig)):
        p, c = elig[i]
        pw, cp = p, w*c
        while cp >= F(1, 500):
            ext(i+1, lab*pw, cp, dist+1)
            pw, cp = pw*p, cp/p
ext(0, 1, F(1), 0)
labels.sort(key=lambda x: (-x[1], x[0]))
top = [c for _, c in labels[:30]]
print('Top 6 caps (a11=3):', [(labels[i][0], str(labels[i][1]), round(float(labels[i][1]), 6)) for i in range(6)])

# Check EVERY Kraft-feasible multiset of cylinder depths j_1 <= j_2 <= ... (sum 3^{-j_r} <= 1 if bare 3 absent, or <= 2/3 if bare 3 present):
# Case 1: bare 3 PRESENT (one depth-1 cylinder deleted, so sum_{r} 3^{-j_r} <= 2/3, total pure deletions >=2 is delta_2 <= 1/6, alpha = 1 - 1/3 - delta_2 = 2/3 - delta_2 >= 1/2):
# Note sum alpha_r <= alpha = 2/3 - delta_2, and sum (3^{-j_r} - alpha_r) <= delta_2!
# For c_1 >= c_2 >= ..., sum c_r (alpha_r + 0.5 * 3^{-j_r}) = sum c_r (1.5 * 3^{-j_r} - (3^{-j_r} - alpha_r)).
# To MAXIMIZE this for fixed depths (j_r) and fixed delta_2 in [0, 1/6]: put the deletions (3^{-j_r} - alpha_r) on the SMALLEST c_r (or outside any C_r if sum 3^{-j_r} < 2/3)!
# Wait: since dividing by alpha = 2/3 - delta_2 increases as delta_2 increases, check BOTH endpoints delta_2 = 0 and delta_2 = 1/6 (fractional linear in delta_2 => monotone on [0, 1/6]!!)!
best_case1 = F(0)
# Enumerate ternary tree leaves up to depth 4 (any deeper split replaces c_r * 1.5 * 3^{-j} by (c_r + c_a + c_b) * 1.5 * 3^{-(j+1)} = 0.5 * (c_r + c_a + c_b) * 3^{-j} < 1.5 * c_r * 3^{-j} ALWAYS!!):
# WAIT A SECOND!! READ THAT INEQUALITY!!
# REPLACING ONE CYLINDER AT DEPTH j BY ITS THREE CHILDREN AT DEPTH j+1 CHANGES:
#   lambda_r = 3^{-j} -> three children of 3^{-(j+1)} each (SAME sum of lambda = 3^{-j}!!),
#   AND replaces c_r * (alpha_r + 0.5 * lambda_r) by sum_{s=1}^3 c_{r_s} * (alpha_{r_s} + 0.5 * lambda_r / 3) <= c_r * (sum alpha_{r_s} + 0.5 * lambda_r) = c_r * (alpha_r + 0.5 * lambda_r)!!
# WAIT A MINUTE!! CHECK THAT!!
print('WAIT: sum_{s=1}^3 c_{r_s} * (alpha_{r_s} + 0.5 * lambda/3) <= max_s c_{r_s} * sum_{s=1}^3 (alpha_{r_s} + 0.5 * lambda/3) = max_s c_{r_s} * (alpha_r + 0.5 * lambda)!!')
# IT IS STRICTLY DOMINATED BY MERGING THE THREE CHILDREN INTO THEIR PARENT CYLINDER AT DEPTH 1!!
# Check depth-1 cylinders ONLY!!
# Subcase 1 (bare 3 present): AT MOST TWO depth-1 cylinders survive!
#   At delta_2 = 0 (alpha = 2/3): (c_0 * (1/3 + 1/6) + c_1 * (1/3 + 1/6)) / (2/3) = (3/4)*(c_0 + c_1)
#   At delta_2 = 1/6 (alpha = 1/2, all 1/6 deleted from second cylinder so alpha_0=1/3, alpha_1=1/6):
#     (c_0 * (1/3 + 1/6) + c_1 * (1/6 + 1/6)) / (1/2) = c_0 + (2/3)*c_1!
# Subcase 2 (bare 3 ABSENT): AT MOST THREE depth-1 cylinders survive (alpha = 1 - delta_2, 0 <= delta_2 <= 1/6)!
#   At delta_2 = 0 (alpha = 1): (1/2)*(c_0 + c_1 + c_2)
#   At delta_2 = 1/6 (alpha = 5/6, all 1/6 deleted from third cylinder so alpha_0=1/3, alpha_1=1/3, alpha_2=1/6):
#     (c_0*(1/2) + c_1*(1/2) + c_2*(1/3)) / (5/6) = (3/5)*(c_0 + c_1) + (2/5)*c_2!
v1_0 = F(3, 4) * (top[0] + top[1])
v1_1 = top[0] + F(2, 3) * top[1]
v2_0 = F(1, 2) * (top[0] + top[1] + top[2])
v2_1 = F(3, 5) * (top[0] + top[1]) + F(2, 5) * top[2]
print('Subcase 1 (bare 3 present): delta2=0 ->', float(v1_0), '| delta2=1/6 ->', float(v1_1), f'({v1_1})')
print('Subcase 2 (bare 3 absent):  delta2=0 ->', float(v2_0), '| delta2=1/6 ->', float(v2_1), f'({v2_1})')
print('EXACT ALL-HEIGHT PACKING SUPREMUM =', max(v1_0, v1_1, v2_0, v2_1), float(max(v1_0, v1_1, v2_0, v2_1)))