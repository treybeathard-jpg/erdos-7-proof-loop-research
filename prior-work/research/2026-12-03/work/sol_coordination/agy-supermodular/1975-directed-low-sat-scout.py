import sys, time
t0 = time.time()
sys.path.insert(0, r"C:\Users\researcher\.gemini\antigravity-cli\brain\b3970e8c-bf36-44cc-abeb-88768e6025cb\scratch\verify")
import verify_all_height_common_fibre_independent as v
from fractions import Fraction as F
from itertools import combinations

all_primes = v.sieve_primes(v.LIMIT)
primes = all_primes[2:]
P_HEAD = 97
head_p = [p for p in primes if p <= P_HEAD]
tail_p = [p for p in primes if p > P_HEAD]
b_rank = len(all_primes) - 1
tail_c = F(32, 27) * (F(100, 99) ** 3) / (b_rank**2 * 64 * 4)

stage_tbl = {}
for p in primes:
    fc, hc = v.ladder_caps(p)
    dl = v.stage_delta(p)
    choices = range(1, fc + 1) if (7 <= p <= P_HEAD) else (fc,)
    stage_tbl[p] = {a: v.stage_data(p, a, hc, dl) for a in choices}

max_z = max(st["z"] for rows in stage_tbl.values() for st in rows.values())
states_set = {1}
for pf in (2, 3, 5, 7):
    ns = set()
    for n in states_set:
        while n < max_z:
            ns.add(n)
            n *= pf
    states_set = ns
states = sorted(states_set)
n_states = len(states)
s_idx = {n: i for i, n in enumerate(states)}
moves = [tuple((j, s_idx[k * n]) for j, n in enumerate(states) if k * n < max_z) for k in range(1, v.FACTOR_CAP + 1)]

def back_step_dir(V_vec, m1_c, m3_c, c_sub, p, a, upper: bool):
    st = stage_tbl[p][a]
    iw, dlcm = st["iw"], st["den_lcm"]
    num = [iw[0] * x for x in V_vec]
    for cw, tr in zip(iw[1:], moves[1:]):
        for old, new in tr:
            num[old] += cw * V_vec[new]
    if upper:
        V_next = [v.ceil_div(x, dlcm) for x in num]
        rf, rf_opp = v.ceil_f, v.floor_f
    else:
        V_next = [x // dlcm for x in num]
        rf, rf_opp = v.floor_f, v.ceil_f
    z, sc = st["z"], st["scale"]
    for i, n in enumerate(states):
        if n >= z: break
        V_next[i] += rf(v.SCALE * (z - n) * sc)
    return V_next, rf(m1_c * st["g1"] + v.SCALE * sc), rf(m3_c * st["g3"]), c_sub + rf_opp(v.SCALE * z * sc)

suf_up = ([0]*n_states, 0, v.ceil_f(v.SCALE * tail_c), 0)
suf_lo = ([0]*n_states, 0, v.floor_f(v.SCALE * tail_c), 0)
for p in reversed(tail_p):
    fc = v.ladder_caps(p)[0]
    suf_up = back_step_dir(*suf_up, p, fc, True)
    suf_lo = back_step_dir(*suf_lo, p, fc, False)

def eval_back_head(amap: dict[int, int], upper: bool) -> int:
    cur = suf_up if upper else suf_lo
    for p in reversed(head_p):
        a = amap.get(p, v.ladder_caps(p)[0])
        cur = back_step_dir(*cur, p, a, upper)
    V_f, m1_f, m3_f, cs_f = cur
    return m1_f + m3_f - cs_f + V_f[0]

print("Interval width at SAT:", (eval_back_head({}, True) - eval_back_head({}, False)) / v.SCALE)

def verts(fc: int):
    dim = fc
    def unit(idx): return tuple(int(j == idx) for j in range(dim))
    cons = [(tuple(-x for x in unit(j)), F(0)) for j in range(dim)]
    cons += [(unit(0), F(1)), (unit(dim - 1), F(3)**(1 - fc))]
    for j in range(dim - 2): cons.append((tuple(y - x for x, y in zip(unit(j), unit(j + 1))), F(0)))
    for i, k in enumerate(range(2, fc + 1)): cons.append((tuple(int(j >= i) for j in range(dim)), F(3)**(2 - k)))
    pts = set()
    for eqs in combinations(cons, dim):
        mat = [[F(x) for x in (*nrm, rhs)] for nrm, rhs in eqs]
        ok = True
        for j in range(dim):
            piv = next((r for r in range(j, dim) if mat[r][j]), None)
            if piv is None: ok = False; break
            mat[j], mat[piv] = mat[piv], mat[j]
            pv = mat[j][j]
            mat[j] = [x / pv for x in mat[j]]
            for r in range(dim):
                if r != j and mat[r][j]:
                    sc = mat[r][j]
                    mat[r] = [o - sc * nw for o, nw in zip(mat[r], mat[j])]
        if ok:
            pt = tuple(row[-1] for row in mat)
            if all(sum(x * y for x, y in zip(nrm, pt)) <= rhs for nrm, rhs in cons):
                pts.add(pt)
    return sorted(pts)

V_by_fc = {fc: verts(fc) for fc in (2, 3, 4, 5)}

for P_MAX in [53, 59, 61, 71, 97]:
    axes = [p for p in head_p if 7 <= p <= P_MAX]
    axes_set = set(axes)
    fixed_up = v.ceil_f(v.SCALE * F(9, 2 * (3 ** (v.LIMIT.bit_length() - 3)))) + v.ceil_f(v.SCALE * F(3, v.LIMIT))
    for p in primes:
        fc, hc = v.ladder_caps(p)
        c_sat = stage_tbl[p][fc]["cf"]
        ax_term = F(0) if p in axes_set else F(3)**(1 - fc)
        fixed_up += v.ceil_f(v.SCALE * c_sat * (ax_term + F(3)**(1 - hc) / (p - 1)))

    low_map = {p: 1 for p in axes}
    u_sat_up = eval_back_head({}, True) + fixed_up
    # Strict lower bound on each increment Delta*_{p,k}: U_lo(low[p=k]) - U_up(low[p=k-1])!
    # Note fixed_ov cancels in U*(low[p=k]) - U*(low[p=k-1])!
    slopes_lo = {}
    for p in axes:
        fc, _ = v.ladder_caps(p)
        for k in range(2, fc + 1):
            val_k_lo = eval_back_head({**low_map, p: k}, False)
            val_km1_up = eval_back_head({**low_map, p: k - 1}, True)
            d_lo = val_k_lo - val_km1_up
            assert d_lo > 0
            slopes_lo[(p, k)] = d_lo

    intercept_up = u_sat_up - sum(slopes_lo.values())
    B_cert = F(intercept_up, v.SCALE)
    for p in axes:
        fc, _ = v.ladder_caps(p)
        c_sat = stage_tbl[p][fc]["cf"]
        lin = tuple(F(slopes_lo[(p, k)], v.SCALE) for k in range(2, fc + 1)) + (c_sat,)
        B_cert += max(sum(c * x for c, x in zip(lin, pt)) for pt in V_by_fc[fc])
    tot_35_55 = B_cert + F(87, 910)
    print(f"STRICT INTERVAL P_MAX={P_MAX:>2} ({len(axes)} axes): B_cert={float(B_cert):.15f}, B_cert+87/910={float(tot_35_55):.15f} (<1: {tot_35_55 < 1})")
print(f"Elapsed: {time.time() - t0:.2f}s")
