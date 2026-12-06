"""Directed exact frozen all-height common-fibre ladder certificate."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import isqrt, lcm
import platform
from time import perf_counter

LIMIT = 60_000
SCALE = 10**24
AXES = (7, 11, 13, 17, 19, 23)
LEVELS = (2, 3, 3, 3, 3, 3)
CAP = 10
MIXED = F(113, 1365)
EARLY = dict(zip(
    (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97),
    (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17, 23, 23, 23, 23),
))


def sieve():
    flags = bytearray(b"\1") * (LIMIT+1)
    for p in range(2, isqrt(LIMIT)+1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((LIMIT-p*p)//p+1)
    return [p for p in range(5, LIMIT+1) if flags[p]]


def settings(p):
    if p == 5:
        bare, higher = 1, 1
    elif p == 7:
        bare, higher = 2, 2
    elif p == 11:
        bare, higher = 3, 2
    elif p <= 151:
        bare, higher = 3 + sum(p > border for border in (23, 61, 113)), 3
    else:
        bare, higher = p.bit_length()-2, 1
    if p <= 7:
        delta = F(0)
    elif p <= 97:
        delta = F(EARLY[p], p-2)
    else:
        delta = F(31, 100) if p <= 3000 else F(89, 200)
    return bare, higher, delta


def survive(p, a, b):
    return 1 - F(a, p) - F(b, p*(p-1))


def first_cap(p):
    a, b, delta = settings(p)
    return 1/(p*survive(p,a,b)*(1-delta))


def ceil(x):
    return -(-x.numerator//x.denominator)


def floor(x):
    return x.numerator//x.denominator


def stage(p, a):
    _, b, delta = settings(p)
    s = survive(p, a, b)
    c = 1/(p*s*(1-delta))
    assert 0 < c < 1
    den = (p-1)*s
    scale = 1/(den*(1-delta))
    z = 1 + den*delta
    mean = 1 + c*F(p,p-1)
    third = 1 + c*F(p*(7*p*p-2*p+1),(p-1)**3)
    law = [1-c] + [c*F(p-1,p**(k-1)) for k in range(2,CAP)] + [c/p**(CAP-2)]
    assert sum(law) == 1 and min(law) >= 0
    q = lcm(*(x.denominator for x in law))
    return z, scale, mean, third, tuple(int(x*q) for x in law), q


def finite_states(maximum):
    states = {1}
    for prime in (2,3,5,7):
        next_states = set()
        for n in states:
            while n < maximum:
                next_states.add(n)
                n *= prime
        states = next_states
    return sorted(states)


def corners(primes):
    stage_table = {p:{a:stage(p,a) for a in
                      (range(1,settings(p)[0]+1) if p in AXES else (settings(p)[0],))}
                   for p in primes}
    largest_cut = max(choice[0] for rows in stage_table.values() for choice in rows.values())
    states = finite_states(largest_cut)
    index = {n:i for i,n in enumerate(states)}
    edges = [tuple((j,index[k*n]) for j,n in enumerate(states) if k*n < largest_cut)
             for k in range(1,CAP+1)]
    assert len(states) == 467 and states[0] == 1
    rank = len(primes)+1
    # Same analytic tail as the previously reviewed β=13 schedule.
    assert F(11,4)**8 < rank
    assert 100*(LIMIT.bit_length()-1) <= 2**(LIMIT.bit_length()-1)
    assert 1400*(LIMIT+1)**2 < 1485*LIMIT**2
    tail = F(32,27)*F(100,99)**3 / (rank**2 * 8**2 * (2*8-12))

    fixed = ceil(SCALE*F(9,2*3**(LIMIT.bit_length()-3))) + ceil(SCALE*F(3,LIMIT))
    for p in primes:
        a,b,_ = settings(p)
        axes_term = F(0) if p in AXES else F(3)**(1-a)
        fixed += ceil(SCALE*first_cap(p)*(axes_term+F(3)**(1-b)/(p-1)))

    def step(payoff, p, a):
        linear, cubic, constant, puts = payoff
        z, scale, mean, third, law, den_law = stage_table[p][a]
        # n cannot decrease. Outside the finite states the put correction is zero.
        # Clipping factors decreases n and therefore increases every future put.
        numerator = [law[0]*v for v in puts]
        for weight, trips in zip(law[1:], edges[1:]):
            for source, target in trips:
                numerator[source] += weight*puts[target]
        updated_puts = [-(-v//den_law) for v in numerator]
        for j,n in enumerate(states):
            if n >= z:
                break
            updated_puts[j] += ceil(SCALE*(z-n)*scale)
        return (ceil(linear*mean+SCALE*scale), ceil(cubic*third),
                constant+floor(SCALE*z*scale), updated_puts)

    value = (0,ceil(SCALE*tail),0,[0]*len(states))
    for p in reversed(primes):
        if p <= AXES[-1]:
            break
        value = step(value,p,settings(p)[0])
    print(f"SUFFIX {len(primes)} exterior primes; {len(states)} states", flush=True)

    output = {}

    def branch(depth, reversed_choices, value):
        if depth < 0:
            a,b,c,v = step(value,5,1)
            output[tuple(reversed(reversed_choices))] = a+b-c+v[0]+fixed
            return
        p = AXES[depth]
        for k in range(1,LEVELS[depth]+1):
            branch(depth-1,reversed_choices+(k,),step(value,p,k))

    branch(len(AXES)-1,(),value)
    assert len(output) == 486
    return output, fixed, rank


def equality_solution(rows, dimensions):
    matrix = [[F(v) for v in (*normal, rhs)] for normal, rhs in rows]
    for j in range(dimensions):
        available = next((i for i in range(j,dimensions) if matrix[i][j]), None)
        if available is None:
            return None
        matrix[j],matrix[available] = matrix[available],matrix[j]
        pivot = matrix[j][j]
        matrix[j] = [v/pivot for v in matrix[j]]
        for i in range(dimensions):
            if i != j and matrix[i][j]:
                scale = matrix[i][j]
                matrix[i] = [old-scale*new for old,new in zip(matrix[i],matrix[j])]
    return tuple(row[-1] for row in matrix)


def vertices(a):
    def unit(index):
        return tuple(int(j == index) for j in range(a))

    constraints = [(tuple(-v for v in unit(j)),F(0)) for j in range(a)]
    constraints += [(unit(0),F(1)), (unit(a-1),F(3)**(1-a))]
    for j in range(a-2):
        constraints.append((tuple(y-x for x,y in zip(unit(j),unit(j+1))),F(0)))
    for k in range(2,a+1):
        constraints.append((tuple(int(j >= k-2) for j in range(a)), F(3)**(2-k)))
    points = set()
    for equalities in combinations(constraints,a):
        point = equality_solution(equalities,a)
        if point is not None and all(sum(x*y for x,y in zip(normal,point)) <= rhs
                                     for normal,rhs in constraints):
            points.add(point)
    assert len(points) == (4 if a == 2 else 8)
    return sorted(points)


def optimize(values):
    increments = {}
    for i, a in enumerate(LEVELS):
        for level in range(2,a+1):
            increments[i,level] = min(value-values[key[:i]+(level-1,)+key[i+1:]]
                                      for key,value in values.items() if key[i] == level)
    intercept = values[LEVELS] - sum(increments.values())
    for key,value in values.items():
        assert value <= intercept+sum(delta for (i,k),delta in increments.items() if key[i]>=k)

    payments = {}
    total = F(intercept,SCALE)
    for i,p in enumerate(AXES):
        a = LEVELS[i]
        linear = tuple(F(increments[i,k],SCALE) for k in range(2,a+1))+(first_cap(p),)
        best, point = max((sum(c*x for c,x in zip(linear,pt)),pt) for pt in vertices(a))
        payments[p] = {"linear": list(map(str,linear)), "vertex": list(map(str,point)),
                       "payment": str(best)}
        total += best
    return total, intercept, payments


def top_two(primes):
    threshold = F(1,26)
    assert F(3,LIMIT) < threshold and 140*10 <= 2**15
    assert F(4,5)*F(111,200) > F(1,3)
    # For p > LIMIT, bare=bit_length(p)-2 <= p/10 by dyadic induction,
    # the higher term is <1/10, so survival >4/5 and the cap is <3/p.
    caps = [(p,first_cap(p)) for p in primes]
    assert all(0 < weight < 1 for _,weight in caps)
    eligible = [(p,weight) for p,weight in caps if weight >= threshold]
    shortlist = []

    def extend(start,label,weight,count):
        if count >= 2:
            shortlist.append((label,weight))
        for i in range(start,len(eligible)):
            p,w = eligible[i]
            power,cap = p,weight*w
            while cap >= threshold:
                extend(i+1,label*power,cap,count+1)
                power,cap = power*p,cap/p

    extend(0,1,F(1),0)
    assert sorted(shortlist) == [(35,F(2,35)),(55,F(1,26))]
    assert F(2,35)+F(2,3)*F(1,26) == MIXED
    return shortlist


def main():
    started = perf_counter()
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}", flush=True)
    primes = sieve()
    roster = top_two(primes)
    print(f"CAPS {roster}", flush=True)
    values, fixed, rank = corners(primes)
    for count in range(0,len(values),27):
        group = dict(list(values.items())[count:count+27])
        print("CORNER_BATCH " + json.dumps({"".join(map(str,k)):v for k,v in group.items()},
                                            separators=(",",":")), flush=True)
    result, intercept, payments = optimize(values)
    total = result + MIXED
    assert total < 1
    summary = {"scale": SCALE, "rank": rank, "fixed": fixed, "intercept": intercept,
               "payments": payments, "roster": [(d,str(c)) for d,c in roster],
               "ladder": str(result), "mixed": str(MIXED), "total": str(total),
               "margin": str(1-total), "corners": len(values)}
    line = json.dumps(summary, sort_keys=True, separators=(",",":"))
    print("PROOF_SUMMARY " + line, flush=True)
    print(f"VERIFIED lad={float(result):.15f} total={float(total):.15f} margin={float(1-total):.15f}", flush=True)
    print(f"FINISH {perf_counter()-started:.3f} s", flush=True)


if __name__ == "__main__":
    main()
