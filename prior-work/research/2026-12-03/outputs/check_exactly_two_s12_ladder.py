"""Directed exact staged S12 ladder for the exactly-two global repeat case."""
from fractions import Fraction as F
from hashlib import sha256
import argparse
import gzip
from pathlib import Path
from itertools import combinations, product
import json
from math import isqrt, lcm
import platform
from time import perf_counter

LIMIT = 60_000
SCALE = 10**24
AXES = (7,11,13,17,19,23,29,31,37,41,43,47)
CAP = 10
SATURATED = (2,3,3,3,3,3,4,4,4,4,4,4)
STAGE1 = tuple(tuple(range(1,a+1)) if p<=23 else (3,4)
               for p,a in zip(AXES,SATURATED))
POS29 = AXES.index(29)
STAGE2_NEW = STAGE1[:POS29]+((1,2),)+STAGE1[POS29+1:]
STAGE2 = STAGE1[:POS29]+((1,2,3,4),)+STAGE1[POS29+1:]
PRICES = {"35+77":F(2,35)+F(45,1456), "35+65":F(2,35)+F(176,5265),
          "35+55":F(2,35)+F(1,26)}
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


def prepare_corners(primes):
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

    def corners(ranges):
        output = {}
        goal = 31104

        def branch(depth, reversed_choices, payoff):
            if depth < 0:
                a,b,c,v = step(payoff,5,1)
                output[tuple(reversed(reversed_choices))] = a+b-c+v[0]+fixed
                if len(output)%4096 == 0:
                    print(f"PROGRESS {len(output)}/{goal} stage-leaf payoff rows",flush=True)
                return
            p = AXES[depth]
            for k in ranges[depth]:
                branch(depth-1,reversed_choices+(k,),step(payoff,p,k))

        branch(len(AXES)-1,(),value)
        assert len(output) == goal
        return output

    return corners, fixed, rank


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


def vertices(levels):
    dim = len(levels)
    a = levels[-1]

    def unit(index):
        return tuple(int(j == index) for j in range(dim))

    constraints = [(tuple(-v for v in unit(j)),F(0)) for j in range(dim)]
    constraints += [(unit(0),F(1)), (unit(dim-1),F(3)**(1-a))]
    for j in range(dim-2):
        constraints.append((tuple(y-x for x,y in zip(unit(j),unit(j+1))),F(0)))
    for i,k in enumerate(levels[1:]):
        constraints.append((tuple(int(j >= i) for j in range(dim)), F(3)**(2-k)))
    points = set()
    for equalities in combinations(constraints,dim):
        point = equality_solution(equalities,dim)
        if point is not None and all(sum(x*y for x,y in zip(normal,point)) <= rhs
                                     for normal,rhs in constraints):
            points.add(point)
    assert points and (dim != 2 or len(points) == 4)
    return sorted(points)


def optimize(values,ranges):
    increments = {}
    for i, levels in enumerate(ranges):
        for level in levels[1:]:
            increments[i,level] = min(value-values[key[:i]+(level-1,)+key[i+1:]]
                                      for key,value in values.items() if key[i] == level)
    intercept = values[SATURATED] - sum(increments.values())
    min_slack = None
    slopes = list(increments.items())
    for key,value in values.items():
        slack = intercept+sum(delta for (i,k),delta in slopes if key[i]>=k)-value
        assert slack >= 0
        min_slack = slack if min_slack is None else min(slack,min_slack)

    payments = {}
    total = F(intercept,SCALE)
    for i,(p,levels) in enumerate(zip(AXES,ranges)):
        linear = tuple(F(increments[i,k],SCALE) for k in levels[1:])+(first_cap(p),)
        geometry = vertices(levels)
        best,point = max((sum(c*x for c,x in zip(linear,pt)),pt) for pt in geometry)
        payments[p] = {"linear": list(map(str,linear)), "vertex": list(map(str,point)),
                       "vertex_count":len(geometry), "payment": str(best)}
        total += best
    return total,intercept,payments,min_slack


def certify(stage_name, values, ranges, fixed, rank, directory):
    b,intercept,payments,min_slack=optimize(values,ranges)
    totals={key:b+cap for key,cap in PRICES.items()}
    rows={"".join(map(str,key)):value for key,value in values.items()}
    body=json.dumps(rows,sort_keys=True,separators=(",",":")).encode()
    checkpoint=directory/(stage_name+"-corners.json.gz")
    checkpoint.write_bytes(gzip.compress(body,compresslevel=6,mtime=0))
    summary={"stage":stage_name,"count":len(values),"range":ranges,"scale":SCALE,
             "fixed":fixed,"rank":rank,"intercept":intercept,"affine_min_slack":min_slack,
             "payments":payments,"ladder":str(b),"pair_totals":{k:str(v) for k,v in totals.items()},
             "margins":{k:str(1-v) for k,v in totals.items()},
             "checkpoint":checkpoint.name,"canonical_sha256":sha256(body).hexdigest(),
             "gzip_sha256":sha256(checkpoint.read_bytes()).hexdigest()}
    (directory/(stage_name+"-summary.json")).write_text(
        json.dumps(summary,sort_keys=True,indent=2)+"\n",encoding="utf-8")
    print("SUMMARY "+json.dumps(summary,sort_keys=True,separators=(",",":")),flush=True)
    print(f"STAGE {stage_name} B={float(b):.15f} "+
          " ".join(f"{k}={float(v):.15f}" for k,v in totals.items()),flush=True)
    return totals


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--output-dir",type=Path,default=Path("s12-checkpoints"))
    args=parser.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    started=perf_counter()
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}",flush=True)
    assert  first_cap(5)*first_cap(7)==F(2,35)
    assert  first_cap(5)*first_cap(11)==F(1,26)
    assert  first_cap(5)*first_cap(13)==F(176,5265)
    assert  first_cap(7)*first_cap(11)==F(45,1456)
    build,fixed,rank=prepare_corners(sieve())
    print("START stage1",flush=True)
    baseline=build(STAGE1)
    totals=certify("stage1",baseline,STAGE1,fixed,rank,args.output_dir)
    if totals["35+65"]>=1 and totals["35+77"]<1:
        print("START stage2 new p29 levels",flush=True)
        added=build(STAGE2_NEW)
        assert not baseline.keys() & added.keys()
        expanded=baseline|added
        assert len(expanded)==62208
        certify("stage2",expanded,STAGE2,fixed,rank,args.output_dir)
    print(f"FINISH {perf_counter()-started:.3f} s",flush=True)


if __name__=="__main__":
    main()
