"""Independent forward interval replay of the S13 LOW and SAT profiles."""
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as F
from itertools import combinations
from hashlib import sha256
import json
from math import isqrt, lcm
import multiprocessing
import os
import platform
from time import perf_counter

LIMIT = 60_000
SCALE = 10**24
CAP = 10
AXES = (7,11,13,17,19,23,29,31,37,41,43,47,53)
PAIR = F(87,910)
SCOUT_SOURCE_SHA = "cdd773d9df4885d6bccaba033ce03e295a3c1d5aed95bacbf54ae4286b47db43"
SCOUT_RECEIPT_SHA = "3a0356761fa81844038c59dcb6b83340fbe2f30baaa74d3d6c02e67356042b1c"
AGY = {'sat_hi': 493861067755728093824163, 'sat_lo': 493861067755506223399444, 'fixed_up': 360944420167193299482421, 'edge_lower': {'11': [18520380448412866261294, 23269195948029791838043], '13': [11615674750750011214733, 13998377263743742398474], '17': [6692369242761627016597, 7661400083356716574034], '19': [5548476992191922731104, 6249337243849879622725], '23': [3143167561738026609048, 3459642098856925254185], '29': [1842317895155177715036, 1984621070513177750302, 2144074126402180176201], '31': [1663872233306164272912, 1783146228532822690854, 1915722156312681907320], '37': [1160140485009109134014, 1228551717546740638909, 1303197897859976809238], '41': [795012171943232239328, 836937665525379550131, 882269428051253770159], '43': [735462387600603636522, 772301290741687490137, 811979155225769476430], '47': [616688613831769823276, 644761524510960331257, 674795985404708301992], '53': [446639068543069210590, 464525269213062059843, 483507834246332032630], '7': [44089340242324157173378]}}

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



def make_stage(p, retained_bare):
    _,higher,delta=settings(p)
    survivor=survive(p,retained_bare,higher)
    first=1/(p*survivor*(1-delta))
    denom=(p-1)*survivor
    hinge=1+denom*delta
    pay_scale=1/(denom*(1-delta))
    mean=1+first*F(p,p-1)
    third=1+first*F(p*(7*p*p-2*p+1),(p-1)**3)
    probability=[1-first]
    probability.extend(first*F(p-1,p**(k-1)) for k in range(2,CAP))
    probability.append(first/p**(CAP-2))
    assert sum(probability)==1 and min(probability)>=0
    common_denominator=lcm(*(q.denominator for q in probability))
    numerators=tuple(int(common_denominator*q) for q in probability)
    return hinge,pay_scale,mean,third,numerators,common_denominator


def smooth_indices(limit):
    states={1}
    for prime in (2,3,5,7):
        values=set()
        for n in states:
            while n<limit:
                values.add(n)
                n *= prime
        states=values
    return sorted(states)


def prepare():
    rows=[]
    primes=sieve()
    for p in primes:
        a=settings(p)[0]
        counts=range(1,a+1) if p in AXES else (a,)
        rows.append((p,{b:make_stage(p,b) for b in counts}))
    largest_cut=max(stage[0] for _,choices in rows for stage in choices.values())
    states=smooth_indices(largest_cut)
    assert len(states)==467 and len(primes)==6055
    index={n:i for i,n in enumerate(states)}
    # Products already outside the put support never reenter, since factors >=1.
    destinations=[tuple(index[k*n] for n in states if k*n<largest_cut)
                  for k in range(2,CAP+1)]
    steps=[]
    for p,choices in rows:
        new={}
        for a,(z,mult,g1,g3,law,den) in choices.items():
            zn,zd=z.as_integer_ratio()
            weights=tuple(zn-zd*n for n in states if zd*n<zn)
            mult=mult/zd
            new[a]=zn,zd,mult.numerator,mult.denominator,weights,g1,g3,law,den
        steps.append((p,settings(p)[0],new))
    terminal=F(32,27)*F(100,99)**3 / ((len(primes)+1)**2*64*4)
    assert F(11,4)**8 < len(primes)+1
    assert 100*(LIMIT.bit_length()-1)<=2**(LIMIT.bit_length()-1)
    assert 1400*(LIMIT+1)**2<1485*LIMIT**2
    fixed=ceil(SCALE*F(9,2*3**(LIMIT.bit_length()-3)))+ceil(SCALE*F(3,LIMIT))
    for p in primes:
        a,b,_=settings(p)
        bare=F(0) if p in AXES else F(3)**(1-a)
        fixed+=ceil(SCALE*first_cap(p)*(bare+F(3)**(1-b)/(p-1)))
    assert fixed==AGY["fixed_up"]
    return steps,destinations,len(states),terminal,fixed


REPLAY=None


def init_worker():
    global REPLAY
    if REPLAY is None:
        REPLAY=prepare()


def replay(profile):
    name,choice=profile
    chosen=dict(zip(AXES,choice))
    steps,destinations,n_states,terminal,_=REPLAY
    low=[SCALE]+[0]*(n_states-1)
    high=low.copy()
    mean_lo=mean_hi=third_lo=third_hi=SCALE
    pay_lo=pay_hi=0
    for p,saturated,choices in steps:
        zn,stage_denom,num,den,weights,g1,g3,law,normalizer=choices[chosen.get(p,saturated)]
        put_lo=sum(w*x for w,x in zip(weights,low))
        put_hi=sum(w*x for w,x in zip(weights,high))
        zd_term=zn*SCALE
        pay_lo+=max(0,((stage_denom*mean_lo-zd_term+put_lo)*num)//den)
        pay_hi+=max(0,-(-((stage_denom*mean_hi-zd_term+put_hi)*num)//den))
        # All coefficients are nonnegative, so each endpoint propagates separately.
        one=law[0]
        left=[one*x for x in low]
        right=[one*x for x in high]
        for coefficient,targets in zip(law[1:],destinations):
            for target,lower,upper in zip(targets,low,high):
                left[target]+=coefficient*lower
                right[target]+=coefficient*upper
        low=[v//normalizer for v in left]
        high=[-(-v//normalizer) for v in right]
        mean_lo=floor(mean_lo*g1)
        mean_hi=ceil(mean_hi*g1)
        third_lo=floor(third_lo*g3)
        third_hi=ceil(third_hi*g3)
    pay_lo+=floor(third_lo*terminal)
    pay_hi+=ceil(third_hi*terminal)
    assert pay_lo>=0 and pay_hi>=pay_lo
    return name,pay_lo,pay_hi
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



def main():
    started=perf_counter()
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}",flush=True)
    global REPLAY
    REPLAY=prepare()
    levels=tuple(settings(p)[0] for p in AXES)
    assert levels==(2,3,3,3,3,3,4,4,4,4,4,4,4)
    low=(1,)*len(AXES)
    profiles=[("LOW",low),("SAT",levels)]
    for i,(p,a) in enumerate(zip(AXES,levels)):
        profiles.extend((f"{p}:{k}",low[:i]+(k,)+low[i+1:]) for k in range(2,a+1))
    assert len(profiles)==34
    affinity=len(os.sched_getaffinity(0)) if hasattr(os,"sched_getaffinity") else (os.cpu_count() or 1)
    workers=min(4,affinity)
    context=multiprocessing.get_context("fork" if platform.system()=="Linux" else "spawn")
    print(f"START {len(profiles)} profiles with {workers} CPU worker processes",flush=True)
    result={}
    with ProcessPoolExecutor(max_workers=workers,mp_context=context,initializer=init_worker) as pool:
        for future in as_completed(pool.submit(replay,profile) for profile in profiles):
            name,lo,hi=future.result()
            result[name]=(lo,hi)
            print(f"PROFILE {name} {lo} {hi} progress {len(result)}/34",flush=True)
    sat_lo,sat_hi=result["SAT"]
    assert max(AGY["sat_lo"],sat_lo)<=min(AGY["sat_hi"],sat_hi)
    sat=F(sat_hi+REPLAY[-1],SCALE)
    bound=sat
    slopes={}
    for p,a in zip(AXES,levels):
        intervals=[]
        for k in range(2,a+1):
            prev_lo,prev_hi=result["LOW" if k==2 else f"{p}:{k-1}"]
            lo,hi=result[f"{p}:{k}"]
            intervals.append((lo-prev_hi,hi-prev_lo))
            assert lo-prev_hi>0 and AGY["edge_lower"][str(p)][k-2]<=hi-prev_lo
        points=vertices(tuple(range(1,a+1)))
        bare_excess_charge=first_cap(p)
        values=[]
        for point in points:
            q,e=point[:-1],point[-1]
            contribution=sum(F(interval[0],SCALE)*(probability-1)
                             for interval,probability in zip(intervals,q))
            values.append((contribution+bare_excess_charge*e,point))
        best,at=max(values)
        bound+=best
        slopes[str(p)]={"edges_scaled":intervals,"point":list(map(str,at)),
                         "payment_from_sat":str(best),"vertex_count":len(points)}
    total=bound+PAIR
    assert len(result)==34 and sum(len(x["edges_scaled"]) for x in slopes.values())==32
    assert total<1
    print(f"VERIFIED B={float(bound):.15f}, total={float(total):.15f}, margin={float(1-total):.15f}",flush=True)
    receipt={"scale":SCALE,"profiles_unfixed_scaled":result,"edges_and_vertices":slopes,
             "fixed_upper_scaled":REPLAY[-1],"sat_plus_fixed":str(sat),
             "ladder":str(bound),"pair":str(PAIR),"total":str(total),"margin":str(1-total),
             "scout_source_sha256":SCOUT_SOURCE_SHA,"scout_receipt_sha256":SCOUT_RECEIPT_SHA,
             "backward_checks":"SAT interval intersects; all 32 archived edge lower endpoints lie below forward upper endpoints",
             "runtimes":{"profile_workers":workers}}
    rendered=json.dumps(receipt,sort_keys=True,separators=(",",":"))
    print("SUMMARY "+rendered,flush=True)
    print("CHECKPOINT "+sha256(rendered.encode()).hexdigest(),flush=True)
    print(f"FINISH {perf_counter()-started:.3f} s",flush=True)


if __name__=="__main__":
    main()
