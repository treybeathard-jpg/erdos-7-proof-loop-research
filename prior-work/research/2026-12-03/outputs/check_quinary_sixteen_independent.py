"""Independent adversarial allocation check for the 16-pair lower bound."""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm, prod

LOSS = F(7934318052793254846484777,9000000000000000000000000)
GAP = 1-LOSS
CYLINDER = F(20,2079)
SMALL = (1,3,9)
MAX_ROWS = 15


def base_compare():
    limit=100000
    unit=10**23
    sieve=bytearray([1])*(limit+1)
    sieve[0:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((limit-p*p)//p+1)
    all_primes=[p for p in range(limit+1) if sieve[p]]
    primes=[p for p in all_primes if p>=11]
    put_limit=F(3*(primes[-1]-1),10)
    values=set(range(1,21))
    for d in (2,3,5,7):
        more=set()
        for n in values:
            while n < put_limit:
                more.add(n)
                n*=d
        values=more
    values=sorted(values)
    index={n:i for i,n in enumerate(values)}
    maps=[[index[d*n] for n in values if d*n<put_limit] for d in range(2,9)]
    state=[F(0)]*len(values)
    atoms3=[F(1,3)]+[F(4,3**d) for d in range(2,21)]
    atoms3[-1]+=1-sum(atoms3)
    for d,m in enumerate(atoms3,1):
        state[index[d]]+=F(2,3)*m
        state[index[2*d]]+=F(1,3)*m

    def ceil(a,b):
        return -(-a//b)

    masses=[ceil(unit*f.numerator,f.denominator) for f in state]
    mean=ceil(8*unit,3)
    cube=ceil(155*unit,3)
    accrued=0
    for p in primes:
        cut=3*(p-1)
        put=0
        for n,m in zip(values,masses):
            if 10*n>=cut:
                break
            put+=(cut-10*n)*m
        accrued+=ceil(10*mean-cut*unit+put,7*(p-1))
        first=F(10,7*p)
        probs=[1-first]+[first*F(p-1,p**(d-1)) for d in range(2,9)]
        probs[-1]+=1-sum(probs)
        den=lcm(*(f.denominator for f in probs))
        coeff=[int(den*f) for f in probs]
        nxt=[m*coeff[0] for m in masses]
        for f,to in zip(coeff[1:],maps):
            for m,i in zip(masses,to):
                nxt[i]+=m*f
        masses=[ceil(m,den) for m in nxt]
        mu=1+F(10,7*(p-1))
        moment=1+F(10*(7*p*p-2*p+1),7*(p-1)**3)
        mean=ceil(mean*mu.numerator,mu.denominator)
        cube=ceil(cube*moment.numerator,moment.denominator)
    b=len(all_primes)-1
    ell=9
    assert 11**ell<b*4**ell
    assert 10*(7*(limit+1)**2-2*(limit+1)+1)<77*limit**2
    tail=F(4000,1701)/(b*b*ell**2*(2*ell-11+3))
    return F(1,9)+F(accrued+ceil(cube*tail.numerator,tail.denominator),unit)


def cap(d):
    n = d
    factor = F(1,3*d)
    for p in range(3,d+1,2):
        if n % p == 0:
            factor *= 2 if p == 3 else F(10,7)
            while n % p == 0:
                n //= p
        if n == 1:
            break
    return factor


def profiles(lo, remaining, slots):
    if slots == 0:
        yield ()
    else:
        for n in range(lo, remaining//slots+1):
            for tail in profiles(n,remaining-n,slots-1):
                yield n,*tail


outside = sorted(((cap(d),d) for d in range(1,4097) if gcd(d,70)==1 and d not in SMALL),reverse=True)
assert F(10,7)**4 < 11
# For d>4096, w(d) <= (2/3) d^(-3/4) <= 1/768.
assert outside[MAX_ROWS-1][0] > F(1,768)
top = [sum(w for w,_ in outside[:n]) for n in range(MAX_ROWS+1)]
small_cap = [cap(d) for d in SMALL]


def named_allocations(shape, required, intersect_singleton):
    # Assign named small labels injectively to row slots, or omit them.
    for where in product(range(-1,5),repeat=len(SMALL)):
        named = [[j for j,i in enumerate(where) if i==g] for g in range(5)]
        if any(len(labels)>n for labels,n in zip(named,shape)):
            continue
        unlabelled = [n-len(labels) for labels,n in zip(named,shape)]
        loads = [sum(small_cap[j] for j in labels) for labels in named]
        # Every set of children needs enough total conditional capacity,
        # with the strongest remaining labels used at most once in that set.
        for mask in range(1,32):
            groups = [g for g in range(5) if mask >> g & 1]
            available = sum(loads[g] for g in groups)+top[sum(unlabelled[g] for g in groups)]
            if available < len(groups)*required:
                break
        else:
            if intersect_singleton and where[1]>=0 and shape[where[1]] == 1:
                # Intersect with the 3-cofactor singleton; any other label
                # outside SMALL has cap at most 20/693 after intersection.
                if any(not named[g] and shape[g]*F(20,693)<required for g in range(5)):
                    continue
            yield where


def allocation_feasible(shape, required, intersect_singleton):
    return any(True for _ in named_allocations(shape,required,intersect_singleton))


def verify():
    base = base_compare()
    assert base == F(793430891683428216502171,900000000000000000000000)
    assert base < LOSS
    print('Independent capped base upper:',base,float(base))
    shapes = list(profiles(1,MAX_ROWS,5))
    assert len(set(shapes))==len(shapes)
    assert all(sum(x)<=MAX_ROWS and len(x)==5 for x in shapes)
    survivors={shape:set(named_allocations(shape,GAP,True)) for shape in shapes
               if allocation_feasible(shape,GAP,True)}
    assert survivors == {(1,1,3,5,5):{(0,1,2),(1,0,2)},
                         (1,2,3,4,5):{(0,1,2)}}

    # Every outsider below the cutoff appears here. Intersections with an
    # additional cylinder never increase a label's original cap, so no
    # d>4096 enters any verified top list above 1/768.
    intersect3=sorted((cap(lcm(3,d)) for _,d in outside),reverse=True)
    assert intersect3[9]>F(1,768)
    assert sum(intersect3[:10]) == F(129998878,602350749)
    assert sum(intersect3[:10]) < 2*GAP
    cap_3_total=sum(intersect3[:9])
    limit=GAP-cap_3_total/2
    assert limit > F(1,768)
    exceptional=[d for w,d in outside if w>=limit]
    assert sorted(exceptional)==[11,13,17,19,23,27,33,39,51]
    worst=F(0)
    for d in exceptional:
        limits=sorted((min(w,cap(lcm(3,e))+cap(lcm(d,e))) for w,e in outside if e!=d),reverse=True)
        assert limits[8]>F(1,768)
        worst=max(worst,sum(limits[:9]))
    assert worst<2*GAP

    cases=0
    # Fifteen rows allow three full parents only with exactly five rows each.
    assert 3*5 == MAX_ROWS and 3*CYLINDER < GAP
    for first in shapes:
        for second in shapes:
            if sum(first)>sum(second) or sum(first)+sum(second)>MAX_ROWS:
                continue
            if (prod(first)+prod(second))*CYLINDER < GAP:
                continue
            cases+=1
            assert not allocation_feasible(second,GAP-prod(first)*CYLINDER,False), (first,second)
    print('Single-parent shapes excluded:',len(shapes),'after intersection tests')
    print('Two-parent shapes tested after witness-count filtering:',cases)
    print('Largest retained sum of nine double-row intersection caps:',worst,float(worst))
    print('Gap:',GAP,'top outsider labels and caps:',outside[:8])


if __name__=='__main__':
    verify()
