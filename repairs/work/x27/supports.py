"""Integer disjoint-support avoidance certificates and exhaustive eight-prime survivor lists."""
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt, prod
import json
import platform

RATIOS={"X27":(27027,21751,5967),"X49":(14553,12347,3745),"X81":(6237,5349,1658),
        "X189":(2079,891,287),"X297":(2079,81,26)}


def integer_table(atoms):
    n=len(atoms)
    nums=[1]*(1<<n)
    dens=[1]*(1<<n)
    Z=[1]*(1<<n)
    for mask in range(1,1<<n):
        v=mask&-mask
        num,den=atoms[v.bit_length()-1]
        rest=mask^v
        nums[mask]=nums[rest]*num
        dens[mask]=dens[rest]*den
        value=Z[rest]*den
        sub=rest
        while sub:
            value-=nums[sub|v]*Z[rest^sub]
            sub=(sub-1)&rest
        Z[mask]=value
    return Z,dens


def coefficients(n):
    # Signed counts of partitions of a specified labelled union of k coordinates
    # into disjoint blocks of size >=2. The block containing vertex 0 is unique.
    c=[1]
    for k in range(1,n+1):
        c.append(-sum(comb(k-1,j-1)*c[k-j] for j in range(2,k+1)))
    return c


def polynomial(atoms):
    elementary=[1]
    for n,d in atoms:
        elementary=[d*x+n*y for x,y in zip(elementary+[0],[0]+elementary)]
    return sum(x*y for x,y in zip(elementary,coefficients(len(atoms))))


def make_atoms(r,qs):
    return [(r.numerator-r.denominator,r.denominator)]+[(1,q-2) for q in qs]


def record(r,qs):
    a=make_atoms(r,qs)
    Z,D=integer_table(a)
    assert Z[-1]==polynomial(a)
    Q=[Fraction(n,d) for n,d in zip(Z,D)]
    return dict(primes=qs,subsets=len(Z),positive_subsets=sum(x>0 for x in Z),
                full=str(Q[-1]),minimum=str(min(Q)),all_positive=min(Z)>0)


def allowed(M,stop):
    return [p for p in range(13,stop+1) if M%p and all(p%i for i in range(2,isqrt(p)+1))]


def candidates(M,r,k):
    first=allowed(M,100)[:k-1]
    a=make_atoms(r,first)
    base=polynomial(a)
    # After multiplying by (q-2), the full polynomial is (q-2)*base + slope.
    slope=polynomial(a+[(1,1)])-base
    assert base>0 and slope<0
    assert record(r,first)["all_positive"]
    greatest=2+(-slope)//base
    primes=allowed(M,greatest)
    survivors=[]
    def visit(prefix,start):
        need=k-len(prefix)
        if need==0:
            survivors.append(prefix)
            return
        for i in range(start,len(primes)-need+1):
            smallest=prefix+primes[i:i+need]
            # Every proper coordinate subset passes: those retaining the old
            # coordinate are bounded by the (k-1)-prime test, and the fresh-only
            # subset is separately verified on the smallest k allowed primes.
            if polynomial(make_atoms(r,smallest))>0:
                break
            visit(prefix+[primes[i]],i+1)
    all_fresh=[(1,p-2) for p in allowed(M,100)[:k]]
    assert min(integer_table(all_fresh)[0])>0
    visit([],0)
    # Direct enumeration on the smallest ten legal primes checks the ordered search.
    first10=allowed(M,100)[:10]
    assert [list(z) for z in combinations(first10,k) if polynomial(make_atoms(r,z))<=0]==[
        s for s in survivors if s[-1]<=first10[-1]]
    return dict(k=k,largest_prime_ceiling=greatest,survivors=survivors,count=len(survivors))


if __name__=="__main__":
    assert integer_table([])[0]==[1]
    for n in range(1,7):
        a=[(j+1,2*j+3) for j in range(n)]
        Z,D=integer_table(a)
        for mask in range(1<<n):
            assert Z[mask]==polynomial([t for j,t in enumerate(a) if mask>>j&1])
        assert integer_table(a[::-1])[0][-1]==Z[-1]
    out={}
    for name,(M,n,d) in RATIOS.items():
        r=Fraction(n,d)
        primes=allowed(M,100)
        rows={k:record(r,primes[:k]) for k in (6,7,8,9)}
        assert rows[7]["all_positive"]
        listing=candidates(M,r,8)
        out[name]=dict(ratio=str(r),bounds=rows,eight=listing)
    print("RUNTIME",platform.system(),platform.python_version())
    print("RESULT",json.dumps(out,sort_keys=True))
