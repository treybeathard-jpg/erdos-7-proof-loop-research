"""Independent capped-factor comparison for coprime-six bare-only multiplicities."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from runpy import run_path
from sys import argv

PRIMARY=run_path(str(Path(__file__).resolve().with_name('check_odd_bare_prime_multiplicity.py')))
L=60_000
SCALE=10**25
D=9


def ceil(n,d):
    return -(-n//d)


def run(case):
    prime_list=PRIMARY['sieve'](L)
    def config(rank,p):
        if case=='all':
            groups=(2,3,3,3)
            a=groups[rank] if rank<4 else 2+(rank-2).bit_length()
            # The block k=1 has rank 4,5 and cap 4.
            den=Q(p-1-a)+Q(a-1,p)
            dt=Q(0) if p<11 else PRIMARY['threshold'](p)
        else:
            den=Q(p-1-(int(case) if p==5 else 3))
            dt=PRIMARY['threshold'](p)
        return den,dt
    stages=[(p,*config(i,p)) for i,p in enumerate(prime_list[2:])]
    limit=max(1+den*dt for p,den,dt in stages)
    reachable={1}
    for p in (2,3,5,7):
        expanded=set()
        for n in reachable:
            while n<limit:
                expanded.add(n)
                n*=p
        reachable=expanded
    states=sorted(reachable)
    ind={n:j for j,n in enumerate(states)}
    transitions=[[(i,ind[n*k]) for i,n in enumerate(states) if n*k<limit]
                 for k in range(1,D+1)]
    distribution=[SCALE]+[0]*(len(states)-1)
    finite=0
    expectation=third=SCALE
    for p,den,delta in stages:
        z=1+den*delta
        a,b=z.as_integer_ratio()
        lower_part=0
        for j,n in enumerate(states):
            if b*n>=a:
                break
            lower_part+=(a-b*n)*distribution[j]
        charge=Q(b*expectation-a*SCALE+lower_part,b)/(den*(1-delta))
        finite+=ceil(charge.numerator,charge.denominator)
        first=Q(p-1,p)/(den*(1-delta))
        law=[1-first]+[first*Q(p-1,p**(k-1)) for k in range(2,D)]
        # Move every omitted factor to the final capped value, an exact law.
        law.append(first/p**(D-2))
        assert sum(law)==1
        scale=lcm(*(w.denominator for w in law))
        accumulated=[0]*len(states)
        for w,moves in zip(law,transitions):
            coefficient=int(w*scale)
            for old,new in moves:
                accumulated[new]+=distribution[old]*coefficient
        distribution=[ceil(w,scale) for w in accumulated]
        mean_multiplier=1+first*Q(p,p-1)
        third_multiplier=1+first*Q(p*(7*p*p-2*p+1),(p-1)**3)
        expectation=ceil(expectation*mean_multiplier.numerator,mean_multiplier.denominator)
        third=ceil(third*third_multiplier.numerator,third_multiplier.denominator)

    # For case all the finite prime's zero-based rank i satisfies i<=p,
    # and the cap formula gives a<=4+floor(log2(p)). On every dyadic
    # band 2^m<=p<2^(m+1), m>=15: 100(4+m)<=2^m-1, by induction.
    assert 100*(4+15)<=2**15-1 and L>=2**15
    factor=Q(100,99) if case=='all' else Q(L,L-3)
    # Require 14*(p+1)^2 <= 15(p-1)^2/factor for every p>L.
    assert 14*(L+1)**2*factor<=15*(L-1)**2
    rank=len(prime_list)-1
    ell=8
    assert Q(11,4)**ell<rank
    coefficient=Q(32,27)*factor**3/(rank**2*ell**2*(2*ell-12))
    tail=ceil(third*coefficient.numerator,coefficient.denominator)
    result=Q(finite+tail,SCALE)
    assert result<1
    print(case,'upper',result,float(result),'finite',float(Q(finite,SCALE)),
          'tail',float(Q(tail,SCALE)),flush=True)

    if case=='all':
        p5,p7=(Q(p-1,p)/(den*(1-delta)) for p,den,delta in stages[:2])
        assert (p5,p7)==(Q(4,11),Q(6,23))
        assert all(Q(p-1,p)/(den*(1-delta))<=p7 for p,den,delta in stages[2:])
        assert Q(200,99*(L+1))<p7
        composite=max(p5*p7,p5/5,p7/7)
        assert composite==Q(24,253)
        one_repeated_composite=result+2*composite
        assert one_repeated_composite==Q(19381068740898074390039091,19765625000000000000000000)<1
        print("One repeated composite cofactor | Upper", one_repeated_composite,
              float(one_repeated_composite),flush=True)


if __name__=='__main__':
    for variant in (argv[1:] or ('all','1','2')):
        run(variant)

