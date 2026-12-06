"""Two exact closing tests. Python 3.11+, standard library. Prints a JSON receipt."""
from fractions import Fraction as F
from math import prod, isqrt
from pathlib import Path
from runpy import run_path
from itertools import combinations
import json

here = Path(__file__).resolve().parent
table = run_path(str(here/"repairs/work/x27/supports.py"))

def prime(n):
    return n >= 2 and all(n % d for d in range(2,isqrt(n)+1))

def eleven():
    # 6070/2141 is the archived maximum for the particular X81 strip model.
    fixed = [13,17,19,23,29,31,37,41,43,47]
    atoms = table["make_atoms"](F(6070,2141),fixed)
    old,_ = table["integer_table"](atoms)
    at_one,_ = table["integer_table"](atoms+[(1,1)])
    count = len(old)
    assert count == 2048 and min(old)>0
    # With the new atom 1/(q-2), each new numerator is affine in q-2.
    slopes = [at_one[i+count]-n for i,n in enumerate(old)]
    cuts = [2-F(b,n) for b,n in zip(slopes,old)]
    cut = max(cuts)
    binding = cuts.index(cut)
    q = max(53,cut.numerator//cut.denominator+1)
    while not prime(q):
        q+=1
    smaller=q-1
    while not prime(smaller):
        smaller-=1
    checks = {}
    for last in sorted({53,smaller,q}):
        assert last > fixed[-1]
        num,den = table["integer_table"](atoms+[(1,last-2)])
        assert num[:count]==old
        for i,n in enumerate(old):
            assert num[i+count]==n*(last-2)+slopes[i]
        independent = table["polynomial"](atoms+[(1,last-2)])
        assert independent==num[-1]
        checks[str(last)] = {"positive_subsets":sum(n>0 for n in num),
                             "subset_count":len(num),"full_value":str(F(num[-1],den[-1]))}
    assert checks[str(q)]["positive_subsets"]==4096
    assert checks[str(smaller)]["positive_subsets"]<4096
    return {"fixed_primes":fixed,"old_ratio":"6070/2141","strict_q_boundary":str(cut),
            "binding_mask":binding,"first_passing_prime":q,"previous_prime":smaller,"checks":checks}

def structural_control():
    primes=[7,11,13,17,19,23,29,31]
    d=prod(primes)
    mods=[3,5,9,15,343,289,d,3*d]
    assert len(set(mods))==len(mods) and all(m>1 and m%2 for m in mods)
    assert all(all(m%k for m in mods) for k in (25,27,121,169))
    assert all(any(m%k==0 for m in mods) for k in (343,289))
    assert all(d%(p*p)!=0 for p in primes)
    # d and 3d give a complete unit-exponent graph on these eight primes.
    edges=set(combinations(primes,2))
    covers=[a for k in range(len(primes)+1) for a in combinations(primes,k)
            if all(p in a or q in a for p,q in edges)]
    reciprocal=min(sum((F(1,p-2) for p in a),F(0)) for a in covers)
    mass=sum((F(1,m) for m in mods),F(0))
    assert min(map(len,covers))==7 and reciprocal>F(3,1000) and mass<1
    return {"moduli":mods,"squarefree_cofactor":d,"minimum_vertex_cover":7,
            "minimum_hit_weight":str(reciprocal),"total_density_upper":str(mass)}

if __name__=="__main__":
    print(json.dumps({"scope":"fixed X81 model and separate noncover control",
                      "eleven":eleven(),"structural_control":structural_control()},indent=2))
