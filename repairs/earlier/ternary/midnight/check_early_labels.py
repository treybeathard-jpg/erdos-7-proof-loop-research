"""Bound the matching on the deleted 9-cell and enumerate its possible heavy labels."""
import json
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "krishiv-packet/research/2026-12-03/outputs/check_s13_forward_interval.py"
BACKGROUND = ROOT / "private-colab-quad/same-fibre-prime-density.json"
SCALE = 10**18


def up(x):
    return F(-(-x.numerator*SCALE//x.denominator), SCALE)


def check():
    source_hash = sha256(SOURCE.read_bytes()).hexdigest()
    assert source_hash == "9a64ab9a19c3a7e78d2e019239357735b5bd33acad128a9a1148cd4e09578b70"
    bg_hash = sha256(BACKGROUND.read_bytes()).hexdigest()
    assert bg_hash == "48f7c359e685a8b314779c2053cb211b940d3c5cb68f59d7ce1e1bcb96c87e5f"
    s = runpy.run_path(str(SOURCE))
    costs = {p:s["first_cap"](p) for p in s["sieve"]()}
    order = sorted(costs, key=costs.get, reverse=True)
    a,b,c,d = [costs[p] for p in order[:4]]
    assert order[:4] == [5,7,11,13] and F(3,60000) < d and c < F(1,5)
    # AM-GM on every edge avoiding the four reserved primes. All unseen
    # primes have cap <3/60000, but may interleave with some known primes.
    # Use a sorted finite head whose weakest cap exceeds 3/60000.
    m = next(i for i,p in enumerate(order) if costs[p] <= F(3,60000))//2*2
    assert m>=4 and costs[order[m-1]]>F(3,60000)
    tail = sum(up(costs[p]**2/2) for p in order[m:]) + F(9,120000)
    common = tail + sum(up(costs[order[i]]*costs[order[i+1]]) for i in range(4,m,2))
    M0 = a*c+b*d+common
    M1 = a*b+c*d+common
    # The representative pair 5,7 of a non-35 label is allowed with reduced cap.
    assert a*b/5+c*d <= a*c+b*d and M1>M0
    bg = json.loads(BACKGROUND.read_bytes())
    B,T = F(bg["baseline"]),F(bg["savings_coefficient"])
    L = F(29,54)
    def required(ambient35,live35):
        return 18*(L*(1-B+T-M0)-T/2-5*M0/18-(M1-M0)*(live35+ambient35/2))
    W = required(F(1,9),F(1,9))
    W_wide35 = required(F(1,3),F(1,3))
    # Since both mass and positive edge caps are bounded, if every individual
    # label cap is at most epsilon, the first n primes touch at most n labels.
    # All remaining edges are accounted for by the tail square-sum prices.
    all_tail = F(9,120000)+sum(up(costs[p]**2/2) for p in order)
    options = []
    for n,p in enumerate(order[:250],1):
        all_tail -= up(costs[p]**2/2)
        if all_tail<W:
            options.append(((W-all_tail)/n,n,all_tail))
    eps,n,tail_price = max(options)
    assert n*eps+tail_price == W
    # For a finite cover W_actual is strictly larger than W: the geometric
    # lower bound L on lambda is strict, and 1-B+T-M0 > 0. Thus cap>eps.
    assert 1-B+T-M0 > 0 and W>0 and eps>F(3,60000)
    # Prove cap(d)^4*d^3 <= 1; above 60k use 3/p and 81 < p.
    assert all(costs[p]**4*p**3 <= 1 for p in order)
    # Check integer cutoff by fourth and third powers, avoiding fractional roots.
    den,num=eps.denominator,eps.numerator
    top=1
    while top**3*num**4 < den**4:
        top*=2
    lo=0
    while lo+1<top:
        mid=(lo+top)//2
        if mid**3*num**4 < den**4:
            lo=mid
        else:
            top=mid
    limit=lo
    # Sieve the exact caps of all odd 3-free mixed cofactors through the cutoff.
    smallest=list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if smallest[p]==p:
            for k in range(p*p,limit+1,p):
                if smallest[k]==k:
                    smallest[k]=p
    cases=[]
    for value in range(5,limit+1,2):
        if value%3==0:
            continue
        k=value
        factors=[]
        weight=F(1)
        while k>1:
            p=smallest[k]
            if p>60000:
                weight=F(0) # cap(d) <= cap(p) < eps, all other factors <= 1
                break
            factors.append(p)
            weight*=costs[p]
            k//=p
            while k%p==0:
                k//=p
                weight/=p
        if len(factors)>=2 and weight>eps:
            cases.append(value)
    assert 35 in cases
    return dict(source_sha256=source_hash,background_sha256=bg_hash,
                conditional_model="archived S13; disjoint 3/9; no shared-prime pair; no effective 27",
                finite_sorted_head=m,unrestricted_matching_cap=str(M1),without35_matching_cap=str(M0),
                deleted_cell_load_lower=str(W),deleted_cell_load_lower_decimal=float(W),
                lower_if_105_on_clean_digit=str(W_wide35),
                tail_price=str(tail_price),top_prime_count=n,individual_cap_threshold=str(eps),
                maximum_cofactor_to_sieve=limit,candidate_count=len(cases),
                largest_actual_candidate=max(cases),cofactors=cases)


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
