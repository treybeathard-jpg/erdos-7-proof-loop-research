"""Exact roster verification on the frozen all-height occupancy ladder."""
from fractions import Fraction as F
import json
from math import isqrt
import platform

LIMIT = 60_000
B_LADDER = F(30085200326468407090413838806007, 32855495400000000000000000000000)
EARLY = dict(zip(
    (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97),
    (1,2,3,3,5,7,7,7,11,11,11,15,15,15,15,15,17,23,23,23,23),
))


def primes_up_to(limit):
    flags = bytearray(b"\1") * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((limit-p*p)//p+1)
    return [p for p in range(5, limit+1) if flags[p]]


def first_cap(p):
    if p == 5:
        bare, higher = 1, 1
    elif p == 7:
        bare, higher = 2, 2
    elif p == 11:
        bare, higher = 3, 2
    elif p <= 151:
        bare, higher = 3+sum(p>k for k in (23,61,113)), 3
    else:
        bare, higher = p.bit_length()-2, 1

    if p < 11:
        delta = F(0)
    elif p <= 97:
        delta = F(EARLY[p],p-2)
    else:
        delta = F(31,100) if p <= 3000 else F(89,200)
    survivor = 1-F(bare,p)-F(higher,p*(p-1))
    return 1/(p*survivor*(1-delta))


def qualifying_labels(threshold):
    # For p>60000, put k=floor(log_2(p)). The dyadic induction
    # k-1 <= 2^k/10 starts at k=15, so bare/p<=1/10.
    # The higher term is <1/10, hence survival>4/5 and cap<3/p.
    assert 14*10 <= 2**15 and F(4,5)*F(111,200)>F(1,3)
    assert F(3,LIMIT)<threshold
    factors = [(p,first_cap(p)) for p in primes_up_to(LIMIT)]
    assert all(0<c<1 for _,c in factors)
    factors = [(p,c) for p,c in factors if c>=threshold]
    found = {}

    def visit(start, label, cap, prime_count):
        if prime_count>=2:
            assert label not in found
            found[label]=cap
        for index in range(start,len(factors)):
            p,c=factors[index]
            power, next_cap=p,cap*c
            while next_cap>=threshold:
                visit(index+1,label*power,next_cap,prime_count+1)
                power *= p
                next_cap /= p

    visit(0,1,F(1),0)
    return sorted(found.items(),key=lambda item:(-item[1],item[0]))


def main():
    floor=1-B_LADDER
    partner_min=floor-F(2,35)
    roster=qualifying_labels(partner_min)
    assert roster==[(35,F(2,35)),(55,F(1,26)),(65,F(176,5265)),(77,F(45,1456))]
    c35,c55,c65=(item[1] for item in roster[:3])
    charges = {
        "without_35": c55+c65,
        "without_3": F(3,5)*(c35+c55),
        "without_live_distinct_level_zero_one_pair": c35+c55/3,
        "different_live_root_digits": c35+F(2,3)*c55,
    }
    assert all(charge<floor for charge in charges.values())
    result = {"backend": f"{platform.system()} {platform.machine()} Python {platform.python_version()}",
              "ladder": str(B_LADDER), "required": str(floor), "partner_threshold": str(partner_min),
              "roster": [(d,str(c)) for d,c in roster],
              "charges": {k:str(v) for k,v in charges.items()},
              "margins": {k:str(floor-v) for k,v in charges.items()}}
    print("HOSTED_RESULT "+json.dumps(result,sort_keys=True),flush=True)


if __name__=="__main__":
    main()
