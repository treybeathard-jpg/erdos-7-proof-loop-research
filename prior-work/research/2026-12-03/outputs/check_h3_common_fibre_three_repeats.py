"""Exact finite H3 incidence and marginal certificate for three common-fibre repeats."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import isqrt
import json
import platform
from time import perf_counter

LIMIT=60000
SCALE=10**24
WITNESS=(13,13,9,9)
FROZEN = {'S13': {'B': '58307857305863286835576684949884945920829876231/64510248874430598864124500000000000000000000000', 'd': 44089340242448969908321, 'source': 'da5e3fcf99c27f58420339f09f6f17d6c415cf8c70d94d83bb1eead9f70412ce', 'payment': '1191374618302857210641753/21000000000000000000000000', 'point': ['2/3', '1/3'], 'payment_convention': 'relative_sat'}, 'S22': {'B': '6438905367115699963789015456977529862157806474172941426512052965904561/7152856638037853456295153328630949307189658701000000000000000000000000', 'd': 43285855210893193919496, 'source': '3a0356761fa81844038c59dcb6b83340fbe2f30baaa74d3d6c02e67356042b1c', 'payment': '43875041103177181559853/437500000000000000000000', 'point': ['2/3', '1/3'], 'payment_convention': 'absolute'}}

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



def check_layouts():
    powers=(3,9,27)
    profiles={}
    bound=tuple(F(sum(WITNESS[:k]),14) for k in range(1,5))
    census=0
    for phases in product(*(range(-1,m) for m in powers)):
        live=[t for t in range(27) if all(t%m!=a for m,a in zip(powers,phases))]
        L=len(live)
        sizes=sorted((sum(t%3==r for t in live) for r in range(3)),reverse=True)
        sizes=tuple(r for r in sizes if r)
        R=len(sizes)
        maxima=[max(sum(t%m==a for t in live) for a in range(m)) for m in powers]
        s1=F(sum(maxima),L)
        s2=F(sum(maxima[1:]),L)
        assert s1<=F(13,14) and s2<=F(2,7)
        assert R in (2,3) and L>= (14 if R==2 else 23)
        assert max(sizes)<=9
        top_one=F(max(sizes)+4,L)
        # At most two labels can have the larger full root as their onset cylinder.
        # Deeper onsets, of size at most 3, contribute at most 4 extra incidences.
        third=F(2*(sizes[0]+4)+(sizes[1]+4),L) if R==2 else 3*top_one
        total=2+F(8*R,L)
        assert all(actual<=ceiling for actual,ceiling in zip(
            (top_one,2*top_one,third,total),bound))
        profiles[(R,L,*sizes)]=profiles.get((R,L,*sizes),0)+1
        census+=1
    assert census==1120
    # Within each full root, ambient multiplicity is at most two.
    # For one cylinder the sum of |C|-1 is at most 8; for at least two
    # it is bounded by the 18 point incidences less at least two cylinders.
    assert max(9-1,2*9-2)//2==8
    return census,profiles


def check_comparisons(mixed):
    outputs={}
    c=F(3,14)
    assert first_cap(7)==c
    for schedule,row in FROZEN.items():
        d=F(row["d"],SCALE)
        assert 0<=d<=c
        before=max(d*q+c*e for q,e in ((F(0),F(0)),(F(1),F(0)),
                                       (F(2,3),F(1,3)),(F(0),F(1,3))))
        assert before==2*d/3+c/3
        archived=F(row["payment"])
        if row["payment_convention"]=="relative_sat":
            archived+=d
        assert archived==before and row["point"]==["2/3","1/3"]
        # Height-three: e<=2/7 and q+e<=13/14, using the same live set.
        after=max(d*q+c*e for q,e in ((F(0),F(0)),(F(13,14),F(0)),
                                      (F(9,14),F(2,7)),(F(0),F(2,7))))
        assert after==13*d/14+2*(c-d)/7
        seven=before-after
        assert seven==c/21+d/42 and seven>=F(1,98)
        five=F(1,42)
        total=F(row["B"])-five-seven+mixed
        robust=F(row["B"])-five-F(1,98)+mixed
        assert total<=robust<1
        outputs[schedule]={**row,"seven_old_payment":str(before),"seven_new_payment":str(after),
                           "seven_saving":str(seven),"five_saving":str(five),
                           "total":str(total),"margin":str(1-total),
                           "total_ignoring_extra_d_saving":str(robust)}
    return outputs


def main():
    started=perf_counter()
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}",flush=True)
    census,profiles=check_layouts()
    roster=qualifying_labels(F(45,1456))
    assert roster==[(35,F(2,35)),(55,F(1,26)),(65,F(176,5265)),(77,F(45,1456))]
    mixed=sum(n/ F(14)*cap for n,(_,cap) in zip(WITNESS,roster))
    assert mixed==F(119369,917280)
    comparisons=check_comparisons(mixed)
    result={"layouts":census,"profiles":[[list(p),n] for p,n in sorted(profiles.items())],
            "incidence_majorant":list(WITNESS),"incidence_denominator":14,
            "mixed_price":str(mixed),"roster":[[p,str(c)] for p,c in roster],
            "comparisons":comparisons}
    raw=json.dumps(result,sort_keys=True,separators=(",",":"))
    for schedule,row in comparisons.items():
        print(f"VERIFIED {schedule} total={float(F(row['total'])):.15f} "
              f"conservative={float(F(row['total_ignoring_extra_d_saving'])):.15f}",flush=True)
    print("SUMMARY "+raw,flush=True)
    print("CHECKPOINT "+sha256(raw.encode()).hexdigest(),flush=True)
    print(f"FINISH {perf_counter()-started:.3f} s",flush=True)


if __name__=="__main__":
    main()
