"""Literal finite checks for affine congruence pullback and distinct label capacity."""

import itertools
import json
import math
from pathlib import Path
import platform
import sys


P = 17


def pullback(m, a, r):
    if m % P == 0:
        return None if (a-r) % P else (m//P, ((a-r)//P) % (m//P))
    return m, ((a-r)*pow(P, -1, m)) % m


def transformed(rows, r):
    reduced=set()
    for m,a in rows:
        image=pullback(m,a,r)
        if image is not None:
            reduced.add(image)
    return reduced


def lift_residue(m, b, r):
    return next(a for a in range(r,P*m,P) if a%m==b)


def capacity(rows, r, m):
    original={a%m for d,a in rows if d==m}
    novel={a%m for d,a in rows if d==P*m and a%P==r and a%m not in original}
    actual={b for d,b in transformed(rows,r) if d==m}
    assert len(actual)==len(original)+len(novel)
    return len(actual),len(novel)


def main():
    literal_checks=0
    for m in (11,13,17,17*11,121,143,289,4913,17**2*13):
        residues={0,1,m-1,-m-2,-1,m+2,m//2}
        for a,r in itertools.product(residues,range(P)):
            image=pullback(m,a,r)
            period=m//math.gcd(m,P)
            for k in range(-3,period+4):
                expected=(r+P*k-a)%m==0
                assert expected==(image is not None and k%image[0]==image[1])
                literal_checks+=1

    assert pullback(P,5,5)==(1,0) and pullback(P,5,6) is None
    m=11
    one_pair_four_digits={(m,a) for a in range(4)}
    one_pair_four_digits|={(P*m,lift_residue(m,4,r)) for r in range(4)}
    assert [r for r in range(P) if capacity(one_pair_four_digits,r,m)[0]>=5]==[0,1,2,3]
    duplicate={(m,a) for a in range(4)}|{(P*m,lift_residue(m,0,0))}
    assert capacity(duplicate,0,m)==(4,0)
    direct_one={(m,0)}|{(P*m,lift_residue(m,b,0)) for b in range(1,5)}
    assert capacity(direct_one,0,m)==(5,4)
    no_collision_with_three_squares={(P**2,a) for a in (0,17,34)}
    assert transformed(no_collision_with_three_squares,0)=={(P,0),(P,1),(P,2)}

    profiles=0
    for base in range(5):
        for a in itertools.product(range(5),repeat=5):
            if sum(a)>4:
                continue
            profiles+=1
            overflows=sum(base+k>=5 for k in a)
            assert overflows*(5-base)<=sum(a)
            assert overflows<=4//(5-base)

    suite={"system":platform.system(),"python":platform.python_version(),"literal_affine_cases":literal_checks,
           "finite_label_capacity_controls":profiles,"separate_digits_one_pair":4,
           "duplicate_lift_new_residues":0,"one_direct_row_four_new_on_one_digit":True,
           "live_digit_17_square_survivors":len(transformed(no_collision_with_three_squares,0))}
    Path(sys.argv[1]).write_text(json.dumps(suite,sort_keys=True,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(suite,sort_keys=True))


if __name__=="__main__":
    main()
