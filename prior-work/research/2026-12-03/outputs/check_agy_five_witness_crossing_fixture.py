"""Exact CRT replay of the local crossing fixtures for AGY's seed."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import json

X=(113847, 72344, 247246, 230614, 205477)
DONOR=(7, 11, 13, 17, 19)
G=prod(DONOR)
Q=31
H=9


def crt(congruences):
    residue=0
    modulus=1
    for phase,d in congruences:
        if d==1:
            continue
        residue+=modulus*((phase-residue)*pow(modulus,-1,d)%d)
        modulus*=d
    return residue,modulus


def seed():
    rows=[(p,r) for p in DONOR for r in range(5)]
    uncovered=[x for x in range(G) if all(x%p>=5 for p in DONOR)]
    for d in range(2,G+1):
        if G%d or d in DONOR:
            continue
        for _ in range(5):
            if not uncovered:
                break
            count=Counter(x%d for x in uncovered)
            phase=min(count,key=lambda r:(-count[r],r))
            rows.append((d,phase))
            uncovered=[x for x in uncovered if x%d!=phase]
    hits=[0]*G
    for d,r in rows:
        for x in range(r,G,d):
            hits[x]+=1
    assert len(rows)==136 and not uncovered and hits.count(1)==41364
    return rows,hits


def fixture(name, donor_points, expected_capacity):
    data=json.loads((Path(__file__).with_name(name)).read_text(encoding='utf-8'))
    assert all(G%d==0 and H%a==0 and 0<=r<d and 0<=z<Q for d,a,r,z in data)
    rows=[crt(((r,d),(0,a),(z,Q))) for d,a,r,z in data]
    assert len({modulus for _,modulus in rows})==len(rows)==76
    full=[]
    for y in range(H):
        if all(any((crt(((x,G),(y,H),(z,Q)))[0]-residue)%modulus==0 for residue,modulus in rows)
               for x in donor_points for z in range(Q)):
            full.append(y)
    assert full==[0]
    divisors=[prod(ps) for n in range(len(DONOR)+1) for ps in combinations(DONOR,n)]
    capacity=sum(max(Counter(x%d for x in donor_points).values()) for d in divisors)
    assert capacity==expected_capacity and 2*capacity<len(donor_points)*Q
    crossings=sum(d>1 for d,a,r,z in data)
    assert crossings==73
    print('Private donor points:',len(donor_points),'distinct CRT rows:',len(rows),
          'crossings:',crossings,'fully repaired auxiliary residues:',full,'Haar mass:',F(len(full),H))


def two_prime_fixture(donor_points):
    inputs=((31,9,0,'agy-4199-all-private-crossing-fixture.json'),
            (37,15,1,'agy-4199-private-crossing-37-fixture.json'))
    rectangles=[]
    label_inventory=set()
    rows_by_prime=[]
    for q,h,centre,name in inputs:
        data=json.loads(Path(__file__).with_name(name).read_text(encoding='utf-8'))
        assert all(G%d==0 and h%a==0 and 0<=r<d and 0<=z<q for d,a,r,z in data)
        rows=[crt(((r,d),(centre%a,a),(z,q))) for d,a,r,z in data]
        labels={m for _,m in rows}
        assert len(labels)==len(rows) and not labels&label_inventory
        label_inventory.update(labels)
        rows_by_prime.append(len(rows))
        covered={}
        for x in donor_points:
            covered[x]={y for y in range(h) if all(
                any((crt(((x,G),(y,h),(z,q)))[0]-r)%d==0 for r,d in rows)
                for z in range(q))}
            assert covered[x]=={centre}
        rectangles.append((h,covered))
    # At fixed (x,y), if neither block covers its whole coordinate, CRT
    # combines one missed digit from each into a jointly missed tuple.
    all_private={y for y in range(45) if all(
        any(y%h in complete[x] for h,complete in rectangles) for x in donor_points)}
    assert rows_by_prime==[76,84] and len(label_inventory)==160
    assert all_private=={0,1,9,16,18,27,31,36}
    print('Two-prime fixture rows:',rows_by_prime,'Haar local rescue mass:',F(len(all_private),45))


def main():
    rows,hits=seed()
    private={r:[x for x in range(r,G,4199) if hits[x]==1] for d,r in rows if d==4199}
    assert [len(private[r]) for r in (474,961,3704,3868,3925)]==[2,2,1,1,2]
    full_x=tuple(x for group in private.values() for x in group)
    assert set(X)<=set(full_x) and all(x%7==6 for x in full_x)
    fixture('agy-five-witness-crossing-fixture.json', X, 70)
    fixture('agy-4199-all-private-crossing-fixture.json', full_x, 112)
    two_prime_fixture(full_x)

    divisors=[prod(ps) for n in range(len(DONOR)+1) for ps in combinations(DONOR,n)]
    # Four unit weights, scaled by four: for any donor divisor, a row
    # reaches only one residue block. Its auxiliary support hits at most k,
    # k and one centres for a=1,3,9, regardless of the chosen phases.
    weighted=sum(max(Counter(x%d for x in X[:4]).values()) for d in divisors)
    assert weighted==48
    assert all((2*k+1)*weighted < 4*k*Q for k in range(2,H+1))
    # Crossing-row lower bound at any one centre. Only d=1,7 can each
    # hit all eight private points by itself.
    assert [d for d in divisors if len(set(x%d for x in full_x))==1]==[1,7]
    at_least=3+2*(Q-6)
    assert at_least==53
    print('Crossing-row lower bound:',at_least,'and at most one centre can be repaired.')

    multiplicities=Counter(d for d,r in rows)
    peak={x for d,r in rows if multiplicities[d]==5 for x in range(r,G,d) if hits[x]==1}
    cap=sum(max(Counter(x%d for x in peak).values()) for d in divisors)
    assert len(peak)==41363 and cap==81442 and 15*cap<len(peak)*Q
    # A larger explicit fixture covers every donor point. For the first 24
    # digits use a single d=1 row, and on each remaining digit partition the
    # whole donor period by its residues at one prime.
    period=15525
    aux=[a for a in range(1,period+1) if period%a==0]
    full_rows=[(a,1,0,z) for z,a in enumerate(aux)]
    partitions=[7,7,7,11,11,13,17]
    assert len(aux)==24 and len(aux)+len(partitions)==Q
    used=Counter()
    for z,p in enumerate(partitions,len(aux)):
        for r in range(p):
            a=aux[used[p]]
            used[p]+=1
            full_rows.append((a,p,r,z))
    assert len({a*d*Q for a,d,_,_ in full_rows})==len(full_rows)
    for z in range(Q):
        candidates=[(d,r) for a,d,r,digit in full_rows if digit==z]
        d0=candidates[0][0]
        assert set(candidates)=={(d0,r) for r in range(d0)}
    print('All maximum-multiplicity private points:',len(peak),'need at least sixteen divisor slots;')
    print('Full donor fixture:',len(full_rows),'rows at auxiliary modulus',period)


if __name__=='__main__':
    main()
