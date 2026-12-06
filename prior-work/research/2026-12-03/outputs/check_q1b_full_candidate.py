"""Exact whole-period replay for the physical fixed-parent stress candidate."""

from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache,reduce
from itertools import combinations
from math import gcd,lcm,prod
from operator import and_
from pathlib import Path
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
helper=run_path(str(HERE/'check_agy_five_witness_crossing_fixture.py'))
G=helper['G']
FULL=(1<<G)-1


def read(filename):
    return json.loads((HERE/filename).read_text(encoding='utf-8'))


@lru_cache(None)
def mask(d,r):
    assert G%d==0 and 0<=r<d
    return (FULL//((1<<d)-1))<<r


def core_rows(data):
    period=data['aux_period']
    seeds=set(helper['seed']()[0])
    used=[]
    free=[FULL]*period
    for a,b in data['aux']:
        assert period%a==0 and 0<=b<a
        used.append(a)
        for y in range(b,period,a): free[y]=0
    for a,b,d,r in data['nonfresh']:
        assert period%a==0 and 0<=b<a and (d,r) in seeds
        used.append(a*d)
        for y in range(b,period,a): free[y]&=~mask(d,r)
    return free,used


def packet(rows,q,centre,y):
    out=[0]*q
    for d,a,r,z in rows:
        if (y-centre)%a==0: out[z]|=mask(d,r)
    return tuple(out)


def weighted_product_bits(base,m1,m2):
    left=Counter(base&~bits for bits in m1)
    right=Counter(~bits for bits in m2)
    return sum((a&b).bit_count()*u*v for a,u in left.items() for b,v in right.items() if a)


def positions(bits):
    return (8*j+k for j,b in enumerate(bits.to_bytes((G+7)//8,'little'))
            for k in range(8) if b>>k&1)


def coarse_cell_cap(base,m31,m37,used31,used37,used_product):
    """Optimistic mass from all unused fresh labels on a fixed y mod 675.

    Units are expected raw donor/31-digit/37-digit incidences per auxiliary
    point, with any finer auxiliary coordinates uniform conditional on y.
    """
    q31_misses=bytearray([31])*G
    q37_misses=bytearray([37])*G
    for bits in m31:
        for x in positions(base&bits): q31_misses[x]-=1
    for bits in m37:
        for x in positions(base&bits): q37_misses[x]-=1
    live=[x for x in positions(base) if q31_misses[x] and q37_misses[x]]
    divs=[prod(t) for k in range(6) for t in combinations(helper['DONOR'],k)]
    aux=prod(F(e+1)+F(1,p-1) for p,e in ((3,3),(5,2),(23,0),(29,0)))
    total=F(0)
    for d in divs:
        z31=Counter();z37=Counter();mixed=Counter()
        for x in live:
            r=x%d
            z31[r]+=q37_misses[x]
            z37[r]+=q31_misses[x]
            mixed[r]+=1
        def available(rows):
            return sum(F(gcd(a,675),a) for a,divisor in rows if divisor==d)
        total+=max(z31.values())*(aux*F(31,30)-available(used31))
        total+=max(z37.values())*(aux*F(37,36)-available(used37))
        total+=max(mixed.values())*(aux*F(31*37,30*36)-available(used_product))
    return total


def main():
    core=read('agy-physical-candidate-core.json')
    q31=read('agy-4199-all-private-crossing-fixture.json')
    q37=read('agy-4199-private-crossing-37-fixture.json')
    product_patch=read('agy-4199-mixed-product-fixture.json')
    full_slice=read('agy-full-slice-179-q31.json')
    recursive=read('agy-recursive-parent-179.json')
    h=core['aux_period']
    m,c=product_patch['H'],product_patch['y']
    n,e=full_slice['H'],full_slice['y']
    R,P,Y=recursive['H'],recursive['parent'],recursive['y']
    assert (h,m,c,n,e,full_slice['q'])==(675,5175,6,10125,179,31)
    for rows,p,a in ((q31,31,9),(q37,37,15)):
        assert all(a%u==0 and G%d==0 and 0<=r<d and 0<=z<p for d,u,r,z in rows)
    assert all(m%a==0 and G%d==0 and 0<=r<d and 0<=j<31 and 0<=k<37
               for d,a,r,j,k in product_patch['rows'])
    new=full_slice['rows']
    assert all(n%a==0 and e%a==b and G%d==0 and 0<=r<d and 0<=z<31 for a,b,d,r,z in new)
    more=recursive['rows']
    assert (R,P,Y,recursive['q'])==(139725,46575,179,31) and R==3*P
    assert all(R%a==0 and 0<=b<a and G%d==0 and 0<=r<d and 0<=z<31 for a,b,d,r,z in more)
    assert len(more)==75 and sum(P%a==0 for a,b,d,r,z in more)==recursive['shared']==63
    assert all(any((Y+j*P)%a==b for j in range(3)) for a,b,d,r,z in more)

    base,labels=core_rows(core)
    labels.extend(31*a*d for d,a,r,j in q31)
    labels.extend(37*a*d for d,a,r,j in q37)
    labels.extend(31*37*a*d for d,a,r,j,k in product_patch['rows'])
    labels.extend(31*a*d for a,b,d,r,z in new)
    labels.extend(31*a*d for a,b,d,r,z in more)
    assert all(w>1 and w%2 for w in labels) and len(labels)==len(set(labels))==1141

    # The 179 class is open before the last patch and afterwards closed
    # for all donor points and both fresh coordinates, even without mixed rows.
    old31=packet(q31,31,0,e)
    old37=packet(q37,37,1,e)
    old_base=base[e%h]
    not_all37=~reduce(and_,old37)
    deficient=[old_base&~old31[z]&not_all37 for z in range(31)]
    assert sum(m.bit_count() for m in deficient)==441629
    live=reduce(int.__or__,deficient,0)
    points=[8*j+k for j,b in enumerate(live.to_bytes((G+7)//8,'little')) for k in range(8) if b>>k&1]
    used31={(a,d) for d,a,r,z in q31}
    supply=0
    for d in range(1,G+1):
        if G%d:
            continue
        available=sum(h%a==0 and (a,d) not in used31 for a in range(1,h+1))
        supply+=available*max(Counter(x%d for x in points).values())
    assert supply==348837
    extra=[0]*31
    for a,b,d,r,z in new: extra[z]|=mask(d,r)
    assert weighted_product_bits(old_base,old31,old37)>0
    assert weighted_product_bits(old_base,tuple(x|y for x,y in zip(old31,extra)),old37)==0

    def more_at_y(y):
        out=[0]*31
        for a,b,d,r,z in more:
            if y%a==b:
                out[z]|=mask(d,r)
        return out

    for j in range(3):
        y=Y+j*P
        old=packet(q31,31,0,y)
        other=packet(q37,37,1,y)
        # The new packet stands on its own, without the earlier fine repair
        # or the mixed product patch.
        assert weighted_product_bits(base[y%h],tuple(a|b for a,b in zip(old,more_at_y(y))),other)==0
        if j:
            assert (y-e)%n!=0
            previous=[0]*31
            for a,b,d,r,z in new:
                if y%a==b: previous[z]|=mask(d,r)
            product_active=defaultdict(int)
            for d,a,r,u,v in product_patch['rows']:
                if (y-c)%a==0: product_active[u,v]|=mask(d,r)
            b0=tuple(a|b for a,b in zip(old,previous))
            lost=sum((base[y%h]&~b0[u]&~other[v]&bits).bit_count() for (u,v),bits in product_active.items())
            assert weighted_product_bits(base[y%h],b0,other)>lost

    H=lcm(h,45,m,n,R)
    period=H*G*31*37
    coarse_patch=((81,17),(405,44),(2025,1529))
    assert all(H%a==0 and a not in labels for a,b in coarse_patch)
    assert all(sum(y%a==b for a,b in coarse_patch)==1 for y in range(179,H,h))
    assert set(a for a,b in core['aux'])=={a for a in range(2,h+1) if h%a==0}
    q31_masks={y:packet(q31,31,0,y) for y in range(45)}
    q37_masks={y:packet(q37,37,1,y) for y in range(45)}
    product_masks={}
    extra_masks={}
    more_masks={}
    more_index=[(a,next(j for j in range(3) if (Y+j*P)%a==b),d,r,z) for a,b,d,r,z in more]
    def profile(y):
        return base[y%h],y%45,gcd(y-c,m),gcd(y-e,n),tuple(gcd(y-Y-j*P,R) for j in range(3))

    def filled(y):
        return any(y%a==b for a,b in coarse_patch)

    groups=Counter(profile(y) for y in range(H) if base[y%h])
    gain_groups=Counter(profile(y) for y in range(H) if base[y%h] and filled(y))
    coarse=358
    survey=Counter((base[coarse],y%45,gcd(y-c,m),gcd(y-e,n),tuple(gcd(y-Y-j*P,R) for j in range(3)))
                   for y in range(coarse,H,h))
    survey_total=0
    coarse_open=0
    coarse_gain=0
    remaining={}
    totals=[0,0,0,0,0]
    for (before,y,g,k,children),multiplicity in groups.items():
        a0,a1=q31_masks[y],q37_masks[y]
        if g not in product_masks:
            tiles=defaultdict(int)
            for d,a,r,j,s in product_patch['rows']:
                if g%a==0: tiles[j,s]|=mask(d,r)
            product_masks[g]=tiles
        if k not in extra_masks:
            tiles=[0]*31
            for a,b,d,r,z in new:
                if k%a==0: tiles[z]|=mask(d,r)
            extra_masks[k]=tiles
        a2=tuple(b|t for b,t in zip(a0,extra_masks[k]))
        if children not in more_masks:
            tiles=[0]*31
            for a,j,d,r,z in more_index:
                if children[j]%a==0: tiles[z]|=mask(d,r)
            more_masks[children]=tiles
        a3=tuple(b|t for b,t in zip(a2,more_masks[children]))
        totals[0]+=multiplicity*before.bit_count()*31*37
        totals[1]+=multiplicity*weighted_product_bits(before,a0,a1)
        for j,left in enumerate((a0,a2,a3),2):
            lost=sum((before&~left[u]&~a1[v]&rows).bit_count() for (u,v),rows in product_masks[g].items())
            deficit=weighted_product_bits(before,left,a1)-lost
            totals[j]+=multiplicity*deficit
            if j==4:
                survey_total+=survey[before,y,g,k,children]*deficit
                remaining[before,y,g,k,children]=deficit
                coarse_gain+=gain_groups[before,y,g,k,children]*deficit
    assert H==698625 and period==259086115913625
    assert totals[:4]==[3*w for w in (4053385117995,3542722534995,3539737108770,3446301804629)]
    assert totals[4]==10285960966072
    old_open_cells=set()
    new_open_cells=set()
    for y in range(H):
        if not base[y%h] or not remaining[profile(y)]:
            continue
        old_open_cells.add(y%h)
        if y%h==179:
            coarse_open+=1
        if not filled(y):
            new_open_cells.add(y%h)
    assert F(coarse_open,H//h)==F(106,115)
    assert F(coarse_open,H//h)>F(2,3)
    assert 179 in (old_open_cells-new_open_cells)
    coarse_deficit=F(survey_total,H//h)
    relief=coarse_cell_cap(base[coarse],q31_masks[coarse%45],q37_masks[coarse%45],
                           [(a,d) for d,a,r,z in q31]+[(a,d) for a,b,d,r,z in new+more],
                           [(a,d) for d,a,r,z in q37],[(a,d) for d,a,r,j,k in product_patch['rows']])
    assert coarse_deficit==F(1659984018,23) and relief==F(299699808923063,4533760)
    assert coarse_deficit>relief
    print('Distinct actual labels:',len(labels),'period:',period,'compressed groups:',len(groups))
    for name,holes in zip(('core','31/37 packets','mixed product patch','full-slice repair','three-child repair'),totals):
        print(name,holes,F(holes,period),float(F(holes,period)))
    print('Exactly open before and closed after: auxiliary 179 mod 10125, all donor and fresh residues')
    print('Q31-only incidence capacity before mixed rows or fine repair:',supply,'<',441629)
    print('Closed all children of 179 mod 46575; two children were open even after previous repair')
    print('Coarse auxiliary 358 mod 675 frozen deficit and universal unused-label cap:',coarse_deficit,relief)
    print('Three shared auxiliary rows close additional original 675-cells:',sorted(old_open_cells-new_open_cells))
    print('Fully closed original cells before and after:',h-len(old_open_cells),h-len(new_open_cells))
    print('Coarse patch advance:',coarse_gain,'new holes',totals[4]-coarse_gain,
          F(totals[4]-coarse_gain,period),'distinct labels',len(labels)+len(coarse_patch))


if __name__=='__main__':
    main()
