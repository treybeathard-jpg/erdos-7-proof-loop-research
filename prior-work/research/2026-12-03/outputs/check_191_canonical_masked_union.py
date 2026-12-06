"""Exact canonical masked-union check of the bundled 191-row CRT fixture."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
from time import perf_counter
import json

import numpy as np

FIXTURE_SHA = "c1ab082debb3cb2ef542f152ea76a0ef15dbdd78da23703604cff33c369fbeea"
PRIMES = (5, 7, 11, 13, 17)
POWERS = (25, 7, 11, 13, 17)
CAPS = {5:(1,1), 7:(2,2), 11:(3,2), 13:(3,3), 17:(3,3)}
DELTAS = (F(0), F(0), F(1,9), F(2,11), F(1,5))


def split_modulus(modulus):
    ternary=1
    while modulus%3==0:
        ternary*=3
        modulus//=3
    return ternary,modulus


def pure_axis(d):
    for p in PRIMES:
        power=d
        while power%p==0:
            power//=p
        if power==1:
            return p,1 if d==p else 2
    return None


def project(rows,t):
    by_d=defaultdict(list)
    for modulus,residue in rows:
        m,d=split_modulus(modulus)
        if d>1 and t%m==residue%m:
            by_d[d].append((m,residue%d))
    pure,retained,discarded=[],[],[]
    for d,rows_at_d in sorted(by_d.items()):
        # Moduli at a fixed d have distinct ternary depths. Keeping the first
        # occurrence of each phase fixes both the order and all duplicate handling.
        phases=list(dict.fromkeys(a for _,a in sorted(rows_at_d)))
        axis=pure_axis(d)
        if axis:
            p,which=axis
            a=CAPS[p][which-1]
            pure.extend((d,r) for r in phases[:a])
        else:
            a=1
            retained.append((d,phases[0]))
        discarded.extend((d,r) for r in phases[a:])
    actual=[(d,a) for d,values in by_d.items() for _,a in values]
    return pure,retained,discarded,actual


def gcd_prime_powers(d):
    factors=[]
    for p in PRIMES:
        power=1
        while d%p==0:
            power*=p
            d//=p
        factors.append(power)
    assert d==1
    return factors


def survivor_axes(retained_pure):
    axes=[]
    for p,power in zip(PRIMES,POWERS):
        cuts=[(d,a) for d,a in retained_pure if pure_axis(d)[0]==p]
        allowed=[v for v in range(power) if all(v%d!=a for d,a in cuts)]
        assert allowed
        axes.append(np.array(allowed,dtype=np.int64))
    return axes


def row_mask(rows,axes):
    result=np.zeros(tuple(len(axis) for axis in axes),dtype=bool)
    for d,a in rows:
        factors=gcd_prime_powers(d)
        assert all(m==1 for m in factors[len(axes):])
        selections=[np.flatnonzero(axis%m==a%m) for m,axis in zip(factors,axes)]
        result[np.ix_(*selections)]=True
    return result


def rational_kernel(n,delta):
    weights=[]
    for count in range(n+1):
        alpha=F(count,n)
        post=max(F(0),alpha-delta)/(1-delta)
        hit=post/count if count else F(0)
        rest=(1-post)/(n-count) if count<n else F(0)
        assert hit>=0 and rest>=0 and count*hit+(n-count)*rest==1
        weights.append((hit,rest))
    denom=lcm(*(w.denominator for pair in weights for w in pair))
    hits=np.array([int(x*denom) for x,_ in weights],dtype=object)
    misses=np.array([int(y*denom) for _,y in weights],dtype=object)
    return denom,hits,misses


def leaf_certificate(rows,t,expected_holes):
    pure,retained,discarded,actual=project(rows,t)
    axes=survivor_axes(pure)
    shape=tuple(map(len,axes))
    stages=[]
    for i,p in enumerate(PRIMES):
        at_p=[(d,a) for d,a in retained
              if max(q for q,power in zip(PRIMES,gcd_prime_powers(d)) if power>1)==p]
        stages.append(row_mask(at_p,axes[:i+1]))
    assert not row_mask(pure,axes).any()
    d_mask=row_mask(discarded,axes)
    actual_mask=row_mask(actual,axes)
    assert int(np.count_nonzero(~actual_mask))==expected_holes

    pred=np.array(1,dtype=object)
    denominator=1
    immediate=[]
    for i,(stage,delta) in enumerate(zip(stages,DELTAS)):
        n=shape[i]
        den,hits,misses=rational_kernel(n,delta)
        count=stage.sum(axis=-1,dtype=np.int64)
        h=np.expand_dims(hits[count],-1)
        m=np.expand_dims(misses[count],-1)
        law=np.expand_dims(pred,-1)*np.where(stage,h,m)
        assert np.array_equal(law.sum(axis=-1),pred*den)
        denominator*=den
        assert int(law.sum())==denominator
        immediate.append(F(int(law[stage].sum()),denominator))
        pred=law

    # Measure the original masks under the completed, normalized law.
    retained_union=np.zeros(shape,dtype=bool)
    final_stages=[]
    for i,stage in enumerate(stages):
        broadcast=np.broadcast_to(stage.reshape(stage.shape+(1,)*(len(shape)-i-1)),shape)
        retained_union |= broadcast
        final_stages.append(F(int(pred[broadcast].sum()),denominator))
    assert immediate==final_stages
    assert np.array_equal(actual_mask,retained_union|d_mask)
    sum_stages=sum(final_stages)
    retained_mass=F(int(pred[retained_union].sum()),denominator)
    masked_discard=F(int(pred[d_mask & ~retained_union].sum()),denominator)
    holes=F(int(pred[~actual_mask].sum()),denominator)
    overlap=sum_stages-retained_mass
    j=sum_stages+masked_discard
    assert retained_mass+masked_discard+holes==1
    assert j==1-holes+overlap and overlap>=0
    quantities=dict(stage_sum=sum_stages,retained_union=retained_mass,
                    masked_discard=masked_discard,holes=holes,overlap=overlap,J=j)
    return dict(leaf=t,shape=shape,raw_holes=expected_holes,retained_pure=len(pure),
                retained_mixed=len(retained),discarded=len(discarded),
                marginal_stage_masses=list(map(str,immediate)),
                **{name:str(value) for name,value in quantities.items()})


def original_holes(rows,period):
    covered=bytearray(period)
    for modulus,residue in rows:
        count=(period-1-residue)//modulus+1
        covered[residue::modulus]=b"\1"*count
    holes=covered.count(0)
    return holes,[covered[t::27].count(0) for t in range(27)]


def main():
    parser=ArgumentParser()
    parser.add_argument("--fixture",type=Path,
                        default=Path(__file__).with_name("erdos7-191-row-fixture.json"))
    parser.add_argument("--receipt",type=Path)
    args=parser.parse_args()
    start=perf_counter()
    raw=args.fixture.read_bytes()
    assert sha256(raw).hexdigest()==FIXTURE_SHA
    fixture=json.loads(raw)
    rows=fixture["rows"]
    period=fixture["period"]
    assert len(rows)==191==len({m for m,_ in rows})
    assert all(m>1 and m%2==1 and 0<=a<m for m,a in rows)
    assert lcm(*(m for m,_ in rows))==period==11486475
    raw_holes,per_leaf=original_holes(rows,period)
    assert raw_holes==fixture["missing"]==655776 and sum(per_leaf)==raw_holes
    pure_ternary=[(m,a) for m,a in rows if split_modulus(m)[1]==1]
    live=[t for t in range(27) if all(t%m!=a for m,a in pure_ternary)]
    assert all(n==0 for t,n in enumerate(per_leaf) if t not in live)
    records=[]
    for t in live:
        r=leaf_certificate(rows,t,per_leaf[t])
        records.append(r)
        print(f"leaf={t:2d} shape={r['shape']} "
              f"holes={float(F(r['holes'])):.9f} overlap={float(F(r['overlap'])):.9f} "
              f"J={float(F(r['J'])):.9f}",flush=True)
    average={name:sum(F(r[name]) for r in records)/len(records)
             for name in ("J","holes","overlap","stage_sum","retained_union","masked_discard")}
    assert average["J"]==1-average["holes"]+average["overlap"]
    witness=dict(fixture_sha256=FIXTURE_SHA,period=period,rows=len(rows),raw_holes=raw_holes,
                 pure_ternary=pure_ternary,leaves=records,
                 averages={name:str(value) for name,value in average.items()},
                 J_ge_one=average["J"]>=1,J_minus_one=str(average["J"]-1))
    raw=json.dumps(witness,sort_keys=True,separators=(",",":")).encode()
    digest=sha256(raw).hexdigest()
    witness["canonical_result_sha256"]=digest
    if args.receipt is not None:
        args.receipt.write_text(json.dumps(witness,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print("exact J:",average["J"])
    print("exact holes:",average["holes"],"exact overlap:",average["overlap"])
    print("J-1:",average["J"]-1,f"({float(average['J']-1):.15f})")
    print("checkpoint:",digest)
    print(f"elapsed: {perf_counter()-start:.3f}s")


if __name__=="__main__":
    main()
