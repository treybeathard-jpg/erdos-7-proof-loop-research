"""Independent normalized X49 root-weighted certificate, with explicit 7^2 leaves."""
from fractions import Fraction
from itertools import product
import json
import numpy as np


def axis(p):
    square = p==7
    live=[x for x in range(49 if square else 11) if x%p and (not square or x!=1)]
    catalog=set()
    # After canonical relabeling of roots outside 0 and possibly 1,
    # there are at most 3 further named roots (3p,9p,77).
    for shallow,deep,pair in product(range(1,5 if square else 4),repeat=3):
        for t,z in product((1,2),(2,4,5,7,8)):
            sizes=[]
            pair_sizes=[]
            shallow_sizes=[]
            for y in range(9):
                live1=[x for x in live if y%3!=t or x%p!=shallow]
                live2=[x for x in live1 if y!=z or x%p!=deep]
                sizes.append(len(live2))
                pair_sizes.append(sum(x%p==pair for x in live2))
                shallow_sizes.append(len(live1))
            catalog.add((tuple(sizes),tuple(pair_sizes),tuple(shallow_sizes)))
    return np.array(sorted(catalog))


def exterior(s,q):
    cap=s+7*(q-1)
    ceilings=[]
    # A 49-row on an exterior 7-root meets at most q 11-values. A
    # 49-row outside the marked exterior 7-root meets only one column.
    # Single active 63: if it uses the exterior 7-root, its 7q points
    # gain at most one outside its strip from the 49-row. If it uses
    # another 7-root, it contributes at most seven points.
    for a,b,d,e in product(range(3),range(9),range(3),range(3)):
        counts=[]
        for y in range(9):
            if y%3==a or y==b or (y%3==d and y%3==e):
                m=cap
            elif y%3==d:
                m=min(cap,max(7*q+1,7+q))
            elif y%3==e:
                m=min(cap,s+q-1)
            else:
                m=q
            counts.append(m)
        ceilings.append(np.cumsum([0]+sorted(counts,reverse=True)))
    return np.array(ceilings).max(axis=0)


def run():
    seven=axis(7)[:,None,:,:]
    eleven=axis(11)[None,:,:,:]
    n=seven.shape[0]*eleven.shape[1]
    shapes=(seven.shape[0],eleven.shape[1],9)
    exterior_table=np.zeros((50,12,10),dtype=np.int64)
    for s,q in product(set(seven[:,:,2,:].flat),set(eleven[:,:,2,:].flat)):
        exterior_table[s,q]=exterior(s,q)
    outer=(1,7,49,11,77,539)
    levels=(1,3,9,27)
    divisors=[e*k for k in levels for e in outer]
    free=[i for i,d in enumerate(divisors) if d not in (1,3,7,9,11,21,27,33,49,63,77,99)]
    assert len(divisors)==len(set(divisors))==24 and len(free)==12
    v1=seven[:,:,0]*eleven[:,:,0]-seven[:,:,1]*eleven[:,:,1]
    W=np.stack([np.broadcast_to(x,shapes) for x in
                (v1,7*eleven[:,:,0],eleven[:,:,0],seven[:,:,0],7,1)],axis=2).reshape(n,6,9)
    profs=set()
    for b in range(27):
        if b%3==0 or b%9==1:
            continue
        live=[x for x in range(27) if x%3 and x%9!=1 and x!=b]
        profs.add(tuple(sum(x%9==z for x in live) for z in range(9)))
    best=(0,1); uniform=(0,1); count=0; below=0
    for T in sorted(profs):
        L=np.array(T)
        part=W*L
        rc=[]
        for g in (1,2):
            r=part[:,:,g::3].sum(axis=2)
            rc.append(np.concatenate((r,r,part[:,:,g::3].max(axis=2),
                (W*(L>0))[:,:,g::3].max(axis=2)),axis=1))
        for ig,g in enumerate((1,2)):
            u=exterior_table[seven[:,:,2,g],eleven[:,:,2,g],sum(T[g::3])].reshape(-1)
            best_n=np.zeros(n,np.int64); best_d=np.zeros(n,np.int64)
            for a,b in [(12,k) for k in range(4,37)]:
                left,right=a*rc[0],b*rc[1]
                c=np.maximum(left,right)
                c[:,:6]=left[:,:6]+right[:,:6]
                weight=(a,b)[ig]
                h=c[:,0]-weight*u-c[:,free].sum(axis=1)
                assert h.min()>0
                c[:,6]=np.maximum((left,right)[ig][:,6]-weight*u,(right,left)[ig][:,6])
                num=h+c[:,1:].sum(axis=1)
                improve=(best_d==0)|(num*best_d<best_n*h)
                best_n[improve]=num[improve];best_d[improve]=h[improve]
                if a==b:
                    i=np.argmax(num/h)
                    assert np.all(num*h[i]<=num[i]*h)
                    if num[i]*uniform[1]>h[i]*uniform[0]:
                        uniform=int(num[i]),int(h[i])
            i=np.argmax(best_n/best_d)
            assert np.all(best_n*best_d[i]<=best_n[i]*best_d)
            if best_n[i]*best[1]>best_d[i]*best[0]:
                best=int(best_n[i]),int(best_d[i])
            below+=int(np.count_nonzero(best_n*27661290617<best_d*86216787069))
            count+=n
    assert count==below==48750 and Fraction(*best)==Fraction(16069,5248)
    print(json.dumps(dict(ratio=str(Fraction(*best)),uniform=str(Fraction(*uniform)),
                          cases=count,below=below,axes=[len(profs),seven.shape[0],eleven.shape[1]]),
                     sort_keys=True))


if __name__=="__main__":
    run()
