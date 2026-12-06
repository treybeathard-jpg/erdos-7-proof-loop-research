"""Exact anchor sweep for powers through the second ternary digit on the 7,11 axes."""
from fractions import Fraction
from itertools import product
from math import prod
import json
import platform
import numpy as np


def orbit(p, power, T):
    # Ordered role list: root for 3p, root for 77, root for 9p.
    # 0 was deleted by old pure p. In the p^2 case root 1 is distinguished.
    reps=[]
    def visit(labels,highest):
        if len(labels)==3:
            reps.append(labels)
        else:
            for r in range(1,highest+2):
                visit(labels+[r],max(r,highest))
    visit([],int(power==2))
    live=[x for x in range(p**power) if x%p and (power==1 or x!=1)]
    orbits={}
    for (shallow,pair,deep),t,z in product(reps,(1,2),(2,4,5,7,8)):
        counts=[]
        hits=[]
        for y in T:
            free=[x for x in live if (y%3!=t or x%p!=shallow) and (y%9!=z or x%p!=deep)]
            counts.append(len(free))
            hits.append(sum(x%p==pair for x in free))
        deleted=tuple(1+int(y%3==t) for y in T)
        orbits[(tuple(counts),tuple(hits),deleted)]=(shallow,pair,deep,t,z)
    return list(orbits)


def scan(a,b,U_values,envelopes=None):
    n=3**a
    M=n*7**b*11
    T=list(range(9))
    ors7=orbit(7,b,T)
    ors11=orbit(11,1,T)
    # Treat each prime-power level as a separate row and keep its old classes disjoint.
    # Representative leaf 1 at depth 2 is disjoint from the removed root 0.
    states={(tuple(x for x in range(n) if x%3 and x%9!=1))}
    for j in range(3,a+1):
        states={tuple(x for x in live if x%3**j!=r) for live in states
                for r in set(x%3**j for x in live) if sum(x%3**j==r for x in live)==n//3**j}
    # Other anchored rows only inspect the ternary coordinate modulo nine.
    # Each deeper fibre's largest survivor count may therefore be taken separately per mod-9 cell.
    profiles=set()
    for live in states:
        p=tuple(tuple(sum(x%9==z for x in live) if j<=2 else
                  max(sum(x%3**j==r for x in live) for r in range(z,3**j,9))
                  for z in T) for j in range(2,a+1))
        profiles.add(p)
    outer=[(i,j) for i in range(b+1) for j in range(2)]
    ds=[3**k*7**i*11**j for k in range(a+1) for i,j in outer]
    anchors={3**k for k in range(1,a+1)}|{7**k for k in range(1,b+1)}|{11,21,33,63,77,99}
    assert anchors<=set(ds)
    free_ids=[i for i,d in enumerate(ds) if d!=1 and d not in anchors]
    peaks={name:(0,1) for name in U_values}
    min_h={name:M for name in U_values}
    worstB=0
    o7,o11=map(np.asarray,(ors7,ors11))
    for start in range(0,len(o7),10):
        seven=o7[start:start+10,None,:,:]
        eleven=o11[None,:,:,:]
        shape=(len(seven),len(o11),9)
        W=[]
        for i,j in outer:
            left=seven[:,:,0,:] if i==0 else 7**(b-i)
            right=eleven[:,:,0,:] if j==0 else 1
            v=np.broadcast_to(left*right,shape)
            if i==0 and j==0:
                v=v-seven[:,:,1,:]*eleven[:,:,1,:]
            W.append(v)
        w=np.stack(W,axis=2).reshape(-1,len(outer),9)
        for profile in profiles:
            weighted=w*np.array(profile[0])
            levels=[weighted.sum(axis=2),weighted.reshape(-1,len(outer),3,3).sum(axis=2).max(axis=2)]
            levels.extend((w*np.array(counts)).max(axis=2) for counts in profile)
            c=np.concatenate(levels,axis=1)
            B=M-c[:,0]+c[:,free_ids].sum(axis=1)
            worstB=max(worstB,int(B.max()))
            for name,U in U_values.items():
                if envelopes is None:
                    h=M-U-B
                else:
                    tab=envelopes[name]
                    u=np.maximum.reduce([tab[seven[:,:,2,g],eleven[:,:,2,g],sum(profile[0][g::3])]
                                         for g in (1,2)]).reshape(-1)
                    assert np.all(u<=U)
                    h=M-u-B
                assert np.min(h)>0
                min_h[name]=min(min_h[name],int(h.min()))
                cost=np.minimum(c,h[:,None]).sum(axis=1)
                # Bound sizes make double safe for screening, but the actual
                # maximizing choice and every comparison are certified by integers.
                ii=np.argmax(cost/h)
                numerator,denominator=int(cost[ii]),int(h[ii])
                assert np.all(cost*denominator<=h*numerator)
                oldnum,oldden=peaks[name]
                if numerator*oldden>oldnum*denominator:
                    peaks[name]=(numerator,denominator)
    out={}
    for name,(num,den) in peaks.items():
        ratio=Fraction(num,den)
        primes=[13,17,19,23,29,31,37,41]
        bounds=[]
        for k in (6,7,8):
            xs=[Fraction(1,p-2) for p in primes[:k]]
            bounds.append(str(ratio*(prod(1+x for x in xs)-1)-sum(xs)))
        out[name]=dict(B=worstB,h=min_h[name],ratio=str(ratio),
            bounds_6_7_8=bounds,states=len(profiles)*len(ors7)*len(ors11))
    return out


if __name__=="__main__":
    results={}
    for a,b,us in [(3,1,{"X189":130,"X297":126,"X189-live":115,"X297-live":111}),
                   (3,2,{"X49":855,"X49-live":748}),(4,1,{"X81":374,"X81-live":330})]:
        results.update(scan(a,b,us))
    print("RUNTIME",platform.system(),platform.python_version(),np.__version__)
    print("RESULT",json.dumps(results,sort_keys=True))
