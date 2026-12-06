"""Independent orbit calculation with every exterior prime pair and one 63 row."""
import itertools
import json
import platform
import numpy as np
from fractions import Fraction
from math import prod


def labels(n):
    # Restricted growth strings represent equality partitions of the live roots.
    if n==0:
        yield ()
        return
    for row in labels(n-1):
        for digit in range(1,max(row,default=0)+2):
            yield row+(digit,)


def orbit(p,deep_primes):
    deep=p in deep_primes
    states=set()
    for roots in labels(3+int(deep)):
        head,left,right=roots[:3]
        for t,z in itertools.product((1,2),(2,4,5,7,8) if deep else (-1,)):
            v=[]
            for j in range(9):
                gone={0}
                if j%3==t: gone.add(head)
                if j==z: gone.add(roots[3])
                v.append((p-len(gone),int(left not in gone),int(right not in gone),int(left==right)))
            states.add(tuple(v))
    return np.array(sorted(states))


def search(U,deep_primes):
    parts=(7,11,13)
    table=[orbit(p,deep_primes) for p in parts]
    exts=list(itertools.product((0,1),repeat=3))
    ds=[3**j*prod(p**k for p,k in zip(parts,ext)) for j in range(4) for ext in exts]
    anchors={3,9,27,7,11,13,21,33,39,77,91,143}|{9*p for p in deep_primes}
    loose=[i for i,d in enumerate(ds) if d>1 and d not in anchors]
    maxB=0
    best=(0,1)
    for start in range(0,len(table[0]),5):
        a=table[0][start:start+5,None,None,:,:]
        b=table[1][None,:,None,:,:]
        c=table[2][None,None,:,:,:]
        dims=(len(a),len(table[1]),len(table[2]),9)
        e01=a[...,1]*b[...,1]
        e02=a[...,2]*c[...,1]
        e12=b[...,2]*c[...,2]
        weights=[]
        for k,l,m in exts:
            v=(1 if k else a[...,0])*(1 if l else b[...,0])*(1 if m else c[...,0])
            if not (k or l): v=v-e01*(1 if m else c[...,0])
            if not (k or m): v=v-e02*(1 if l else b[...,0])
            if not (l or m): v=v-e12*(1 if k else a[...,0])
            if k==l==m==0:
                v=v+e01*e02*a[...,3]+e01*e12*b[...,3]+e02*e12*c[...,3]
                v=v-e01*e02*e12*a[...,3]*b[...,3]*c[...,3]
            weights.append(np.broadcast_to(v,dims))
        W=np.stack(weights,axis=3).reshape(-1,len(exts),9)
        for leaf in (2,4,5,7,8):
            n=np.array([0 if j%3==0 or j==1 else 3-int(j==leaf) for j in range(9)])
            w=W*n
            caps=np.concatenate((w.sum(axis=2),w.reshape(-1,len(exts),3,3).sum(axis=2).max(axis=2),
                                 w.max(axis=2),(W*(n>0)).max(axis=2)),axis=1)
            B=27027-caps[:,0]+caps[:,loose].sum(axis=1)
            h=27027-U-B
            assert h.min()>0
            T=np.minimum(caps,h[:,None]).sum(axis=1)
            i=int(np.argmax(T/h))
            num,den=int(T[i]),int(h[i])
            assert np.all(T*den<=h*num)
            if best[0]*den<num*best[1]: best=(num,den)
            maxB=max(maxB,int(B.max()))
    R=Fraction(*best)
    capped={}
    for k in (6,7,8):
        xs=[Fraction(1,p-2) for p in (17,19,23,29,31,37,41,43)[:k]]
        capped[k]=str(R*(prod(1+x for x in xs)-1)-sum(xs))
    return dict(B=maxB,h=27027-U-maxB,ratio=str(R),bounds=capped,states=5*prod(len(x) for x in table))


if __name__=="__main__":
    assert len(list(labels(4)))==15
    print("RUNTIME",platform.system(),platform.python_version(),np.__version__)
    print("RESULT",json.dumps({"X27":search(1581,(7,)),"X27-live":search(1290,(7,)),
                               "X27-two-deep":search(1290,(7,11))},sort_keys=True))
