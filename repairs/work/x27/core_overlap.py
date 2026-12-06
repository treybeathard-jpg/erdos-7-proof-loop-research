"""Upper envelopes for uniformly covered residues on one surviving first-3 digit."""
from itertools import product
from math import lcm
import numpy as np

HEADS = {"X49":(9,27,49,63,99), "X81":(9,27,63,81,99),
         "X189":(9,27,63,99,189), "X297":(9,27,63,99,297)}


def overlap_table(head):
    M=lcm(3,7,11,21,33,*head)
    ext=1
    n=M
    for p in (7,11):
        while n%p==0:
            n//=p
            ext*=p
    layers=n//3
    row_ext=[]
    depth=[]
    for d in head:
        e=d
        while e%3==0: e//=3
        row_ext.append(e)
        depth.append(max(1,d//e//3))
    phase=np.asarray(list(product(*(range(d) for d in depth))))
    active=np.zeros((len(phase),layers),dtype=np.uint8)
    t=np.arange(layers)
    for j,d in enumerate(depth):
        active+=(1<<j)*(t[None,:]%d==phase[:,j,None]).astype(np.uint8)
    x=np.arange(ext)
    third=(x%7==0)|(x%11==0)
    representatives=[range(1+sum(a%p==0 for a in row_ext)) if e>1 else range(1)
                     for e in row_ext for p in [7 if e%7==0 else 11]]
    result=np.zeros((3,3,layers+1),dtype=np.int64)
    for k7,k11 in product((1,2),repeat=2):
        # Removed roots may be moved to untouched labels. At 7^2, if a
        # second 7-root is deleted, the square deletion may be inside it.
        keep=third&(x%7<7-k7)&(x%11<11-k11)
        if ext%49==0 and k7==1:
            keep &= x%49!=5
        for reps in product(*representatives):
            masks=[(x%e==s) for e,s in zip(row_ext,reps)]
            hits=np.array([np.count_nonzero(keep&np.logical_or.reduce(
                [masks[j] for j in range(5) if code>>j&1],initial=False,axis=0))
                if code else 0 for code in range(32)])
            # Replacing a rooted set of l live ternary descendants by the
            # l heaviest slices only increases what the core could cover.
            top=np.sort(hits[active],axis=1)[:,::-1].cumsum(axis=1).max(axis=0)
            result[k7,k11,1:]=np.maximum(result[k7,k11,1:],top)
    return result
