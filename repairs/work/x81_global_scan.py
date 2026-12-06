"""All 49,100 public nine-anchor X81 orbits; exact rectangular fibre bounds."""
from fractions import Fraction
from pathlib import Path
from itertools import product
import json,sys
import numpy as np
import runpy
from math import gcd,prod

here=Path(__file__).resolve().parent
tree=runpy.run_path(str(here/"x81_global_geometry.py"))["tree_reps"]
depths=(1,1,2,3,4,1,1,2)
divs=[3**i*7**j*11**k for i in range(5) for j,k in product(range(2),repeat=2)]
free=[i for i,d in enumerate(divs) if d>1 and d not in (3,7,9,11,21,27,33,63,81)]
threshold=(86216787069,27661290617)
def batches(ternary,seven,eleven,weights):
    t=np.array(ternary)
    leaf=np.arange(81)[None,:]
    col=lambda i:t[:,i:i+1]
    live=(leaf%3!=col(1)) & (leaf%9!=col(2)) & (leaf%27!=col(3)) & (leaf!=col(4))
    n7=np.full(live.shape,6,dtype=np.int64)
    n11=np.full(live.shape,10,dtype=np.int64)
    seven_first=(leaf%3==col(5)) & (seven[1]!=0)
    n7-=seven_first.astype(int)
    n7-=((leaf%9==col(7)) & (seven[2]!=0) & (~seven_first | (seven[1]!=seven[2]))).astype(int)
    n11-=((leaf%3==col(6)) & (eleven[1]!=0)).astype(int)
    # All surviving fibres factor in the 7 and 11 coordinates. One unused
    # digit on each axis avoids all the anchor classes simultaneously.
    # Therefore fixing that digit attains the largest count for every prefix.
    perleaf=np.stack((live*n7*n11,live*n7,live*n11,live.astype(int)),axis=-1)
    def root_caps(r):
        pieces=[]
        v=perleaf[:,r::3,:]
        pieces.append(v.sum(axis=1))
        for j in range(1,5):
            a=3**(j-1)
            pieces.append(v.reshape(len(t),27//a,a,4).sum(axis=1).max(axis=1))
        return np.concatenate(pieces,axis=1)
    c=np.stack([root_caps(r) for r in range(3)],axis=1)
    roots=c[:,:,0]
    # A pure old 3-row is present in the full canonical tuple, so at most one
    # non-distinguished root can be live if the distinguished root survives.
    L=live[:,::3].sum(axis=1)
    # The third branch is a union of a mod-7 strip and a mod-11 strip.
    # Disregard the deeper 63-row when computing the two shallow axis limits.
    n7root=6-((t[:,5]==0)&(seven[1]!=0)).astype(int)
    n11root=10-((t[:,6]==0)&(eleven[1]!=0)).astype(int)
    cross=n7root+n11root-1
    # The rows 9,27,81 can meet at most 9+3+1 leaves on this root.
    # At 63 and 99 a single mixed row occupies at most 9 leaves.
    up=np.minimum(np.minimum(L*cross,np.minimum(13,L)*cross+9*(n7root+n11root)),roots[:,0])
    def eval_weight(a,b):
        scale=np.array([a,b,b])[None,:,None]
        rc=c*scale
        caps=rc.max(axis=1)
        caps[:,:4]=rc[:,:,:4].sum(axis=1)
        h=caps[:,0]-a*up-caps[:,free].sum(axis=1)
        assert h.min()>0
        caps[:,4]=np.maximum.reduce((rc[:,0,4]-a*up,rc[:,1,4],rc[:,2,4]))
        num=h+caps[:,1:].sum(axis=1)
        return num,h
    un,ud=eval_weight(1,1)
    bn,bd=un.copy(),ud.copy()
    for a,b in weights:
        n,d=eval_weight(a,b)
        better=n*bd<bn*d
        bn=np.where(better,n,bn)
        bd=np.where(better,d,bd)
    # Compare against the published coarse X81 four/five-prime test.
    totals=c.max(axis=1)
    totals[:,:4]=c[:,:,:4].sum(axis=1)
    rawcross=(live*(n7+n11-1))[:,::3].sum(axis=1)
    coarse_u=np.minimum(374,rawcross)
    old_min=totals[:,0]-coarse_u-totals[:,free].sum(axis=1)
    coarse=2128896*old_min-671837*(totals.sum(axis=1)-coarse_u)
    return un,ud,bn,bd,coarse

def main():
    states=tree(depths,3)
    groups7=tree((1,1,1),7)
    groups11=tree((1,1),11)
    assert (len(states),len(groups7),len(groups11))==(4910,5,2)
    weights=[(a,b) for a,b in product(range(1,7),repeat=2) if gcd(a,b)==1]
    worst={}; nonpositive=0; coarse_worst=None; all_ratios=[]; nbad=0
    for seven,eleven in product(groups7,groups11):
        un,ud,bn,bd,coarse=batches(states,seven,eleven,weights)
        nonpositive+=int(np.count_nonzero(coarse<=0))
        coarse_worst=int(coarse.min()) if coarse_worst is None else min(coarse_worst,int(coarse.min()))
        for label,num,den in [('uniform',un,ud),('weighted',bn,bd)]:
            i=int(np.argmax(num/den))
            assert np.all(num*den[i]<=num[i]*den)
            rat=Fraction(int(num[i]),int(den[i]))
            if label not in worst or rat>worst[label][0]:
                worst[label]=(rat,{'ternary':states[i],'seven':seven,'eleven':eleven})
        nbad+=int(np.count_nonzero(bd*threshold[0]<=bn*threshold[1]))
        all_ratios.extend((int(n),int(d)) for n,d in zip(bn,bd))
    print(json.dumps({'anchors':len(all_ratios),'coarse_nonpositive':nonpositive,'coarse_worst':coarse_worst,
          'worst':{k:[str(v[0]),v[1]] for k,v in worst.items()},'hardest_unresolved_count':nbad,
          'at_or_above_five_threshold':sum(n*671837>=2128896*d for n,d in all_ratios)},sort_keys=True),flush=True)

if __name__=='__main__':main()

