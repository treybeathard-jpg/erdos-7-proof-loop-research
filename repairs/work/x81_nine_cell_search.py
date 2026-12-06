"""Try cell-specific old sampling weights only on the X81 states that miss nine primes."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json,runpy,sys
import numpy as np

root=Path(__file__).resolve().parent
coupled=runpy.run_path(str(root/"x27/coupled.py"))
profiles=runpy.run_path(str(root/"x81-uniform-critic/weighted.py"))["profiles"]
sup=runpy.run_path(str(root/"x27/supports.py"))
Q=[13,17,19,23,29,31,37,41,43]
A=sup["polynomial"](sup["make_atoms"](Fraction(1),Q))
B=sup["polynomial"](sup["make_atoms"](Fraction(2),Q))
target=1+Fraction(A,A-B)
# Integer threshold comparison needs arbitrary precision beyond int64 for some weights.
def positive(n,d):
    # Equivalent to n/d < target by Euclidean division at this bounded d.
    return n*target.denominator < d*target.numerator

def certify():
    tab=coupled["overlap_table"](coupled["HEADS"]["X81"])
    s=np.asarray(coupled["orbit"](7,1,range(9)))[:,None,:,:]
    e=np.asarray(coupled["orbit"](11,1,range(9)))[None,:,:,:]
    shape=(len(s),e.shape[1],9)
    cells=np.stack([np.broadcast_to(x,shape) for x in
        (s[:,:,0]*e[:,:,0]-s[:,:,1]*e[:,:,1], e[:,:,0],s[:,:,0],np.ones(9,dtype=int))],axis=2).astype(np.int64).reshape(-1,4,9)
    free=[i for i,d in enumerate(3**k*q for k in range(5) for q in (1,7,11,77)) if d not in (1,3,7,9,11,21,27,33,63,77,81,99)]
    rates0=[np.array([8,k]) for k in range(4,17)]
    total=firstbad=finalbad=after_cross=0;worst=Fraction(0); witness=None
    for pf in profiles():
        L=np.array(pf[0])
        for g in (1,2):
            other=3-g
            cross=(7-s[:,:,2,g])+(11-e[:,:,2,g])-1
            limits=np.broadcast_to(cross,shape[:2]).reshape(-1,1)*L[g::3]
            u=tab[s[:,:,2,g],e[:,:,2,g],sum(L[g::3])].reshape(-1)
            ids=np.arange(len(cells))
            bn=np.zeros(len(ids),dtype=np.int64);bd=bn.copy()
            def update(idx,rates):
                # Both potential old maxima and upper capacities on the removed
                # exterior are computed on this same weight distribution.
                if not len(idx):return
                w=cells[idx]*rates[None,None,:]
                levels=w*L
                root1=levels[:,:,g::3].sum(axis=2);root2=levels[:,:,other::3].sum(axis=2)
                c=np.concatenate([root1+root2,np.maximum(root1,root2),*((w*np.array(p)).max(axis=2) for p in pf)],axis=1)
                budget=u[idx].copy();uweight=np.zeros(len(idx),dtype=np.int64)
                for z in np.argsort(-rates[g::3]):
                    take=np.minimum(budget,limits[idx,z])
                    budget-=take
                    uweight+=rates[g+3*z]*take
                h0=c[:,0]-c[:,free].sum(axis=1)
                if np.any(h0-uweight<=0):return
                # If cell i is largest after U, any U-mass above the largest
                # possible mass outside i must be subtracted from that cell.
                # Each candidate cell is piecewise affine in the actual U loss.
                # For each affine piece the ratio peaks at an endpoint.
                if len(idx)<len(cells):
                    cylinders=levels[:,0,g::3]
                    outside=[]
                    for z in range(3):
                        room=tab[s[:,:,2,g],e[:,:,2,g],sum(L[g::3])-L[g+3*z]].reshape(-1)[idx].copy()
                        val=np.zeros(len(idx),dtype=np.int64)
                        for k in np.argsort(-rates[g::3]):
                            if k!=z:
                                take=np.minimum(room,limits[idx,k]);room-=take;val+=rates[g+3*k]*take
                        outside.append(val)
                    hx=nx=None
                    for loss in [np.zeros_like(uweight),uweight]+[np.minimum(v,uweight) for v in outside]:
                        h=h0-loss
                        c[:,4]=np.maximum(root1[:,0]-loss,root2[:,0])
                        surviving=cylinders-np.maximum(0,loss[:,None]-np.stack(outside,axis=1))
                        c[:,8]=np.maximum(surviving.max(axis=1),levels[:,0,other::3].max(axis=1))
                        n=h+c[:,1:].sum(axis=1)
                        if hx is None: nx,hx=n.copy(),h.copy()
                        else:
                            larger=n*hx>nx*h
                            nx=np.where(larger,n,nx);hx=np.where(larger,h,hx)
                    n,h=nx,hx
                else:
                    h=h0-uweight
                    c[:,4]=np.maximum(root1[:,0]-uweight,root2[:,0])
                    n=h+c[:,1:].sum(axis=1)
                better=(bd[idx]==0)|(n*bd[idx]<bn[idx]*h)
                bn[idx[better]]=n[better];bd[idx[better]]=h[better]
            for a,b in rates0:
                rates=np.zeros(9,dtype=int);rates[g::3]=a;rates[other::3]=b
                update(ids,rates)
            failures=np.asarray([i for i in ids if not positive(int(bn[i]),int(bd[i]))],dtype=int)
            firstbad+=len(failures);total+=len(ids)
            if len(failures) and "--simple" not in sys.argv:
                # Vary the three cell weights on either digit separately, so the finite
                # test can exploit the loss of a disproportionately valuable mod-9 cell.
                for level in (0,1):
                    for a,b in [(8,6),(8,7),(8,8),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(8,16),(8,18)]:
                        for changes in ((0,0,0),(-2,0,0),(0,-2,0),(0,0,-2),(2,0,0),(0,2,0),(0,0,2),(-4,0,0),(0,-4,0),(0,0,-4),(4,0,0),(0,4,0),(0,0,4)):
                            r=np.zeros(9,dtype=int);r[g::3]=a;r[other::3]=b
                            r[(other if level==0 else g)::3]+=np.array(changes)
                            update(failures,r)
                        failures=np.asarray([i for i in failures if not positive(int(bn[i]),int(bd[i]))],dtype=int)
                        if not len(failures):break
                    if not len(failures):break
            finalbad+=len(failures)
            if len(failures):
                # Select only holes *outside* the third-branch cross. On each
                # marked-root cell remove one live 7 digit and one live 11 digit,
                # choosing the actual strip digit whenever it was live. This
                # makes the remaining set disjoint from U in every phase.
                idx=failures
                nin7=np.broadcast_to(s[:,:,0],shape).reshape(-1,9)[idx].copy()
                nin11=np.broadcast_to(e[:,:,0],shape).reshape(-1,9)[idx].copy()
                pair=(s[:,:,1]*e[:,:,1]).reshape(-1,9)[idx]
                nin7[:,g::3]-=1;nin11[:,g::3]-=1
                bare=nin7*nin11
                lo=bare-pair
                hi=lo.copy();hi[:,g::3]=bare[:,g::3]
                cc=np.stack((hi,nin11,nin7,np.ones_like(hi)),axis=1)
                for a in range(4,13):
                    for b in range(4,13):
                        rr=np.zeros(9,dtype=int);rr[g::3]=a;rr[other::3]=b
                        wd=cc*rr
                        lv=wd*L
                        v1=lv[:,:,g::3].sum(axis=2);v2=lv[:,:,other::3].sum(axis=2)
                        caps=np.concatenate([v1+v2,np.maximum(v1,v2),*((wd*np.array(p)).max(axis=2) for p in pf)],axis=1)
                        h=(lo*rr*L).sum(axis=1)-caps[:,free].sum(axis=1)
                        assert h.min()>0
                        n=h+caps[:,1:].sum(axis=1)
                        better=n*bd[idx]<bn[idx]*h
                        bn[idx[better]]=n[better];bd[idx[better]]=h[better]
                after_cross+=sum(not positive(int(bn[i]),int(bd[i])) for i in idx)
            i=int(np.argmax(bn/bd)); assert np.all(bn*bd[i]<=bn[i]*bd)
            q=Fraction(int(bn[i]),int(bd[i]))
            if q>worst:
                worst=q;witness={'pf':pf,'index':int(i),'g':g}
    return {'profiles_with_root':total,'failed_with_two_weights':firstbad,'failed_after_cell_weights':finalbad,'failed_after_cross':after_cross,'R':str(worst),'threshold':str(target),'witness':witness,'nine':sup["record"](worst,Q)}
if __name__=='__main__':print(json.dumps(certify(),sort_keys=True))
