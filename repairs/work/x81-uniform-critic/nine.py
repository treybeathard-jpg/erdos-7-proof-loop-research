"""Nine fresh primes on normalized X81. Every accepted score uses integer arithmetic."""
from fractions import Fraction
from itertools import product
import json
import numpy as np

roots=(1,2)
cell=np.arange(9)%3
target=Fraction(511861753921,172845459076)
parts=(1,7,11,77)
ds=[q*k for k in (1,3,9,27,81) for q in parts]
free=[i for i,d in enumerate(ds) if d not in (1,3,7,9,11,21,27,33,63,77,81,99)]
def axis(p):
    cat=set()
    for a,b,c in product(range(1,4), repeat=3):
        for t,z in product((1,2),(2,4,5,7,8)):
            rows=[set(range(1,p))-({a} if j%3==t else set())-({b} if j==z else set()) for j in range(9)]
            cat.add((tuple(map(len,rows)),tuple(int(c in row) for row in rows),
                     tuple(p-1-(j%3==t) for j in range(9))))
    return np.array(sorted(cat))

def profiles():
    cat=set()
    for b in range(27):
        if b%3==0 or b%9==1:
            continue
        for c in range(81):
            if c%3==0 or c%9==1 or c%27==b:
                continue
            live=[x for x in range(81) if x%3 and x%9!=1 and x%27!=b and x!=c]
            profile=[]
            for d in (9,27,81):
                counts=np.bincount(np.array(live)%d,minlength=d).reshape(-1,9).max(axis=0)
                profile.append(tuple(map(int,counts)))
            cat.add(tuple(profile))
    return sorted(cat)

def data(T,s,e,g,cut):
    selected=(cell==g)&cut
    a=s[:,0]-selected
    b=e[:,0]-selected
    pair=s[:,1]*e[:,1]
    lower=a*b-pair
    upper=a*b-pair*(~selected)
    W=np.stack((upper,b,a,np.broadcast_to(np.ones(9,np.int64),a.shape)),axis=1)
    live,mid,deep=map(np.array,T)
    caps=np.stack((W*live,W*live,W*live,W*mid,W*deep),axis=1).reshape(len(a),20,9)
    return lower*live,caps

def get_score(mass,caps,weights,u,g):
    weighted=caps*weights[:,None,:]
    bounds=np.empty(weighted.shape[:2],np.int64)
    bounds[:,:4]=weighted[:,:4].sum(axis=2)
    perroot=[weighted[:,4:8,r::3].sum(axis=2) for r in roots]
    bounds[:,4:8]=np.maximum(*perroot)
    bounds[:,8:]=weighted[:,8:].max(axis=2)
    h=(mass*weights).sum(axis=1)-u-bounds[:,free].sum(axis=1)
    bounds[:,4]=np.maximum(perroot[g-1][:,0]-u,perroot[2-g][:,0])
    return h+bounds[:,1:].sum(axis=1),h

def update(num,den,best_n,best_d):
    assert den.min()>0
    pick=(best_n==0)|(num*best_d<best_n*den)
    best_n[pick]=num[pick]
    best_d[pick]=den[pick]

def main():
    s_axis,e_axis=axis(7),axis(11)
    S,E=np.broadcast_arrays(s_axis[:,None],e_axis[None,:])
    S,E=S.reshape(-1,3,9),E.reshape(-1,3,9)
    Tlist=profiles()
    glob=(0,1); cases=unresolved=0
    mode_glob=[(0,1),(0,1)]
    failures=[]
    for iT,T in enumerate(Tlist):
        for g in roots:
            best_n=np.zeros(len(S),np.int64)
            best_d=np.ones(len(S),np.int64)
            for cut in (False,True):
                mode_n=np.zeros(len(S),np.int64)
                mode_d=np.ones(len(S),np.int64)
                mass,caps=data(T,S,E,g,cut)
                L=sum(T[0][g::3])
                r=S[:,2,g]+E[:,2,g]
                u=np.minimum(L*(r-1),13*(r-1)+9*r) if not cut else 0
                for a,b in [(6,k) for k in range(2,20)]:
                    weights=np.array([np.where(cell==1,a,b)])
                    num,den=get_score(mass,caps,weights,u*(a,b)[g-1],g)
                    update(num,den,best_n,best_d)
                    update(num,den,mode_n,mode_d)
                top=np.argmax(mode_n/mode_d)
                assert np.all(mode_n*mode_d[top]<=mode_n[top]*mode_d)
                if mode_n[top]*mode_glob[cut][1]>mode_glob[cut][0]*mode_d[top]:
                    mode_glob[cut]=int(mode_n[top]),int(mode_d[top])
            # Comparisons by object integers avoid overflow at the larger denominator.
            bad=np.array([int(n)*target.denominator>=int(d)*target.numerator for n,d in zip(best_n,best_d)])
            cases+=len(S)
            unresolved+=int(bad.sum())
            if any(bad):
                failures.extend((iT,g,int(j)) for j in np.where(bad)[0])
            top=int(np.argmax(best_n/best_d))
            assert np.all(best_n*best_d[top]<=best_n[top]*best_d)
            if best_n[top]*glob[1]>glob[0]*best_d[top]: glob=int(best_n[top]),int(best_d[top])
    assert cases==76050 and unresolved==0 and Fraction(*glob)==Fraction(2133,742)
    print(json.dumps(dict(root_weighted_upper=str(Fraction(*glob)),target=str(target),cases=cases,
                          mode_max=[str(Fraction(*v)) for v in mode_glob],
                          unresolved=unresolved,examples=failures[:10],axes=[len(Tlist),len(s_axis),len(e_axis)])))
    return failures

if __name__=="__main__":
    main()
