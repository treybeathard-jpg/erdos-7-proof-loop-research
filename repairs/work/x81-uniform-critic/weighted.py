"""Root-weighted avoidance bound for all normalized X81 anchors."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import runpy
import sys
import numpy as np


def profiles():
    # The old pure classes at 3,9 are 0,1. Every other normalized
    # pure class lies on a fully live prefix immediately before addition.
    rows = set()
    for a, b in product(range(27), range(81)):
        if a % 3 == 0 or a % 9 == 1 or b % 3 == 0 or b % 9 == 1 or b % 27 == a:
            continue
        live = [x for x in range(81) if x % 3 and x % 9 != 1 and x % 27 != a and x != b]
        rows.add(tuple(tuple(max(sum(x % d == r for x in live) for r in range(z,d,9))
                              for z in range(9)) for d in (9,27,81)))
    return sorted(rows)


def main():
    src = Path(__file__).resolve().parents[1] / "x27" / "coupled.py"
    coupled = runpy.run_path(str(src))
    mode=sys.argv[1] if len(sys.argv)>1 else "overlap"
    tab = coupled["overlap_table"](coupled["HEADS"]["X81"]) if mode=="overlap" else None
    orbit = coupled["orbit"]
    s = np.asarray(orbit(7,1,range(9)))[:,None,:,:]
    e = np.asarray(orbit(11,1,range(9)))[None,:,:,:]
    extra=tuple(map(int,sys.argv[2:])) if len(sys.argv)>2 else (77,99)
    if 99 not in extra:
        for g in range(3):
            e[:,:,0:2,g::3]=e[:,:,0:2,g::3].max(axis=3,keepdims=True)
    shape = (len(s),e.shape[1],9)
    axes = [1,7,11,77]
    w = np.stack([np.broadcast_to(x,shape) for x in
                  (s[:,:,0]*e[:,:,0]-(77 in extra)*s[:,:,1]*e[:,:,1], e[:,:,0], s[:,:,0], np.ones(9))],axis=2).astype(np.int64).reshape(-1,4,9)
    free = [k for k,d in enumerate(f*q for f in [1,3,9,27,81] for q in axes)
            if d not in (1,3,7,9,11,21,27,33,63,81,*extra)]
    ratios = [(8,k) for k in range(4,17)]
    total = 0
    n_good = 0
    worst = (0,1)
    worst_base = (0,1)
    for prof in profiles():
        levels = w*np.array(prof[0])
        rc = []
        for g in (1,2):
            caps=[levels[:,:,g::3].sum(axis=2)]
            caps.append(caps[0])
            caps.extend((w*np.array(p))[:,:,g::3].max(axis=2) for p in prof)
            rc.append(np.concatenate(caps,axis=1))
        for ig, g in enumerate((1,2)):
            live_layers=sum(prof[0][g::3])
            if mode=="overlap":
                u=tab[s[:,:,2,g],e[:,:,2,g],live_layers].reshape(-1)
            elif mode=="constant":
                u=np.full(len(w),330)
            elif mode in ("elementary","cross","first"):
                n7=7-s[:,:,2,g]
                n11=11-e[:,:,2,g]
                cross=n7+n11-1
                bound=live_layers*cross
                if mode=="first":
                    bound=np.full(shape[:2],15*live_layers)
                if mode=="elementary":
                    bound=np.minimum(bound,min(13,live_layers)*cross+9*(n7+n11))
                u=bound.reshape(-1)
            else:
                raise ValueError(mode)
            # Most adverse permitted u is the largest value: for fixed
            # weights each nonunit constant stays fixed or loses at most
            # the weight of one hole per increase of u (only the c3 cap
            # is debited). For any target ratio >2 the margin decreases.
            best_n=np.zeros(len(w),np.int64)
            best_d=np.zeros(len(w),np.int64)
            for a,b in ratios:
                scaled=[a*rc[0],b*rc[1]]
                c=np.maximum(*scaled)
                c[:,:4]=scaled[0][:,:4]+scaled[1][:,:4]
                weight=(a,b)[ig]
                h=c[:,0]-weight*u-c[:,free].sum(axis=1)
                assert np.min(h)>0
                c[:,4]=np.maximum(scaled[ig][:,4]-weight*u,scaled[1-ig][:,4])
                num=h+c[:,1:].sum(axis=1)
                improve=(best_d==0)|(num*best_d<best_n*h)
                best_n[improve]=num[improve]
                best_d[improve]=h[improve]
                if a==b:
                    i=np.argmax(num/h)
                    assert np.all(num*h[i]<=num[i]*h)
                    if num[i]*worst_base[1]>h[i]*worst_base[0]:
                        worst_base=int(num[i]),int(h[i])
            total+=len(w)
            n_good+=np.count_nonzero(best_n*27661290617<best_d*86216787069)
            i=np.argmax(best_n/best_d)
            assert np.all(best_n*best_d[i]<=best_n[i]*best_d)
            if best_n[i]*worst[1]>best_d[i]*worst[0]:
                worst=int(best_n[i]),int(best_d[i])
    print(json.dumps(dict(mode=mode,rooted_profile_branches=total,below_hardest=int(n_good),
                          max_uniform_density=str(Fraction(*worst_base)),
                          max_weighted_ratio=str(Fraction(*worst))),sort_keys=True))


if __name__=="__main__":
    main()
