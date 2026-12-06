"""Extra anchor 77. Run with the definitions in anchors.py (build_pair_replay.ps1)."""


def axis_orbits(p,n,edge):
    # For each first-digit t, record the live axis size, and how many of those
    # lie in the root selected by the 77 row. Equality of these data is enough.
    assert n in (1,2)
    size=p**n
    base=[x for x in range(size) if x%p and (n!=2 or x!=1)]
    orbits=set()
    for t in (0,1,2):
        for mixed in range(p):
            live=[[x for x in base if digit!=t or x%p!=mixed] for digit in range(3)]
            counts=tuple(map(len,live))
            for special in range(p) if edge else (0,):
                hits=tuple(sum(x%p==special for x in xs) for xs in live) if edge else (0,0,0)
                orbits.add((counts,hits))
    return sorted(orbits)


def pair_bound(M,U):
    parts=factors(M)
    a=parts[0][1]
    axes=parts[1:]
    old={p**k for p,n in parts for k in range(1,n+1)} | {3*p for p,n in axes} | {77}
    ds=[]
    for powers in product(*(range(n+1) for p,n in parts)):
        d=prod(p**k for (p,n),k in zip(parts,powers))
        ds.append((d,powers[0],powers[1:]))
    ext_powers=sorted(set(x[2] for x in ds))
    signatures=ternary_signatures(a,True)
    high=Fraction()
    state_count=0
    bigB=0
    witness=None
    for config in product(*(axis_orbits(p,n,p in (7,11)) for p,n in axes)):
        weights={}
        for ext in ext_powers:
            w=[]
            for t in range(3):
                cnt=prod(p**(n-k) if k else cfg[0][t] for (p,n),k,cfg in zip(axes,ext,config))
                if ext[0]==ext[1]==0:
                    loss=prod(cfg[1][t] if p in (7,11) else p**(n-k) if k else cfg[0][t]
                              for (p,n),k,cfg in zip(axes,ext,config))
                    cnt-=loss
                w.append(cnt)
            weights[ext]=w
        for sig in signatures:
            caps={}
            for d,j,ext in ds:
                w=weights[ext]
                if j: caps[d]=max(x*y for x,y in zip(sig[j-1],w))
                else: caps[d]=sum(x*y for x,y in zip(sig[0],w))
            B=M-caps[1]+sum(c for d,c in caps.items() if d!=1 and d not in old)
            h=M-U-B
            assert h>0
            T=sum(min(h,c) for c in caps.values())
            r=Fraction(T,h)
            if r>high:
                high,witness=r,dict(h=h,T=T,B=B,axes=config,ternary=sig)
            bigB=max(bigB,B)
            state_count+=1
    bounds={}
    for k in (6,7,8):
        primes,mix,single=fresh_factors(M,k)
        bounds[k]=str(high*mix-single)
    return dict(B=bigB,h=M-U-bigB,ratio=str(high),witness=witness,states=state_count,fresh=bounds)


if __name__=="__main__":
    out={name:pair_bound(M,U) for name,(M,U,_) in CASES.items()}
    print("RUNTIME",platform.system(),platform.python_version())
    print("RESULT",json.dumps(out,sort_keys=True))
