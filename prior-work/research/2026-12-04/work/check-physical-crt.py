from itertools import product
from math import prod
from fractions import Fraction

def powers(n):
    out = {}
    for p in range(2,n+1):
        while n%p==0:
            out[p] = out.get(p,1)*p
            n//=p
    return out

def main():
    count=0
    for M in (1,5,7,25,35,125,175,245):
        axes=powers(M)
        coords={x:tuple(x%k for k in axes.values()) for x in range(M)}
        assert set(coords.values())==set(product(*(range(k) for k in axes.values())))
        weights={u:1+sum((i+1)*a for i,a in enumerate(u)) for u in coords.values()}
        norm=sum(weights.values())
        assert sum(Fraction(weights[u],norm) for u in coords.values())==1
        for d in range(1,M+1):
            if M%d: continue
            ex=powers(d)
            for a in range(-d,2*d):
                direct={x for x in coords if (x-a)%d==0}
                mapped={x for x,u in coords.items() if all((u[i]-a)%ex[p]==0
                      for i,p in enumerate(axes) if p in ex)}
                assert direct==mapped
                count+=1
    print(f'{count} signed row cylinders and all finite CRT points checked')

if __name__=='__main__':
    main()
