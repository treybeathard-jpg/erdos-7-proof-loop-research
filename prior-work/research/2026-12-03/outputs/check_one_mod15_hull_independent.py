from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

api=run_path(str(Path(__file__).with_name('check_one_mod15_cell_45_multiples.py')))


def direct(a,b,r,w,t,s):
    return w*max(0,t*(a+s)-1)+(1-w)*max(0,t*(b+r-s)-1)


checks=0
for a,b,r,w in product(range(1,7),range(1,7),range(5),(F(1,3),F(2,5),F(1,2))):
    hull=list(api['hull'](a,b,r,w))
    for t in (F(1,11), F(1,6),F(3,11),F(7,20),F(2,3),F(1),F(4,3),F(11,5)):
        exact=sum(slope*max(0,t-knot) for knot,slope in hull)
        assert exact==max(direct(a,b,r,w,t,0),direct(a,b,r,w,t,r))
        assert all(direct(a,b,r,w,t,F(j,3))<=exact for j in range(3*r+1))
        checks+=1


for lo,hi,w in api['BANDS']:
    g0=1/lo;g1=1/(F(1,2)-hi)
    assert min(g0,g1)>=3
    A=list(api['coupled'](3,g0,g1))
    B=list(api['coupled'](5,api['QUINARY0'],api['QUINARY1']))
    for p, g, pair in ((3,max(g0,g1),A),(5,api['QUINARY0'],B)):
        unret=1-sum(m for _,_,m in pair)
        assert unret==g/p**api['HEAD']
        for k in range(1,api['HEAD']+1):
            assert sum(m for x,y,m in pair if max(x,y)>=k+1)+unret==min(1,g/p**k)
    _,tail_mean,third,_=api['make_band'](lo,hi,w)
    momentsA=api['moments'](3,max(g0,g1))
    momentsB=api['moments'](5,api['QUINARY0'])
    full_mean=momentsA[1]+2*momentsB[1]-2
    retained_mean=sum((max(a0,a1)+2*max(b0,b1)-2)*q*r
                      for (a0,a1,q),(b0,b1,r) in product(A,B))
    assert 0<full_mean-retained_mean<tail_mean
    direct_moments=[sum(comb(k,j)*momentsA[j]*momentsB[k-j]*2**(k-j) for j in range(k+1)) for k in range(4)]
    assert sum(comb(3,i)*(-2)**(3-i)*x for i,x in enumerate(direct_moments))==third
print('Exact hull and intermediate allocation tests:',checks,'Banded omits/moments: 12')
