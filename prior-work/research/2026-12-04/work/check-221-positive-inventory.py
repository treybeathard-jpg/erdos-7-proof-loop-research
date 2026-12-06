"""Rebuild the undistorted 11/13/17 prefix using only positive inventory charges.

The 19+ continuation still comes from the pinned rolling certificate. No
counterfactual weight is subtracted from any real or auxiliary 221 class.
Only the final prefix is rounded up, after taking exact finite expectations
and summing all three infinite geometric tails.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import argparse
import json
import runpy

UNIT = 10**22
PREFIX = 16_000
LIMIT = 300_000

def fingerprint(path):
    return sha256(path.read_bytes()).hexdigest()

def enumerated_head(d11,d13,n221,n2431,eta17):
    first=0
    high=0
    for i in range(d11):
        for j in range(d13):
            if (i,j)==(0,0):
                continue
            slots = n221 if (i,j)==(0,1) else n2431 if (i,j)==(1,1) else 4
            first+=slots
            high+=4
    return eta17*(Q(first,17)+Q(high,17*16))

def positive_blocks(a,b,n221,n2431,eta17):
    # a and b hold the mean depth, probability of positive depth, and mean
    # depth strictly beyond 1 for the 11 and 13 axes, respectively.
    am,ap,ah=a
    bm,bp,bh=b
    # Unchanged depth-one slots: all (i>0,j=0), (i=0,j>=2),
    # (i>=2,j>=1), and (i=1,j>=2). These four sets are disjoint.
    other = am + bh + ah*bm + ap*bh
    first = 4*other + n221*bp + n2431*ap*bp
    higher = 4*(am+bm+am*bm)
    return eta17*(first/17+higher/(17*16))

def axis(p,eta):
    return eta/(p-1), eta/p, eta/(p*(p-1))

def test():
    for a in range(7):
        for b in range(7):
            aa=(Q(a),Q(a>=1),Q(max(0,a-1)))
            bb=(Q(b),Q(b>=1),Q(max(0,b-1)))
            for i in range(5):
                for j in range(5):
                    assert enumerated_head(a+1,b+1,i,j,Q(17,13))==positive_blocks(aa,bb,i,j,Q(17,13))
    return 7*7*5*5

def pmf(p,eta,n):
    if n==1:
        return 1-eta/p
    return eta*(p-1)/p**n

def continuation(tail,eta17):
    table=tail['upper']
    slope,intercept=tail['high_slope'],tail['high_intercept']
    B=len(table)
    primes=(11,13,17)
    etas=(Q(5,3),Q(3,2),eta17)
    probs=[[Q(0)]+[pmf(p,e,n) for n in range(1,B)] for p,e in zip(primes,etas)]
    # Compute the exact probability of each finite product state. Everything
    # outside the table is affine, so only its total probability and mean matter.
    finite=[Q(0)]*B
    for a in range(1,B):
        for b in range(1,(B-1)//a+1):
            ab=a*b
            abprob=probs[0][a]*probs[1][b]
            for c in range(1,(B-1)//ab+1):
                finite[ab*c]+=abprob*probs[2][c]
    outside_prob=1-sum(finite)
    outside_mean=prod(1+eta/(p-1) for p,eta in zip(primes,etas))-sum(n*v for n,v in enumerate(finite))
    assert 0<=outside_prob<=1 and outside_mean>=B*outside_prob
    return (sum(finite[n]*table[n] for n in range(1,B)) + slope*outside_mean+intercept*outside_prob)/UNIT

def main():
    parser=argparse.ArgumentParser()
    for k in ('core','schedule','helpers','hosted','out'):
        parser.add_argument(k,type=Path)
    args=parser.parse_args()
    assert fingerprint(args.core)=='7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27'
    assert fingerprint(args.schedule)=='1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a'
    assert fingerprint(args.helpers)=='97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7'
    assert fingerprint(args.hosted)=='c813d3217dc2eca0ccf8be7879364c113aacaba63a584c934fcdfe7bda0ef0bd'
    controls=test()
    print(f'{controls} direct positive finite-inventory controls passed',flush=True)
    schedule=json.loads(args.schedule.read_bytes())
    core=runpy.run_path(str(args.core))
    h=runpy.run_path(str(args.helpers))
    primes=core['primes_through'](LIMIT)
    stages=[(p,Q(schedule['stages'].get(str(p),schedule['default']))) for p in primes if p>=13]
    assert dict(stages)[13]==dict(stages)[17]==0
    tail=h['capture_tables'](core['centered_backward'],[(p,d) for p,d in stages if 19<=p<=PREFIX])
    low=tail['low']
    assert all(0<=low[i]<=tail['upper'][i] for i in (1,2,3))
    host=json.loads(args.hosted.read_bytes())
    results=[]
    for name,cap in [('ordinary_pure17',Q(13,68)),('effective289_at_most_3',Q(217,1156)),('no_new_4913',Q(3741,19652))]:
        eta17=1/(1-cap)
        upper_cont=continuation(tail,eta17)
        prob1,prob2=eta17/17,eta17/17**2
        low17=h['floor']((1-prob1)*low[1]+(prob1-prob2)*low[2]+prob2*low[3])
        beta13=1-Q(min(UNIT,max(0,low17)),UNIT)
        beta17=1-Q(min(UNIT,max(0,low[1])),UNIT)
        a=axis(11,Q(5,3)); b=axis(13,Q(3,2))
        charge13=beta13*4*a[0]/8
        denom=16*(1-cap)
        core['centered_backward'].__globals__['denominator']=lambda p,k: denom if p==17 else Q(p-5)
        _,analytic,finite=core['scalar_remainders'](primes,stages,4,[PREFIX])
        suffix=analytic+finite[PREFIX]
        hosted={(r['b221'],r['b2431']):Q(r['branch_native_upper']) for r in host['count_grid_75_cells'] if r['cap_name']==name}
        for i in range(5):
            for j in range(5):
                pos=upper_cont+charge13+beta17*positive_blocks(a,b,i,j,eta17)
                upper=Q(h['ceil'](UNIT*pos),UNIT)+suffix
                assert upper<=hosted[i,j] and (upper<1)==(hosted[i,j]<1)
                results.append(dict(cap=name,n221=i,n2431=j,positive_upper=str(upper),hosted_upper=str(hosted[i,j]),excluded=upper<1))
        print(name,'25 positive-inventory results match hosted decisions',flush=True)
    args.out.write_text(json.dumps({'checker_sha256':fingerprint(Path(__file__)),'core_sha256':fingerprint(args.core),'schedule_sha256':fingerprint(args.schedule),'helpers_sha256':fingerprint(args.helpers),'hosted_sha256':fingerprint(args.hosted),'direct_controls':controls,'rows':results,'strict':sum(r['excluded'] for r in results)},indent=2)+'\n',encoding='utf-8')

if __name__=='__main__': main()
