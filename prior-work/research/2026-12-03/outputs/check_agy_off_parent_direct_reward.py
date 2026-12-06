"""Independent exact direct upper reward evaluation for the coupled core/fresh prefix."""
from fractions import Fraction as F
from json import loads
from math import lcm
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
sieve = run_path(str(HERE / 'check_seven_free_unbounded_five.py'))['primes_up_to']
schedule={int(p):F(d,100) for p,d in loads((HERE / 'agy-off-parent-fresh31-schedule.json').read_text(encoding='utf-8')).items()}
UNIT=10**20
fresh=[(p,schedule.get(p,F(1,2))) for p in sieve(20000) if p>=31]
core=((3,F(0)),(5,F(0)),(7,F(1,6)),(11,F(3,10)),(13,F(5,12)),(17,F(7,16)),
       (23,F(1,3)),(19,F(4,9)),(29,F(5,9)))
P={3,5,23,29}
H=1+max(int(1+(p-2)*d) for p,d in fresh)

def ceil(v,d):
    return -(-v//d)
def up(x):
    return ceil(x.numerator,x.denominator)

def transform(n,grade,pden,delta,base_num,base_den,value):
    z=F(grade*n-1,pden)
    c=1/(1-delta)
    k=1/(1-min(delta,z))
    B=F(base_num,base_den)
    return value+up(c*max(F(0),z-delta)*UNIT+max(k*B,c*B-(c-k)*UNIT/c))

def geometric(V,p,delta,grade,cap):
    vals,slope,intercept=V
    pden=p-2
    c=1/(1-delta)
    first=F(p-1,p*pden)
    probabilities=[F((p-1)**2,pden*p**d) for d in range(2,cap+1)]
    tail_mass=first/p**(cap-1)
    tail_moment=tail_mass*(cap+1+F(1,p-1))
    scale=lcm(first.denominator,tail_moment.denominator,*(w.denominator for w in probabilities))
    weights=[int(w*scale) for w in probabilities]
    base=[n*slope*int(tail_moment*scale)-v*int(first*scale) for n,v in enumerate(vals)]
    for d,w in enumerate(weights,2):
        mid=H//d
        for n in range(1,mid+1):
            base[n]+=w*vals[n*d]
        for n in range(mid+1,H+1):
            base[n]+=w*(slope*n*d+intercept)
    # Above this stage's cutoff, kappa equals c and the immediate cost is affine.
    threshold=F(1+pden*delta,grade)
    first_linear=up(threshold)
    result=[0]*(H+1)
    for n in range(1,min(first_linear,H+1)):
        result[n]=transform(n,grade,pden,delta,base[n],scale,vals[n])
    a,b=delta.as_integer_ratio()
    coeff_d=scale*pden*(b-a)
    immediate=scale*UNIT*b*grade
    shift=scale*UNIT*(b+a*pden)
    for n in range(max(1,first_linear),H+1):
        result[n]=vals[n]+ceil(pden*b*base[n]+immediate*n-shift,coeff_d)
    next_slope=up((1+c/pden)*slope+c*grade*UNIT/pden)
    next_intercept=up(intercept-c*(delta+F(1,pden))*UNIT)
    return result,next_slope,next_intercept

def bernoulli(A,B,p,delta,grade):
    vals,slope,intercept=A
    bigger,new_slope,new_intercept=B
    den=p-1
    c=1/(1-delta)
    out=[0]+[transform(n,grade,den,delta,bigger[n]-vals[n],den,vals[n])
             for n in range(1,H+1)]
    return (out,up((1-c/den)*slope+c*(new_slope+grade*UNIT)/den),
            up((1-c/den)*intercept+c*new_intercept/den-c*(delta+F(1,den))*UNIT))

V=([0]*(H+1),0,0)
for p,d in reversed(fresh):
    V=geometric(V,p,d,1,8)
states=[V]*6
for p,d in reversed(core):
    if p in P:
        states=[geometric(x,p,d,2**j,24) for j,x in enumerate(states)]
    else:
        states=[bernoulli(x,y,p,d,2**j) for j,(x,y) in enumerate(zip(states,states[1:]))]
answer=F(states[0][0][1],UNIT)
assert answer == F(99580107281625517583, 10**20)
# This scalar term is independently replayed by check_agy_off_parent_all_fresh.py.
late = F(416869251014722465947437, 10**26)
assert answer + late < 1
print("Independent directed upper for coupled prefix", answer, float(answer))
print("Combined upper with separately checked late scalar", answer + late, float(answer + late))
