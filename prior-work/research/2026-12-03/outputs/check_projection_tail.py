"""The exterior-tail margin for high-prime duplicate cofactors."""

from fractions import Fraction as F
import json
from pathlib import Path

from runpy import run_path


HERE=Path(__file__).resolve().parent
BASE=run_path(str(HERE/'check_seven_free_small_exponents.py'))
moment_increment=BASE['moment_increment']
primes_up_to=BASE['primes_up_to']
upper=BASE['upper']
N=1200000
SCALE=10**27


def run():
    raw=json.loads((HERE/'seven-free-unbounded-five-inputs.json').read_text(encoding='utf-8'))
    early={int(p):F(d) for p,d in raw['early_overrides'].items()}
    ps=primes_up_to(N)
    J=len(ps)
    J_far=7*J
    far_primes=primes_up_to(10000000)
    far=far_primes[J_far-1]
    assert far==9772811
    b=J-1
    # e<11/4 and e>8/3, obtained from the exponential series.
    assert 11**11 < b*4**11
    assert 9*(J_far-1)<64*(J-1)
    # p>=N is sufficient for both doubled-tail estimates.
    assert 14*N*N<=15*(N-3)*(N-1)
    assert 8*(N-1)**3<=9*(N-3)**3
    sharp=F(32,27)*F(N,N-1)**3/(b*b*11**2*(22-15+3))
    multiplier=F(9,49)*F(13,11)**15
    mass=upper(48*SCALE,11)
    for p in far_primes[4:J_far]:
        mass=upper(mass*p,p-2)
    word_mass=F(mass,SCALE)
    ignored=word_mass*(F(5,11*5**8)+F(22,9)*(F(1,11**7)+F(1,6*11**6)))
    assert ignored < F(3,10000)

    def phase_tail(caps3):
        c3_3=1+sum((3*e*e+3*e+1)*a for e,a in enumerate(caps3,1))
        c5_3=1+moment_increment(5)
        init=c3_3*c5_3*SCALE
        moment=upper(init.numerator,init.denominator)
        for p in ps:
            if p<=7:
                continue
            delta=early.get(p,F(31,100) if p<=3000 else F(89,200) if p<=60000 else F(1,2))
            factor=1+moment_increment(p)/(1-delta)
            moment=upper(moment*factor.numerator,factor.denominator)
        cap=sharp * F(moment,SCALE)
        return F(upper(SCALE*cap.numerator,cap.denominator),SCALE)

    initial=[
        ('45 phase',F(492900588009427241034506173,500000000000000000000000000),phase_tail((F(1,2),F(1,4),F(1,8)))),
        ('15 phase',F(20308976359004843110080950051,21000000000000000000000000000),phase_tail((F(9,14),F(3,14),F(1,14)))),
        ('height three',F(76700306492633267994965385539,77000000000000000000000000000),F(1492842779388945111453507,SCALE)),
    ]
    print('Prime index at N:',J,'Largest prime cutoff:',far,'at index',J_far)
    print('Marked high-exponent row allowance:',float(ignored))
    for name,base,tail in initial:
        extra=tail*multiplier
        total=base+extra+ignored
        print(name,'early moment tail bound:',tail,'new double tail <=',float(extra),'total',float(total))
        assert total<1


if __name__=='__main__':
    run()
