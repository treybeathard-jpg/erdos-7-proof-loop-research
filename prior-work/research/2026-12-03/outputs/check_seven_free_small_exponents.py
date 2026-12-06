"""Directed-integer 7-free scalar comparison, with arbitrary exterior powers."""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path


UNIT = 10**27
STAGE11_TO97 = (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17,
                23, 23, 23, 23)


def upper(value, divisor):
    return -(-value // divisor)


def primes_up_to(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p, live in enumerate(sieve) if live]


def cap_mass(p):
    # Unconditioned-inflation survival cap at the first positive p-depth.
    return F(p-1, p*(p-2))


def cut_law(p, c, maximum):
    first = c * cap_mass(p)
    assert first <= 1
    return [F(1)-first] + [first * F(p-1, p**(d-1)) for d in range(2, maximum+1)]


def moment_increment(p):
    # sum_{e>=1} ((e+1)^3 - e^3) (p-1)/(p-2) p^(-e)
    r = F(1, p)
    return F(p-1, p-2)*(7*r-2*r*r+r*r*r)/(1-r)**3


def run(caps3, limit, height5=None, floor5=None, factor5=F(1), caps5=None, overrides=None, sharp_tail=False, density5=None, cap_large_factors=False):
    all_primes = primes_up_to(limit)
    ps = [p for p in all_primes if p >= 11]
    early = dict(zip((p for p in ps if p <= 97), STAGE11_TO97, strict=True))
    schedule = [F(early[p],p-2) if p <= 97 else F(31,100) if p <= 3000 else
                F(89,200) if p <= 60_000 else F(1,2)
                for p in ps]
    if overrides:
        schedule = [overrides.get(p,delta) for p,delta in zip(ps,schedule)]
    assert max(schedule) <= F(1,2)
    max_put = max(1+(p-2)*delta for p, delta in zip(ps, schedule))
    smooth = {1}
    for prime in (2,3,5,7):
        enlarged = set()
        for n in smooth:
            while n < max_put:
                enlarged.add(n)
                n *= prime
        smooth = enlarged
    values = sorted(smooth)
    index = {n:i for i,n in enumerate(values)}
    maps = [[index[d*n] for n in values if d*n < max_put] for d in range(2,9)]

    # Let Y <= X be the restarted product. On a discarded large factor,
    # restart the whole product at 1. Thus its put always upper bounds X's.
    a,b,c3 = caps3
    law3 = (1-a,a-b,b-c3,c3)
    if density5 is not None:
        tails5 = [F(1)] + [density5 / 5**e for e in range(1,9)]
        law5 = [a-b for a,b in zip(tails5,tails5[1:])]
        mean5 = 1+density5/4
        cube5 = 1+density5*F(3,4)*moment_increment(5)
    elif height5 is None and caps5 is None:
        law5 = cut_law(5,F(1),7)
        mean5 = F(4,3)
        cube5 = 1+moment_increment(5)
    else:
        if caps5 is None:
            live5 = floor5 if floor5 is not None else 5**height5-(5**height5-1)//4
            caps5 = [factor5 * F(5**(height5-e),live5) for e in range(1,height5+1)]
        tails5 = [F(1),*caps5,F(0)]
        law5 = [a-b for a,b in zip(tails5,tails5[1:])]
        mean5 = sum(d*m for d,m in enumerate(law5,1))
        cube5 = sum(d**3*m for d,m in enumerate(law5,1))
    missing = F(1)-sum(law5)
    if cap_large_factors:
        law5 = list(law5)
        law5[-1] += missing
        missing = F(0)
    raw = [missing] + [F(0)]*(len(values)-1)
    for i, m3 in enumerate(law3,1):
        for j, m5 in enumerate(law5,1):
            raw[index[i*j]] += m3*m5
    state = [upper(UNIT*x.numerator,x.denominator) for x in raw]
    mean = (1+sum(caps3))*mean5
    mean = upper(mean.numerator*UNIT,mean.denominator)
    cube = sum(d**3*m for d,m in enumerate(law3,1))*cube5
    cube = upper(cube.numerator*UNIT,cube.denominator)

    loss = 0
    for p, delta in zip(ps, schedule):
        x,y = delta.numerator,delta.denominator
        num_cut = y+(p-2)*x
        put_numerator = 0
        for n,m in zip(values,state):
            if n*y >= num_cut:
                break
            put_numerator += (num_cut-n*y)*m
        loss += upper(y*mean-num_cut*UNIT+put_numerator, (p-2)*(y-x))

        c = F(y,y-x)
        geometric = cut_law(p,c,8)
        reset = 1-sum(geometric)
        if cap_large_factors:
            geometric[-1] += reset
            reset = F(0)
        den = lcm(*(t.denominator for t in geometric),reset.denominator)
        probs = [t.numerator*(den//t.denominator) for t in geometric]
        new = [m*probs[0] for m in state]
        new[0] += UNIT*reset.numerator*(den//reset.denominator)
        for inds,weight in zip(maps,probs[1:]):
            for m,k in zip(state,inds):
                new[k] += m*weight
        state = [upper(m,den) for m in new]
        f = 1+c/(p-2)
        mean = upper(mean*f.numerator,f.denominator)
        f = 1+c*moment_increment(p)
        cube = upper(cube*f.numerator,f.denominator)

    b = len(all_primes)-1
    log_bound = 8
    while 11**(log_bound+1) < b*4**(log_bound+1):
        log_bound += 1
    assert 11**log_bound < b*4**log_bound  # e < 11/4 and log(b) > log_bound
    assert 14*(limit+1)**2 < 15*(limit-1)*limit
    # For p>LIMIT and delta=1/2, third-moment growth is bounded by
    # 1+15/(p-1). DLLY Lemma 2.10 with L=8, beta=15 then bounds the tail.
    cubic = F(32,27) if height5 == 3 or sharp_tail else F(64,27)
    coefficient = cubic*F(limit,limit-1)**3 / (b*b*log_bound**2*(2*log_bound-15+3))
    tail = upper(cube*coefficient.numerator,coefficient.denominator)
    return F(loss, UNIT), F(tail, UNIT), len(all_primes), log_bound


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--cutoff', type=int, default=600000)
    parser.add_argument('--unbounded-height5', action='store_true')
    parser.add_argument('--height5-three', action='store_true')
    parser.add_argument('--floor5', type=int)
    parser.add_argument('--eight-leaf-reference', action='store_true')
    parser.add_argument('--phase-case', choices=('27-ineffective','27-opposite','15-short','ten-leaf'))
    parser.add_argument('--conditional-quinary', choices=('separate','depleted-heavy'))
    parser.add_argument('--all-height-three', action='store_true')
    parser.add_argument('--arbitrary-five-avoid-45', action='store_true')
    parser.add_argument('--arbitrary-five-phase-case', choices=('15-short','27-ineffective','27-opposite'))
    parser.add_argument('--exclude-ternary-height-three', action='store_true')
    parser.add_argument('--extra-675', action='store_true', help='allow one additional class at modulus 675')
    args = parser.parse_args()
    if args.exclude_ternary_height_three or args.extra_675:
        raw = json.loads(Path(__file__).with_name('seven-free-unbounded-five-inputs.json').read_text(encoding='utf-8'))
        overrides = {int(p):F(value) for p,value in raw['early_overrides'].items()}
        bins = [(left,right,F(delta)) for left,right,delta in raw['threshold_bins']]
        for p in primes_up_to(max(right for _,right,_ in bins)):
            for left,right,value in bins:
                if left < p <= right:
                    overrides[p] = value
                    break
        caps = (F(9,14),F(3,14),F(1,14))
        density=F(raw['quinary_density'])
        limit = 5000000 if args.extra_675 else args.cutoff
        finite, tail, _, _ = run(caps,limit,overrides=overrides,sharp_tail=True,density5=density,
                                 cap_large_factors=limit>raw['exterior_cutoff'])
        joint = run_path(str(Path(__file__).with_name('check_seven_free_put_discount.py')))
        q = tuple(density/5**e for e in range(1,16))
        future,end = (24000,4500) if args.extra_675 else (raw['joint_future'],raw['joint_end'])
        prefix = joint['finite_discounts'](overrides,future=future,end=end)
        gain = joint['replay'](caps,*prefix,caps5=q,last_tail=density/5**16)
        extra = F(2,385) if args.extra_675 else F(0)
        total = finite+tail+F(raw['head_bound'])+extra-gain
        print('finite exterior <=',finite,'exterior tail <=',tail,'joint discount >=',gain)
        print('directed comparison <=',total,float(total))
        expected = {600000:F(76947500057772714461466716063,77000000000000000000000000000),
                    1200000:F(76700306492633267994965385539,77000000000000000000000000000)}
        if args.extra_675:
            assert total == F(76980762888024737177760308337,77000000000000000000000000000)
            assert total < 1
        elif limit in expected:
            assert total == expected[limit] and total < 1
        raise SystemExit(0)
    if args.arbitrary_five_avoid_45 or args.arbitrary_five_phase_case:
        case = 'avoid-45' if args.arbitrary_five_avoid_45 else args.arbitrary_five_phase_case
        caps,head,expected = {
            'avoid-45': ((F(1,2),F(1,4),F(1,8)),F(9,40),F(492900588009427241034506173,500000000000000000000000000)),
            '15-short': ((F(9,14),F(3,14),F(1,14)),F(13,42)-F(2,35),F(20308976359004843110080950051,21000000000000000000000000000)),
            '27-ineffective': ((F(9,15),F(3,15),F(1,15)),F(13,45),F(8645154663972712043534062967,9000000000000000000000000000)),
            '27-opposite': ((F(8,14),F(3,14),F(1,14)),F(2,7),F(1351747461016110473995942501,1400000000000000000000000000)),
        }[case]
        raw = json.loads(Path(__file__).with_name('seven-free-nonproduct-schedule.json').read_text(encoding='utf-8'))
        overrides = {int(p):F(value) for p,value in raw.items()}
        finite, tail, _, _ = run(caps,args.cutoff,overrides=overrides,sharp_tail=True)
        joint = run_path(str(Path(__file__).with_name('check_seven_free_put_discount.py')))
        q = tuple(F(4,3*5**e) for e in range(1,8))
        gain = joint['replay'](caps,*joint['finite_discounts'](overrides),caps5=q,last_tail=F(4,3*5**8))
        total = finite+tail+head-gain
        print('head <=',head,'exterior <=',finite+tail,'joint discount >=',gain)
        print('directed comparison <=',total,float(total))
        if args.cutoff == 600000:
            assert total == expected and total < 1
        raise SystemExit(0)
    if args.all_height_three:
        caps = (F(9,14),F(3,14),F(1,14))
        q = (F(7,20),F(7,100),F(7,500))
        raw = json.loads(Path(__file__).with_name('seven-free-nonproduct-schedule.json').read_text(encoding='utf-8'))
        overrides = {int(p):F(value) for p,value in raw.items()}
        assert len(overrides) == 32 and max(overrides) == 151
        finite, tail, _, _ = run(caps,args.cutoff,3,caps5=q,overrides=overrides)
        joint = run_path(str(Path(__file__).with_name('check_seven_free_put_discount.py')))
        head = F(37,280)
        gain = joint['replay'](caps,*joint['finite_discounts'](overrides),caps5=q)
        total = finite+tail+head-gain
        print('head <=',head,'finite exterior <=',finite,'exterior tail <=',tail,'joint discount >=',gain)
        print('directed comparison <=',total,float(total))
        if args.cutoff == 600000:
            assert total == F(3455468676157955507885083981,3500000000000000000000000000)
            assert total < F(99,100)
        raise SystemExit(0)
    if args.conditional_quinary:
        caps = (F(9,14), F(3,14), F(1,14))
        separate = args.conditional_quinary == 'separate'
        q = (F(67,200) if separate else F(7,20), F(7,100), F(7,500))
        head = F(1977,14000) if separate else F(227,1750)-F(6,1000)
        distribution5 = (665,265,56,14) if separate else (325,140,28,7)
        finite, tail, _, _ = run(caps,args.cutoff,3,caps5=q)
        joint = run_path(str(Path(__file__).with_name('check_seven_free_joint_discount.py')))
        gain = joint['forward'](*joint['backward']({}), (5,6,2,1), distribution5)
        total = finite+tail+head-gain
        print(args.conditional_quinary, 'head <=',head,'joint discount >=',gain)
        print('directed comparison <=',total,float(total))
        if args.cutoff == 600000:
            assert total < 1
        raise SystemExit(0)
    if args.phase_case:
        case = args.phase_case
        caps,head,factor = {
            '27-ineffective': ((F(9,15), F(3,15), F(1,15)), F(31,94)*F(13,15), F(1)),
            '27-opposite': ((F(8,14), F(3,14), F(1,14)), F(31,94)*F(12,14), F(1)),
            '15-short': ((F(9,14), F(3,14), F(1,14)), F(403-75,14*94), F(1)),
            'ten-leaf': ((F(3,5), F(1,5), F(1,10)), F(50,37)*F(9,10)*(F(31,94)-F(13,50)), F(50,37)),
        }[case]
        finite, tail, _, _ = run(caps,args.cutoff,3,94,factor)
        total = finite+tail+head
        print(case, 'directed comparison <=',total,float(total))
        if args.cutoff == 600000:
            assert total < 1
        raise SystemExit(0)
    if args.eight_leaf_reference:
        assert not args.unbounded_height5 and not args.floor5
        leaves = (5,7,8,13,14,17,22,25)
        assert all(t % 3 and t % 9 != 1 and t != 4 and t % 9 != 2 for t in leaves)
        caps = tuple(F(max(sum(t % 3**e == r for t in leaves)
                           for r in range(3**e)), len(leaves)) for e in range(1,4))
        assert caps == (F(1,2),F(1,4),F(1,8))
        finite,tail,_,_ = run(caps,args.cutoff,3,94)
        fixture = finite+tail+F(31,188)
        without45 = finite+tail+(F(31,2)+F(6,4)+F(31,8))/94
        print('Explicit 403-cell placement <=',fixture,float(fixture))
        print('General eight-leaf obstruction <=',without45,float(without45))
        if args.cutoff == 600000:
            assert fixture < F(939,1000) and without45 < F(996,1000)
        raise SystemExit(0)
    height5 = None if args.unbounded_height5 else 3 if args.height5_three else 2
    caps3 = (F(9,14),F(3,14),F(1,14))
    finite, tail, prime_count, log_bound = run(caps3, args.cutoff, height5, args.floor5)
    print('primes through cutoff:',prime_count,'tail log lower bound:',log_bound)
    print('finite later stages <=', finite, float(finite))
    print('infinite tail <=', tail, float(tail))
    u5 = {2:F(6,args.floor5 or 19),3:F(31,args.floor5 or 94),None:F(1,3)}[height5]
    total = finite + tail + sum(caps3)*u5
    print('full scalar comparison <=', total, float(total))
    if args.cutoff == 600000 and height5 == 2 and args.floor5 is None:
        assert total == F(66084899988347783639510390513,66500000000000000000000000000)
        assert total < F(497,500)
    if args.cutoff == 600000 and height5 == 3:
        floor5 = args.floor5 or 94
        if floor5 == 99:
            assert total == F(692662865037626473843108041161,693000000000000000000000000000)
            assert total < 1
        if floor5 in (94,95):
            needed = upper(((1-finite-tail)*14*floor5).numerator,
                           ((1-finite-tail)*14*floor5).denominator)
            assert needed == {94:351,95:362}[floor5]
            print('necessary occupied cells:',needed)
