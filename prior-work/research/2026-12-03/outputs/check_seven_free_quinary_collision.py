"""Directed-integer 7-free scalar comparison, with arbitrary exterior powers."""

from fractions import Fraction as F
from math import isqrt, lcm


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


def run(caps3, limit, height5=None, floor5=None, caps5=None):
    all_primes = primes_up_to(limit)
    ps = [p for p in all_primes if p >= 11]
    early = dict(zip((p for p in ps if p <= 97), STAGE11_TO97, strict=True))
    schedule = [F(early[p],p-2) if p <= 97 else F(31,100) if p <= 3000 else
                F(89,200) if p <= 60_000 else F(1,2)
                for p in ps]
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
    if height5 is None:
        law5 = cut_law(5,F(1),7)
        mean5 = F(4,3)
        cube5 = 1+moment_increment(5)
    else:
        live5 = floor5 if floor5 is not None else 5**height5-(5**height5-1)//4
        tails5 = [F(1)] + [F(5**(height5-e),live5) for e in range(1,height5+1)] + [F(0)]
        if caps5 is not None:
            tails5 = [F(1), *caps5, F(0)]
            assert all(left >= right for left, right in zip(tails5, tails5[1:]))
        law5 = [a-b for a,b in zip(tails5,tails5[1:])]
        mean5 = sum(d*m for d,m in enumerate(law5,1))
        cube5 = sum(d**3*m for d,m in enumerate(law5,1))
    raw = [F(1)-sum(law5)] + [F(0)]*(len(values)-1)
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
    cubic = F(32,27) if height5 == 3 else F(64,27)
    coefficient = cubic*F(limit,limit-1)**3 / (b*b*log_bound**2*(2*log_bound-15+3))
    tail = upper(cube*coefficient.numerator,coefficient.denominator)
    return F(loss, UNIT), F(tail, UNIT), len(all_primes), log_bound



if __name__ == '__main__':
    head3 = (F(9, 14), F(3, 14), F(1, 14))
    head5 = (F(1, 4), F(1, 16), F(1, 64))
    finite, tail, prime_count, log_bound = run(head3, 600000, 3, caps5=head5)
    head = sum(head3) * sum(head5) - (head3[0] + head3[1]) * head5[1]
    assert head == F(225, 896)
    total = finite + tail + head
    assert total == F(1397600979454746756318861703, 1400000000000000000000000000) < 1
    print('Quinary collision exclusion:', total, float(total))
    print('Exterior finite and tail upper bounds:', finite, tail)
