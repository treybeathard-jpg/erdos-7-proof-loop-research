"""Directed scalar certificate for distinct composite labels and repeated bare primes."""

from fractions import Fraction as F
from math import isqrt, lcm


UNIT = 10**22
LIMIT = 60000


def up(numerator, denominator):
    return -(-numerator // denominator)


def scale(value):
    return up(UNIT * value.numerator, value.denominator)


def sieve(limit):
    flags = bytearray(b'\1') * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (limit - p*p) // p)
    return [p for p, flag in enumerate(flags) if flag]


def threshold(p):
    if p == 5:
        return F(0)
    if p == 7:
        return F(1, 3)
    if p <= 97:
        early = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                 59, 61, 67, 71, 73, 79, 83, 89, 97)
        cuts = (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17, 23, 23, 23, 23)
        return F(dict(zip(early, cuts))[p], p - 2)
    return F(31, 100) if p <= 3000 else F(89, 200)


def all_heights_caps(primes):
    caps = [2, 3, 3, 3]
    cap, width = 4, 2
    while len(caps) < len(primes):
        caps.extend([cap] * width)
        cap += 1
        width *= 2
    assert sum(F(3)**(1-a) for a in (2, 3, 3, 3)) + F(2, 27)/(1-F(2, 3)) == F(8, 9)
    return dict(zip(primes, caps))


def compare(bare_five, bare_other=3, sharp=False, all_heights=False, pure_power_repeats=False):
    primes = sieve(LIMIT)
    variable_caps = all_heights_caps([p for p in primes if p >= 5]) if all_heights else {}
    stages = []
    for p in primes:
        if p < 5:
            continue
        copies = variable_caps.get(p, bare_five if p == 5 else bare_other)
        den = F(p - 1 - copies) + (F(copies - 1, p) if sharp else 0)
        delta = F(0) if sharp and p == 7 else threshold(p)
        if pure_power_repeats:
            assert bare_five == 1 and bare_other == 3 and not sharp and not all_heights
            if p == 5:
                den = F(13, 5)
            if p == 7:
                delta = F(0)
        first = F(p - 1, p) / den / (1 - delta)
        assert 0 <= first <= 1
        stages.append((p, den, delta, first))

    cutoff = max(1 + den * delta for _, den, delta, _ in stages)
    states = {1}
    for factor in (2, 3, 5, 7):
        extended = set()
        for n in states:
            while n < cutoff:
                extended.add(n)
                n *= factor
        states = extended
    states = sorted(states)
    index = {n: i for i, n in enumerate(states)}
    targets = [[index[d*n] for n in states if d*n < cutoff] for d in range(2, 9)]
    masses = [UNIT] + [0] * (len(states) - 1)
    omitted = total = 0
    mean = cubic = UNIT
    for p, den, delta, first in stages:
        x, y = delta.as_integer_ratio()
        a, c = den.as_integer_ratio()
        cut = c*y + a*x
        put = cut * omitted
        for n, mass in zip(states, masses):
            if c*y*n >= cut:
                break
            put += (cut - c*y*n) * mass
        total += up(c*y*mean - cut*UNIT + put, a*(y-x))

        discarded = first / p**7
        omitted += scale(discarded)
        law = [1-first] + [first * F(p-1, p**(d-1)) for d in range(2, 9)]
        assert sum(law) + discarded == 1
        denominator = lcm(*(weight.denominator for weight in law))
        weights = [int(denominator * weight) for weight in law]
        moved = [weights[0] * mass for mass in masses]
        for weight, target in zip(weights[1:], targets):
            for mass, i in zip(masses, target):
                moved[i] += weight * mass
        masses = [up(mass, denominator) for mass in moved]
        growth = 1 + F(c*y, a*(y-x))
        mean = up(mean * growth.numerator, growth.denominator)
        growth = 1 + first * F(p*(7*p*p-2*p+1), (p-1)**3)
        cubic = up(cubic * growth.numerator, growth.denominator)

    b = len(primes) - 1
    ell = 8
    while 11**(ell+1) < b * 4**(ell+1):
        ell += 1
    assert 11**ell < b * 4**ell
    if all_heights:
        power = LIMIT.bit_length() - 1
        assert 100*(power+4) <= 2**power - 1
        assert 14*100*(LIMIT+1)**2 < 15*99*LIMIT**2
        inflation = F(100, 99)
    else:
        lower_denominator = LIMIT - bare_other
        assert 14*(LIMIT+1)**2 < 15*lower_denominator*LIMIT
        inflation = F(LIMIT, lower_denominator)
    tail_coefficient = F(32, 27) * inflation**3 / (b*b*ell*ell*(2*ell-12))
    tail = up(cubic * tail_coefficient.numerator, tail_coefficient.denominator)
    return F(total, UNIT), F(tail, UNIT)


if __name__ == '__main__':
    targets = {(1, 3, False): F(6617629500603047647601, 10**22),
               (2, 3, False): F(223134370109162529703, 250000000000000000000),
               (1, 4, True): F(8065981321673793288993, 10**22)}
    for (bare_five, bare_other, sharp), target in targets.items():
        finite, tail = compare(bare_five, bare_other, sharp)
        total = finite + tail
        assert total == target < 1
        print('Bare-five cap:', bare_five, '| Other bare cap:', bare_other)
        print('Finite charge:', finite, '| Tail charge:', tail)
        print('Total:', total, '≈', float(total))

    p5, p7, p11_plus = F(4, 15), F(9, 23), F(45, 308)
    for p in sieve(97):
        if p >= 11:
            # We may use the looser reference denominator p-4 here.
            assert F(p-1, p*(p-4))/(1-threshold(p)) <= p11_plus
    assert 2*F(100, 101*97) <= p11_plus
    maximum = p5*p7
    second = max(p5/5, p7/7, p7*p11_plus)
    assert second <= maximum
    assert targets[1, 3, False] + 2*(maximum+second) < 1
    print('Two repeated composite cofactors cannot bridge the gap:',
          targets[1, 3, False] + 2*(maximum+second))

    finite, tail = compare(2, sharp=True, all_heights=True)
    total = finite + tail
    assert total == F(1582586094360761872629, 2000000000000000000000) < 1
    print('All heights | Finite charge:', finite, '| Tail charge:', tail)
    print('Total:', total, '≈', float(total))

    finite, tail = compare(1, pure_power_repeats=True)
    total = finite + tail
    assert total == F(162274999588608420799, 250000000000000000000) < 1
    p5, p7, p11, p13 = F(4, 13), F(2, 7), F(45, 308), F(44, 351)
    for p in sieve(97):
        if p >= 13:
            assert F(p-1, p*(p-4))/(1-threshold(p)) <= p13
    assert 2*F(100, 101*97) <= p13
    biggest = (p5*p7, p5*p11, p7*p11)
    assert max(p5*p13, p5*p7/5) < biggest[-1]
    with_extras = total + 2*sum(biggest)
    assert with_extras < 1
    print('Shallow mixed projection | Finite charge:', finite, '| Tail charge:', tail)
    print('Total:', total, '≈', float(total))
    print('Adding extra phases at the three largest mixed labels:', with_extras, '≈', float(with_extras))
