"""Disjoint 35/55 fixture and a lower evaluation of its frozen envelope."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, lcm
import platform

LIMIT = 60_000
SCALE = 10**24
AXES = (7, 11, 13, 17, 19, 23)
CORNERS = ("000000", "110000", "111111")
B_OCC = F(846935029196585294745611823716591, 903526123500000000000000000000000)
EARLY = dict(zip(
    (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97),
    (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17, 23, 23, 23, 23),
))


def primes_up_to(limit):
    flags = bytearray(b"\1") * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((limit-p*p)//p+1)
    return [p for p in range(5, limit+1) if flags[p]]


def coefficients(p):
    if p == 5:
        bare, higher = 1, 1
    elif p <= 11:
        bare, higher = 2, 2
    elif p <= 151:
        bare, higher = 3 + sum(p > border for border in (23, 61, 113)), 3
    else:
        bare, higher = p.bit_length()-2, 1
    if p <= 7:
        delta = F(0)
    elif p <= 97:
        delta = F(EARLY[p], p-2)
    else:
        delta = F(31, 100) if p <= 3000 else F(89, 200)
    return bare, higher, delta


def survive(p, bare, higher):
    return 1 - F(bare, p) - F(higher, p*(p-1))


def first_cap(p):
    bare, higher, delta = coefficients(p)
    return 1 / (p * survive(p, bare, higher) * (1-delta))


def floor(value):
    return value.numerator // value.denominator


def lower_corners(primes):
    cutoff = max(
        1 + (p-1) * survive(p, bare - (p in AXES), higher) * delta
        for p in primes for bare, higher, delta in (coefficients(p),)
    )
    states = {1}
    for prime_factor in (2, 3, 5, 7):
        expanded = set()
        for n in states:
            while n < cutoff:
                expanded.add(n)
                n *= prime_factor
        states = expanded
    states = sorted(states)
    index = {v: k for k, v in enumerate(states)}
    targets = [
        [index[m*n] for n in states if m*n < cutoff] for m in range(2, 11)
    ]
    assert len(states) == 467
    rank = len(primes) + 1
    tail_coeff = F(32, 27) * F(100, 99)**3 / (rank**2 * 8**2 * (2*8-12))
    result = {}
    for bits in CORNERS:
        selector = dict(zip(AXES, map(int, bits)))
        mean = cubic = SCALE
        charge = 0
        masses = [SCALE] + [0] * (len(states)-1)
        for p in primes:
            a, b, delta = coefficients(p)
            a -= 1 - selector.get(p, 1)
            s = survive(p, a, b)
            first = 1 / (p*s*(1-delta))
            d = (p-1)*s
            z_num, z_den = (1+d*delta).as_integer_ratio()
            put = sum((z_num-z_den*n)*mass for n, mass in zip(states, masses)
                      if z_den*n < z_num)
            current = F(z_den*mean - z_num*SCALE + put, z_den*d*(1-delta))
            charge += max(0, floor(current))

            # Dropping every factor >10 only removes nonnegative put terms.
            # Retain the exact law at factor 10 instead of clipping higher factors.
            weights = [1-first] + [first*F(p-1, p**(k-1)) for k in range(2, 11)]
            den = lcm(*(w.denominator for w in weights))
            numerators = [int(den*w) for w in weights]
            updated = [numerators[0]*mass for mass in masses]
            for weight, destinations in zip(numerators[1:], targets):
                for mass, target in zip(masses, destinations):
                    updated[target] += weight*mass
            masses = [mass // den for mass in updated]
            mean = floor(mean*(1+first*F(p, p-1)))
            cubic = floor(cubic*(1+first*F(p*(7*p*p-2*p+1), (p-1)**3)))
        # This is a lower evaluation of the formula used for the algorithm's
        # prescribed tail allowance, not a lower bound on the true coverage tail.
        result[bits] = F(charge+floor(cubic*tail_coeff), SCALE)
        print(f"CORNER {bits} {result[bits]}", flush=True)
    return result


def s(height, level):
    if level > height:
        return F(0)
    return F(3**(height-level+1)-1, 3**height+1)


def rows_for(height):
    pure = [(3, 0)] + [(3**i, 1+3**(i-1)) for i in range(2, height+1)]
    assert all(b % u != a for (u, a), (v, b) in combinations(pure, 2))
    max_level = min(7, height)
    phases = {35: (0,) + (2,)*max_level,
              55: (0, 1) + (7,)*(max_level-1)}
    mixed_rows = {
        d: [(3**i*d, i + d*((a-i)*pow(d, -1, 3**i) % 3**i))
            for i, a in enumerate(digits)]
        for d, digits in phases.items()
    }
    all_rows = pure + mixed_rows[35] + mixed_rows[55]
    assert len(set(modulus for modulus, _ in all_rows)) == len(all_rows)
    assert all(0 <= residue < modulus and modulus % 2 for modulus, residue in all_rows)
    return pure, phases, mixed_rows


def verify_geometry(height):
    pure, phases, rows = rows_for(height)
    live = [t for t in range(3**height) if all(t % m != a for m, a in pure)]
    assert len(live) == (3**height+1)//2
    for i in range(1, height+1):
        counts = [0] * 3**i
        for t in live:
            counts[t % 3**i] += 1
        assert max(counts) == counts[2] == 3**(height-i)
    repeat_sets = {}
    weighted = F(0)
    for d, digits in phases.items():
        counts = [sum(t % 3**i == a for i, a in enumerate(digits)) for t in live]
        repeat_sets[d] = {t for t, n in zip(live, counts) if n > 1}
        extras = sum(n-1 for n in counts)
        expected = (sum(3**(height-i) for i in range(1, min(7,height)+1)) if d == 35
                    else (3**(height-1)+1)//2
                    + sum(3**(height-i) for i in range(2, min(7,height)+1)))
        assert extras == expected
        for i, ((modulus, residue), a) in enumerate(zip(rows[d], digits)):
            assert modulus == d*3**i and residue % d == i and residue % 3**i == a
        weighted += F(extras, len(live))*first_cap(5)*first_cap(d//5)
    assert repeat_sets[35].isdisjoint(repeat_sets[55])
    return weighted


def fixed_and_bare_lower(height, primes):
    fixed = 0
    bare = F(0)
    for p in primes:
        a, b, _ = coefficients(p)
        cp = first_cap(p)
        higher = s(height, b)/(p-1)
        if p in AXES:
            fixed += floor(SCALE*cp*higher)
            excess = s(height, a)
            if p == 7 and height == 7:
                # On the chosen feasible occupancy tower, level 7 duplicates
                # level zero at p=7 to respect the seven available residues.
                excess -= F(2, 3**height+1)
            bare += cp*excess
        else:
            fixed += floor(SCALE*cp*(higher+s(height,a)))
    # Omit the two nonnegative pure-tail allowances entirely for a lower check.
    return F(fixed, SCALE), bare


def main():
    print(f"HOST {platform.system()} {platform.machine()} Python {platform.python_version()}", flush=True)
    primes = primes_up_to(LIMIT)
    corners = lower_corners(primes)
    for height in range(1, 8):
        mixed = verify_geometry(height)
        first = F(2*3**(height-1),3**height+1)
        second = F(2*3**(height-2),3**height+1) if height>=2 else F(0)
        # Place levels 0..h of every varied bare-prime column above the
        # same nested intact ternary branch (level zero is global).
        box = (1-first, first-second, second)
        for p in AXES:
            a, _, _ = coefficients(p)
            q = first if a == 2 else second
            e = s(height, a)
            assert e <= s(height, a) and q+e == s(height, a-1)
        fixed, bare = fixed_and_bare_lower(height, primes)
        refined = sum(w*corners[c] for w, c in zip(box,CORNERS))+fixed+bare+mixed
        simple = B_OCC-(1-s(height,1))/3+mixed
        print(f"HEIGHT {height} MIXED {mixed} FIVE_ONLY {simple} REFINED_LOWER {refined} DECIMAL {float(refined):.12f}", flush=True)

        if height == 5:
            assert refined == F(42838733467919432813796757349291,
                                42824470500000000000000000000000) > 1
        if refined >= 1:
            print(f"WITNESS {height} MARGIN {refined-1} ROWS {rows_for(height)[2]}", flush=True)
    asym_mixed = (F(2,35)*sum(F(2,3**i) for i in range(1,8))
                  +F(3,88)*(F(1,3)+sum(F(2,3**i) for i in range(2,8))))
    print(f"LIMIT FIVE_ONLY {B_OCC+asym_mixed}", flush=True)


if __name__ == "__main__":
    main()
