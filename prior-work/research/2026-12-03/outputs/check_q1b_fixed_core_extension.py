"""Replay the fixed near-cover and certify its 31/37 extension capacity."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
AUXILIARY_PRIMES = (3, 5, 23, 29)
DONOR_PRIMES = (7, 11, 13, 17, 19)
M = prod(DONOR_PRIMES)
ALL_DONOR_POINTS = (1 << M) - 1


def read(name):
    return json.loads((HERE / name).read_text(encoding='utf-8'))


def auxiliary_part(modulus):
    result = 1
    for p in AUXILIARY_PRIMES:
        while modulus % p == 0:
            result *= p
            modulus //= p
    return result


@cache
def donor_mask(d, residue):
    mask = 1 << residue
    block = d
    while block < M:
        mask |= mask << block
        block *= 2
    return mask & ALL_DONOR_POINTS


def records_from_fixtures(core, rows31, rows37, pair):
    period, seed_rows = run_path(str(HERE / 'check_agy_five_colour_lift.py'))['check_seed']()
    assert period == M
    parents = set(seed_rows)
    assert all((d, r) in parents for a, b, d, r in core['nonfresh'])
    unfresh = [(a, b, 1, 0, -1, -1) for a, b in core['aux']]
    unfresh += [(a, b, d, r, -1, -1) for a, b, d, r in core['nonfresh']]
    unary = [(a, 0, d, r, i, -1) for d, a, r, i in rows31]
    unary += [(a, 1 % a, d, r, -1, j) for d, a, r, j in rows37]
    paired = [(a, pair['y'] % a, d, r, i, j) for d, a, r, i, j in pair['rows']]
    records = unfresh + unary + paired
    assert all(auxiliary_part(a) == a and M % d == 0 and 0 <= r < d and 0 <= b < a
               and -1 <= i < 31 and -1 <= j < 37 for a, b, d, r, i, j in records)

    def label(row):
        a, _, d, _, i, j = row
        return a * d * (31 if i >= 0 else 1) * (37 if j >= 0 else 1)

    all_labels = [label(row) for row in records]
    assert len(all_labels) == len(set(all_labels))
    assert all(m > 1 and m % 2 for m in all_labels)
    return records, [label(row) for row in unary + paired]


def residual_replay(records):
    """Group the auxiliary points by exact active row sets, then count fresh/donor misses."""
    H = lcm(*(a for a, _, _, _, _, _ in records))
    active_rows = [0] * H
    for index, (a, b, _, _, _, _) in enumerate(records):
        for y in range(b, H, a):
            active_rows[y] |= 1 << index
    groups = Counter(active_rows)
    uncovered = 0
    for active, weight in groups.items():
        core_hit = 0
        cover31 = [0] * 31
        cover37 = [0] * 37
        paired = defaultdict(int)
        while active:
            bit = active & -active
            active ^= bit
            _, _, d, r, i, j = records[bit.bit_length()-1]
            mask = donor_mask(d, r)
            if i < 0 and j < 0:
                core_hit |= mask
            elif i < 0:
                cover37[j] |= mask
            elif j < 0:
                cover31[i] |= mask
            else:
                paired[i, j] |= mask
        if core_hit == ALL_DONOR_POINTS:
            continue
        core_miss = ALL_DONOR_POINTS ^ core_hit
        for i, first in enumerate(cover31):
            miss = core_miss & ~first
            for j, second in enumerate(cover37):
                uncovered += weight * (miss & ~(second | paired.get((i, j), 0))).bit_count()
    assert (uncovered, H*M*31*37) == (235982473918, 5757469242525)
    print('Full CRT residual:', uncovered, '/', H*M*31*37, 'across', len(groups), 'auxiliary patterns')
    return Fraction(uncovered, H*M*31*37)


def extension_capacity(core, used_fresh, residual):
    H = core['aux_period']
    assert all(H % a == 0 for a, _ in core['aux'])
    outside_fragment = [y for y in range(H) if all(y % a != b for a, b in core['aux'])]
    divisors = [g for g in range(1, H+1) if H % g == 0]
    caps = {g: Fraction(g * max(Counter(y % g for y in outside_fragment).values()), H)
            for g in divisors}

    def grouped_label_sum(g):
        # A prime exponent can run above v_p(H) only if g already contains that whole power.
        return Fraction(1, g) * prod(Fraction(p, p-1) for p in AUXILIARY_PRIMES if (H // g) % p)

    assert sum(grouped_label_sum(g) for g in divisors) == prod(Fraction(p, p-1) for p in AUXILIARY_PRIMES)
    aux_mass = sum(caps[g] * grouped_label_sum(g) for g in divisors)
    base = aux_mass * prod(1 + Fraction(1, p) for p in DONOR_PRIMES)
    debit = sum(caps[gcd(auxiliary_part(m), H)] / m for m in used_fresh)
    fresh_factor = Fraction(31, 30) * Fraction(37, 36)
    available = base * (fresh_factor - 1) - debit
    assert available == Fraction(36985049, 1181592225) < residual
    print('All unused 31/37 labels:', available, '<', residual)
    third_limit = 1 + base * fresh_factor / (residual - available)
    assert 143 < third_limit < 144
    print('Maximum allowable third-prime parameter:', third_limit, '< 144')
    return residual - available


def new_prime_tail(gap):
    """Half-distortion cubic charges from 251 and a directed infinite tail."""
    cutoff = 100_000
    primality = bytearray(b'\1')*(cutoff+1)
    primality[:2] = b'\0\0'
    for p in range(2, isqrt(cutoff)+1):
        if primality[p]:
            primality[p*p:cutoff+1:p] = b'\0'*((cutoff-p*p)//p+1)
    odd_prime_count = sum(primality)-1
    ell = 9
    assert 11**ell < odd_prime_count*4**ell  # e < 11/4
    assert 14*(cutoff+1)**2 < 15*cutoff*(cutoff-1)
    initial_tail = (Fraction(32, 27)*Fraction(cutoff, cutoff-1)**3
                    / (odd_prime_count**2*ell**2*(2*ell-12)))
    precision = 10**22

    def up(value):
        return -(-value.numerator // value.denominator)

    continuation = up(precision*initial_tail)
    for p in range(cutoff, 250, -1):
        if primality[p]:
            fee = Fraction(32, 27*(p-2)*p*p)
            growth = 1 + Fraction(2*(7*p*p-2*p+1), (p-2)*(p-1)**2)
            continuation = up(precision*fee) + up(continuation*growth)

    old_cube = prod(1 + Fraction(7*p*p-2*p+1, (p-1)**3)
                   for p in (*AUXILIARY_PRIMES, 31, 37))
    old_cube *= prod(1 + Fraction(7, p) for p in DONOR_PRIMES)
    total = old_cube*Fraction(continuation, precision)
    assert total == Fraction(4810584371826775803756660206939, 499170918400000000000000000000000) < gap
    print('All stages using new primes >=251:', total, '<', gap)


if __name__ == '__main__':
    core = read('agy-physical-candidate-core.json')
    records, used = records_from_fixtures(core,
        read('agy-4199-all-private-crossing-fixture.json'),
        read('agy-4199-private-crossing-37-fixture.json'),
        read('agy-4199-mixed-product-fixture.json'))
    new_prime_tail(extension_capacity(core, used, residual_replay(records)))
