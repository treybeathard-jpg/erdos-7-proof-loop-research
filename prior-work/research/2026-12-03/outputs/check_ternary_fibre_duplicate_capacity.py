"""Exact bounded comparison for repetitions in ternary-fibre projections."""

from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
API = run_path(str(HERE / 'check_seven_free_mixed_divisibility.py'))
EXPECTED = F(3978015493471522600459, 15000000000000000000000)


def factor_atom(p, gamma, n):
    if n == 1:
        return 1 - gamma / p
    return gamma * F(p - 1, p**n)


def starter():
    factors = ((5, F(4, 3)), (7, F(6, 5)))
    atoms = {}
    for a in range(1, 17):
        for b in range(1, 17):
            mass = factor_atom(*factors[0], a) * factor_atom(*factors[1], b)
            atoms[a*b] = atoms.get(a*b, F(0)) + mass
    mean = cubic = F(1)
    for p, gamma in factors:
        mean *= 1 + gamma / (p - 1)
        cubic *= 1 + gamma * F(7*p*p - 2*p + 1, (p - 1)**3)
    return atoms, (F(1), mean, None, cubic)


def row_cap(n, schedule):
    remaining = n
    cap = F(1)
    for p in range(5, isqrt(n)+1, 2):
        if remaining % p:
            continue
        depth = 0
        while remaining % p == 0:
            remaining //= p
            depth += 1
        cap *= F(p-1, (p-2)*p**depth) / (1-schedule(p))
    if remaining > 1:
        cap *= F(remaining-1, remaining*(remaining-2)) / (1-schedule(remaining))
    return cap


def main():
    config = json.loads((HERE / 'seven-free-unbounded-five-inputs.json').read_text())
    base_schedule = API['BASE']['make_schedule'](config['early_overrides'], config['threshold_bins'])

    def schedule(p):
        return F(0) if p in (5, 7) else base_schedule(p)

    # Beyond p=7 use the same exterior (fully unmasked) scalar computation.
    # The 7-stage charge is (E[D5]-1)/5 because its threshold is zero.
    upper = API['compare'](1, 1, 100_000, head_bound=F(1, 15),
                           head_override=starter(), thresholds=schedule)
    assert upper == EXPECTED
    gap = 1-upper
    ranked = sorted(((row_cap(d, schedule), d) for d in range(5, 1000, 2) if d%3),
                    reverse=True)
    weights = dict((d, w) for w, d in ranked)
    total = lambda ds: sum(weights[d] for d in ds)

    # For p>=11 the density factor is at most 2(p-1)/(p-2), hence at
    # most p**(1/3). Check 5 and 7 separately. Thus d>=1000 has cap <=1/100.
    assert all(schedule(p) <= F(1, 2) for p in API['BASE']['sieve'](100_000) if p>=11)
    assert all(F(p-1,p-2)**3 <= p for p in (5,7))
    assert F(20,9)**3 <= 11

    assert total((5,7,13,11)) < gap # at least 5 repeats if cap two
    assert total((5,5,7)) < gap # at least 4 extras with cap three
    assert total((5,7,7,13)) < gap # exactly 4 requires two extras at 5
    assert total((7,7,13,13,11)) < gap # no extra at 5 requires at least 6
    first_eight = tuple(d for _, d in ranked[:8])
    assert first_eight == (5,7,13,11,19,17,23,25)
    assert F(3,4)*total(first_eight) < gap # at least 9 distinct globally
    ninth_options = tuple(d for weight, d in ranked[8:]
                          if F(3,4)*(total(first_eight)+weight) >= gap)
    assert ninth_options == (29,35,31)
    assert F(3,4)*total(first_eight[:-1]+(29,35)) < gap # all eight mandatory at equality
    print('Exact base coverage cap:', upper, float(upper))
    print('Exact gap:', gap, float(gap))
    print('Top eight:', first_eight, 'ninth options:', ninth_options)


if __name__ == '__main__':
    main()
