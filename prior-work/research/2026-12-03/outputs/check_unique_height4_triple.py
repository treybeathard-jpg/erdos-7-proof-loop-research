"""Exact finite check of the cofactor LCM for a unique height-four triple."""
from fractions import Fraction as F
from math import gcd, isqrt, prod
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LONG_TOTAL = F(76700306492633267994965385539, 77000000000000000000000000000)
EXTRA_TOTAL = F(76980762888024737177760308337, 77000000000000000000000000000)


def factors(number):
    for prime in range(5, isqrt(number) + 1, 2):
        if prime * prime > number:
            break
        exponent = 0
        while number % prime == 0:
            exponent += 1
            number //= prime
        if exponent:
            yield prime, exponent
    if number > 1:
        yield number, 1


def main():
    frozen = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    early = {int(p): F(value) for p, value in frozen["early_overrides"].items()}
    bins = [(lo, hi, F(value)) for lo, hi, value in frozen["threshold_bins"]]

    def cap(p, e):
        if p == 5:
            return F(20, 11 * p**e)
        delta = early.get(p, next((delta for lo, hi, delta in bins if lo < p <= hi), F(1, 2)))
        return F(p - 1, (p - 2) * p**e) / (1 - delta)

    epsilon = 1 - LONG_TOTAL
    d_max = isqrt(3750**3) // 27
    assert d_max == 8505
    feasible = {}
    maximum = F(0)
    for d in range(1, d_max + 1):
        if gcd(d, 42) != 1:
            continue
        word = list(factors(d))
        if prod(e + 1 for _, e in word) < 3:
            continue
        upper = F(1, 14) * prod(cap(p, e) for p, e in word)
        maximum = max(maximum, upper)
        if upper >= epsilon:
            feasible[d] = upper
    assert feasible == {25: F(2, 385)}, feasible
    assert maximum == F(2, 385)
    print("Long comparison gap:", epsilon, float(epsilon))
    print("Unique compatible triple, remaining cofactor LCM and mass cap:", feasible)

    # In a four-row configuration, one singleton cofactor is a prime.
    # Any second cylinder must supply at least the remaining hole gap.
    needed = 1 - EXTRA_TOTAL
    cutoff_cube = (F(5, 2) / needed)**3
    cutoff = isqrt(cutoff_cube.numerator // cutoff_cube.denominator) // 27
    assert cutoff == 37074
    options = {}
    for d in range(1, cutoff + 1):
        if gcd(d, 42) != 1:
            continue
        word = list(factors(d))
        if prod(e + 1 for _, e in word) < 3:
            continue
        upper = F(1, 14) * prod(cap(p, e) for p, e in word)
        if upper < needed:
            continue
        for prime, exponent in word:
            options.setdefault(prime, {})[d] = upper
            if exponent == 1:
                options[prime][d // prime] = upper
    survivors = {}
    for prime, by_label in options.items():
        passed = {
            (a, b) for a in by_label for b in by_label
            if a < b and by_label[a] + by_label[b] >= needed + maximum
        }
        if passed:
            survivors[prime] = passed
    assert set(survivors) == {5, 11, 13}
    assert survivors[11] == {(5, 55)} and survivors[13] == {(5, 65)}
    assert len(survivors[5]) == 83
    assert all(25 in pair or set(pair) <= {11, 13, 55, 65} for pair in survivors[5])
    print("Four-row singleton primes and residual pair counts:",
          {p: len(pairs) for p, pairs in survivors.items()})


if __name__ == "__main__":
    main()
