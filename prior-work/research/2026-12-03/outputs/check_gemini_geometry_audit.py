"""Exact arithmetic and the point-count counterexample for the Gemini audit."""

from fractions import Fraction
from math import prod


def mixed_bound(weights):
    return prod(1 + weight for weight in weights) - 1 - sum(weights)


def finite_bound(factors):
    floor = prod(p**e - sum(p**j for j in range(e)) for p, e in factors)
    axis_weights = [Fraction(p**e-1, (p-2)*p**e+1) for p, e in factors]
    return floor, mixed_bound(axis_weights)


def main():
    cases = (
        (((3, 3), (5, 1), (7, 1), (11, 1)), 3360, Fraction(2179, 3360)),
        (((3, 3), (5, 1), (7, 1), (13, 1)), 4032, Fraction(277, 448)),
        (((3, 2), (5, 2), (7, 1), (11, 1)), 5700, Fraction(749, 1140)),
    )
    for factors, guessed_floor, guessed_bound in cases:
        floor, bound = finite_bound(factors)
        assert (floor, bound) == (guessed_floor, guessed_bound)
        print(prod(p**e for p, e in factors), 'pure floor', floor,
              'mixed fraction cap', bound, 'ambient survivors at least', floor*(1-bound))

    primes = (3, 5, 7, 11, 13)
    assert mixed_bound([Fraction(1, p-2) for p in primes[:4]]) == Fraction(41, 45)
    assert mixed_bound([Fraction(1, p-2) for p in primes]) == Fraction(566, 495)

    rows = ((15, 1), (21, 2), (33, 2), (35, 0), (45, 4), (55, 3), (63, 5), (77, 1))
    pure_survivors = [x for x in range(10395) if all(x % p for p in (3, 9, 27))]
    hit = sum(any(x % d == r for d, r in rows) for x in pure_survivors)
    assert len(pure_survivors) == 6930 and hit == 2220 > 2179
    print('The eight mixed rows cover', hit, 'of', len(pure_survivors), 'pure survivors')


if __name__ == '__main__':
    main()
