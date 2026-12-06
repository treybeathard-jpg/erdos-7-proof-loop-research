"""Exact arithmetic for both fresh-prime 3 repair gaps."""
from fractions import Fraction
from itertools import product
from math import prod


def check_overlap_example():
    primes = (5, 7, 11, 13, 17, 19, 37, 257)
    period = prod(primes)
    capacity = Fraction(period, prod(q - 1 for q in primes))
    assert period == 15372392035
    assert capacity == Fraction(3074478407, 1528823808)
    assert 2 < capacity < 2 + Fraction(1, 90)
    assert capacity * Fraction(40, 81) < 1
    assert capacity * Fraction(121, 243) == Fraction(372011887247, 371504185344) > 1

    # Multiplication by units normalizes active exterior phases to 1.
    # Enumerate the three ternary digits and the nonzero residues on 5, 7, 11.
    points = tuple(product(range(3), range(1, 5), range(1, 7), range(1, 11)))
    budget = sum(Fraction(1, 3 * size) for size in (1, 4, 6, 10))
    losses = []
    for digits in product(range(3), repeat=4):
        covered = sum(
            digit == digits[0]
            or (digit == digits[1] and mod5 == 1)
            or (digit == digits[2] and mod7 == 1)
            or (digit == digits[3] and mod11 == 1)
            for digit, mod5, mod7, mod11 in points
        )
        losses.append(budget - Fraction(covered, len(points)))
    assert min(losses) == Fraction(1, 180)
    covered_mass_bound = capacity / 2 - min(losses)
    assert covered_mass_bound == Fraction(15287457379, 15288238080)
    assert 1 - covered_mass_bound == Fraction(780701, 15288238080)
    assert Fraction(1, 30) > min(losses)
    assert (period * 3**5) % 45 == 0
    print("45-compatible example: integral survivor mass >=", 1 - covered_mass_bound)


check_overlap_example()

primes = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
period = prod(primes)
capacity = Fraction(period, prod(q - 1 for q in primes))
assert period == 3909612711980232366109
assert capacity == Fraction(5855632691117327, 2889476997120000) > 2

depth_3 = capacity * (1 - Fraction(1, 27)) / 2
depth_4 = capacity * (1 - Fraction(1, 81)) / 2
assert depth_3 == Fraction(76123224984525251, 78015878922240000) < 1
assert depth_4 == Fraction(5855632691117327, 5851190919168000) > 1

# For D >= 19 every hinge is affine: 10*D*2**k - 3*q > 0.
# Conditional on D >= 19, D - 19 is geometric with mean 1/2.
tail_probability = Fraction(2, 3**18)
tail_first_moment = tail_probability * Fraction(39, 2)
ternary_atoms = (Fraction(1, 3), *(Fraction(4, 3**d) for d in range(2, 19)))
assert sum(ternary_atoms) + tail_probability == 1
assert sum(d * mass for d, mass in enumerate(ternary_atoms, 1)) + tail_first_moment == 2

# Coefficient of z**k divided by denominator is P(K=k).
coefficients = [1]
denominator = 1
hinge_total = Fraction(0)
cubic_total = Fraction(0)
preceding_moment = Fraction(31, 2)
for q in primes:
    for k, count in enumerate(coefficients):
        scale = 10 * 2**k
        truncated = sum(
            mass * max(0, scale * d - 3 * q)
            for d, mass in enumerate(ternary_atoms, 1)
        )
        tail = scale * tail_first_moment - 3 * q * tail_probability
        hinge_total += Fraction(count, 7 * q * denominator) * (truncated + tail)

    cubic_total += Fraction(4000, 1701 * q**3) * preceding_moment
    preceding_moment *= 1 + Fraction(10, q)

    # Multiply by ((7q-10)+10z)/(7q).
    updated = [0] * (len(coefficients) + 1)
    for k, count in enumerate(coefficients):
        updated[k] += (7 * q - 10) * count
        updated[k + 1] += 10 * count
    coefficients = updated
    denominator *= 7 * q
    assert sum(coefficients) == denominator

assert hinge_total == Fraction(31170668260251313272672906487087528,
                               94622807407007753505730569222218061)
assert hinge_total < Fraction(33, 100)
assert cubic_total == Fraction(2130325817600516792838740762893759928800343613131363002000,
                               2831466935934860889359209614687774199036537665220570851351)
assert cubic_total < Fraction(753, 1000)
print("Exact kappa", capacity)
print("Optimal fractional loads at depths 3 and 4", depth_3, depth_4)
print("Finite comparison bounds", hinge_total, cubic_total)
