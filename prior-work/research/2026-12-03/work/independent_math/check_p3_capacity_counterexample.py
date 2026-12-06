"""Exact finite scalar comparison for a p=3 capacity counterexample.

The arithmetic is self-contained Python. The covering implication uses
the standard distortion inequality and reverse convex comparison.
No claim to solve Erdos 7 or to establish priority is made.
"""
from fractions import Fraction as F
from math import isqrt, prod


def primes_to(n):
    return [q for q in range(2, n + 1)
            if all(q % d for d in range(2, isqrt(q) + 1))]


primes = [q for q in primes_to(61) if q >= 7]
assert primes == [7, 11, 13, 17, 19, 23, 29, 31,
                  37, 41, 43, 47, 53, 59, 61]
M = prod(primes)
capacity = prod((F(q, q - 1) for q in primes), start=F(1))
assert capacity > 2


def ternary_hinge(multiplier, threshold):
    # D has P(D=1)=1/3, P(D=d)=4/3**d for d>=2, and E[D]=2.
    # E[(bD-a)+] = 2b-a + E[(a-bD)+]; the latter sum is finite.
    out = 2 * multiplier - threshold
    for d in range(1, threshold // multiplier + 1):
        probability = F(1, 3) if d == 1 else F(4, 3 ** d)
        out += probability * (threshold - multiplier * d)
    assert out >= 0
    return out


probabilities = [F(1)]  # K, number of successful previous Bernoulli tests
total = F(0)
charges = []
for q in primes:
    charge = F(10, 7 * q) * sum(
        (prob * ternary_hinge(F(2 ** k), F(3 * q, 10))
         for k, prob in enumerate(probabilities)), F(0))
    total += charge
    charges.append((q, charge))
    success = F(10, 7 * q)
    updated = [F(0)] * (len(probabilities) + 1)
    for k, prob in enumerate(probabilities):
        updated[k] += prob * (1 - success)
        updated[k + 1] += prob * success
    probabilities = updated
    assert sum(probabilities) == 1

assert total == F(31170668260251313272672906487087528,
                  94622807407007753505730569222218061)
assert total < F(33, 100) < 1
print('M =', M)
print('kappa(units modulo M) =', capacity)
print('kappa > 2:', capacity > 2)
print('Finite comparison total =', total)
print('Total < 0.33:', total < F(33, 100))
print('No infinite tail or bound on the ternary exponent is needed.')

# A much shorter, weaker certificate already suffices. The elementary
# hinge inequality (x-a)+ <= 4*x**3/(27*a**2) gives these fifteen terms.
third_moment = F(31, 2)
cubic_total = F(0)
for q in primes:
    cubic_total += F(4000, 1701 * q ** 3) * third_moment
    third_moment *= 1 + F(10, q)
assert cubic_total == F(
    2130325817600516792838740762893759928800343613131363002000,
    2831466935934860889359209614687774199036537665220570851351)
assert total <= cubic_total < F(753, 1000) < 1
print('Simpler third-moment total =', cubic_total)
print('Third-moment total < 0.753:', cubic_total < F(753, 1000))

