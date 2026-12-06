"""Directed exact replay of an enhanced-q 21-block Schroeder schedule."""

from fractions import Fraction
import json
from math import isqrt


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79)
THRESHOLDS = (0, 0, 1, 2, 3, 5, 5, 7, 11, 11, 15, 15, 15, 19, 23, 23, 31, 31, 31, 35, 47)
SAFE_BOUNDS = (Fraction(5, 3),) + tuple(Fraction(p - 2) for p in PRIMES[1:])
SCALE = 10**18
HEIGHT = 1 + max(THRESHOLDS)


def round_up(x):
    return Fraction(-(-x.numerator * SCALE // x.denominator), SCALE)


def apply_block(prime, q, threshold, values, slope, intercept):
    """Apply the full-depth operator (26) with the exact completion (30)."""
    capacity = q - threshold
    assert 0 <= threshold and capacity >= 1

    def continuation(k):
        return values[k - 1] if k < HEIGHT else slope * k + intercept

    next_values = []
    for k in range(1, HEIGHT):
        depth = (HEIGHT - 1) // k
        # At every omitted depth both inputs lie on the affine tail.
        gain = slope * Fraction(k, prime**depth)
        for d in range(1, depth + 1):
            increment = continuation(k * (d + 1)) - continuation(k * d)
            gain += Fraction(prime - 1, prime**d) * increment
        load = k - 1
        live_denominator = q - min(threshold, load)
        paid = max(0, load - threshold) / capacity
        kept = max(gain / live_denominator,
                   gain / capacity - (1 - capacity / live_denominator))
        next_values.append(round_up(continuation(k) + paid + kept))

    # For k >= HEIGHT, min(threshold, k-1) = threshold and both branches agree.
    return (tuple(next_values), round_up(slope + (1 + slope) / capacity),
            round_up(intercept - (1 + threshold) / capacity))


def main():
    assert PRIMES == tuple(p for p in range(3, 80, 2)
                           if all(p % d for d in range(3, isqrt(p) + 1, 2)))
    state = (tuple(Fraction(0) for _ in range(1, HEIGHT)), Fraction(0), Fraction(0))
    stages = []
    for prime, q, threshold in reversed(tuple(zip(PRIMES, SAFE_BOUNDS, THRESHOLDS, strict=True))):
        state = apply_block(prime, q, threshold, *state)
        values, slope, intercept = state
        stages.append({'prime': prime, 'root_upper': str(values[0]),
                       'tail_slope': str(slope), 'tail_intercept': str(intercept)})
    upper = state[0][0]
    assert upper < 1
    print(json.dumps({'primes_outermost_first': PRIMES, 'safe_bounds': list(map(str, SAFE_BOUNDS)),
                      'thresholds': THRESHOLDS, 'scale': SCALE, 'affine_from': HEIGHT,
                      'stages_outermost_first': list(reversed(stages)),
                      'root_upper': str(upper), 'margin_below_one': str(1 - upper)}, indent=2))


if __name__ == '__main__':
    main()
