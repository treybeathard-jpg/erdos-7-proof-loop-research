"""Directed rational replay of the frozen 45- and 85-block schedules."""

import argparse
from fractions import Fraction
import json
from math import ceil, isqrt
from pathlib import Path


SCALE = 10**18
ENHANCED = {3: Fraction(5, 3), 5: Fraction(19, 5), 7: Fraction(41, 7)}


def ceil_scaled(x):
    return Fraction(-(-x.numerator * SCALE // x.denominator), SCALE)


def apply_block(prime, q, threshold, height, continuation):
    small, slope, intercept = continuation
    capacity = q - threshold
    assert 0 <= threshold and capacity >= 1
    beta = [Fraction(prime - 1, prime**d) for d in range(height)]
    result = []
    for k in range(1, height):
        depth = (height - 1) // k
        # Simultaneously compute h(kd), h(k(d+1)) through the first affine point.
        points = [small[k * d - 1] for d in range(1, depth + 1)]
        points.append(slope * k * (depth + 1) + intercept)
        gain = slope * Fraction(k, prime**depth)
        for d in range(1, depth + 1):
            gain += beta[d] * (points[d] - points[d - 1])
        load = k - 1
        denom = q - min(threshold, load)
        paid = max(0, load - threshold) / capacity
        kept = max(gain / denom, gain / capacity - (1 - capacity / denom))
        result.append(ceil_scaled(points[0] + paid + kept))

    return (tuple(result), ceil_scaled(slope + (1 + slope) / capacity),
            ceil_scaled(intercept - (1 + threshold) / capacity))


def replay(schedule):
    primes = tuple(schedule['primes'])
    absent = tuple(schedule['bare_absent'])
    thresholds = tuple(map(Fraction, schedule['thresholds']))
    assert (len(primes), absent) in ((45, (3, 5)), (85, (3, 5, 7)))
    expected = tuple(p for p in range(3, 444, 2)
                     if all(p % d for d in range(3, isqrt(p) + 1, 2)))
    assert primes == expected[:len(primes)]
    safe = [ENHANCED[p] if p in absent else Fraction(p - 2) for p in primes]
    height = max(2, 1 + ceil(max(thresholds)))
    continuation = (tuple(Fraction(0) for _ in range(1, height)), Fraction(0), Fraction(0))
    roots = []
    for p, q, threshold in reversed(tuple(zip(primes, safe, thresholds, strict=True))):
        continuation = apply_block(p, q, threshold, height, continuation)
        small, slope, intercept = continuation
        roots.append({'prime': p, 'root_upper': str(small[0]),
                      'tail_slope': str(slope), 'tail_intercept': str(intercept)})

    upper = continuation[0][0]
    assert upper < 1
    if 'root_upper' in schedule:
        assert upper == Fraction(schedule['root_upper'])
    return {'primes': primes, 'bare_absent': absent, 'thresholds': list(map(str, thresholds)),
            'scale': SCALE, 'affine_from': height, 'root_upper': str(upper),
            'margin_below_one': str(1 - upper), 'stages_outermost_first': list(reversed(roots))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('schedule', type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(json.loads(args.schedule.read_text(encoding='utf-8'))), indent=2))


if __name__ == '__main__':
    main()
