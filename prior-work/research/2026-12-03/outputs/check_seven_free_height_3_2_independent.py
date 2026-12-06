"""Independent 7-free arithmetic using discarded probability, without resets."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import isqrt, lcm
from pathlib import Path


UNIT = 10**22
LIMIT = 600000
EARLY_PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                59, 61, 67, 71, 73, 79, 83, 89, 97)
EARLY_CUTS = (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15,
              15, 15, 15, 15, 17, 23, 23, 23, 23)


def up(a, b):
    return (a + b - 1) // b


def scale(value):
    return up(value.numerator * UNIT, value.denominator)


def sieve(limit):
    is_prime = bytearray(b"\1") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = bytes(1 + (limit - p*p) // p)
    return [n for n in range(limit + 1) if is_prime[n]]


def schedule(p):
    if p <= 97:
        return F(dict(zip(EARLY_PRIMES, EARLY_CUTS))[p], p - 2)
    if p <= 3000:
        return F(31, 100)
    if p <= 60000:
        return F(89, 200)
    return F(1, 2)


def make_schedule(override_values, bin_values):
    overrides = {int(p): F(value) for p, value in override_values.items()}
    bins = [(lo, hi, F(value)) for lo, hi, value in bin_values]
    def selected(prime):
        if prime in overrides:
            return overrides[prime]
        for lo, hi, value in bins:
            if lo < prime <= hi:
                return value
        return schedule(prime)

    return selected


def read_schedule(overrides_path, bins_path):
    overrides = (json.loads(Path(overrides_path).read_text(encoding="utf-8-sig"))
                 if overrides_path else {})
    bins = (json.loads(Path(bins_path).read_text(encoding="utf-8-sig"))
            if bins_path else [])
    return make_schedule(overrides, bins)


def unbounded_five_head():
    """Return exact masses through 20, then tail mass and full moments."""
    first = F(4, 11)
    cutoff = 20
    probabilities = [1 - first] + [first * F(4, 5**(k - 1))
                                  for k in range(2, cutoff + 1)]
    tail = first / 5**(cutoff - 1)
    assert sum(probabilities) + tail == 1
    return probabilities, tail, 1 + first * F(5, 4), 1 + first * F(830, 64)


def tilted_403_head():
    pure3 = ((3, 0), (9, 1), (27, 4))
    pure5 = ((5, 0), (25, 4), (125, 24))
    survivors3 = {x for x in range(27) if all(x % d != r for d, r in pure3)}
    survivors5 = {y for y in range(125) if all(y % d != r for d, r in pure5)}
    support = {5, 7, 8, 13, 14, 17, 22, 25}
    assert support <= survivors3 and not any(x % 9 == 2 for x in support)
    assert len(survivors3) == 14 and len(survivors5) == 94
    caps = [
        F(max(Counter(x % 3**e for x in support).values()), len(support))
        for e in (1, 2, 3)
    ]
    assert caps == [F(1, 2), F(1, 4), F(1, 8)]

    mixed = []
    for i in (1, 2, 3):
        for j, phase in enumerate((i, 4 + 5 * i, 24 + 25 * i), 1):
            mixed.append({(x, y) for x in survivors3 for y in survivors5
                          if x % 3**i == 2 and y % 5**j == phase})
    covered = set.union(*mixed)
    assert len(covered) == sum(map(len, mixed)) == 403
    head_charge = F(sum(x in support for x, _ in covered), len(support) * len(survivors5))
    assert head_charge == F(31, 188)
    return (4, 2, 1, 1), head_charge


def avoid_45_head():
    # None models a missing row. It also models an ineffective 45, whose
    # quinary phase lies entirely inside a deleted pure-quinary cylinder.
    for pure3, pure9, pure27, mixed45 in product(
        (None, *range(3)), (None, *range(9)),
        (None, *range(27)), (None, *range(9))
    ):
        roots = []
        for root in range(3):
            if root == pure3:
                continue
            children = [child for child in range(root, 9, 3)
                        if child not in (pure9, mixed45)]
            if len(children) >= 2:
                roots.append(children)
        if len(roots) < 2:
            assert pure3 is not None and pure9 is not None and mixed45 is not None
            assert pure9 != mixed45 and pure9 % 3 == mixed45 % 3 != pure3
            continue
        support = {
            leaf for children in roots[:2] for child in children[:2]
            for leaf in [leaf for leaf in range(child, 27, 9) if leaf != pure27][:2]
        }
        assert len(support) == 8
        assert not any(x % 3 == pure3 or x % 9 in (pure9, mixed45) or x == pure27
                       for x in support)
        assert [max(Counter(x % 3**e for x in support).values())
                for e in (1, 2, 3)] == [4, 2, 1]
    return (4, 2, 1, 1), F(167, 752)


def avoid_quinary_mixed_head():
    # A translation normalizes the pure5 root to zero when it is present.
    for pure5, forbidden25 in product((None, 0), product((None, *range(25)), repeat=3)):
        roots = []
        for root in range(5):
            if root == pure5:
                continue
            children = [c for c in range(root, 25, 5) if c not in forbidden25]
            if len(children) >= 4:
                roots.append(children)
        if len(roots) < 4:
            assert pure5 is not None
            assert any(c is not None and d is not None and c != d
                       and c % 5 == d % 5 != pure5
                       for c, d in combinations(forbidden25, 2))
    # Any chosen child has 5 depth-three leaves, of which no more than one
    # can be removed by the only pure125 row; retain exactly four.
    return (48, 12, 3, 1), F(225, 896)


def main():
    parser = ArgumentParser()
    head = parser.add_mutually_exclusive_group()
    head.add_argument("--five-survivors", type=int, choices=(94, 95, 99),
                      help="use quinary height three with this survivor lower bound")
    head.add_argument("--tilt-403", action="store_true",
                      help="use the supported ternary tilt on the explicit 403-cell fixture")
    head.add_argument("--avoid-45", action="store_true",
                      help="use the eight-leaf ternary tilt avoiding pure rows and 45")
    head.add_argument("--avoid-75-225", action="store_true",
                      help="use the quinary tilt avoiding pure rows, 75, and 225")
    head.add_argument("--avoid-135", action="store_true",
                      help="use ten ternary leaves avoiding pure rows and 135")
    head.add_argument("--opposite-27", action="store_true",
                      help="use uniform survivors when pure27 and pure9 are in opposite branches")
    head.add_argument("--nonproduct-separated", action="store_true",
                      help="use caps for pure25 and pure125 in distinct live quinary roots")
    head.add_argument("--nonproduct-worst", action="store_true",
                      help="use the comparison caps for the remaining conditional-head case")
    head.add_argument("--unbounded-five", action="store_true",
                      help="use quinary tails (20/11)/5^e for every positive exponent")
    parser.add_argument("--schedule-json",
                        help="optional exact rational threshold overrides keyed by prime")
    parser.add_argument("--schedule-bins",
                        help="optional exact thresholds on intervals (lo, hi]")
    parser.add_argument("--unbounded-inputs",
                        help="read the consolidated unbounded-quinary certificate settings")
    args = parser.parse_args()
    if args.unbounded_inputs:
        assert args.unbounded_five and not args.schedule_json and not args.schedule_bins
        frozen = json.loads(Path(args.unbounded_inputs).read_text(encoding="utf-8-sig"))
        assert frozen["exterior_cutoff"] == LIMIT
        assert F(frozen["quinary_density"]) == F(20, 11)
        assert F(frozen["head_bound"]) == F(17, 154)
        chosen_schedule = make_schedule(frozen["early_overrides"], frozen["threshold_bins"])
    else:
        chosen_schedule = read_schedule(args.schedule_json, args.schedule_bins)
    primes = sieve(LIMIT)
    assert len(primes) == 49098
    tail_start = len(primes) - 1
    assert 11**10 < tail_start * 4**10
    assert 14 * (LIMIT + 1)**2 < 15 * (LIMIT - 1) * LIMIT

    selected = [(p, chosen_schedule(p)) for p in primes if p > 7]
    assert all(0 <= delta <= F(1, 2) for _, delta in selected)
    bound = max(1 + (p - 2) * delta for p, delta in selected)
    smooth = set(range(1, 21)) if args.unbounded_five else {1}
    for factor in (2, 3, 5, 7):
        extended = set()
        for n in smooth:
            while n < bound:
                extended.add(n)
                n *= factor
        smooth = extended
    values = sorted(smooth)
    lookup = {n: i for i, n in enumerate(values)}
    outgoing = [[lookup[k * n] for n in values if k * n < bound] for k in range(2, 9)]

    # Exact head mass numerators for D3 on {1,2,3,4} and D5 on up to four values.
    if args.unbounded_five:
        head3 = (5, 6, 2, 1)
        head5, head_discarded, full_mean5, full_cubic5 = unbounded_five_head()
        head_loss = F(17, 154)
    elif args.nonproduct_separated:
        head3, head5 = (5, 6, 2, 1), (665, 265, 56, 14)
        head_loss = F(1977, 14000)
    elif args.nonproduct_worst:
        head3, head5 = (5, 6, 2, 1), (325, 140, 28, 7)
        head_loss = F(0)  # Print the exterior bound alone for this head.
    elif args.opposite_27:
        head3, head5 = (6, 5, 2, 1), (69, 20, 4, 1)
        head_loss = F(12, 14) * F(31, 94)
    elif args.avoid_135:
        head3, head5 = (4, 4, 1, 1), (69, 20, 4, 1)
        head_loss = F(127, 470)
    elif args.avoid_75_225:
        head3 = (5, 6, 2, 1)
        head5, head_loss = avoid_quinary_mixed_head()
    elif args.tilt_403 or args.avoid_45:
        head3, head_loss = tilted_403_head() if args.tilt_403 else avoid_45_head()
        head5 = (69, 20, 4, 1)
    else:
        head3 = (5, 6, 2, 1)
        head5 = ((args.five_survivors - 25, 20, 4, 1) if args.five_survivors
                 else (14, 4, 1))
        head_loss = F(403, 14 * args.five_survivors) if args.five_survivors else F(39, 133)
    if args.unbounded_five:
        head_mass = Counter()
        for i, a in enumerate(head3, 1):
            for j, b in enumerate(head5, 1):
                head_mass[i * j] += F(a, sum(head3)) * b
        masses = [scale(head_mass[n]) for n in values]
        mean = scale(full_mean5 * F(sum(i * a for i, a in enumerate(head3, 1)), sum(head3)))
        cubic = scale(full_cubic5 * F(sum(i**3 * a for i, a in enumerate(head3, 1)), sum(head3)))
        discarded = scale(head_discarded)
    else:
        denominator = sum(head3) * sum(head5)
        head = [0] * len(values)
        for i, a in enumerate(head3, 1):
            for j, b in enumerate(head5, 1):
                head[lookup[i * j]] += a * b
        masses = [up(n * UNIT, denominator) for n in head]
        mean = up(UNIT * sum(n * a for n, a in zip(values, head)), denominator)
        cubic = up(UNIT * sum(n**3 * a for n, a in zip(values, head)), denominator)
        discarded = 0
    loss = 0
    for p, delta in selected:
        x, y = delta.as_integer_ratio()
        cut = y + (p - 2) * x
        put = cut * discarded
        for n, mass in zip(values, masses):
            if n * y >= cut:
                break
            put += (cut - n * y) * mass
        loss += up(y * mean - cut * UNIT + put, (p - 2) * (y - x))

        first = F(y * (p - 1), (y - x) * p * (p - 2))
        large = first / p**7
        discarded += scale(large)
        probabilities = [1 - first] + [first * F(p - 1, p**(k - 1)) for k in range(2, 9)]
        assert sum(probabilities) + large == 1
        divisor = lcm(*(prob.denominator for prob in probabilities))
        weights = [prob.numerator * (divisor // prob.denominator) for prob in probabilities]
        next_masses = [weights[0] * m for m in masses]
        for weight, indices in zip(weights[1:], outgoing):
            for m, index in zip(masses, indices):
                next_masses[index] += weight * m
        masses = [up(m, divisor) for m in next_masses]

        factor = 1 + first * F(p, p - 1)
        mean = up(mean * factor.numerator, factor.denominator)
        factor = 1 + first * F(p * (7 * p**2 - 2 * p + 1), (p - 1)**3)
        cubic = up(cubic * factor.numerator, factor.denominator)

    tail_scale = F(32, 27) * F(LIMIT, LIMIT - 1)**3 / (tail_start**2 * 10**2 * 8)
    tail = F(up(cubic * tail_scale.numerator, tail_scale.denominator), UNIT)
    later = F(loss, UNIT) + tail
    total = head_loss + later
    if args.tilt_403:
        assert total < F(47, 50)
    elif args.avoid_45:
        assert total == F(117003608863014273587333, 117500000000000000000000)
        assert total < 1
    elif args.avoid_75_225:
        assert total < 1
    elif args.opposite_27:
        assert total < 1
    elif args.avoid_135:
        discount = F(29711967538692843833, 2000000000000000000000)
        assert total - discount < 1
        print("Independent total minus joint discount", total - discount, float(total - discount))
    elif args.nonproduct_separated or args.nonproduct_worst or args.unbounded_five:
        pass
    elif args.five_survivors in (None, 99):
        assert total < (1 if args.five_survivors else F(497, 500))
    if args.five_survivors:
        cells = 14 * args.five_survivors * (1 - later)
        threshold = up(cells.numerator, cells.denominator)
        expected = {94: 351, 95: 362, 99: 404}
        assert threshold == expected[args.five_survivors]
        print("Necessary head occupancy >=", threshold)
    if args.unbounded_five:
        print("Exact finite exterior bound and exterior tail", F(loss, UNIT), tail)
    print("Exact independent late bound", later)
    print("Exact independent total", total)
    print("Decimal for orientation", float(total))


if __name__ == "__main__":
    main()
