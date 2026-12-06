"""Exact bounds for odd helper primes that never occur together in one row."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt, prod


TILES = (5, 7, 11, 13, 17)
PRIME_CUTOFF = 251
SHIFT_LIMIT = 18
MOMENT_LIMIT = 7


def certificate(tiles):
    tails = [1/(p-3-F(2, p-1)) for p in tiles]
    mean = sum(cap*F(p, p-1) for p, cap in zip(tiles, tails))
    all_zero = prod(1-cap for cap in tails)
    rescue5 = mean if 5 not in tiles else F(0)
    rescue7 = mean-1+all_zero if 7 not in tiles else F(0)
    geometric_tail = F(1, 16)
    exp_moment = 2*prod(
        1+cap*F(p, p-2) for p, cap in zip(tiles, tails))
    return rescue5 + rescue7 + geometric_tail*exp_moment


def verify_one_tile():
    cases = (
        (5, 7, 11, 13, 17),
        (7, 11, 13, 17, 19),
        (5, 11, 13, 17, 19),
        (11, 13, 17, 19, 23),
    )
    totals = []
    for tiles in cases:
        result = certificate(tiles)
        totals.append(result)
        assert result < 1
        print(tiles, result, float(result))
    print("Worst rescue upper", max(totals), float(max(totals)))


def tile_parameters(blocked, copies):
    caps = [1/(p-k-F(copies, p-1)) for p, k in zip(TILES, blocked, strict=True)]
    depth_sums = [cap*F(p, p-1) for p, cap in zip(TILES, caps)]
    mixed = copies*(prod(1+x for x in depth_sums)-1-sum(depth_sums))
    return caps, mixed


def product_moments(caps):
    """Raw moments of the product of one plus independent geometric counts."""
    partitions = [[1]]
    for n in range(1, MOMENT_LIMIT+1):
        old = partitions[-1]
        partitions.append([0] + [old[j-1]+j*old[j] if j < n else 1 for j in range(1,n+1)])

    tile_moments = []
    for p, cap in zip(TILES, caps):
        falling = [F(1)] + [
            cap*F(factorial(j)*p, (p-1)**j) for j in range(1,MOMENT_LIMIT+1)
        ]
        raw = [
            sum(multiplicity*falling[j] for j, multiplicity in enumerate(row))
            for row in partitions
        ]
        tile_moments.append([
            sum(comb(k,j)*raw[j] for j in range(k+1))
            for k in range(MOMENT_LIMIT+1)
        ])
    return [prod(row[k] for row in tile_moments) for k in range(MOMENT_LIMIT+1)]


def small_product_atoms(caps):
    """Product probabilities at values strictly below the largest shift."""
    atoms = {1: F(1)}
    for p, cap in zip(TILES, caps):
        next_atoms = {}
        for value, mass in atoms.items():
            for factor in range(1, (SHIFT_LIMIT-1)//value + 1):
                probability = 1-cap if factor == 1 else cap*F(p-1, p**(factor-1))
                new_value = value*factor
                next_atoms[new_value] = next_atoms.get(new_value, F(0)) + mass*probability
        atoms = next_atoms
    return atoms


def all_sensor_upper(caps, copies, extra_pure=False):
    primes = [
        p for p in range(19, PRIME_CUTOFF+1, 2)
        if all(p % divisor for divisor in range(3, isqrt(p)+1, 2))
    ]
    raw = product_moments(caps)
    atoms = small_product_atoms(caps)
    shifted = {}
    for k in range(1, MOMENT_LIMIT+1):
        for a in range(SHIFT_LIMIT+1):
            moment = sum(comb(k,j)*(-a)**(k-j)*raw[j] for j in range(k+1))
            moment -= sum(mass*(value-a)**k for value, mass in atoms.items() if value < a)
            assert moment >= 0
            shifted[a,k] = moment

    prefix = F(0)
    for r in primes:
        threshold = F(r-1-int(extra_pure), copies)
        prefix += min(moment/(threshold-a)**k
                      for (a,k), moment in shifted.items() if a < threshold)

    threshold = F(PRIME_CUTOFF-1-int(extra_pure), copies)
    tail = min(
        F(copies,2)*moment/((k-1)*(threshold-a)**(k-1))
        for (a,k), moment in shifted.items() if k >= 2
    )
    return prefix + tail


def verify_all_tiles():
    costs = {}
    for blocked in product(range(1,4), repeat=5):
        caps, tile_only = tile_parameters(blocked, 2)
        costs[blocked] = tile_only+all_sensor_upper(caps, 2, extra_pure=True)

    placements = list(product(range(2), range(5)))
    smallest = F(1)
    for config in product(placements, repeat=5):
        fingerprints = [
            tuple(1+(root == (leaf >= 2))+(fine == leaf) for root, fine in config)
            for leaf in range(5)
        ]
        hole_budget = sum(max(0,1-costs[blocked]) for blocked in fingerprints)
        max_blocked = tuple(map(max, zip(*fingerprints)))
        worst_caps, _ = tile_parameters(max_blocked, 2)
        remaining_pure_budget = sum(
            cap/(p-1) for cap, p in zip(worst_caps, TILES, strict=True)
        )
        smallest = min(smallest, hole_budget-remaining_pure_budget)

    assert smallest > F(2818,100_000)
    print("Fingerprints", len(costs), "phase configurations", len(placements)**5)
    print("Smallest exact positive margin", smallest, float(smallest))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--one-tile", action="store_true",
                        help="verify the variant with arbitrary choices of five tile primes")
    if parser.parse_args().one_tile:
        verify_one_tile()
    else:
        verify_all_tiles()
