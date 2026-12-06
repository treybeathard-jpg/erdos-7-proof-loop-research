"""Replay small spectra and a physical CRT witness using only Python."""

from functools import cache
from itertools import combinations
from math import isqrt, prod


@cache
def prefix_blocks(height, depth):
    return tuple(
        frozenset(range(prefix, 3**height, 3**depth))
        for prefix in range(3**depth)
    )


def lcp(first, second, height):
    return next(
        (depth - 1 for depth in range(1, height + 1)
         if first % 3**depth != second % 3**depth),
        height,
    )


@cache
def feasible_pairs(height, threshold):
    """Enumerate disjoint shallow-label placements, then fill fine slots."""
    remaining = {prefix_blocks(height, 0)[0]}
    for depth in range(1, threshold + 1):
        remaining = {
            free - left - right
            for free in remaining
            for left, right in combinations(prefix_blocks(height, depth), 2)
            if left <= free and right <= free
        }
    assert all(len(free) == 3**(height - threshold) for free in remaining)
    return frozenset(
        pair for free in remaining for pair in combinations(sorted(free), 2)
    )


def groups_fit(height, forbidden, second):
    """Fix a=0 by symmetry and search the possible occupied group blocks."""
    constraints = tuple(sorted(forbidden, reverse=True))

    def search(index, used):
        if index == len(constraints):
            return True
        depth = constraints[index]
        admissible = [
            block for block in prefix_blocks(height, depth + 1)
            if not block & used
            and (0, min(block)) in feasible_pairs(height, depth)
            and all(pair in feasible_pairs(height, depth + 1)
                    for pair in combinations(sorted(block), 2))
        ]
        return any(search(index + 1, used | first | second_block)
                   for first, second_block in combinations(admissible, 2))

    return search(0, {0, second})


def next_primes(count):
    primes = []
    candidate = 5
    while len(primes) < count:
        if all(candidate % divisor for divisor in range(2, isqrt(candidate) + 1)):
            primes.append(candidate)
        candidate += 2
    return primes


def check_physical_witness(height, allowed, wanted):
    phase = [0, 3**wanted]  # a, b; ternary digits read least significant first.
    depth = [height, height]
    sites = [[]]

    def new_label(label_depth, label_phase):
        label = len(depth)
        depth.append(label_depth)
        phase.append(label_phase)
        return label

    def add_leaf(first, second, threshold):
        scope = [first, second]
        target = phase[first] % 3**threshold
        assert target == phase[second] % 3**threshold
        for level in range(1, threshold + 1):
            parent = target % 3**(level - 1)
            survivor = target % 3**level
            for child in range(3):
                prefix = parent + child * 3**(level - 1)
                if prefix != survivor:
                    scope.append(new_label(level, prefix))
        for fine in range(target, 3**height, 3**threshold):
            if fine not in (phase[first], phase[second]):
                scope.append(new_label(height, fine))
        sites.append(scope)

    hub = [0, 1]
    for k in sorted(set(range(height)) - allowed):
        for digit in (1, 2):
            group = [
                new_label(height, address)
                for address in range(digit * 3**k, 3**height, 3**(k + 1))
            ]
            hub.extend(group)
            for first, second in zip(group, group[1:]):
                add_leaf(first, second, k + 1)
            if k:
                add_leaf(0, group[0], k)
    occupied = {phase[label] for label in hub}
    assert len(occupied) == len(hub)
    for missing in sorted(set(range(3**height)) - occupied):
        hub.append(new_label(height, missing))
    sites[0] = hub

    primes = next_primes(len(depth))
    exterior_period = prod(primes)
    crt_units = [
        (exterior_period // prime) * pow(exterior_period // prime, -1, prime)
        for prime in primes
    ]
    exterior_sites = [
        sum(crt_units[label] for label in range(len(depth)) if label not in scope)
        % exterior_period
        for scope in sites
    ]
    assert len(set(exterior_sites)) == len(sites)

    moduli = [prime * 3**j for prime, j in zip(primes, depth)]
    residues = [
        prime * (r * pow(prime, -1, 3**j) % 3**j)
        for prime, j, r in zip(primes, depth, phase)
    ]
    assert len(set(moduli)) == len(moduli)
    assert all(modulus > 1 and modulus % 2 == 1 for modulus in moduli)
    inverse = pow(exterior_period, -1, 3**height)
    for exterior, scope in zip(exterior_sites, sites):
        assert [label for label, prime in enumerate(primes)
                if exterior % prime == 0] == sorted(scope)
        if scope is not hub:
            assert len(set(scope) & set(hub)) == 2
        for ternary in range(3**height):
            point = exterior + exterior_period * ((ternary - exterior) * inverse % 3**height)
            covering = [label for label, modulus in enumerate(moduli)
                        if point % modulus == residues[label]]
            assert len(covering) == 1 and covering[0] in scope
    assert lcp(phase[0], phase[1], height) == wanted
    return len(moduli), len(sites)


def main():
    spectra = 0
    for height in range(1, 4):
        words = range(3**height)
        lengths = set(range(height))
        for threshold in lengths:
            expected = {pair for pair in combinations(words, 2)
                        if lcp(*pair, height) >= threshold}
            assert feasible_pairs(height, threshold) == expected
        for size in range(1, height + 1):
            for requested in combinations(range(height), size):
                allowed = set(requested)
                result = {lcp(0, second, height) for second in range(1, 3**height)
                          if groups_fit(height, lengths - allowed, second)}
                assert result == allowed
                spectra += 1

    assert spectra == 11
    for wanted in (0, 2):
        rows, fibres = check_physical_witness(3, {0, 2}, wanted)
        assert (rows, fibres) == (65, 7)
    print("Verified all 11 nonempty spectra through height 3.")
    print("Verified {0,2} at height 3 with 65 distinct odd moduli and 7 selected sites.")


if __name__ == "__main__":
    main()
