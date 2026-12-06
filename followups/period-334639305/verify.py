"""Replay the whole-period lower bound with Python 3 and integer arithmetic."""
from collections import Counter
from math import prod


def bound(live, stages):
    # Weights for the convex upper envelope of the number of matching divisors.
    weights = {1: live - 3, 2: 2, 3: 1}
    holes = live
    leaf_count = live
    history = []
    for prime, cut in stages:
        children = prime - 1 - cut
        assert children >= 1 and cut >= 0 and sum(weights.values()) == leaf_count
        charge = sum(w * max(n - 1 - cut, 0) for n, w in weights.items())
        holes = children * holes - charge
        next_weights = Counter()
        for n, w in weights.items():
            next_weights[n] += (children - 1) * w
            next_weights[2 * n] += w
        weights = next_weights
        leaf_count *= children
        history.append(holes)
    assert sum(weights.values()) == leaf_count
    return leaf_count, history


if __name__ == "__main__":
    primes = (5, 7, 11, 13, 17, 19, 23)
    cuts = (0, 1, 1, 1, 2, 3, 3)
    assert 9 * prod(primes) == 334639305
    stages = tuple(zip(primes, cuts))
    for live, name, expected in [(5, "disjoint", 11720634), (6, "nested", 19178226)]:
        count, history = bound(live, stages)
        assert history[-1] == expected
        print(name, "retained leaves:", count, "hole lower bounds:", *history)
