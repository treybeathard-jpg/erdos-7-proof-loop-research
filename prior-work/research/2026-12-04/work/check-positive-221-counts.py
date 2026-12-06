"""Exact positive virtual catalogue and missing-trigger controls at stage 17."""

from fractions import Fraction as F
from itertools import product
import json


CAPS = (F(13, 68), F(217, 1156), F(3741, 19652))


def literal(a, b, c221, c2431, eta):
    score = F(0)
    for i, j in product(range(a), range(b)):
        if i + j == 0:
            continue
        for e in range(1, 5):
            count = {(0, 1, 1): c221, (1, 1, 1): c2431}.get((i, j, e), 4)
            score += count * eta / 17**e
        score += 4 * eta / (17**4 * 16)
    return score


def closed(a, b, c221, c2431, eta):
    use221 = int(b >= 2)
    use2431 = int(a >= 2 and b >= 2)
    ordinary = a*b - 1 - use221 - use2431
    assert ordinary >= 0
    return (
        ordinary * 4 * eta / 16
        + use221 * (c221 * eta / 17 + 4 * eta / (17*16))
        + use2431 * (c2431 * eta / 17 + 4 * eta / (17*16))
    )


def main():
    exact = 0
    for cap, a, b, c221, c2431 in product(CAPS, range(1, 9), range(1, 9), range(5), range(5)):
        eta = 1 / (1 - cap)
        positive = literal(a, b, c221, c2431, eta)
        x = closed(a, b, c221, c2431, eta)
        separated = 4 * (a*b - 1) * eta / 16
        separated -= (4-c221) * (b>=2) * eta / 17
        separated -= (4-c2431) * (a>=2 and b>=2) * eta / 17
        assert positive == x == separated >= 0
        exact += 1
    for cap in CAPS:
        eta = 1 / (1 - cap)
        correct = literal(1, 2, 4, 3, eta)
        assert correct == literal(1, 2, 4, 4, eta)
        assert correct - eta/17 < correct
        assert literal(2, 2, 4, 4, eta) - literal(2, 2, 4, 3, eta) == eta/17
    print(json.dumps({"literal_positive_catalogue_matches": exact, "missing_11_trigger_counterexamples": len(CAPS)}))


if __name__ == "__main__":
    main()
