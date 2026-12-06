"""Exact arbitrary-power terminal bound for disjoint fresh-prime pairs."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

common = run_path(str(Path(__file__).with_name("check_agy_terminal_rescue.py")))
P = common["P"]
UNIT = common["UNIT"]
ceil = common["ceil"]
low_product_law = common["low_product_law"]
prime = common["prime"]
prod = common["prod"]

LIMIT = 512


def stoploss(limit):
    law = low_product_law(limit)
    mean = prod(F(p, p - 1) for p in P)
    mass = moment = F(0)
    bounds = []
    for a in range(limit + 1):
        bounds.append(mean - a + a * mass - moment)
        atom = law.get(a, F(0))
        mass += atom
        moment += a * atom
    return bounds


def pair_bound(q, r, a, b, c, stop):
    m = q - 1 - a
    n = r - 1 - b
    assert m > 0 and n > 0 and m * n > c
    return (n * stop[a] + m * stop[b] + stop[c]) / (m * n - c)


def low_components_bound(stop):
    # The final low prime can have a high-prime partner.
    prime_chain = (31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79)
    unary_anchors = (24, 30, 32, 32, 36, 42, 48, 48, 54, 60, 60)
    pair_anchors = (
        (20, 24, 20), (24, 28, 24), (28, 30, 28), (30, 32, 30),
        (35, 36, 35), (40, 40, 40), (42, 45, 42), (48, 48, 48),
        (48, 50, 48), (50, 54, 50), (54, 60, 54),
    )
    assert prime_chain == tuple(q for q in range(31, 80) if prime(q))
    units = 0
    for q, r, a, anchors in zip(prime_chain[:-1], prime_chain[1:],
                                 unary_anchors, pair_anchors, strict=True):
        singleton = stop[a] / (q - 1 - a)
        pair = pair_bound(q, r, *anchors, stop)
        units += ceil(UNIT * max(singleton, pair))
    upper = F(units, UNIT)
    assert upper < F(1233, 10**6)
    return upper


def main():
    stop = stoploss(3 * LIMIT // 4)
    prefix = 0
    for q in range(31, LIMIT + 1):
        if prime(q):
            a = 3 * (q - 1) // 4
            singleton = stop[a] / (q - 1 - a)
            # Monotonicity in the larger partner r allows r >= q here.
            pair = pair_bound(q, q, a, a, a, stop)
            prefix += ceil(UNIT * max(singleton, pair))
    assert prefix == 1832208135269
    coeff = (1, 57, 302, 302, 57, 1)
    moment6 = prod(sum(F(c, p**i) for i, c in enumerate(coeff)) /
                   (1 - F(1, p))**6 for p in P)
    tail = 64 * moment6 / (5 * (LIMIT - 2)**5)
    total = F(prefix, UNIT) + tail
    assert total < F(1833, 10**6) < F(53, 10000)
    print("Prefix:", F(prefix, UNIT))
    print("Sixth moment tail:", tail)
    print("All-matching upper bound:", total, float(total))
    one_pair = pair_bound(31, 37, 20, 24, 20, stop)
    assert one_pair < common["DEFICIT"]
    print("Single-pair upper bound:", one_pair, float(one_pair))
    low = low_components_bound(stop)
    print("Low-prime singleton/pair components through 73:", low, float(low))


if __name__ == "__main__":
    main()
