"""Reproduce the Carbon attachment's scalar and two-row comparison arithmetic."""
from fractions import Fraction as F


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
THRESHOLDS = (0, 0, 1, 3, 3, 7, 7, 11)
HEIGHT = 13
ZERO = (tuple(F(0) for _ in range(1, HEIGHT)), F(0), F(0))


def value(state, k):
    small, slope, intercept = state
    return small[k - 1] if k < HEIGHT else slope * k + intercept


def block(state, prime, q, t, missing_at=None):
    """Apply Schroeder (26), optionally subtracting one missing 5-ending type."""
    q, t = F(q), F(t)
    capacity = q - t
    assert capacity >= 1
    assert missing_at is None or prime == 5
    removed_weight = F(0) if missing_at is None else F(4, 5)
    _, slope, intercept = state
    small = []
    for k in range(1, HEIGHT):
        depth = (HEIGHT - 1) // k
        gain = slope * F(k, prime**depth)
        for d in range(1, depth + 1):
            step = value(state, k * (d + 1)) - value(state, k * d)
            gain += F(prime - 1, prime**d) * step
        load = F(k - 1)
        if missing_at is not None and k >= missing_at:
            load -= removed_weight
        denominator = q - min(t, load)
        paid = max(0, load - t) / capacity
        kept = max(gain / denominator,
                   gain / capacity - (1 - capacity / denominator))
        small.append(value(state, k) + paid + kept)
    return (tuple(small), slope + (1 + slope) / capacity,
            intercept - (1 + t + removed_weight) / capacity)


def show(label, number):
    print(f"{label}: {float(number):.12f}")


def main():
    six = ZERO
    for prime, t in reversed(tuple(zip(PRIMES[2:], THRESHOLDS[2:]))):
        six = block(six, prime, prime - 2, t)

    cases = (
        ("Baseline", 1, 3, 0, None, "1.083576"),
        ("No bare 5", 1, F(19, 5), 1, None, "0.897703"),
        ("No 9", F(11, 9), 3, 0, None, "0.898742"),
        ("No 15", 1, 3, F(1, 5), 2, "0.902080"),
        ("No 27 or 45", F(29, 27), 3, 0, 3, "0.958294"),
        ("No 27", F(29, 27), 3, 0, None, "1.013467"),
        ("No 45", 1, 3, 0, 3, "1.024317"),
        ("No 25", 1, F(79, 25), 0, None, "1.042403"),
    )
    for name, q3, q5, t5, missing_at, reported in cases:
        result = value(block(block(six, 5, q5, t5, missing_at), 3, q3, 0), 1)
        assert abs(result - F(reported)) < F(1, 2_000_000)
        show(name, result)

    full = block(six, 5, 3, 0)
    u1, u2 = value(full, 1), value(full, 2)
    u_no15 = value(block(six, 5, 3, 0, 2), 2)
    first_affine_depth = HEIGHT - 1
    _, slope, intercept = full
    tail = F(1, 3**(first_affine_depth - 1)) * (
        slope * (first_affine_depth + F(3, 2)) + intercept
    )
    common = u1 / 3 + tail
    for depth in range(2, first_affine_depth):
        common += F(2, 3**depth) * value(full, depth + 1)

    def joint(x, y):
        alpha, beta = x - F(1, 3), y - F(1, 3)
        if x >= y:
            first = beta * u1 + alpha * u2
        else:
            first = alpha * (u1 + u2) + (beta - alpha) * u_no15
        return (first + common) / (x + y)

    for x, reported in (
        (F(1, 2), "0.994687"), (F(2, 3), "0.963865"),
        (F(3, 4), "0.948455"), (F(5, 6), "0.993495"),
        (F(8, 9), "1.023522"), (F(1), "1.083576"),
    ):
        result = joint(x, F(3, 2) - x)
        assert abs(result - F(reported)) < F(1, 2_000_000)
        show(f"J({x}, 3/2 - {x})", result)

    # Each branch has numerator a*x + b*y + constant.
    constant = common - (u1 + u2) / 3
    sectors = ((u2, u1), (u1 + u2 - u_no15, u_no15))
    for a, b in sectors:
        assert all((b - a) * x < constant for x in (F(1, 2), F(1)))
    assert u2 > u1
    assert u1 + u2 < 2 * u_no15
    critical = F(3, 4) + F(3, 2) * (1 - joint(F(3, 4), F(3, 4))) / (u2 - u1)
    assert joint(critical, F(3, 2) - critical) == 1
    show("Crossing in phi1", critical)
    print(f"Exact crossing: {critical}")
    show("Minimum opposite share of pure-3 deletion budget", 2 * (critical - F(1, 2)))
    show("J for disjoint 9 and 27 opposite 15", joint(F(1), F(5, 9)))
    show("Row-1 envelope at K=2 after 15 excision",
         value(block(six, 5, F(11, 5), 0, 2), 2))

    rows = ((15, 1), (21, 2), (35, 1))
    types = tuple({int(modulus % 3 == 0) for modulus, residue in rows
                   if modulus % 3 != 0 or residue % 3 == row}
                  for row in (1, 2))
    assert types == ({0, 1}, {0, 1})
    print("Physical mixed head at d=1: K1=K2=2, so K1+K2=4 > d+2.")


if __name__ == "__main__":
    main()
