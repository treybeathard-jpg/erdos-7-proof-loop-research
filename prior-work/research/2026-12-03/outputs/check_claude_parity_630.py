"""Exact split enumeration for the two-row projection at period 630."""
from itertools import combinations_with_replacement, product


def axis_profiles():
    """At most two first-depth rows and two fine rows on five leaves."""
    for short in range(3):
        for fine in combinations_with_replacement(range(5), 2):
            yield tuple(
                (short if leaf < 2 else 2-short) + fine.count(leaf)
                for leaf in range(5)
            )


def required_fine_rows(quinary, septenary, short):
    residual = [
        max(0, 3-five)*max(0, 5-seven)
        for five, seven in zip(quinary, septenary, strict=True)
    ]
    short_deficit = max(0, sum(residual[:2])-2*(2+short))
    long_deficit = max(0, sum(residual[2:])-3*(4-short))
    return short_deficit + long_deficit


def verify():
    profiles = list(axis_profiles())
    assert len(profiles) == 45
    least = min(
        required_fine_rows(five, seven, short)
        for five, seven, short in product(profiles, profiles, range(3))
    )
    assert least == 4
    available_fine_rows = 2
    assert least > available_fine_rows
    print("Split profiles checked", len(profiles)**2*3)
    print("Required fine rows", least, "available", available_fine_rows)


if __name__ == "__main__":
    verify()
