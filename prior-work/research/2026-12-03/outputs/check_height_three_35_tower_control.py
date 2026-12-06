"""Replay the one partial-head control reserved under Foundry d41dbe2e."""

from fractions import Fraction
from math import lcm


PURE_TERNARY = ((3, 0), (9, 1), (27, 4))
TOWER = ((35, 0), (105, 71), (315, 212), (945, 248))
SAVED_BOUND = Fraction(246986669505710249720497, 250000000000000000000000)


def main():
    rows = PURE_TERNARY + TOWER
    assert len({modulus for modulus, _ in rows}) == len(rows)
    assert all(modulus > 1 and modulus % 2 and 0 <= residue < modulus
               for modulus, residue in rows)
    assert lcm(*(modulus for modulus, _ in rows)) == 945

    live = [leaf for leaf in range(27)
            if all(leaf % modulus != residue for modulus, residue in PURE_TERNARY)]
    active_phases = {leaf: set() for leaf in live}
    for x in range(945):
        leaf = x % 27
        if leaf in active_phases and any(x % modulus == residue for modulus, residue in TOWER):
            active_phases[leaf].add(x % 35)

    # A retained phase is one exterior point in its fibre, so all choices
    # of a single active representative give the same minimum excess.
    extra = sum(max(0, len(phases) - 1) for phases in active_phases.values())
    denominator = len(live) * 35
    extra_mass = Fraction(extra, denominator)
    gap = 1 - SAVED_BOUND

    assert (len(live), extra, denominator) == (14, 13, 490)
    assert extra_mass > gap
    print(f"Pure ternary rows (modulus, residue): {PURE_TERNARY}")
    print(f"Tower rows (modulus, residue): {TOWER}")
    print("Active exterior phases by live ternary leaf:")
    for leaf, phases in active_phases.items():
        print(f"  {leaf}: {sorted(phases)}")
    print(f"Extra mass: {extra}/{denominator} = {extra_mass}")
    print(f"Saved gap: {gap}")
    print(f"Excess over gap: {extra_mass - gap}")


if __name__ == "__main__":
    main()
