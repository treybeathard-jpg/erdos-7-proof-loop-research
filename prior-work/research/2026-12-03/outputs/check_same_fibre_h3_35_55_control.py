"""Check one height-three partial head for the two-cofactor cap debit."""

from fractions import Fraction
from math import gcd, lcm


PURE = ((3, 0), (9, 1), (27, 4))
TOWERS = {
    35: ((35, 0), (105, 71), (315, 212), (945, 248)),
    55: ((55, 0), (165, 1), (495, 277), (1485, 223)),
}
CAP = {35: Fraction(2, 35), 55: Fraction(3, 88)}
SAVED_BOUND = Fraction(846935029196585294745611823716591,
                      903526123500000000000000000000000)


def main():
    rows = PURE + tuple(row for tower in TOWERS.values() for row in tower)
    assert len(rows) == len({modulus for modulus, _ in rows})
    assert all(modulus > 1 and modulus % 2 and 0 <= residue < modulus
               for modulus, residue in rows)
    assert lcm(*(modulus for modulus, _ in rows)) == 27 * 385
    for d, tower in TOWERS.items():
        assert gcd(d, 3) == 1
        assert tuple(modulus for modulus, _ in tower) == tuple(3**i * d for i in range(4))

    excess_totals = dict.fromkeys(TOWERS, 0)
    live_count = 0
    print(f"Pure (modulus, residue): {PURE}")
    for d, tower in TOWERS.items():
        print(f"Exterior cofactor {d} (modulus, residue): {tower}")
    for leaf in range(27):
        active = {
            d: {residue % d for modulus, residue in tower
                if leaf % (modulus // d) == residue % (modulus // d)}
            for d, tower in TOWERS.items()
        }
        live = all(leaf % modulus != residue for modulus, residue in PURE)
        print(f"{leaf:2}: {'live' if live else 'pure'} 35={sorted(active[35])} 55={sorted(active[55])}")
        if live:
            live_count += 1
            extra = {d: max(0, len(phases) - 1) for d, phases in active.items()}
            assert sum(count > 0 for count in extra.values()) <= 1
            for d, count in extra.items():
                excess_totals[d] += count

    assert (live_count, excess_totals) == (14, {35: 13, 55: 9})
    debit = sum(CAP[d] * count for d, count in excess_totals.items()) / live_count
    slack = 1 - SAVED_BOUND
    assert debit == Fraction(3233, 43120) and debit > slack
    print(f"Live leaves: {live_count}; total excess counts: {excess_totals}")
    print(f"Mean cap debit: {debit}")
    print(f"Saved slack: {slack}")
    print(f"Debit minus slack: {debit - slack}")


if __name__ == "__main__":
    main()
