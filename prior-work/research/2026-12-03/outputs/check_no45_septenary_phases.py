"""Exact replay for the 7-phase restriction when every multiple of 45 is absent."""
from fractions import Fraction as F
from json import loads
from math import comb, isqrt
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
MASKED = run_path(str(HERE / "check_seven_free_mixed_divisibility.py"))
JOINT = run_path(str(HERE / "check_seven_free_joint_discount.py"))
COEFFICIENTS = loads((HERE / "seven-free-unbounded-five-inputs.json").read_text(encoding="utf-8"))
BASE = MASKED["BASE"]["make_schedule"](COEFFICIENTS["early_overrides"], COEFFICIENTS["threshold_bins"])
GAMMA = F(42, 29)


def schedule(p):
    return F(2, 9) if p == 11 else BASE(p)


def starter(gamma):
    head, moments = MASKED["head_counts"](2, 1)
    atoms = {}
    for n, weight in head.items():
        for d in range(1, MASKED["HEAD_CAP"] + 1):
            total = n + d - 1
            atoms[total] = atoms.get(total, F(0)) + weight * MASKED["law"](7, gamma, d)
    septenary = (F(1), gamma/6, gamma*F(8, 36), gamma*F(78, 216))
    result = [sum(comb(k, j)*moments[k-j]*septenary[j] for j in range(k+1)) for k in range(4)]
    return atoms, result


def upper_comparison(gamma=GAMMA, thresholds=schedule):
    atoms, moments = starter(gamma)
    scalar = MASKED["compare"](2, 1, 120_000, head_override=(atoms, moments), thresholds=thresholds)
    future = JOINT["backward"](thresholds, 12_000, 3_000)
    law = [atoms.get(n, F(0)) for n in range(1, max(atoms)+1)]
    saving = JOINT["forward"](*future, (1,), None, quinary_probabilities=law)
    return scalar, saving


def cylinder_cap(modulus):
    remaining = modulus
    weight = F(1, modulus)
    for p in MASKED["BASE"]["sieve"](isqrt(modulus)) + [modulus]:
        if remaining == 1:
            break
        if p == modulus:
            p = remaining
        if remaining % p:
            continue
        if p == 3:
            weight *= 2
        elif p == 5:
            weight *= F(4, 3)
        elif p == 7:
            weight *= GAMMA
        else:
            weight *= F(p-1, p-2)/(1-schedule(p))
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1
    return weight


def unrestricted_tail(cutoff):
    scale = 10**24
    def up(value):
        return -(-value.numerator // value.denominator)

    primes = MASKED["BASE"]["sieve"](cutoff)
    index = len(primes) - 1
    # Start from the unmasked word count A*B*C, for labels after cutoff.
    cube = up(scale * F(3317, 48) * (1 + GAMMA*F(330, 216)))
    for p in primes:
        if p >= 11:
            delta = schedule(p)
            assert p <= 120_000 or delta == F(1, 2)
            factor = 1 + F(7*p*p - 2*p + 1, (p-2)*(p-1)**2)/(1-delta)
            cube = up(cube*factor)
    ell = 11
    assert 11**ell < index*4**ell
    assert 14*(cutoff+1)**2 < 15*(cutoff-1)*cutoff
    multiplier = F(32, 27)*F(cutoff, cutoff-1)**3/(index**2*ell**2*(2*ell-12))
    return F(up(cube*multiplier), scale)


def main():
    scalar, saving = upper_comparison()
    assert scalar == F(11544410209083554458969, 11250000000000000000000)
    assert saving == F(331219421298085927417, 10**22)
    charge = scalar - saving
    assert charge == F(89374306880985662324999, 90000000000000000000000) < 1
    print("Single excluded septenary phase, exact total:", charge, float(charge))
    tail = unrestricted_tail(1_000_000)
    assert tail == F(5935844096921302188841, 10**24)
    assert charge + tail == F(8990853284970857952199469, 9000000000000000000000000) < 1
    print("Localized through prime bound one million:", charge + tail, float(charge + tail))
    gap = 1 - charge
    assert F(20, 9)**3 < 11
    assert (F(4, 3))**3 < 5 and GAMMA**3 < 7
    cutoff = 1
    while gap**3 * cutoff**2 <= F(8, 3):
        cutoff += 1
    assert cutoff == 2818
    labels = tuple(m for m in range(1, cutoff, 2)
                   if (m % 21 == 0 or m % 35 == 0) and m % 45 and cylinder_cap(m) >= gap)
    assert labels == (21, 35, 63, 105, 147, 175, 189, 231, 245, 273, 357, 385, 399, 483, 525)
    print("No-45 candidate labels if two mixed rows:", labels)


if __name__ == "__main__":
    main()
