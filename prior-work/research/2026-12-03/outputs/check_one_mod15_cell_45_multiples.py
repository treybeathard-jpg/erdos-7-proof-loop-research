"""Exact weighted-root exclusion for a single mod-15 cell of 45-multiples."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import accumulate, product
from math import comb, lcm
from pathlib import Path
from runpy import run_path
import argparse
import json


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "check_seven_free_height_3_2_independent.py"))
LIMIT = 600_000
UNIT = 10**22
HEAD = 16
QUINARY0 = F(20, 11)
QUINARY1 = F(4, 3)
BANDS = (
    (F(1, 6), F(9, 50), F(1, 3)),
    (F(9, 50), F(1, 5), F(2, 5)),
    (F(1, 5), F(11, 50), F(2, 5)),
    (F(11, 50), F(6, 25), F(1, 2)),
    (F(6, 25), F(13, 50), F(1, 2)),
    (F(13, 50), F(7, 25), F(1, 2)),
    (F(7, 25), F(3, 10), F(1, 2)),
    (F(3, 10), F(31, 100), F(1, 2)),
    (F(31, 100), F(8, 25), F(1, 2)),
    (F(8, 25), F(13, 40), F(1, 2)),
    (F(13, 40), F(33, 100), F(1, 2)),
    (F(33, 100), F(1, 3), F(1, 2)),
)
CENTRAL_QUINARY_BANDS = tuple((F(i, 100), F(i+1, 100), F(1, 2)) for i in range(20, 30))
CROSS_CUTS = (F(1, 6), *(F(i, 100) for i in (17, 18, 19, 20, 22, 24, 26, 28, 30, 31, 32, 33)), F(1, 3))
CROSS_BANDS = tuple(
    (lo, hi, (F(2, 5) if hi <= F(18, 100) else F(17, 40) if hi <= F(19, 100) else F(1, 2)))
    for lo, hi in zip(CROSS_CUTS, CROSS_CUTS[1:])
)
ROW_CUTS = (F(1, 6), *(F(i, 100) for i in (17, 18, 20, 22, 24, 26, 28, 30, 31, 32, 33)), F(1, 3))
ROW_BANDS_OTHER = tuple(zip(ROW_CUTS, ROW_CUTS[1:],
                            map(F, ("7/20", "7/20", "7/20", "2/5", "1/2", "1/2",
                                    "1/2", "1/2", "1/2", "1/2", "1/2", "1/2"))))


def up(n, d):
    return -(-n // d)


def scaled(x):
    return up(x.numerator*UNIT, x.denominator)


def coupled(p, gamma0, gamma1):
    """The retained exact joint masses under one common uniform."""
    tails0 = [min(1, gamma0/p**e) for e in range(1, HEAD+1)]
    tails1 = [min(1, gamma1/p**e) for e in range(1, HEAD+1)]
    boundary = max(tails0[-1], tails1[-1])
    cuts = sorted({F(1), *(t for t in tails0+tails1 if t >= boundary)})
    for lower, upper in zip(cuts, cuts[1:]):
        u = (lower+upper)/2
        yield (1+sum(u <= t for t in tails0),
               1+sum(u <= t for t in tails1), upper-lower)


def hull(a, b, r, w):
    """Write the maximum of the two allocations as a positive hinge sum."""
    lines = {F(0): F(0)}
    for x, y in ((a+r, b), (a, b+r)):
        for slope, bias in ((w*x, -w), ((1-w)*y, w-1), (w*x+(1-w)*y, -1)):
            lines[slope] = max(lines.get(slope, -2), bias)
    hull_lines = []
    for slope, bias in sorted(lines.items()):
        while hull_lines:
            previous, previous_bias, start = hull_lines[-1]
            cross = F(previous_bias-bias, slope-previous)
            if start is None or cross > start:
                break
            hull_lines.pop()
        hull_lines.append((slope, bias, cross if hull_lines else None))
    assert hull_lines[0] == (0, 0, None)
    for (old, _, _), (new, _, point) in zip(hull_lines, hull_lines[1:]):
        assert 0 < point <= 1 and new >= old
        yield point, new-old


def moments(p, gamma):
    """Full moments with the first tail capped at one when necessary."""
    first = min(F(1), gamma/p)
    next_tail = gamma/p**2
    assert next_tail <= first
    rho = F(1, p)
    geometric = (1, rho/(1-rho), rho*(1+rho)/(1-rho)**2,
                 rho*(1+4*rho+rho*rho)/(1-rho)**3)
    return [
        1-first + (first-next_tail)*2**k
        + next_tail*sum(comb(k,j)*3**(k-j)*geometric[j] for j in range(k+1))
        for k in range(4)
    ]


def make_band(lo, hi, w, quinary1=QUINARY1, cross=False, quinary0=QUINARY0, priority=F(7, 20)):
    gamma0, gamma1 = 1/lo, 1/(F(1, 2)-hi)
    terms = {}
    for (a0, a1, sa), (b0, b1, sb) in product(coupled(3, gamma0, gamma1),
                                              coupled(5, quinary0, quinary1)):
        mixed0 = int(b0 >= 2) if cross else b0-1
        mixed1 = int(b1 >= 2) if cross else b1-1
        shared = min(a0-1, a1-1) + min(mixed0, mixed1)
        n0 = a0+b0-1+mixed0-shared
        n1 = a1+b1-1+mixed1-shared
        for point, slope in hull(n0, n1, shared, w):
            terms[point] = terms.get(point, F(0)) + sa*sb*slope

    gamma = max(gamma0, gamma1)
    gamma5 = max(quinary0, quinary1)
    ma, mb = moments(3, gamma), moments(5, gamma5)
    # Z = max(A_i) + 2 max(B_i) - 2 bounds either full branch count.
    max_cubic = sum(
        comb(3, i)*comb(3-i, j)*2**j*(-2)**(3-i-j)*ma[i]*mb[j]
        for i in range(4) for j in range(4-i)
    )
    tail_a, tail_b = gamma/3**HEAD, gamma5/5**HEAD
    # E[Z 1_{max A > HEAD or max B > HEAD}], by the union bound.
    omitted_mean = (tail_a*(HEAD+1+F(1, 2)+2*mb[1]-2)
                    + tail_b*(2*(HEAD+1+F(1, 4))+ma[1]-2))
    head_charge = w*max(0, 1-priority*quinary0)
    if not cross:
        head_charge += max(w*quinary0, (1-w)*quinary1)/20
    knots = [(t.numerator, t.denominator, scaled(weight)) for t, weight in sorted(terms.items())]
    return knots, omitted_mean, max_cubic, head_charge


def verify(bands=BANDS, quinary1=QUINARY1, cross=False, quinary0=QUINARY0,
           priority=F(7, 20), phase_count=False):
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    original_schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])
    primes = BASE["sieve"](LIMIT)
    stages = [(p, F(2, 9) if p == 11 else original_schedule(p)) for p in primes if p >= 11]
    cutoff = max(1+(p-2)*delta for p, delta in stages)
    states = {1}
    for d in (2, 3, 5, 7):
        more = set()
        for n in states:
            while n < cutoff:
                more.add(n)
                n *= d
        states = more
    states = sorted(states)
    index = {n:i for i,n in enumerate(states)}
    targets = [[index[d*n] for n in states if d*n < cutoff] for d in range(2, 9)]
    endpoints = (F(1, 5), F(3, 10)) if bands == CENTRAL_QUINARY_BANDS else (F(1, 6), F(1, 3))
    assert (bands[0][0], bands[-1][1]) == endpoints
    assert all(first[1] == second[0] for first, second in zip(bands, bands[1:]))
    certs = [make_band(*b, quinary1=quinary1, cross=cross, quinary0=quinary0,
                       priority=priority) for b in bands]
    print("Weighted-root interval knot counts:", [len(row[0]) for row in certs], flush=True)
    losses = [0] * len(certs)
    masses = [UNIT] + [0] * (len(states)-1)
    discarded = 0
    mean = cubic = UNIT

    for p, delta in stages:
        x, y = delta.as_integer_ratio()
        threshold_num = y+(p-2)*x
        size = bisect_left(states, up(threshold_num, y))
        prefix_mass = [0] + list(accumulate(masses[:size]))
        prefix_mean = [0] + list(accumulate(a*n for a,n in zip(masses[:size],states[:size])))
        for i, (knots, _, _, _) in enumerate(certs):
            weighted = 0
            for numerator, denominator, slope in knots:
                kn = numerator * threshold_num
                kd = denominator * y
                stop = bisect_left(states, up(kn, kd))
                put_num = kn*(prefix_mass[stop]+discarded)-kd*prefix_mean[stop]
                hinge = max(0, up(kd*mean-kn*UNIT+put_num, kd))
                weighted += slope*hinge
            losses[i] += up(y*weighted, (p-2)*(y-x)*UNIT)

        first = F(y*(p-1), (y-x)*p*(p-2))
        large = first/p**7
        law = [1-first] + [first*F(p-1,p**(d-1)) for d in range(2,9)]
        assert sum(law)+large == 1
        discarded += scaled(large)
        denominator = lcm(*(w.denominator for w in law))
        weights = [int(w*denominator) for w in law]
        next_masses = [weights[0]*m for m in masses]
        for weight, indices in zip(weights[1:],targets):
            for mass,j in zip(masses,indices):
                next_masses[j] += weight*mass
        masses = [up(m,denominator) for m in next_masses]
        first_moment = 1+F(y,(y-x)*(p-2))
        third_moment = 1+first*F(p*(7*p*p-2*p+1),(p-1)**3)
        mean = up(mean*first_moment.numerator,first_moment.denominator)
        cubic = up(cubic*third_moment.numerator,third_moment.denominator)

    b = len(primes)-1
    ell = 10
    assert 11**ell < b*4**ell
    assert 14*(LIMIT+1)**2 < 15*LIMIT*(LIMIT-1)
    tail_constant = F(32,27)*F(LIMIT,LIMIT-1)**3 / (b*b*ell**2*(2*ell-12))
    totals = []
    for band, loss, (_, missed_start, head_cubic, charge) in zip(bands,losses,certs):
        omitted = missed_start * F(mean-UNIT,UNIT)
        tail = tail_constant * head_cubic * F(cubic,UNIT)
        total = charge + F(loss,UNIT) + omitted + tail
        upper = F(scaled(total),UNIT)
        totals.append(upper)
        if phase_count:
            w = band[2]
            phase_cap = max(w, 1-w)*QUINARY0/25
            assert upper + 2*phase_cap < 1
        print(*band, upper, float(upper), flush=True)
    assert max(totals) < 1
    if phase_count:
        assert max(totals) + QUINARY0/25 < 1
    print("Worst exact interval loss upper:", max(totals), float(max(totals)))


def verify_ternary_projection(cross=False):
    masked = run_path(str(HERE / "check_seven_free_mixed_divisibility.py"))
    joint = run_path(str(HERE / "check_seven_free_joint_discount.py"))
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    original = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])

    def schedule(p):
        return F(2, 9) if p == 11 else original(p)

    continuation = joint["backward"](schedule, 12_000, 3_000)
    cases = (
        (F(5, 18), F(50, 37), F(4954301777867780621391, 5000000000000000000000)),
        (F(17, 54), F(10, 7), F(388890792965082591821, 400000000000000000000)),
    )
    if cross:
        cases = (
            (F(17, 54), F(20, 11), F(4998013122610755084803, 5000000000000000000000)),
            (F(2, 9), F(4, 3), F(2472469461006117559591, 2500000000000000000000)),
        )
    for survivor_mass, gamma5, expected in cases:
        gamma3 = 1/survivor_mass
        atoms = {}
        for (a, _, pa), (b, _, pb) in product(coupled(3, gamma3, gamma3),
                                              coupled(5, gamma5, gamma5)):
            n = a+b-1+int(b>=2) if cross else a+2*b-2
            atoms[n] = atoms.get(n, F(0))+pa*pb
        ma, mb = moments(3, gamma3), moments(5, gamma5)
        starter_moments = [
            sum(comb(k, i)*comb(k-i, j)*2**j*(-2)**(k-i-j)*ma[i]*mb[j]
                for i in range(k+1) for j in range(k+1-i))
            for k in range(4)
        ]
        if cross:
            tail = gamma5/5**HEAD
            g = (F(1), F(1, 4), F(3, 8), F(23, 32))
            mb_shift = [F(1)] + [
                sum(prob*(b-1+int(b>=2))**k for _, b, prob in coupled(5, gamma5, gamma5))
                + tail*sum(comb(k,j)*(HEAD+1)**(k-j)*g[j] for j in range(k+1))
                for k in range(1, 4)
            ]
            starter_moments = [
                sum(comb(k,i)*ma[i]*mb_shift[k-i] for i in range(k+1))
                for k in range(4)
            ]
        scalar = masked["compare"](2, 1, 120_000, head_bound=0,
                                   head_override=(atoms, starter_moments), thresholds=schedule)
        starter_masses = [atoms.get(n, F(0)) for n in range(1, max(atoms)+1)]
        saving = joint["forward"](*continuation, (1,), None, quinary_probabilities=starter_masses)
        total = scalar-saving
        assert total == expected < 1
        print(survivor_mass, gamma5, scalar, saving, total, float(total), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument("--quinary-central", action="store_true")
    checks.add_argument("--ternary-projection", action="store_true")
    checks.add_argument("--ternary-cross", action="store_true")
    checks.add_argument("--quinary-cross", action="store_true")
    checks.add_argument("--two-cells-row", choices=("15-outside-row",))
    args = parser.parse_args()
    if args.quinary_central:
        verify(CENTRAL_QUINARY_BANDS, QUINARY0)
    elif args.ternary_projection:
        verify_ternary_projection()
    elif args.ternary_cross:
        verify_ternary_projection(cross=True)
    elif args.quinary_cross:
        verify(CROSS_BANDS, QUINARY0, cross=True, phase_count=True)
    elif args.two_cells_row == "15-outside-row":
        verify(ROW_BANDS_OTHER, QUINARY0, cross=True, quinary0=F(20, 7), priority=F(1))
    else:
        verify()
