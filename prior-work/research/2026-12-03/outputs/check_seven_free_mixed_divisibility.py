"""Directed exact tests for physical multiples of 45 and 75 in seven-free covers."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json
from itertools import product
from math import comb, isqrt, lcm, prod
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
BASE = run_path(str(HERE / "check_seven_free_height_3_2_independent.py"))
UNIT = 10**22
HEAD_CAP = 20


def up(n, d):
    return -(-n // d)


def scaled(x):
    return up(UNIT * x.numerator, x.denominator)


def law(p, gamma, k):
    return 1 - gamma / p if k == 1 else gamma * F(p - 1, p**k)


def tail_moments(p, gamma, maximum):
    r = F(1, p)
    moments = (1, r/(1-r), r*(1+r)/(1-r)**2, r*(1+4*r+r*r)/(1-r)**3)
    mass = gamma / p**maximum
    return [
        mass * sum(comb(k, j)*(maximum+1)**(k-j)*moments[j] for j in range(k+1))
        for k in range(4)
    ]


def head_counts(a, b, gamma5=F(4, 3)):
    """Exact moments of N=AB-(A-a)_+(B-b)_+, and retained lower-factor masses."""
    gamma3 = F(2)
    tail3 = tail_moments(3, gamma3, a)
    tail5 = tail_moments(5, gamma5, b)
    low3 = [sum(k**r * law(3, gamma3, k) for k in range(1, a+1)) for r in range(4)]
    low5 = [sum(k**r * law(5, gamma5, k) for k in range(1, b+1)) for r in range(4)]
    moments = []
    for k in range(4):
        # A<=a or B<=b: N=AB. In the remaining region N=bA+aB-ab.
        moment = low3[k]*(low5[k]+tail5[k]) + tail3[k]*low5[k]
        for i in range(k+1):
            for j in range(k-i+1):
                moment += (
                    comb(k, i) * comb(k-i, j) * b**i * a**j * (-a*b)**(k-i-j)
                    * tail3[i] * tail5[j]
                )
        moments.append(moment)
    assert moments[0] == 1

    masses = {}
    for i in range(1, HEAD_CAP+1):
        for j in range(1, HEAD_CAP+1):
            n = i*j - max(i-a, 0)*max(j-b, 0)
            masses[n] = masses.get(n, F(0)) + law(3, gamma3, i)*law(5, gamma5, j)
    return masses, moments


def add_isolated_seven(head, moments):
    """Allow 7 in the exterior only after deleting all 3x7 and 5x7 labels."""
    atoms = {}
    for n, mass in head.items():
        for d in range(1, HEAD_CAP+1):
            combined = n+d-1
            atoms[combined] = atoms.get(combined, F(0)) + mass*law(7, F(6, 5), d)
    # The independent summand D7-1 has these first three moments.
    septenary = (F(1), F(1, 5), F(4, 15), F(13, 30))
    combined = [sum(comb(k, j)*moments[k-j]*septenary[j] for j in range(k+1))
                for k in range(4)]
    return atoms, combined


def quinary_height_two_head(a, b):
    """Starter distribution when five has height two and 3^a5^b is forbidden."""
    high = tail_moments(3, F(2), a)
    low = [sum(k**r * law(3, F(2), k) for k in range(1, a+1)) for r in range(4)]
    quinary = (F(14, 19), F(4, 19), F(1, 19))
    moments = [F(0)] * 4
    for r in range(4):
        for j, w in enumerate(quinary, 1):
            if j <= b:
                mass_moment = (low[r]+high[r])*j**r
            else:
                mass_moment = low[r]*j**r + sum(
                    comb(r, i)*b**i*(a*(j-b))**(r-i)*high[i] for i in range(r+1)
                )
            moments[r] += w*mass_moment
    assert moments[0] == 1
    atoms = {}
    for i in range(1, HEAD_CAP+1):
        for j, weight in enumerate(quinary, 1):
            n = i*j - max(i-a, 0)*max(j-b, 0)
            atoms[n] = atoms.get(n, F(0)) + law(3, F(2), i)*weight
    return atoms, moments


def compare(a, b, limit, include_seven=False, unmasked_tail=False, gamma5=F(4, 3), head_bound=None,
            head_override=None, thresholds=None):
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"]) if thresholds is None else thresholds
    primes = BASE["sieve"](limit)
    stages = [(p, schedule(p)) for p in primes if p >= 11]
    cutoff = max(1 + (p-2)*d for p, d in stages)
    head, moments = head_counts(a, b, gamma5) if head_override is None else head_override
    if include_seven:
        head, moments = add_isolated_seven(head, moments)
    values = set(head)
    for factor in (2, 3, 5, 7):
        extended = set()
        for n in values:
            while n < cutoff:
                extended.add(n)
                n *= factor
        values = extended
    states = sorted(values)
    index = {n: i for i, n in enumerate(states)}
    targets = [[index[d*n] for n in states if d*n < cutoff] for d in range(2, 9)]
    masses = [scaled(head.get(n, F(0))) for n in states]
    discarded = scaled(1 - sum(head.values()))
    mean = scaled(moments[1])
    # For localization we allow the masked labels after the finite range.
    # The full starter A*B has third moment E[A^3]E[B^3]=3317/48.
    cubic = scaled(F(3317, 48) if unmasked_tail else moments[3])
    loss = 0
    for p, delta in stages:
        x, y = delta.as_integer_ratio()
        cut = y + (p-2)*x
        put = cut * discarded
        for n, mass in zip(states, masses):
            if y*n >= cut:
                break
            put += (cut-y*n)*mass
        loss += up(y*mean - cut*UNIT + put, (p-2)*(y-x))

        first = F(y*(p-1), (y-x)*p*(p-2))
        tail = first / p**7
        discarded += scaled(tail)
        transition = [1-first] + [first * F(p-1, p**(d-1)) for d in range(2, 9)]
        assert sum(transition) + tail == 1
        denominator = lcm(*(atom.denominator for atom in transition))
        weights = [int(atom*denominator) for atom in transition]
        moved = [weights[0]*mass for mass in masses]
        for weight, indices in zip(weights[1:], targets):
            for mass, i in zip(masses, indices):
                moved[i] += weight*mass
        masses = [up(mass, denominator) for mass in moved]
        factor = 1 + F(y, (y-x)*(p-2))
        mean = up(mean*factor.numerator, factor.denominator)
        factor = 1 + first*F(p*(7*p*p-2*p+1), (p-1)**3)
        cubic = up(cubic*factor.numerator, factor.denominator)

    rank = len(primes)-1
    ell = 8 if limit < 50_000 else 10 if limit >= 300_000 else 9
    assert F(1957, 720) + F(1, 4410) < F(68, 25)
    assert 68**ell < rank*25**ell
    assert 14*(limit+1)**2 < 15*(limit-1)*limit
    bound = F(32, 27)*F(limit, limit-1)**3 / (rank*rank*ell*ell*(2*ell-12))
    tail = up(cubic*bound.numerator, bound.denominator)
    head_loss = F(1, 3) - F(1, 3**a * 5**(b-1)) if head_bound is None else head_bound
    return head_loss + F(loss+tail, UNIT)


def global_alternative():
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])
    scalar = compare(2, 1, 120_000, include_seven=True)
    head, moments = head_counts(2, 1)
    atoms, _ = add_isolated_seven(head, moments)
    mass = [atoms.get(n, F(0)) for n in range(1, max(atoms)+1)]
    joint = run_path(str(HERE / "check_seven_free_joint_discount.py"))
    savings = joint["forward"](*joint["backward"](schedule, 12_000, 3_000),
                               (1,), None, quinary_probabilities=mass)
    total = scalar - savings
    assert total == F(8818793735054597849423, 9000000000000000000000) < 1
    print("21/35/45 alternative", scalar, savings, total, float(total), flush=True)

    gap = 1 - total
    cap35, cap175, cap245, cap385, cap455 = (
        F(8, 175), F(8, 875), F(8, 1225), F(2, 385), F(12, 2275))
    assert max(cap175, cap245) + cap385 + cap455 < gap
    needed = gap - cap175 - cap245
    assert max(F(1, 25), F(1, 49), F(1, 35), F(2, 21)) * cap35 < needed
    for prime in (17, 19):
        inflated_cylinder = F(prime-1, prime*(prime-2)) / (1-schedule(prime))
        assert cap35*inflated_cylinder < needed
    lower175 = gap - cap245 - cap455
    lower245 = gap - cap175 - cap455
    compatible_overlap = lower175 * lower245 / (F(6, 35)*F(4, 15))
    assert cap175 + cap245 + cap455 - compatible_overlap < gap


def localization():
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])
    scalar45 = compare(2, 1, 28_000, unmasked_tail=True)
    scalar75 = compare(1, 2, 100_000, unmasked_tail=True)
    atoms, _ = head_counts(1, 2)
    masses = [atoms.get(n, F(0)) for n in range(1, max(atoms)+1)]
    joint = run_path(str(HERE / "check_seven_free_joint_discount.py"))
    savings = joint["forward"](*joint["backward"](schedule, 12_000, 3_000),
                               (1,), None, quinary_probabilities=masses)
    assert scalar45 == F(85987926454625233258349, 90000000000000000000000)
    assert scalar75 - savings == F(1472764312965082761319, 1500000000000000000000)
    assert scalar45 < 1 and scalar75-savings < 1
    print("45 by largest prime 28000:", scalar45, float(scalar45), flush=True)
    print("75 by largest prime 100000:", scalar75, savings, scalar75-savings,
          float(scalar75-savings), flush=True)


def added_row_cap(modulus, schedule):
    remaining = modulus
    cap = F(1)

    def prime_cap(p, e):
        if p == 3:
            return F(2, p**e)
        if p == 5:
            return F(4, 3*p**e)
        return F(p-1, (p-2)*p**e) / (1-schedule(p))

    for p in range(3, isqrt(modulus)+1, 2):
        if p*p > remaining:
            break
        exponent = 0
        while remaining % p == 0:
            exponent += 1
            remaining //= p
        if exponent:
            cap *= prime_cap(p, exponent)
    if remaining > 1:
        cap *= prime_cap(remaining, 1)
    return cap


def sparse_rows():
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])
    joint = run_path(str(HERE / "check_seven_free_joint_discount.py"))
    future = joint["backward"](schedule, 12_000, 3_000)

    def saving(a, b):
        atoms, _ = head_counts(a, b)
        starter = [atoms.get(n, F(0)) for n in range(1, max(atoms)+1)]
        return joint["forward"](*future, (1,), None, quinary_probabilities=starter)

    gap45 = 1 - compare(2, 1, 120_000) + saving(2, 1)
    assert gap45 == F(1257379308550476165661, 9000000000000000000000)
    cutoff = 100_000
    caps = sorted([(added_row_cap(d, schedule), d)
                   for d in range(45, cutoff+1, 90) if d % 7], reverse=True)
    no225 = [(w, d) for w, d in caps if d % 225]
    # The uniform bound (5/2)d^(-2/3) makes all labels beyond the scan smaller.
    assert min(caps[15][0], no225[21][0])**3 * cutoff**2 > F(5, 2)**3
    assert sum(w for w, _ in caps[:14]) < gap45
    assert sum(w for w, _ in no225[:21]) < gap45
    assert 2*F(8, 135) < gap45
    slack = sum(w for w, _ in caps[:15]) - gap45
    required = [d for w, d in caps[:15] if w-caps[15][0] > slack]
    assert required == [45, 135, 225, 585, 495, 405, 855, 765, 675, 1035]
    intersection = ((added_row_cap(135, schedule)-slack) * (added_row_cap(225, schedule)-slack)
                    / (F(4, 15)*F(2, 9)))
    assert intersection > slack
    head45 = added_row_cap(45, schedule)
    exterior_caps = [added_row_cap(d, schedule)/head45 for d in (495, 585, 765, 855, 1035)]

    def loss_in_group(group):
        return head45 * (sum(group) - 1 + prod(1-cap for cap in group))

    assert min(head45*cap for cap in exterior_caps) > slack
    two_children_loss = min(
        sum(loss_in_group([cap for cap, child in zip(exterior_caps, placement) if child == j])
            for j in (0, 1))
        for placement in product((0, 1), repeat=len(exterior_caps))
    )
    assert two_children_loss == F(1445243, 860501070) > slack
    print("45 gap, required labels for exactly 15 multiples, phase slack:", gap45, required, slack,
          flush=True)
    print("Exactly 15 multiples of 45 cannot all occupy a mod-15 cell:", two_children_loss,
          flush=True)

    gap75 = 1 - compare(1, 2, 400_000) + saving(1, 2)
    assert gap75 == F(542901013193870029673, 15000000000000000000000)
    assert gap75 > F(8, 225)
    no75_label = sorted((added_row_cap(d, schedule)
                         for d in range(225, cutoff+1, 150) if d % 7), reverse=True)
    assert no75_label[5]**3 * cutoff**2 > F(5, 2)**3
    assert sum(no75_label[:6]) == F(931574, 27509625) < gap75
    print("75 gap (requires two mod-75 phases):", gap75, float(gap75), flush=True)

    one_cell = compare(2, 1, 120_000, gamma5=F(20, 11), head_bound=F(2, 33))
    assert one_cell == F(35633258421284454163159, 41250000000000000000000)
    assert one_cell < 1
    print("45 subcase with one projected mod-15 cell avoided:", one_cell, float(one_cell), flush=True)


def no225_height_two():
    config = json.loads((HERE / "seven-free-unbounded-five-inputs.json").read_text())
    schedule = BASE["make_schedule"](config["early_overrides"], config["threshold_bins"])
    head = quinary_height_two_head(2, 2)
    scalar = compare(2, 2, 120_000, head_bound=F(17, 57), head_override=head)
    atoms, _ = head
    law = [atoms.get(n, F(0)) for n in range(1, max(atoms)+1)]
    joint = run_path(str(HERE / "check_seven_free_joint_discount.py"))
    saving = joint["forward"](*joint["backward"](schedule, 12_000, 3_000),
                              (1,), None, quinary_probabilities=law)
    assert scalar - F(10, 171) < 1
    assert scalar - F(2, 57) - saving < 1
    print("At quinary height two, absence of 225 requires effective 45 and 75:",
          scalar, saving, "conditional bounds", scalar-F(10, 171),
          scalar-F(2, 57)-saving, flush=True)


CASES = {
    "45": (2, 1, 120_000, F(15952094522287323732427, 18000000000000000000000)),
    "75": (1, 2, 200_000, F(29889570394411907699207, 30000000000000000000000)),
}


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--case", choices=[*CASES, "21-35-45", "localization", "sparse",
                                        "no-225-height-two"])
    args = parser.parse_args()
    for label in (args.case,) if args.case else [*CASES, "21-35-45"]:
        if label == "21-35-45":
            global_alternative()
            continue
        if label == "localization":
            localization()
            continue
        if label == "sparse":
            sparse_rows()
            continue
        if label == "no-225-height-two":
            no225_height_two()
            continue
        a, b, limit, exact = CASES[label]
        bound = compare(a, b, limit)
        assert bound == exact and bound < 1
        print("Excluded absence of a multiple of", label, "by exact loss upper", bound, float(bound),
              flush=True)
