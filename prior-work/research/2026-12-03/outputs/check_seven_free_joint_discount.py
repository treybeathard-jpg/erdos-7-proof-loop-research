"""Independent exact lower bound for the seven-free joint continuation discount.

Unlike the put-transform replay, enclose the full future reward directly.
Drop positive large-branch increments when producing the saving certificate.
"""

from argparse import ArgumentParser
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("check_seven_free_height_3_2_independent.py")))
SCALE = 10**22
FUTURE_LIMIT = 6000
DISCOUNT_LIMIT = 1259
CAP = 8


def down(x):
    return x.numerator // x.denominator


def up(x):
    return -down(-x)


def weights(values):
    denominator = lcm(*(value.denominator for value in values))
    return denominator, [down(denominator * value) for value in values]


def backward(schedule, future_limit=FUTURE_LIMIT, discount_limit=DISCOUNT_LIMIT,
             multiplicity=1, first_prime=11):
    primes = [p for p in BASE["sieve"](future_limit) if p >= first_prime]
    stages = [(p, schedule(p)) for p in primes]
    assert all(0 <= delta <= Fraction(1, 2) for _, delta in stages)
    thresholds = [1 + (p - multiplicity - 1) * delta / multiplicity
                  for p, delta in stages]
    limit = 1 + max(map(int, thresholds))
    gain_limit = max(int(t) for (p, _), t in zip(stages, thresholds) if p <= discount_limit)

    lower = [0] * (limit + 1)
    upper = lower.copy()
    slope_lo = slope_hi = intercept_lo = intercept_hi = 0
    discounts = {}
    for (p, delta), threshold in reversed(list(zip(stages, thresholds))):
        c = 1 / (1 - delta)
        denominator_p = p - multiplicity - 1
        stage_scale = multiplicity * c / denominator_p
        first = Fraction(p - 1, p * denominator_p)
        base = [first * Fraction(p - 1, p**(d - 1)) for d in range(2, CAP + 1)]

        def enclosure(n):
            if n <= limit:
                return lower[n], upper[n]
            return slope_lo * n + intercept_lo, slope_hi * n + intercept_hi

        if p <= discount_limit:
            saving = [0] * (gain_limit + 1)
            k_values = [1 / (1 - min(delta, Fraction(multiplicity * max(0, n - 1), denominator_p)))
                        for n in range(gain_limit + 1)]
            denominator, factors = weights(base)
            for n in range(1, gain_limit + 1):
                if n >= threshold:
                    break
                increment = sum(w * max(0, enclosure(n * d)[0] - upper[n])
                                for d, w in enumerate(factors, 2))
                B = Fraction(increment, denominator)
                saving[n] = down((c - k_values[n]) * min(B, SCALE / c))
            discounts[p] = (saving, k_values, 1 - c * first, base)

        law = [1 - c * first, *(c * prob for prob in base)]
        large = c * first / p**(CAP - 1)
        assert sum(law) + large == 1
        large_first_moment = large * (CAP + 1 + Fraction(1, p - 1))
        denominator, factors = weights(law)
        tail_upper_slope = large_first_moment * slope_hi
        immed_slope = SCALE * stage_scale
        immed_intercept = -immed_slope * threshold
        reward_denominator, (im_slope, im_intercept, tail_slope) = weights(
            (immed_slope, immed_intercept, tail_upper_slope))
        new_lower, new_upper = [0] * (limit + 1), [0] * (limit + 1)
        for n in range(1, limit + 1):
            lo = hi = 0
            for d, probability in enumerate(factors, 1):
                lower_value, upper_value = enclosure(n * d)
                lo += probability * lower_value
                hi += probability * upper_value
            immediate = max(0, im_slope * n + im_intercept)
            new_lower[n] = lo // denominator + immediate // reward_denominator
            new_upper[n] = -(-hi // denominator) - (
                -(immediate + tail_slope * n) // reward_denominator)

        # All future hinge arguments are positive once n is above limit,
        # so there the reward has exactly this affine form.
        mean = 1 + c / denominator_p
        slope_lo, slope_hi = (down(mean * slope_lo + SCALE * stage_scale),
                              up(mean * slope_hi + SCALE * stage_scale))
        intercept_lo, intercept_hi = (down(intercept_lo - SCALE * stage_scale * threshold),
                                      up(intercept_hi - SCALE * stage_scale * threshold))
        lower, upper = new_lower, new_upper

    return gain_limit, discounts


def forward(gain_limit, discounts, head3, head5, quinary_probabilities=None):
    exact = [Fraction(0)] * (gain_limit + 1)
    if quinary_probabilities is None:
        quinary_probabilities = [Fraction(b, sum(head5)) for b in head5]
    for i, a in enumerate(head3, 1):
        for j, b in enumerate(quinary_probabilities, 1):
            if i * j <= gain_limit:
                exact[i * j] += Fraction(a, sum(head3)) * b
    masses = [down(m * SCALE) for m in exact]
    savings = 0
    for p in sorted(discounts):
        local, k_values, zero_exponent_mass, base = discounts[p]
        savings += sum(m * saved for m, saved in zip(masses, local)) // SCALE
        moved = [down(m * zero_exponent_mass) for m in masses]
        for n, m in enumerate(masses[1:], 1):
            if not m:
                continue
            for d, probability in enumerate(base, 2):
                if n * d > gain_limit:
                    break
                moved[n * d] += down(m * k_values[n] * probability)
        masses = moved
    return Fraction(savings, SCALE)


if __name__ == "__main__":
    parser = ArgumentParser()
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--nonproduct-separated", action="store_true")
    choice.add_argument("--nonproduct-worst", action="store_true")
    choice.add_argument("--unbounded-inputs",
                        help="read the consolidated unbounded-quinary certificate settings")
    parser.add_argument("--schedule-json",
                        help="optional exact rational threshold overrides keyed by prime")
    parser.add_argument("--unbounded-joint-future", type=int)
    parser.add_argument("--unbounded-joint-end", type=int)
    args = parser.parse_args()
    selected = BASE["read_schedule"](args.schedule_json, None)
    if args.unbounded_inputs:
        assert not args.schedule_json
        frozen = json.loads(Path(args.unbounded_inputs).read_text(encoding="utf-8-sig"))
        assert Fraction(frozen["quinary_density"]) == Fraction(20, 11)
        selected = BASE["make_schedule"](frozen["early_overrides"], frozen["threshold_bins"])
        head5, _, _, _ = BASE["unbounded_five_head"]()
        future = args.unbounded_joint_future or frozen["joint_future"]
        end = args.unbounded_joint_end or frozen["joint_end"]
        assert future >= end
        result = backward(selected, future, end)
        certificate = forward(*result, (5, 6, 2, 1), None, quinary_probabilities=head5)
    elif args.nonproduct_separated:
        head3, head5 = (5, 6, 2, 1), (665, 265, 56, 14)
    elif args.nonproduct_worst:
        head3, head5 = (5, 6, 2, 1), (325, 140, 28, 7)
    else:
        head3, head5 = (4, 4, 1, 1), (69, 20, 4, 1)
    if not args.unbounded_inputs:
        certificate = forward(*backward(selected), head3, head5)
    print("Exact independent joint discount lower bound", certificate, float(certificate))
    if not (args.nonproduct_separated or args.nonproduct_worst or args.unbounded_inputs
            or args.schedule_json):
        assert certificate == Fraction(29711967538692843833, 2000000000000000000000)
