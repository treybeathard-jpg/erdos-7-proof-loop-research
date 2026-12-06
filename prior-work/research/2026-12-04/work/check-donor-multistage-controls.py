"""Small exact Bellman controls for the later-first positive-stage debit."""

from fractions import Fraction as F
from functools import cache
from itertools import product
import json


P = (19, 23, 29, 31, 37)
BETA = dict(zip(P, (F(9, 10), F(4, 5), F(7, 10), F(3, 4), F(8, 9))))
THRESHOLDS = {q: F(4, q - 5) for q in P}
THRESHOLDS[37] = F(1, 4)
EARLY = ((11, F(5, 3)), (13, F(3, 2)), (17, F(4, 3)))


def law(p, gamma):
    return F(1) - gamma / p, gamma * F(p - 1, p**2), gamma / p**2


def beta_hinge(p, load):
    c = 1 / (1 - THRESHOLDS[p])
    return BETA[p] * c * max(F(0), load - THRESHOLDS[p])


def stage_value(p, load, child):
    eta = F(p - 1, p - 5)
    delta = THRESHOLDS[p]
    c = 1 / (1 - delta)
    kappa = 1 / (1 - min(load, delta))

    def compare(rho):
        return sum(w * reward for w, reward in zip(law(p, rho * eta), child))

    return beta_hinge(p, load) + max(compare(kappa), compare(c) - (c - kappa) * BETA[p] / c)


def backward(removed):
    @cache
    def recurrence(index, n, active11, active13):
        if index == len(P):
            return F(0)
        p = P[index]
        missing11, missing13 = removed[index] if p < 37 else (0, 0)
        load = F(4 * (n - 1), p - 5) - F(p - 1, p * (p - 5)) * (missing11 * active11 + missing13 * active13)
        assert load >= 0
        children = [recurrence(index + 1, n * d, active11, active13) for d in (1, 2, 3)]
        return stage_value(p, load, children)

    initial_laws = [law(p, eta) for p, eta in EARLY]
    return sum(
        initial_laws[0][a - 1] * initial_laws[1][b - 1] * initial_laws[2][c - 1]
        * recurrence(0, a * b * c, a >= 2, b >= 2)
        for a, b, c in product((1, 2, 3), repeat=3)
    )


def formula(removed):
    gammas = dict(EARLY)
    lower = F(0)
    for index, p in enumerate(P[:-1]):
        c = 1 / (1 - THRESHOLDS[p])
        eta = F(p - 1, p - 5)
        for anchor, slots in zip((11, 13), removed[index]):
            no_others = F(1)
            for q, gamma in gammas.items():
                if q != anchor:
                    no_others *= 1 - gamma / q
            active = gammas[anchor] / anchor - law(anchor, gammas[anchor])[1] * no_others
            lower += slots * BETA[p] * c * eta / p * active
        gammas[p] = c * eta
    return lower


def check_bad_order():
    p, n = 19, 2
    physical_after_deletion = F(4 * (n - 1), p - 5) - 4 * F(p - 1, p * (p - 5))
    child = (F(0), F(1, 10), F(1, 10))
    observed = stage_value(p, physical_after_deletion, child) - stage_value(p, physical_after_deletion, (0, 0, 0))
    c = 1 / (1 - THRESHOLDS[p])
    wrongly_full = c * F(p - 1, p * (p - 5)) / 10
    assert observed < wrongly_full
    return {"propagated_gain": str(observed), "invalid_full_reference_gain": str(wrongly_full)}


def main():
    cases = [
        ((4, 4),) * 4,
        ((1, 4), (0, 2), (3, 1), (0, 0)),
        ((0, 0), (0, 0), (2, 0), (0, 4)),
    ]
    for position in range(4):
        for pair in ((4, 0), (0, 4), (4, 4)):
            cases.append(tuple(pair if i == position else (0, 0) for i in range(4)))
    uncut = backward(((0, 0),) * 4)
    for removed in cases:
        exact_gain = uncut - backward(removed)
        lower = formula(removed)
        assert exact_gain >= lower > 0
    print(json.dumps({
        "exact_finite_recursive_comparisons": len(cases),
        "order_counterexample": check_bad_order(),
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
