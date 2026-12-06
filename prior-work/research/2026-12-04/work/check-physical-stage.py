"""Exact finite controls for one pure-conditioned physical distortion step."""

from fractions import Fraction as F
from itertools import product


def stage(reference, forbidden, bad, delta):
    survival = sum(w for i, w in enumerate(reference) if i not in forbidden)
    conditioned = [0 if i in forbidden else w / survival for i, w in enumerate(reference)]
    alpha = sum(conditioned[i] for i in bad)
    target = max(0, alpha - delta) / (1 - delta)
    bad_scale = target / alpha if alpha else 0
    good_scale = (1 - target) / (1 - alpha) if alpha != 1 else 0
    law = [v * (bad_scale if i in bad else good_scale) for i, v in enumerate(conditioned)]
    assert all(w >= 0 for w in law) and sum(law) == 1
    assert sum(law[i] for i in forbidden) == 0
    assert sum(law[i] for i in bad) == target
    for i, w in enumerate(law):
        assert w <= reference[i] / (survival * (1 - delta))
    return law


def main():
    points = range(3)
    sets = [set(i for i, yes in enumerate(flags) if yes) for flags in product((0, 1), repeat=3)]
    count = 0
    for counts in product(range(4), repeat=3):
        if sum(counts) == 0:
            continue
        reference = [F(c, sum(counts)) for c in counts]
        for pure in sets:
            if sum(reference[i] for i in points if i not in pure) == 0:
                continue
            for bad in sets:
                for delta in (F(0), F(1, 3), F(1, 2), F(99, 100)):
                    stage(reference, pure, bad, delta)
                    count += 1
    # An extremal prefix-dependent extension on two fair axes.
    # The second digit always reproduces the first. Each marginal is fair,
    # while the joint mass at (0, 0) is one half.
    prefix = (F(1, 2), F(1, 2))
    law = ((F(1), F(0)), (F(0), F(1)))
    joint = [[p * k for k in row] for p, row in zip(prefix, law)]
    assert [sum(row) for row in joint] == list(prefix)
    assert sum(row[0] for row in joint) == F(1, 2)
    assert joint[0][0] == F(1, 2) > F(1, 4)
    print(f"Exact normalized-kernel cases: {count}")
    print("Dependent-axis control: joint=1/2, product of marginals=1/4")


if __name__ == "__main__":
    main()
