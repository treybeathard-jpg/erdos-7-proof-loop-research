"""Exact finite-rank cap-three seed comparison at septenary height one."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
from math import ceil, floor
import json


HERE = Path(__file__).resolve().parent
RANK = 85
SCALE = 10**18
BASE = run_path(str(HERE / "check_seven_free_height_3_2_independent.py"))


def evaluate(stages):
    limit = max(ceil(1 + (p - 4) * delta / 3) for p, delta in stages)
    reward = [F(0)] * (limit + 1)
    slope = intercept = F(0)
    local_less = {}
    for p, delta in reversed(stages):
        c = 1 / (1 - delta)
        stage = 3 * c / (p - 4)
        cut = 1 + (p - 4) * delta / 3
        first = F(p - 1, p * (p - 4))
        probabilities = [F(0), 1 - first] + [
            first * F(p - 1, p**(d - 1)) for d in range(2, limit + 1)
        ]
        next_reward = [F(0)] * (limit + 1)
        savings = [F(0)] * (limit + 1)
        kappa = [F(1)] * (limit + 1)
        for n in range(1, limit + 1):
            last = limit // n
            tail_mass = first / p**(last - 1)
            tail_mean = tail_mass * (last + 1 + F(1, p - 1))
            increment = sum(probabilities[d] * (reward[n*d] - reward[n])
                            for d in range(2, last + 1))
            increment += slope*n*tail_mean + tail_mass*(intercept - reward[n])
            assert increment >= 0
            kappa[n] = 1 / (1 - min(F(3 * (n - 1), p - 4), delta))
            savings[n] = (c - kappa[n]) * min(increment, 1/c)
            next_reward[n] = stage*max(0, n - cut) + reward[n] + c*increment
        local_less[p] = (savings, kappa, 1-c*first, probabilities)
        slope, intercept = slope*(1+c/(p-4)) + stage, intercept-stage*cut
        reward = next_reward

    masses = [F(0), F(3, 4), F(1, 4)] + [F(0)] * (limit - 2)
    scalar = sum(m * r for m, r in zip(masses, reward))
    saving = F(0)
    for p, _ in stages:
        local, kappa, stay, probabilities = local_less[p]
        saving += sum(m * r for m, r in zip(masses, local))
        updated = [m * stay for m in masses]
        for n in range(1, limit + 1):
            if masses[n]:
                for d in range(2, limit // n + 1):
                    updated[n*d] += masses[n]*kappa[n]*probabilities[d]
        masses = updated
    return scalar, saving


def main():
    raw = json.loads((HERE / "cap-three-septenary-rank-schedule.json").read_text())
    stages = [(int(p), F(delta)) for p, delta in raw.items()]
    primes = [p for p in BASE["sieve"](max(p for p, _ in stages)) if p >= 11]
    assert len(stages) == RANK - 1 and list(primes) == [p for p, _ in stages]
    assert all(0 <= d <= F(1, 2) for _, d in stages)
    scalar, saving = evaluate(stages)
    upper = ceil(SCALE * scalar)
    lower = floor(SCALE * saving)
    assert upper - lower < SCALE
    print("Scalar upper numerator, joint lower numerator, common denominator:", upper, lower, SCALE)
    print("Corrected upper bound:", F(upper - lower, SCALE), float(F(upper - lower, SCALE)))


if __name__ == "__main__":
    main()
