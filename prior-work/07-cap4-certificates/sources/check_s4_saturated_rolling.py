"""Rolling centered comparison for four bare 11 classes and arbitrary cap-four bare 13."""

import argparse
from fractions import Fraction as F
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import time


UNIT = 10**22
LIMIT = 300_000
ETA11 = F(5, 3)
PREFIXES = (3_000, 6_000, 16_000)


def denominator(p, k):
    return F(152-12*k, 13) if p == 13 else F(p-5)


def ceil(x: F) -> int:
    return -(-x.numerator // x.denominator)


def ceil_ratio(n: int, d: int) -> int:
    return -(-n // d)


def primes_through(limit: int) -> list[int]:
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((limit - p*p)//p + 1)
    return [p for p, flag in enumerate(flags) if flag]


def positive_reward(n, p, table, slope, intercept, p_powers):
    """Return W and R with Σ_{j≥2} (p−1)^2 p^−j f(nj) = W/R.

    The entry is in scale-UNIT units. Every finite nonaffine entry is included.
    The terminal geometric mass and its first moment are summed exactly.
    """
    boundary = len(table)
    first_affine = max(2, (boundary + n - 1) // n)
    weighted = 0
    for j in range(2, first_affine):
        weighted = weighted * p + table[n*j]
    tail = slope*n*((p-1)*first_affine + 1) + (p-1)*intercept
    return (p-1)**2 * weighted + tail, p_powers[first_affine - 1]


def powers(a, n):
    values = [1]
    for _ in range(n):
        values.append(values[-1] * a)
    return values


def audit_orientation():
    # Positive terms at p=19, with either an exactly affine or a constant reward.
    p, n, boundary, divisor = 19, 3, 19, 14
    power_table = powers(p, boundary)
    w, r = positive_reward(n, p, [7]*boundary, 0, 7, power_table)
    u1 = F(p-1, p*divisor)
    assert F(w, r*divisor) == 7*u1
    w, r = positive_reward(n, p, list(range(boundary)), 1, 0, power_table)
    assert F(w, r*divisor) == n*(u1 + F(1, divisor))
    # With a positive density gap, each direction of the max can genuinely win.
    c, kappa = F(2), F(1)
    for gain, left_wins in ((F(1, 4), True), (F(3, 4), False)):
        branch_l = kappa * gain
        branch_r = c * gain - (c-kappa)/c
        assert (branch_l > branch_r) == left_wins


def backward(stages, k, *, joint):
    boundary = max(2, *(math.ceil(1 + denominator(p, k)*delta/4) for p, delta in stages))
    table = [0] * boundary
    slope = intercept = 0
    for p, delta in reversed(stages):
        divisor = denominator(p, k)
        c = 1 / (1-delta)
        power_table = powers(p, boundary)
        stage_slope = UNIT * 4 * c / divisor
        stage_intercept = -UNIT * c * (F(4) / divisor + delta)
        updated = [0] * boundary
        for n in range(1, boundary):
            load = F(4*(n-1)) / divisor
            hinge = max(F(0), c*(load-delta)) * UNIT
            positive, radial = positive_reward(n, p, table, slope, intercept, power_table)
            gain = F(positive*p - radial*(p-1)*table[n], p*radial) / divisor
            use = c * gain
            if joint and load < delta:
                kappa = 1 / (1-load)
                use = max(kappa*gain, use - UNIT*(c-kappa)/c)
            updated[n] = ceil(table[n] + hinge + use)
        slope, intercept = (
            ceil(slope * (1 + c/divisor) + stage_slope),
            ceil(intercept + stage_intercept),
        )
        table = updated
    pos, radix = positive_reward(1, 11, table, slope, intercept, powers(11, boundary))
    return F(ceil((1 - ETA11/11)*table[1] + F(pos, radix)*ETA11/10), UNIT)


def scalar_remainders(all_primes, stages, k, prefixes):
    """Accumulate only charges after each requested split, with full prefix law."""
    ceiling_state = max(1 + denominator(p, k)*delta/4 for p, delta in stages)
    seed = {1: 1 - ETA11/11}
    seed.update({d: 10*ETA11/11**d for d in range(2, 21)})
    possible = set(seed)
    for q in (2, 3, 5, 7):
        fresh = set()
        for n in possible:
            while n < ceiling_state:
                fresh.add(n)
                n *= q
        possible = fresh
    grid = sorted(possible)
    index = {n: k for k, n in enumerate(grid)}
    moves = [[index[d*n] for n in grid if d*n < ceiling_state] for d in range(2, 9)]
    masses = [ceil(UNIT * seed.get(n, 0)) for n in grid]
    omitted = ceil(UNIT * (1 - sum(seed.values())))
    mean = ceil(UNIT * (1 + ETA11/10))
    cubic = ceil(UNIT * (1 + ETA11*F(826, 1000)))
    rewards = dict.fromkeys(prefixes, 0)
    complete = 0
    for p, delta in stages:
        d = denominator(p, k)
        d_num, d_den = d.as_integer_ratio()
        x, y = delta.as_integer_ratio()
        cut = 4*d_den*y + d_num*x
        put = cut*omitted
        for n, m in zip(grid, masses):
            if 4*d_den*y*n >= cut:
                break
            put += (cut - 4*d_den*y*n)*m
        payment = ceil_ratio(4*d_den*y*mean - cut*UNIT + put, d_num*(y-x))
        complete += payment
        for prefix in prefixes:
            if p > prefix:
                rewards[prefix] += payment
        first_mass = F(y*(p-1), (y-x)*p) / d
        probabilities = [1-first_mass] + [first_mass*F(p-1, p**j) for j in range(1, 8)]
        omitted += ceil(UNIT*(1 - sum(probabilities)))
        radix = math.lcm(*(w.denominator for w in probabilities))
        weights = [int(radix*w) for w in probabilities]
        output = [weights[0]*m for m in masses]
        for w, destinations in zip(weights[1:], moves):
            for m, j in zip(masses, destinations):
                output[j] += w*m
        masses = [ceil_ratio(w, radix) for w in output]
        mean = ceil(mean*(1+F(y,y-x)/d))
        multiplier = 1 + (F(y*(p-1), y-x) / d) * F(7*p*p-2*p+1, (p-1)**3)
        cubic = ceil(cubic*multiplier)
    b = len(all_primes) - 1
    ell = 8
    while 11**(ell+1) < b * 4**(ell+1):
        ell += 1
    assert 11**ell < b*4**ell
    assert 14*(LIMIT+1)**2 < 15*(LIMIT-4)*LIMIT
    coefficient = F(2048, 27) * F(LIMIT, LIMIT-4)**3 / (b*b*ell*ell*(2*ell-12))
    tail = ceil(cubic * coefficient)
    return F(complete + tail, UNIT), F(tail, UNIT), {
        p: F(value, UNIT) for p, value in rewards.items()
    }


def floor(x):
    return x.numerator // x.denominator


def smooth_states(boundary, depth):
    reached = {1}
    added = [1]
    while added:
        n = added.pop()
        for factor in range(2, depth + 2):
            child = n * factor
            if child < boundary and child not in reached:
                reached.add(child)
                added.append(child)
    return sorted(reached)


def centered_backward(stages, depth, *, centered=True):
    """Downward finite-depth baseline and upward infinite-depth comparison."""
    cap = 4  # all cases here use saturated bare 13
    boundary = max(
        2, *(math.ceil(1 + denominator(p, cap) * delta / (4 * (1 - F(1, p**depth))))
             for p, delta in stages)
    )
    lower_states = smooth_states(boundary, depth)
    low = {n: 0 for n in lower_states}
    upper = [0] * boundary
    low_slope = low_intercept = high_slope = high_intercept = 0
    baselines = []
    for p, delta in reversed(stages):
        unit_v = min(UNIT, max(0, low[1])) if centered else 0
        beta = F(UNIT-unit_v, UNIT)
        baselines.append((p, unit_v))
        divisor = denominator(p, cap)
        c = 1/(1-delta)
        eta = F(p-1)/divisor
        threshold = UNIT*beta/c
        u = [eta/p**e for e in range(1, depth+1)]
        weights = [u[e] - u[e+1] for e in range(depth-1)] + [u[-1]]
        assert sum(weights) == u[0] and 0 <= c*u[0] <= 1

        finite_gain = (1 - F(1, p**depth))/divisor
        infinite_gain = 1/divisor
        power_table = powers(p, boundary)
        next_low = {}
        next_high = [0]*boundary
        high_current_slope = 4*UNIT*beta*c/divisor
        low_current_slope = 4*UNIT*beta*c*finite_gain

        def continuation_gain(gain, a):
            if a >= delta:
                return c*gain
            kappa = 1/(1-a)
            return max(kappa*gain, c*gain - (c-kappa)*threshold)

        for n in lower_states:
            a = 4*(n-1)*finite_gain
            head = UNIT*beta*c*max(F(0), a-delta)
            gain = -u[0]*low[n]
            for factor, weight in enumerate(weights, 2):
                state = n*factor
                bounded = low[state] if state < boundary else low_slope*state + low_intercept
                gain += weight*bounded
            next_low[n] = floor(low[n] + head + continuation_gain(gain, a))
        for n in range(1, boundary):
            a = 4*(n-1)*infinite_gain
            head = UNIT*beta*c*max(F(0), a-delta)
            pos, radial = positive_reward(n, p, upper, high_slope, high_intercept, power_table)
            gain = F(pos*p - radial*(p-1)*upper[n], p*radial) / divisor
            next_high[n] = ceil(upper[n] + head + continuation_gain(gain, a))

        low_slope = floor(low_slope*(1+c*finite_gain) + low_current_slope)
        low_intercept = floor(low_intercept-low_current_slope-UNIT*beta*c*delta)
        high_slope = ceil(high_slope*(1+c*infinite_gain) + high_current_slope)
        high_intercept = ceil(high_intercept-high_current_slope-UNIT*beta*c*delta)
        low, upper = next_low, next_high
        assert 0 <= low[1] <= upper[1]
    pos, radial = positive_reward(1, 11, upper, high_slope, high_intercept, powers(11, boundary))
    starter = F(ceil((1-ETA11/11)*upper[1]+F(pos, radial)*ETA11/10), UNIT)
    trace = {
        "baseline_digest": hashlib.sha256(json.dumps(baselines, separators=(",", ":")).encode()).hexdigest(),
        "positive_baselines": sum(v > 0 for _, v in baselines),
        "first_axes": [(p, str(F(v, UNIT))) for p, v in reversed(baselines[-8:])],
        "max_baseline": str(F(max((v for _, v in baselines), default=0), UNIT)),
        "infinite_boundary": boundary,
        "finite_state_count": len(lower_states),
    }
    return starter, trace


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("schedule", type=Path)
    arg.add_argument("--depth", type=int, choices=(2,3), default=2)
    arg.add_argument("--prefixes", type=int, nargs="+", default=PREFIXES)
    args = arg.parse_args()
    prefixes = sorted(set(args.prefixes))
    assert all(13 <= p <= LIMIT for p in prefixes)
    data = args.schedule.read_bytes()
    schedule_sha = hashlib.sha256(data).hexdigest()
    assert schedule_sha == "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
    schedule = json.loads(data)
    default = F(schedule["default"])
    overrides = {int(p): F(d) for p, d in schedule["stages"].items()}
    assert default == F(1, 2) and overrides[13] == overrides[17] == 0
    assert all(0 <= d <= F(1, 2) for d in overrides.values())
    start = time.monotonic()
    print(json.dumps({
        "job": "E7-20261204-S4-ROLLING-CENTERED", "kind": "finite-depth lower / infinite-depth upper",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "schedule_sha256": schedule_sha, "gamma11": str(ETA11), "limit": LIMIT,
        "depth": args.depth, "prefixes": prefixes, "system": platform.system(),
        "machine": platform.machine(), "python": platform.python_version(),
        "cpus": os.cpu_count(), "colab_release": os.environ.get("COLAB_RELEASE_TAG"),
    }, sort_keys=True), flush=True)
    audit_orientation()
    tiny = [(13,F(0)), (17,F(0)), (19,F(1,4)), (23,F(1,2))]
    reference = backward(tiny, 4, joint=True)
    control, _ = centered_backward(tiny, args.depth, centered=False)
    assert control == reference
    primes = primes_through(LIMIT)
    assert overrides.keys() <= set(primes)
    stages = [(p, overrides.get(p, default)) for p in primes if p >= 13]
    print("START unconditional scalar remainders", flush=True)
    scalar, tail, suffixes = scalar_remainders(primes, stages, 4, prefixes)
    print(json.dumps({"scalar_regression": str(scalar), "tail": str(tail),
                      "finite_suffixes": {p:str(v) for p,v in suffixes.items()}},
                     sort_keys=True), flush=True)
    for limit in prefixes:
        since = time.monotonic()
        print(f"START rolling finite prefix {limit}", flush=True)
        covered, baseline_receipt = centered_backward(
            [(p,d) for p,d in stages if p <= limit], args.depth
        )
        total = covered + suffixes[limit] + tail
        print(json.dumps({
            "prefix": limit, "rolling_prefix_upper": str(covered), "total_upper": str(total),
            "approx_total": float(total), "strict": total < 1,
            "elapsed_sec": round(time.monotonic()-since,3), **baseline_receipt,
        }, sort_keys=True), flush=True)
    print(f"ELAPSED_SEC={time.monotonic()-start:.3f}", flush=True)


if __name__ == "__main__":
    main()
