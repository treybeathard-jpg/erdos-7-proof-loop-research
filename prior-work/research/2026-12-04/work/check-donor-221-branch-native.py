"""Branch-native replay of one missing effective 221 slot at the two pure-17 caps."""

import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import platform
import runpy
import sys


CORE_SHA = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
SQUARE_SHA = "4358961189a116d19326c2f5e412df883fa28e204966b4316765a526187e12c1"
CUBE_SHA = "7a8083b875d34f1bf60dcd047b933b2aa1c3114859ab1f3a8646cf919ddef49c"
UNIT = 10**22
PREFIX = 16_000


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def ceil(x):
    return -(-x.numerator // x.denominator)


def floor(x):
    return x.numerator // x.denominator


def capture_tables(engine, retained_stages):
    # Record the actual top-of-tail tables on return without editing the archived source.
    snapshots = []
    names = ("boundary", "low", "upper", "low_slope", "low_intercept", "high_slope", "high_intercept")

    def local_trace(frame, event, value):
        if event == "return":
            snapshots.append({name: frame.f_locals[name] for name in names})
        return local_trace

    def trace(frame, event, value):
        if event == "call" and frame.f_code is engine.__code__:
            frame.f_trace_lines = False
            return local_trace
        return None

    prior = sys.gettrace()
    try:
        sys.settrace(trace)
        engine(retained_stages, 2)
    finally:
        sys.settrace(prior)
    assert len(snapshots) == 1
    return snapshots[0]


def value(t, slope, intercept, n):
    return t[n] if n < len(t) else slope * n + intercept


def positive_geom(t, slope, intercept, n, p, eta):
    # Sum over D>=2 under P(D>=e+1)=eta/p^e. The final arithmetic tail is affine.
    first_affine = max(2, (len(t) + n - 1) // n)
    ordinary = sum(
        F(eta * (p - 1), p**d) * t[n*d] for d in range(2, first_affine)
    )
    tail_mass = eta / p**(first_affine - 1)
    tail_mean = first_affine + F(1, p - 1)
    return ordinary + tail_mass * (slope * n * tail_mean + intercept)


def full_geom(t, slope, intercept, n, p, eta):
    return (1 - eta/p) * value(t, slope, intercept, n) + positive_geom(t, slope, intercept, n, p, eta)


def build_upper17(tail, eta17, d17, beta17, missing, active13):
    values = tail["upper"]
    slope, intercept = tail["high_slope"], tail["high_intercept"]
    head_slope = UNIT * beta17 * 4 / d17
    per_slot = UNIT * beta17 * eta17 / 17
    updated = [0] * len(values)
    for n in range(1, len(values)):
        current = head_slope * (n - 1)
        if active13 and n >= 2:
            current -= missing * per_slot
        assert current >= 0
        updated[n] = ceil(full_geom(values, slope, intercept, n, 17, eta17) + current)
    high_slope = ceil(slope * (1 + eta17/16) + head_slope)
    high_intercept = ceil(intercept - head_slope - (missing * per_slot if active13 else 0))
    return updated, high_slope, high_intercept


def build_upper13(low13, high13, beta13):
    t0, s0, a0 = low13
    t1, s1, a1 = high13
    eta13 = F(3, 2)
    zero = 1 - eta13/13
    mean = 1 + eta13/12
    head_slope = UNIT * beta13 / 2
    updated = [0] * len(t0)
    for n in range(1, len(t0)):
        future = zero * t0[n] + positive_geom(t1, s1, a1, n, 13, eta13)
        updated[n] = ceil(future + head_slope * (n - 1))
    high_slope = ceil(zero*s0 + (mean - zero)*s1 + head_slope)
    high_intercept = ceil(zero*a0 + (1 - zero)*a1 - head_slope)
    return updated, high_slope, high_intercept


def replay_case(core, schedule, witness, kind):
    archived = witness["replay"][1]
    cap = F(archived["pure_union_cap"])
    eta17, d17 = 1 / (1 - cap), 16 * (1 - cap)
    assert F(archived["D_17"]) == d17
    common = core["centered_backward"].__globals__
    common["denominator"] = lambda p, k: d17 if p == 17 else F(p - 5)
    primes = core["primes_through"](300_000)
    stages = [(p, F(schedule["stages"].get(str(p), schedule["default"]))) for p in primes if p >= 13]
    bounded = [(p, delta) for p, delta in stages if 19 <= p <= PREFIX]
    tail = capture_tables(core["centered_backward"], bounded)
    low, upper = tail["low"], tail["upper"]
    slope, intercept = tail["high_slope"], tail["high_intercept"]
    points = {}
    for n in (1, 2, 3):
        assert 0 <= low[n] <= upper[n]
        points[n] = {"lower19": str(F(low[n], UNIT)), "upper19": str(F(upper[n], UNIT))}
    assert all(low[n] <= upper[n] for n in low)
    assert all(upper[n] <= upper[n + 1] for n in range(1, len(upper) - 1))
    assert slope >= 0 and upper[-1] <= slope * len(upper) + intercept
    v17 = F(min(UNIT, max(0, low[1])), UNIT)
    u1, u2 = eta17/17, eta17/17**2
    low17 = floor((1 - u1)*low[1] + (u1 - u2)*low[2] + u2*low[3])
    v13 = F(min(UNIT, max(0, low17)), UNIT)
    beta13, beta17 = 1-v13, 1-v17
    assert beta13 == F(archived["beta_13"]) and beta17 == F(archived["beta_17"])
    conditional_17 = build_upper17(tail, eta17, d17, beta17, 0, False)
    totals = {}
    for missing in (0, 1):
        other_17 = build_upper17(tail, eta17, d17, beta17, missing, True)
        a, s, i = build_upper13(conditional_17, other_17, beta13)
        totals[missing] = F(ceil(full_geom(a, s, i, 1, 11, F(5, 3))), UNIT)
    _, tail_upper, suffixes = core["scalar_remainders"](primes, stages, 4, [PREFIX])
    suffix = tail_upper + suffixes[PREFIX]
    assert totals[0] + suffix == F(archived["total_upper"])
    reduced = totals[1] + suffix
    post_hoc = totals[0] + suffix - beta17 * eta17 / 17 * F(3, 26)
    assert 0 <= abs(reduced - post_hoc) <= F(5, UNIT)
    assert reduced < 1
    return {
        "case": kind, "pure_17_union_cap": str(cap), "D17": str(d17), "beta13": str(beta13), "beta17": str(beta17),
        "low19_and_upper19": points, "all_finite_lower_samples_below_upper": len(low),
        "upper19_table_is_monotone": True, "upper19_affine_slope_nonnegative": str(F(slope, UNIT)),
        "replayed_ordinary_upper": str(totals[0] + suffix), "branch_native_upper": str(reduced),
        "post_hoc_upper": str(post_hoc), "difference_native_minus_post_hoc": str(reduced - post_hoc),
        "strict": reduced < 1,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("core", type=Path)
    parser.add_argument("schedule", type=Path)
    parser.add_argument("square", type=Path)
    parser.add_argument("cube", type=Path)
    args = parser.parse_args()
    pin(args.core, CORE_SHA)
    schedule = json.loads(pin(args.schedule, SCHEDULE_SHA))
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    core = runpy.run_path(str(args.core))
    print(json.dumps({
        "system": platform.system(), "python": platform.python_version(),
        "core_sha256": CORE_SHA, "schedule_sha256": SCHEDULE_SHA,
        "square_input_sha256": SQUARE_SHA, "cube_input_sha256": CUBE_SHA,
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }, sort_keys=True), flush=True)
    for path, sha, kind in ((args.square, SQUARE_SHA, "at_most_three_effective_289"), (args.cube, CUBE_SHA, "no_new_4913")):
        result = replay_case(core, schedule, json.loads(pin(path, sha)), kind)
        print(json.dumps(result, sort_keys=True), flush=True)
    print(json.dumps({"complete": True}), flush=True)


if __name__ == "__main__":
    main()
