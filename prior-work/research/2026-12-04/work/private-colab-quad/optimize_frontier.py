"""Exact early-threshold search for one private occupancy profile."""
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import platform
import runpy
from types import FunctionType

ROOT = Path(__file__).resolve().parent
SOURCE = runpy.run_path(str(ROOT / "compare.py"))
PRIMES = SOURCE["PRIMES"]
PROFILE = tuple(SOURCE["SHAPES"][i] for i in (0, 0, 2, 2))
REFERENCE_HASH = "4642c237eeeeea62f99e6d6c598ccc61110b624684bd672f53167f3f3b38c443"
COLAB_HASH = "344d1245b498ad64648261a5d153d3582cfce70c819427726d0202d212616ce3"


def load(name, wanted):
    raw = (ROOT / name).read_bytes()
    assert sha256(raw).hexdigest() == wanted
    return json.loads(raw)


@cache
def moments(p, pair, delta):
    first, gamma = pair
    c = 1 / (1 - delta)
    assert 0 < c * gamma / p**2 < c * first < 1
    excess = c * (first + gamma / (p * (p - 1)))
    stops = (1 + excess, excess, c * gamma / (p * (p - 1)))
    return stops, 1 + c * (SOURCE["cube"](p, pair) - 1)


def run():
    grid = load("result.json", COLAB_HASH)
    checked = load("astra-frontier.json", REFERENCE_HASH)
    rb, primes, stages, frozen, late = SOURCE["setup"]()
    seed = next(r for r in grid["records"] if tuple(map(tuple, r["shapes"])) == PROFILE)
    old = tuple(frozen.get(p, F(0)) for p in PRIMES)
    seed_caps = tuple(tuple(map(F, p)) for p in seed["caps"])
    anchors = []
    for name, r in checked["anchors"].items():
        pairs = tuple(tuple(map(F, p)) for p in r["caps"])
        reference = [moments(p, c, d) for p, c, d in zip(PRIMES, pairs, old)]
        anchors.append((name, reference, F(r["finite"]), F(r["tail"])))
    memo = {}

    def prefix(caps, deltas):
        state = late
        key = ()
        for i in (3, 2, 1):
            key += ((caps[i], deltas[i]),)
            if key not in memo:
                memo[key] = rb["stage"](state, PRIMES[i], deltas[i], *caps[i])[0]
            state = memo[key]
        table, slope, intercept = (state[k] for k in ("upper", "high_slope", "high_intercept"))
        first, gamma = caps[0]
        return F(rb["ceil"]((1-first)*table[1]+rb["positive"](table,slope,intercept,1,11,first,gamma)), 10**22)

    def score(caps, deltas):
        data = [moments(p, pair, d) for p, pair, d in zip(PRIMES, caps, deltas)]
        finite_bounds, tail_bounds = [], []
        for name, ref, finite, tail in anchors:
            hinge = prod(max(a/b for a,b in zip(t[0], u[0])) for t,u in zip(data, ref))
            third = prod(t[1] / u[1] for t,u in zip(data, ref))
            finite_bounds.append((finite * hinge, name))
            tail_bounds.append((tail * third, name))
        high = prefix(caps, deltas)
        finite, finite_ref = min(finite_bounds)
        tail, tail_ref = min(tail_bounds)
        return high+finite+tail, (high, finite, tail, finite_ref, tail_ref)

    seed_bound, seed_components = score(seed_caps, old)
    assert seed_bound == F(64963297110009864735774792892913, 64920892230468750000000000000000)
    best, best_components = seed_bound, seed_components
    best_caps, best_deltas = seed_caps, old
    attempted = set()

    def consider(caps, deltas):
        nonlocal best, best_components, best_caps, best_deltas
        identity = (caps, deltas)
        if identity in attempted:
            return
        attempted.add(identity)
        value, parts = score(caps, deltas)
        if value < best:
            best, best_components, best_caps, best_deltas = value, parts, caps, deltas
            print("Improved", str(best), tuple(map(str, deltas)), flush=True)

    for axis in (3, 2, 1):
        p = PRIMES[axis]
        first, gamma = best_caps[axis]
        kink = 4 * (first + gamma/(p*(p-1)))
        lower_kink = 4 * (first + gamma/p**2)
        thresholds = {F(k, 28) for k in range(15)} | {old[axis], lower_kink, kink}
        for threshold in sorted(d for d in thresholds if 0 <= d <= F(1, 2)):
            consider(best_caps, best_deltas[:axis]+(threshold,)+best_deltas[axis+1:])
    for axis in (0, 3, 2, 1):
        p, shape = PRIMES[axis], PROFILE[axis]
        legal = SOURCE["candidate_pairs"](p, shape, expanded=True)
        ranked = sorted(legal, key=lambda pair: (SOURCE["proxy"](p, pair), pair))
        for pair in ranked if axis == 0 else ranked[:8]:
            consider(best_caps[:axis]+(pair,)+best_caps[axis+1:], best_deltas)
    for axis in (3, 2, 1):
        center = best_deltas[axis]
        for shift in range(-3,4):
            candidate = center + F(shift,224)
            if 0 <= candidate <= F(1,2):
                consider(best_caps, best_deltas[:axis]+(candidate,)+best_deltas[axis+1:])

    selected = dict(zip(PRIMES, best_caps))
    original = rb["scalar_suffix"]
    env = dict(original.__globals__, caps=lambda p,_: selected.get(p,SOURCE["ordinary"](p)))
    exact = FunctionType(original.__code__, env)
    changed = dict(zip(PRIMES, best_deltas))
    finite, tail = exact(primes, [(p,changed.get(p,d)) for p,d in stages], ())
    direct = prefix(best_caps,best_deltas) + finite + tail
    bound = min(best,direct)
    result = {"system":platform.system(), "profile":PROFILE,
              "driver_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "source_result_sha256":COLAB_HASH, "reference_sha256":REFERENCE_HASH,
              "trials":len(attempted), "old_bound":str(seed_bound),
              "thresholds":tuple(map(str, best_deltas)), "caps":[tuple(map(str,p)) for p in best_caps],
              "transferred_bound":str(best), "transferred_components":tuple(map(str,best_components)),
              "direct_bound":str(direct), "finite_suffix":str(finite), "analytic_tail":str(tail),
              "bound":str(bound), "strict":bound<1}
    path = ROOT / "frontier-result.json"
    path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print("Frontier SHA256", sha256(path.read_bytes()).hexdigest(), flush=True)


if __name__ == "__main__":
    run()
