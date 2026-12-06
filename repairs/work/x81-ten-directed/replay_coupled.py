"""Bounded exact search for a better X81 strip sampler."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path
import json
import platform

import numpy as np

WORK = Path(__file__).resolve().parents[1]
nine = run_path(str(WORK / "x81-uniform-critic" / "nine.py"))
supports = run_path(str(WORK / "x27" / "supports.py"))
BASELINE = Fraction(2133, 742)
M = 6237
SCALE = 64


def ten_threshold():
    qs = supports["allowed"](M, 100)[:10]

    def at(r):
        return supports["polynomial"](supports["make_atoms"](Fraction(r), qs))

    assert at(1) > at(2)
    rat = 1 + Fraction(at(1), at(1) - at(2))
    assert at(rat) == 0
    return rat, qs


def search():
    target, qs = ten_threshold()
    a, b = nine["axis"](7), nine["axis"](11)
    s, e = np.broadcast_arrays(a[:, None], b[None, :])
    s, e = s.reshape(-1, 3, 9), e.reshape(-1, 3, 9)
    profiles = nine["profiles"]()
    get_score = nine["get_score"]
    cell = nine["cell"]
    cases = baseline_fails = improved = unresolved = trials = 0
    baseline_max = final_max = Fraction(0)
    final_witness = None
    coupled_witnesses = []
    min_h = None
    root_grid = [SCALE * np.where(cell == 1, 6, k) for k in range(2, 20)]
    limit = 4096
    for i, profile in enumerate(profiles):
        for root in nine["roots"]:
            mass, caps = nine["data"](profile, s, e, root, True)
            cap = int(caps.max())
            mass_max = int(mass.max())
            score_range = 9 * limit * (mass_max + 2 * 20 * cap)
            assert score_range**2 <= np.iinfo(np.int64).max
            size = len(s)
            h = np.ones(size, dtype=np.int64)
            n = np.zeros(size, dtype=np.int64)
            w = np.zeros((size, 9), dtype=np.int64)
            for candidate in root_grid:
                num, den = get_score(mass, caps, candidate[None, :], 0, root)
                assert (den > 0).all()
                pick = (n == 0) | (num * h < n * den)
                n[pick], h[pick], w[pick] = num[pick], den[pick], candidate
            baseline_max = max(baseline_max, max(Fraction(int(x), int(y)) for x, y in zip(n, h)))

            def failing(indices):
                return np.array(
                    [j for j in indices if int(n[j]) * target.denominator
                     >= int(h[j]) * target.numerator],
                    dtype=np.intp,
                )

            bad = failing(range(size))
            baseline_fails += len(bad)
            original_n, original_h = n[bad].copy(), h[bad].copy()
            original_bad = bad
            for step in (64, 32, 16, 8, 4, 2, 1):
                if not len(bad):
                    break
                for _ in range(3):
                    if not len(bad):
                        break
                    center = w[bad].copy()
                    for j in np.flatnonzero(cell):
                        for delta in (-step, step):
                            candidate = center.copy()
                            candidate[:, j] = np.clip(candidate[:, j] + delta, 1, limit)
                            num, den = get_score(mass[bad], caps[bad], candidate, 0, root)
                            trials += len(bad)
                            pick = (den > 0) & (num * h[bad] < n[bad] * den)
                            idx = bad[pick]
                            n[idx], h[idx], w[idx] = num[pick], den[pick], candidate[pick]
                    same = np.array_equal(center, w[bad])
                    bad = failing(bad)
                    if same:
                        break

            stage_one = [(int(j), w[j].tolist(), int(n[j]), int(h[j])) for j in bad]
            for j, _, _, _ in stage_one:
                # Cell 1 and the multiples of three have no live ternary points.
                active = np.flatnonzero(mass[j] | caps[j].max(axis=0))
                shifts = np.array(list(product((-1, 0, 1), repeat=len(active))), dtype=np.int64)
                for step in (256, 192, 128, 96, 64, 48, 32, 24, 16, 12, 8, 6, 4, 3, 2, 1):
                    for _ in range(4):
                        center = w[j].copy()
                        candidate = np.broadcast_to(center, (len(shifts), 9)).copy()
                        candidate[:, active] = np.clip(center[active] + step * shifts, 1, limit)
                        massj = np.broadcast_to(mass[j], (len(shifts), 9))
                        capsj = np.broadcast_to(caps[j], (len(shifts), 20, 9))
                        num, den = get_score(massj, capsj, candidate, 0, root)
                        trials += len(shifts)
                        eligible = np.flatnonzero((den > 0) & (num * h[j] < n[j] * den))
                        if not len(eligible):
                            break
                        k = min(eligible, key=lambda t: Fraction(int(num[t]), int(den[t])))
                        n[j], h[j], w[j] = num[k], den[k], candidate[k]
                coupled_witnesses.append(dict(profile=i, root=root, axis_pair=j, active=active.tolist(),
                                              before=next(t[1:] for t in stage_one if t[0] == j),
                                              after=[w[j].tolist(), int(n[j]), int(h[j])]))
            bad = failing(bad)

            cases += size
            improved += int(np.count_nonzero(n[original_bad] * original_h < original_n * h[original_bad]))
            unresolved += len(bad)
            assert (w > 0).all() and (w <= limit).all() and (h > 0).all()
            replay_n, replay_h = get_score(mass, caps, w, 0, root)
            assert np.array_equal(replay_n, n) and np.array_equal(replay_h, h)
            min_h = int(h.min()) if min_h is None else min(min_h, int(h.min()))
            top, ratio = max(enumerate(Fraction(int(x), int(y)) for x, y in zip(n, h)), key=lambda x: x[1])
            if ratio > final_max:
                final_max = ratio
                final_witness = dict(profile=i, root=root, axis_pair=top, weights=w[top].tolist(),
                                     n=int(n[top]), h=int(h[top]))
    assert cases == 76050 and baseline_max == BASELINE and final_max <= BASELINE
    shortlist = supports["candidates"](M, BASELINE, 10)
    if final_max < target:
        assert supports["record"](final_max, qs)["all_positive"]
        final_shortlist = dict(count=0, survivors=[])
    else:
        final_shortlist = supports["candidates"](M, final_max, 10)
    print(json.dumps(dict(
        runtime=platform.system(), axes=[len(profiles), len(a), len(b)], cases=cases,
        baseline=str(baseline_max), hardest_target=str(target), baseline_fails=baseline_fails,
        final_max=str(final_max), final_witness=final_witness, exact_trials=trials,
        improved=improved, unresolved=unresolved, min_h=min_h,
        baseline_shortlist=shortlist, final_shortlist=final_shortlist,
        coupled_witnesses=coupled_witnesses,
    ), indent=2))


if __name__ == "__main__":
    search()

