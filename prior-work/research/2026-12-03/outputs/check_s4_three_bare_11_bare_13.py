"""Directed certificate for a cap-four donor with three bare classes modulo 11.

Adapted from AGY's lts_attack1_s4_donor.py fixed opt1 300,000 comparison.
The only changed mathematical parameter is the denominator at the 13-stage.
The program first checks the original endpoint, then the four smaller caps.
"""
from bisect import bisect_right
from fractions import Fraction as F
import hashlib
import json
import math
import os
import platform
from pathlib import Path
import time

UNIT = 10**22
CUTS = (17, 37, 73, 149, 293, 587, 1171, 2341, 4679, 9371, 18743, 37483, 74959)


def up(num: int, den: int) -> int:
    assert isinstance(num, int) and isinstance(den, int) and den > 0
    return -(-num // den)


def down_f(x: F) -> int:
    return x.numerator // x.denominator


def up_f(x: F) -> int:
    return -down_f(-x)


def sieve(limit: int) -> list[int]:
    flags = bytearray(b"\1") * (limit + 1)
    flags[:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = b"\0" * ((limit - p * p) // p + 1)
    return [i for i, fl in enumerate(flags) if fl]


def factors_11(g: F, retained: int = 20) -> list[F]:
    return [1 - g / 11] + [g * F(10, 11**d) for d in range(2, retained + 1)]


def evaluate(
    primes_all: list[int],
    limit: int,
    init_probs: list[F],
    mean_exact: F,
    cube_exact: F,
    sched_fn,
    bare_thirteen_cap: int,
    fut_lim: int = 12000,
    disc_lim: int = 3000,
) -> tuple[F, F, F, F]:
    assert 0 <= bare_thirteen_cap <= 4

    def denominator(p: int) -> F:
        if p == 13:
            return F(152 - 12 * bare_thirteen_cap, 13)
        return F(p - 5)

    stages = [(p, sched_fn(p)) for p in primes_all if 13 <= p <= limit]
    cutoff = max(1 + denominator(p) * dl / 4 for p, dl in stages)
    init = {d: m for d, m in enumerate(init_probs, 1) if m}
    possible = set(init)
    for q in (2, 3, 5, 7):
        fresh = set()
        for n in possible:
            while n < cutoff:
                fresh.add(n)
                n *= q
        possible = fresh
    possible = sorted(possible)
    index = {n: i for i, n in enumerate(possible)}
    moves = [[index[d * n] for n in possible if d * n < cutoff] for d in range(2, 9)]

    state = [up_f(UNIT * init.get(n, F(0))) for n in possible]
    dropped = up_f(UNIT * (1 - sum(init.values())))
    mean = up_f(UNIT * mean_exact)
    cube = up_f(UNIT * cube_exact)
    total = 0

    for p, delta in stages:
        d = denominator(p)
        d_num, d_den = d.as_integer_ratio()
        x, y = delta.as_integer_ratio()
        cut = 4 * d_den * y + d_num * x
        put = cut * dropped
        for n, m in zip(possible, state):
            if 4 * d_den * y * n >= cut:
                break
            put += (cut - 4 * d_den * y * n) * m
        total += up(4 * d_den * y * mean - cut * UNIT + put, d_num * (y - x))
        first_mass = F(y * (p - 1), (y - x) * p) / d
        probs = [1 - first_mass] + [first_mass * F(p - 1, p ** (j - 1)) for j in range(2, 9)]
        dropped += up_f(UNIT * (1 - sum(probs)))
        denom = math.lcm(*(w.denominator for w in probs))
        weights = [int(denom * w) for w in probs]
        moved = [weights[0] * v for v in state]
        for w, out in zip(weights[1:], moves):
            for v, idx in zip(state, out):
                moved[idx] += w * v
        state = [up(v, denom) for v in moved]
        mean = up_f(mean * (1 + F(y, y - x) / d))
        f3 = 1 + F(y * (p - 1), (y - x)) / d * F(7 * p * p - 2 * p + 1, (p - 1) ** 3)
        cube = up_f(cube * f3)

    b = len([p for p in primes_all if p <= limit]) - 1
    ell = 8
    while 11 ** (ell + 1) < b * (4 ** (ell + 1)):
        ell += 1
    assert 11**ell < b * (4**ell)
    assert 14 * (limit + 1) ** 2 < 15 * (limit - 4) * limit
    coef = F(2048, 27) * (F(limit, limit - 4) ** 3) / (b * b * ell * ell * (2 * ell - 12))
    tail = up_f(cube * coef)
    bound = F(total + tail, UNIT)

    # Fast exact backward + ascending-prime forward joint continuation discount
    fut_stages = [(p, sched_fn(p)) for p in primes_all if 13 <= p <= fut_lim]
    thresholds = [1 + denominator(p) * dl / 4 for p, dl in fut_stages]
    lj = 1 + max(int(t) for t in thresholds)
    gl = max(int(t) for (p, _), t in zip(fut_stages, thresholds) if p <= disc_lim)
    lo = [0] * (lj + 1)
    hi = [0] * (lj + 1)
    slo = shi = ilo = ihi = 0
    discs = {}

    for (p, dl), thr in reversed(list(zip(fut_stages, thresholds))):
        c = 1 / (1 - dl)
        dp = denominator(p)
        scp = 4 * c / dp
        fst = F(p - 1, p) / dp
        base = [fst * F(p - 1, p ** (d - 1)) for d in range(2, 9)]

        def enc(n):
            if n <= lj:
                return lo[n], hi[n]
            return slo * n + ilo, shi * n + ihi

        if p <= disc_lim:
            sav = [0] * (gl + 1)
            kv = [1 / (1 - min(dl, 4 * max(0, n - 1) / dp)) for n in range(gl + 1)]
            db = math.lcm(*(v.denominator for v in base))
            wb = [down_f(db * v) for v in base]
            for n in range(1, gl + 1):
                if n >= thr:
                    break
                inc = sum(w * max(0, enc(n * dd)[0] - hi[n]) for dd, w in enumerate(wb, 2))
                sav[n] = down_f((c - kv[n]) * min(F(inc, db), F(UNIT) / c))
            discs[p] = (sav, kv, 1 - c * fst, base)

        law = [1 - c * fst, *(c * pr for pr in base)]
        lg = c * fst / (p**7)
        assert sum(law) + lg == 1
        lg_m1 = lg * (9 + F(1, p - 1))
        dlcm = math.lcm(*(v.denominator for v in law))
        wl = [down_f(dlcm * v) for v in law]
        ts = lg_m1 * shi
        ims = UNIT * scp
        imi = -ims * thr
        dr2 = math.lcm(ims.denominator, imi.denominator, ts.denominator)
        wims, wimi, wts = down_f(dr2 * ims), down_f(dr2 * imi), down_f(dr2 * ts)
        nlo, nhi = [0] * (lj + 1), [0] * (lj + 1)
        for n in range(1, lj + 1):
            ls = hs = 0
            for dd, pr in enumerate(wl, 1):
                lv, hv = enc(n * dd)
                ls += pr * lv
                hs += pr * hv
            iv = max(0, wims * n + wimi)
            nlo[n] = ls // dlcm + iv // dr2
            nhi[n] = -(-hs // dlcm) - (-(iv + wts * n) // dr2)
        mean_f = 1 + c / dp
        slo, shi = down_f(mean_f * slo + UNIT * scp), up_f(mean_f * shi + UNIT * scp)
        ilo, ihi = down_f(ilo - UNIT * scp * thr), up_f(ihi - UNIT * scp * thr)
        lo, hi = nlo, nhi

    masses = [0] * (gl + 1)
    for j, bval in enumerate(init_probs, 1):
        if j <= gl:
            masses[j] += down_f(bval * UNIT)
    sv_tot = 0
    for p in sorted(discs):
        loc, kv, z_mass, base = discs[p]
        sv_tot += sum(m * s for m, s in zip(masses, loc)) // UNIT
        moved = [down_f(m * z_mass) for m in masses]
        for n, m in enumerate(masses[1:], 1):
            if not m:
                continue
            for dd, pr in enumerate(base, 2):
                if n * dd > gl:
                    break
                moved[n * dd] += down_f(m * kv[n] * pr)
        masses = moved
    saving = F(sv_tot, UNIT)
    return bound, saving, bound - saving, F(tail, UNIT)


def schedule(p: int) -> F:
    if p <= 17:
        return F(0)
    if p > 73:
        return F(7, 20)
    level = (1 << bisect_right(CUTS, p)) - 1
    return min(F(1, 2), F(17 * level, 5 * (p - 5)))


def main() -> None:
    started = time.monotonic()
    if "__file__" in globals():
        source_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    else:
        # The Colab CLI can send this file as a notebook cell without __file__.
        source_sha = os.environ["E7_SOURCE_SHA256"]
    print(json.dumps({
        "job": "E7-20261203-S4-B11-3-BARE13",
        "python": platform.python_version(),
        "system": platform.system(),
        "machine": platform.machine(),
        "cpu_count": os.cpu_count(),
        "colab_release": os.environ.get("COLAB_RELEASE_TAG"),
        "source_sha256": source_sha,
        "limit": 300_000,
        "future_limit": 12_000,
        "saving_limit": 3_000,
        "unit": UNIT,
    }, sort_keys=True), flush=True)
    primes = sieve(300_000)
    gamma = F(55, 38)
    mean = 1 + gamma / 10
    cube = 1 + gamma * F(826, 1000)
    reference_total = F(1028538229897520779473, 10**21)
    outcomes = {}
    for k in (4, 0, 1, 2, 3):
        before = time.monotonic()
        print(f"START k={k}", flush=True)
        upper, lower_saving, total, tail = evaluate(
            primes, 300_000, factors_11(gamma), mean, cube, schedule, k
        )
        if k == 4:
            assert upper == F(1088038613800766336509, 10**21)
            assert lower_saving == F(14875095975811389259, 250000000000000000000)
            assert tail == F(578291873838282811, 250000000000000000000)
            assert total == reference_total
        outcomes[k] = {
            "D13": str(F(152 - 12*k, 13)),
            "scalar_upper": str(upper),
            "joint_saving_lower": str(lower_saving),
            "tail_upper": str(tail),
            "total_upper": str(total),
            "margin": str(1 - total),
            "strict": total < 1,
        }
        print(json.dumps({
            "k": k, **outcomes[k], "approx_total": float(total),
            "elapsed_sec": round(time.monotonic() - before, 3),
        }, sort_keys=True), flush=True)
    print("RESULT " + json.dumps(outcomes, sort_keys=True), flush=True)
    print(f"ELAPSED_SEC={time.monotonic() - started:.3f}", flush=True)


if __name__ == "__main__":
    main()
