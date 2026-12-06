"""Standalone prime schedule, distortion thresholds, and mixed cylinder caps."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt

S_PRIMES: tuple[int, ...] = (7, 11, 13, 17, 19, 23)

_EARLY_CUTS: dict[int, int] = {
    11: 1,
    13: 2,
    17: 3,
    19: 3,
    23: 5,
    29: 7,
    31: 7,
    37: 7,
    41: 11,
    43: 11,
    47: 11,
    53: 15,
    59: 15,
    61: 15,
    67: 15,
    71: 15,
    73: 17,
    79: 23,
    83: 23,
    89: 23,
    97: 23,
}


@dataclass(frozen=True)
class StageParams:
    """Per-prime exterior stage parameters under the mixed-separation schedule."""

    p: int
    bare_cap: int
    higher_cap: int
    delta: F
    survivor: F
    den: F
    cylinder_at_first: F


def sieve_primes(limit: int) -> list[int]:
    """Return all primes <= limit using a byte-array Sieve of Eratosthenes."""
    if limit < 2:
        return []
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes(1 + (limit - p * p) // p)
    return [p for p, is_prime in enumerate(flags) if is_prime]


def prime_caps(p: int) -> tuple[int, int]:
    """Return (bare_cap, higher_cap) for an exterior prime p >= 5."""
    if p < 5:
        raise ValueError(f"Expected exterior prime p >= 5, got {p}")
    if p == 5:
        return 1, 1
    if p <= 11:
        return 2, 2
    if p <= 151:
        bare = 3 + sum(p > edge for edge in (23, 61, 113))
        return bare, 3
    return p.bit_length() - 2, 1


def distortion_threshold(p: int) -> F:
    """Return DLLY sequential distortion threshold delta_p for prime p >= 5."""
    if p < 5:
        raise ValueError(f"Expected exterior prime p >= 5, got {p}")
    if p <= 7:
        return F(0)
    if p <= 97:
        if p not in _EARLY_CUTS:
            raise ValueError(f"Expected prime p in early schedule, got {p}")
        return F(_EARLY_CUTS[p], p - 2)
    return F(31, 100) if p <= 3000 else F(89, 200)


def stage_parameters(p: int, bare_cap_override: int | None = None) -> StageParams:
    """Compute exact survivor density, denominator, and first-depth cap at prime p."""
    bare_cap, higher_cap = prime_caps(p)
    if bare_cap_override is not None:
        if bare_cap_override < 0:
            raise ValueError(f"bare_cap_override must be non-negative, got {bare_cap_override}")
        bare_cap = bare_cap_override
    delta = distortion_threshold(p)
    survivor = 1 - F(bare_cap, p) - F(higher_cap, p * (p - 1))
    if survivor <= 0:
        raise ValueError(f"Non-positive survivor density at p={p}: {survivor}")
    den = (p - 1) * survivor
    cylinder_at_first = F(1, p) / (survivor * (1 - delta))
    return StageParams(
        p=p,
        bare_cap=bare_cap,
        higher_cap=higher_cap,
        delta=delta,
        survivor=survivor,
        den=den,
        cylinder_at_first=cylinder_at_first,
    )


def _factor_exterior_cofactor(d: int) -> list[tuple[int, int]]:
    """Factor a mixed integer d > 1 coprime to 6 with >= 2 distinct prime factors."""
    if d < 2 or d % 2 == 0 or d % 3 == 0:
        raise ValueError(f"Mixed exterior cofactor must be > 1 and coprime to 6, got {d}")
    factors: list[tuple[int, int]] = []
    rem = d
    p = 5
    step = 2
    while p * p <= rem:
        if rem % p == 0:
            exp = 0
            while rem % p == 0:
                rem //= p
                exp += 1
            factors.append((p, exp))
        p += step
        step = 6 - step
    if rem > 1:
        factors.append((rem, 1))
    if len(factors) < 2:
        raise ValueError(f"Cofactor d={d} is a prime power, not a mixed cofactor")
    return factors


def mixed_cofactor_cap(d: int) -> F:
    """Return the universal baseline cylinder cap c(d) for mixed cofactor d."""
    factors = _factor_exterior_cofactor(d)
    cap = F(1)
    for p, exp in factors:
        c1 = stage_parameters(p).cylinder_at_first
        cap *= c1 / (p ** (exp - 1))
    return cap


def certify_universal_mixed_cap_le_two_thirtyfifths(limit: int = 60_000) -> dict[str, object]:
    """Certify that max c(d) over all mixed cofactors d > 1 is 2/35 (attained at d=35)."""
    if limit < 60_000:
        raise ValueError(f"Analytic tail verification requires limit >= 60000, got {limit}")
    primes = [p for p in sieve_primes(limit) if p >= 5]
    c1_by_prime = [(p, stage_parameters(p).cylinder_at_first) for p in primes]
    # Because c_{p,e} = c_{p,1} * p^{1-e} <= c_{p,1}, sort single-prime c_{p,1} descending.
    # For the analytic tail p > limit >= 60_000:
    # 100 * bit <= 2**bit holds inductively from bit = limit.bit_length() - 1 >= 15,
    # guaranteeing a_p = p.bit_length() - 2 <= p/100 and survivor >= 99/100 - 1/(limit*(limit-1)).
    bit = limit.bit_length() - 1
    assert 100 * bit <= (1 << bit)
    survivor_tail_lb = 1 - F(1, 100) - F(1, limit * (limit - 1))
    gamma_tail_ub = F(1) / (survivor_tail_lb * (1 - F(89, 200)))
    assert gamma_tail_ub < 3
    tail_c1_ub = gamma_tail_ub / limit

    top_primes = sorted(c1_by_prime, key=lambda item: item[1], reverse=True)
    # Any mixed product involving tail primes has factor <= tail_c1_ub < top_primes[-1]? Verify < c_{11,1}.
    assert tail_c1_ub < stage_parameters(11).cylinder_at_first
    c_tail_pair = top_primes[0][1] * tail_c1_ub

    # Exhaustively maximize product of >= 2 factors using top primes (and single-prime squarefree vs squared).
    p_top = top_primes[:6]
    pair_caps: list[tuple[F, tuple[int, ...]]] = []
    for i, (pi, ci) in enumerate(p_top):
        for pj, cj in p_top[i + 1 :]:
            pair_caps.append((ci * cj, tuple(sorted((pi, pj)))))
        # Adding a prime power or third prime can only shrink since all c_{p,1} <= 4/15 < 1.
        assert ci < 1
    assert all(c1 < 1 for _, c1 in c1_by_prime)
    pair_caps.sort(reverse=True)
    max_cap, max_pair = pair_caps[0]
    second_cap, second_pair = pair_caps[1]
    assert max_cap == F(2, 35) and max_pair == (5, 7)
    assert second_cap == F(3, 88) and second_pair == (5, 11)
    assert c_tail_pair < second_cap

    return {
        "max_cap": max_cap,
        "max_cofactor": max_pair[0] * max_pair[1],
        "second_cap": second_cap,
        "second_cofactor": second_pair[0] * second_pair[1],
        "tail_c1_ub": tail_c1_ub,
        "analytic_tail_verified": True,
    }
