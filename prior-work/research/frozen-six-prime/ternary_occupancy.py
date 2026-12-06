"""Exact ternary-fibre occupancy-excess identities and finite partial-head controls."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F


@dataclass(frozen=True)
class TernaryBareReport:
    """Exact statistics for a bare-p row family on pure-3-surviving ternary leaves."""

    height: int
    live_leaves: int
    live_density: F
    q_p: F
    mean_excess: F
    tail_bound_q_plus_e: F
    tail_bound_e: F


def _ternary_split(n: int) -> tuple[int, int]:
    """Return (v_3(n), n / 3**v_3(n)) for positive integer n."""
    if n <= 0:
        raise ValueError(f"Modulus must be positive, got {n}")
    exp = 0
    rem = n
    while rem % 3 == 0:
        rem //= 3
        exp += 1
    return exp, rem


def _live_ternary_leaves(pure_ternary_rows: tuple[tuple[int, int], ...], min_height: int = 1) -> tuple[int, list[int]]:
    """Validate pure-3 rows and return (height, live_leaves mod 3**height)."""
    seen_mods: set[int] = set()
    pure_checks: list[tuple[int, int]] = []
    height = min_height
    for mod, res in pure_ternary_rows:
        if mod in seen_mods:
            raise ValueError(f"Duplicate modulus {mod} in pure_ternary_rows")
        seen_mods.add(mod)
        exp, rem = _ternary_split(mod)
        if exp < 1 or rem != 1:
            raise ValueError(f"Expected pure 3-power >= 3, got {mod}")
        if not (0 <= res < mod):
            raise ValueError(f"Residue {res} out of range for modulus {mod}")
        height = max(height, exp)
        pure_checks.append((mod, res))
    period = 3**height
    live = [leaf for leaf in range(period) if all(leaf % mod != res for mod, res in pure_checks)]
    return height, live


def evaluate_ternary_bare_family(
    p: int,
    cap_a: int,
    pure_ternary_rows: tuple[tuple[int, int], ...],
    bare_rows: tuple[tuple[int, int], ...],
) -> TernaryBareReport:
    """Evaluate q_p and mean excess E[(M_p - cap_a)_+] on pure-3-surviving fibres."""
    if p < 5 or cap_a < 1:
        raise ValueError(f"Invalid prime p={p} or cap_a={cap_a}")
    seen_mods: set[int] = set()
    min_height = 1
    parsed_bare: list[tuple[int, int, int]] = []
    for mod, res in bare_rows:
        if mod in seen_mods:
            raise ValueError(f"Duplicate modulus {mod} in bare_rows")
        seen_mods.add(mod)
        if not (0 <= res < mod):
            raise ValueError(f"Residue {res} out of range for modulus {mod}")
        exp, rem = _ternary_split(mod)
        if rem != p:
            raise ValueError(f"Expected bare-{p} row 3^i * {p}, got {mod}")
        min_height = max(min_height, exp)
        parsed_bare.append((3**exp, res % (3**exp), res % p))

    height, live = _live_ternary_leaves(pure_ternary_rows, min_height=min_height)
    period = 3**height
    if not live:
        raise ValueError("Pure ternary rows cover all leaves")

    active_phases: dict[int, set[int]] = {leaf: set() for leaf in live}
    for t_mod, t_res, p_res in parsed_bare:
        for leaf in live:
            if leaf % t_mod == t_res:
                active_phases[leaf].add(p_res)

    occupied = sum(1 for phases in active_phases.values() if len(phases) >= cap_a)
    excess = sum(max(0, len(phases) - cap_a) for phases in active_phases.values())
    n_live = len(live)
    return TernaryBareReport(
        height=height,
        live_leaves=n_live,
        live_density=F(n_live, period),
        q_p=F(occupied, n_live),
        mean_excess=F(excess, n_live),
        tail_bound_q_plus_e=F(3) ** (2 - cap_a),
        tail_bound_e=F(3) ** (1 - cap_a),
    )


def optimize_prime_occupancy_term(cap_a: int, alpha_p: F, c_first_1: F) -> F:
    """Maximize alpha_p * q + c_first_1 * e over q in [0,1], e <= 3^(1-a), q+e <= 3^(2-a)."""
    if cap_a < 1:
        raise ValueError(f"cap_a must be >= 1, got {cap_a}")
    e_max = F(3) ** (1 - cap_a)
    q_max = F(3) ** (2 - cap_a)
    candidates = [
        (F(0), F(0)),
        (F(0), e_max),
        (min(F(1), q_max - e_max), min(e_max, q_max - min(F(1), q_max - e_max))),
        (min(F(1), q_max), max(F(0), min(e_max, q_max - min(F(1), q_max)))),
        (min(F(1), q_max), F(0)),
    ]
    feasible = [
        alpha_p * q + c_first_1 * e
        for q, e in candidates
        if 0 <= q <= 1 and 0 <= e <= e_max and q + e <= q_max
    ]
    return max(feasible)


def evaluate_partial_head_35_control(
    pure_ternary_rows: tuple[tuple[int, int], ...],
    tower_rows: tuple[tuple[int, int], ...],
) -> dict[str, object]:
    """Evaluate exact extra phase mass on live ternary leaves for a 35-tower control."""
    seen_mods: set[int] = set()
    min_height = 1
    parsed_tower: list[tuple[int, int, int]] = []
    for mod, res in tower_rows:
        if mod in seen_mods:
            raise ValueError(f"Duplicate modulus {mod} in tower_rows")
        seen_mods.add(mod)
        if mod % 2 == 0 or not (0 <= res < mod):
            raise ValueError(f"Invalid odd modulus/residue ({mod}, {res})")
        exp, rem = _ternary_split(mod)
        if rem != 35:
            raise ValueError(f"Expected 35-tower row 3^i * 35, got {mod}")
        min_height = max(min_height, exp)
        parsed_tower.append((3**exp, res % (3**exp), res % 35))

    height, live = _live_ternary_leaves(pure_ternary_rows, min_height=min_height)
    if not live:
        raise ValueError("Pure ternary rows cover all leaves")

    active_phases: dict[int, set[int]] = {leaf: set() for leaf in live}
    for t_mod, t_res, ext_res in parsed_tower:
        for leaf in live:
            if leaf % t_mod == t_res:
                active_phases[leaf].add(ext_res)

    extra_cells = sum(max(0, len(phases) - 1) for phases in active_phases.values())
    denominator = len(live) * 35
    return {
        "height": height,
        "live_leaves": len(live),
        "extra_cells": extra_cells,
        "denominator": denominator,
        "extra_mass": F(extra_cells, denominator),
    }
