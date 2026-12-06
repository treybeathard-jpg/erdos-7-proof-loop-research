"""Exact one-row relocation experiment for the AGY S5(323323) seed."""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

BASE = run_path(str(Path(__file__).with_name("check_agy_five_colour_lift.py")))
PRIMES = (7, 11, 13, 17, 19)
DIVISORS = tuple(sorted(prod(group) for n in range(1, 6) for group in combinations(PRIMES, n)))
TARGET = 4199


def census(period, rows):
    hits = bytearray(period)
    assert len(set(rows)) == len(rows)
    assert max(Counter(d for d, _ in rows).values()) <= 5
    for d, r in rows:
        for point in range(r, period, d):
            hits[point] += 1
    assert min(hits) == 1
    private = {(d, r): tuple(x for x in range(r, period, d) if hits[x] == 1)
               for d, r in rows}
    essential = Counter(d for (d, _), points in private.items() if points)
    return private, essential


def proposals(rows, private):
    occupied = Counter(d for d, _ in rows)
    row_set = set(rows)
    for old in rows:
        for target in rows:
            if target[0] != TARGET:
                continue
            demand = private[old] + private[target]
            for d in DIVISORS:
                if occupied[d] - int(d == old[0]) >= 5:
                    continue
                phase = demand[0] % d
                replacement = (d, phase)
                if replacement not in row_set and all(x % d == phase for x in demand):
                    yield old, replacement


def main():
    period, rows = BASE["check_seed"]()
    private, old_counts = census(period, rows)
    assert len(rows) == 136 and sum(n == 5 for n in old_counts.values()) == 22
    assert sorted(len(pts) for (d, _), pts in private.items() if d == 7) == [5474]*5
    assert tuple(d for d in DIVISORS if d <= period // 5474) == PRIMES
    assert all(old_counts[p] == 5 for p in PRIMES)
    protected = sum((5 - old_counts[d]) * (period // d) for d in DIVISORS)
    assert protected == 3294 < 5474
    print("New-row capacity when every initially essential row is retained:", protected)

    trials = set(proposals(rows, private))
    improvements = []
    for old, new in sorted(trials):
        modified = tuple(new if row == old else row for row in rows)
        _, counts = census(period, modified)
        if counts[TARGET] < old_counts[TARGET]:
            key = max(counts.values()), sum(n == 5 for n in counts.values()), counts[TARGET], old, new
            improvements.append((key, counts))

    assert len(trials) == 111 and len(improvements) == 103
    best, new_counts = min(improvements)
    assert best == (5, 21, 3, (247, 24), (247, 220))
    print("Best target-improving one-row relocation:", best)
    print("Essential rows at each divisor (before, after):",
          [(d, old_counts[d], new_counts[d]) for d in DIVISORS])

    moved = rows
    moves = (
        ((247, 24), (247, 220)),
        ((247, 36), (24871, 2582)),
        ((17017, 1658), (17017, 1153)),
    )
    for before, after in moves:
        assert before in moved and after not in moved
        moved = tuple(after if row == before else row for row in moved)
        _, batch_counts = census(period, moved)
    assert max(batch_counts.values()) == 5 and sum(n == 5 for n in batch_counts.values()) == 19
    assert sorted(d for d in DIVISORS if old_counts[d] == 5 and batch_counts[d] < 5) == [2431, 3553, 4199]
    print("Three-relocation witness leaves 19 peak divisors and removes 2431, 3553 and 4199")


if __name__ == "__main__":
    main()
