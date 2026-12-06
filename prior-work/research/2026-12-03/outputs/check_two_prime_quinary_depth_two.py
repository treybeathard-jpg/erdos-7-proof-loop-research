"""Exact bounded-width search for the 3,5 auxiliary gadget at quinary depth two."""

from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic


# Slot order: three fragment rows followed by three pooled repair rows.
# Each label 3^i 5^j has one slot in each portfolio at level i.
FULL = 0b111111
F0 = 1
EMPTY = ((0, 0, 0),) * 5
ROOT = ((0, 0, 5),) * 5


def canon(groups):
    return tuple(sorted(groups))


@lru_cache(maxsize=None)
def actions(node, slot):
    depth = slot % 3
    portfolios = (0,) if slot < 3 else (1, 2)
    result = set()
    for portfolio in portfolios:
        if depth == 0:
            if portfolio == 0:
                result.add(EMPTY)
            elif portfolio == 1:
                result.add(canon((0, c2 + both, 0) for _, c2, both in node))
            else:
                result.add(canon((c1 + both, 0, 0) for c1, _, both in node))
            continue
        for index, (c1, c2, both) in enumerate(node):
            if index and node[index] == node[index - 1]:
                continue
            if depth == 1:
                group = (0, 0, 0)
                if portfolio == 1:
                    group = (0, c2 + both, 0)
                if portfolio == 2:
                    group = (c1 + both, 0, 0)
                result.add(canon(node[:index] + (group,) + node[index + 1:]))
                continue
            for k, count in enumerate((c1, c2, both)):
                if count == 0 or portfolio and k == 2 - portfolio:
                    continue
                group = [c1, c2, both]
                group[k] -= 1
                if portfolio and k == 2:
                    group[2 - portfolio] += 1
                result.add(canon(node[:index] + (tuple(group),) + node[index + 1:]))
    return result - {node}


@lru_cache(maxsize=None)
def effects(node, mask):
    """Outcomes using any of mask's slots. Each pair records the slots used."""
    if mask == 0 or node == EMPTY:
        return frozenset(((node, 0),))
    bit = mask & -mask
    leftover = mask ^ bit
    slot = bit.bit_length() - 1
    result = set(effects(node, leftover))
    for next_node in actions(node, slot):
        result.update((out, used | bit) for out, used in effects(next_node, leftover))
    return frozenset(result)


@lru_cache(maxsize=None)
def kill_masks(node):
    full = sorted((used for out, used in effects(node, FULL) if out == EMPTY), key=int.bit_count)
    minimal = []
    for mask in full:
        if not any(mask & other == other for other in minimal):
            minimal.append(mask)
    return tuple(minimal)


def survivors_after_kills(to_kill):
    masks = {0}
    for node in sorted(to_kill, key=lambda n: len(kill_masks(n))):
        masks = {mask | new for mask in masks for new in kill_masks(node) if not mask & new}
        if not masks:
            return set()
    return {FULL ^ mask for mask in masks if mask & F0}


@lru_cache(maxsize=None)
def transitions(state):
    result = set()
    counts = Counter(state)
    for kept in product(*(range(min(3 * count, 2) + 1) for count in counts.values())):
        if sum(kept) > 2:
            continue
        survive = tuple(node for node, k in zip(counts, kept, strict=True) for _ in range(k))
        killed = tuple(node for node, k in zip(counts, kept, strict=True)
                       for _ in range(3 * counts[node] - k))
        for mask in survivors_after_kills(killed):
            if not survive:
                result.add(())
            elif len(survive) == 1:
                result.update((x,) for x, _ in effects(survive[0], mask) if x != EMPTY)
            else:
                for x, used in effects(survive[0], mask):
                    if x == EMPTY:
                        continue
                    for y, _ in effects(survive[1], mask ^ used):
                        if y != EMPTY:
                            result.add(tuple(sorted((x, y))))
    return frozenset(result)


def initial_states():
    # No pure 3^0 row: auxiliary modulus 1 belongs to the automatic colour.
    # Deciding all possible placements of 5 and 25 in either portfolio.
    return {(node,) for node, _ in effects(ROOT, 0b110110)}


def main():
    start = monotonic()
    initial = initial_states()
    first = {target for state in initial for target in transitions(state)}
    second = {target for state in first for target in transitions(state)}
    assert len(initial) == 68 and all(len(state) == 1 for state in initial)
    assert len(first) == 154_738 and all(len(state) == 2 for state in first)
    assert len(second) == 16_699 and all(len(state) == 2 for state in second)
    assert len(first & second) == 1_743
    smallest_pending_union = min(sum(sum(group) for group in node)
                                for state in second for node in state)
    assert smallest_pending_union == 8
    # Without a universal slot, a child needing 8 leaves must receive
    # both size-five slots: one size-five slot and both point slots give 7.
    # The two universal slots can kill at most two other children, leaving
    # at least three of the six children live, a permanent width obstruction.
    print("Raw states after depths 0, 1, 2:", len(initial), len(first), len(second))
    print("Distinct states across depths:", len(initial | first | second))
    print("Minimum pending leaves per node at depth 2:", smallest_pending_union)
    print("No auxiliary gadget at quinary depth <= 2, at any ternary height")
    print(f"Replay: {monotonic() - start:.2f}s")


if __name__ == "__main__":
    main()
