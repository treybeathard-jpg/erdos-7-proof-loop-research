"""Exact width-one search in the quinary direction at ternary height three."""

from collections import Counter
from functools import lru_cache
from time import monotonic


FULL = 255
F0 = 1
SIZES = (27, 9, 3, 1)


def tree(leaf, depth=3):
    if depth == 0:
        return leaf
    return (tree(leaf, depth - 1),) * 3


EMPTY = tree(0)
ROOT = tree(3)


@lru_cache(maxsize=None)
def erase(node, removal):
    if isinstance(node, int):
        return node & ~removal
    return tuple(sorted(erase(child, removal) for child in node))


@lru_cache(maxsize=None)
def act_at(node, depth, removal):
    if depth == 0:
        return frozenset((erase(node, removal),))
    outputs = set()
    for index, child in enumerate(node):
        if index and node[index - 1] == child:
            continue
        for modified in act_at(child, depth - 1, removal):
            outputs.add(tuple(sorted(node[:index] + (modified,) + node[index + 1:])))
    return frozenset(outputs)


@lru_cache(maxsize=None)
def actions(node, slot):
    masks = (3,) if slot < 4 else (1, 2)
    return frozenset(out for removal in masks for out in act_at(node, slot % 4, removal))


@lru_cache(maxsize=None)
def masses(node):
    if isinstance(node, int):
        return (int(bool(node)), node.bit_count(), int(bool(node & 1)), int(bool(node & 2)))
    return tuple(map(sum, zip(*(masses(child) for child in node), strict=True)))


@lru_cache(maxsize=None)
def capacities(mask):
    fragment = sum(n for i, n in enumerate(SIZES) if mask & (1 << i))
    repair = sum(n for i, n in enumerate(SIZES) if mask & (1 << (i + 4)))
    return fragment, repair


@lru_cache(maxsize=None)
def can_kill(node, mask):
    if node == EMPTY or mask & F0:
        return True
    fragment, repair = capacities(mask)
    union, total, first, second = masses(node)
    if max(union, first, second) > fragment + repair or total > 2 * fragment + repair:
        return False
    bit = mask & -mask
    return any(can_kill(out, mask ^ bit) for out in actions(node, bit.bit_length() - 1) | {node})


@lru_cache(maxsize=None)
def kill_masks(node):
    valid = []
    # F0 independently kills one child. There are at least three further
    # children to kill, so no one additional child may spend more than 5 slots.
    for mask in sorted(range(2, FULL, 2), key=int.bit_count):
        if mask.bit_count() <= 5 and not any(mask & b == b for b in valid) and can_kill(node, mask):
            valid.append(mask)
    return tuple(valid)


@lru_cache(maxsize=None)
def effects(node, mask):
    if mask == 0 or node == EMPTY:
        return frozenset((node,))
    bit = mask & -mask
    return frozenset(target for out in actions(node, bit.bit_length() - 1) | {node}
                     for target in effects(out, mask ^ bit))


def main():
    start = monotonic()
    initial = effects(ROOT, 0b11101110)
    assert EMPTY not in initial and len(initial) == 1580

    counts = Counter()
    for node in initial:
        spent = {F0}
        masks = kill_masks(node)
        for kills in range(3):
            spent = {used | new for used in spent for new in masks if not used & new}
            if not spent:
                counts[kills] += 1
                break
        else:
            raise AssertionError("Found three disjoint additional killing bundles")

    assert counts == {0: 10, 1: 1178, 2: 392}
    print("Initial profiles:", len(initial))
    print("Maximum additional kills with bundles of at most five slots:", sorted(counts.items()))
    print("No auxiliary gadget at ternary depth <= 3, at any quinary height")
    print(f"Replay: {monotonic() - start:.2f}s")


if __name__ == "__main__":
    main()
