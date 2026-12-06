"""Exact pilot for E7-20261203-H3-COMMON-FIBRE-PACKING."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json

B_OCC = F(846935029196585294745611823716591, 903526123500000000000000000000000)
THRESHOLD = F(1, 500)
LIMIT = 60000
EARLY = dict(zip(
    (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97),
    (1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17, 23, 23, 23, 23),
))


def primes_up_to(limit):
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, int(limit**0.5) + 1):
        if prime[p]:
            prime[p*p::p] = b"\0" * ((limit-p*p)//p + 1)
    return [p for p in range(5, limit + 1) if prime[p]]


def first_cap(p):
    if p == 5:
        first, higher = 1, 1
    elif p <= 11:
        first, higher = 2, 2
    elif p <= 151:
        first, higher = 3 + sum(p > edge for edge in (23, 61, 113)), 3
    else:
        first, higher = p.bit_length() - 2, 1
    if p <= 7:
        delta = F(0)
    elif p <= 97:
        delta = F(EARLY[p], p-2)
    else:
        delta = F(31, 100) if p <= 3000 else F(89, 200)
    survivor = 1 - F(first, p) - F(higher, p*(p-1))
    return 1 / (p * survivor * (1-delta))


def roster():
    # Beyond the cutoff, first <= p/10 by dyadic induction:
    # on 2^k <= p < 2^(k+1), first=k-1 <= 2^k/10 for k>=15.
    # The higher term is <1/10, so survivor>4/5. Combining with
    # 1-delta=111/200 gives first_cap<3/p<THRESHOLD.
    assert 14 * 10 <= 2**15 and F(3, LIMIT) < THRESHOLD
    assert F(4, 5) * F(111, 200) > F(1, 3)
    all_caps = [(p, first_cap(p)) for p in primes_up_to(LIMIT)]
    assert all(0 < cap < 1 for _, cap in all_caps)
    eligible = [(p, cap) for p, cap in all_caps if cap >= THRESHOLD]
    assert sum(first_cap(5) * cap >= THRESHOLD for p, cap in eligible if p != 5) >= 27
    labels = []

    def extend(start, label, weight, distinct):
        if distinct >= 2:
            labels.append((label, weight))
        for idx in range(start, len(eligible)):
            p, c = eligible[idx]
            power, cap = p, weight*c
            while cap >= THRESHOLD:
                extend(idx + 1, label*power, cap, distinct+1)
                power, cap = p*power, cap/p

    extend(0, 1, F(1), 0)
    labels.sort(key=lambda pair: (-pair[1], pair[0]))
    assert len(labels) >= 27 and labels[0] == (35, F(2, 35))
    assert dict(labels)[55] == F(3, 88)
    return labels[:27], len(labels)


def partitions(left, maximum):
    if not left:
        yield ()
        return
    for first in range(min(left, maximum), 0, -1):
        for tail in partitions(left-first, first):
            yield (first,) + tail


def live_profiles():
    powers = (3, 9, 27)
    profile = {}
    for deletions in product(*(range(-1, modulus) for modulus in powers)):
        live = tuple(t for t in range(27)
                     if all(t % modulus != d for modulus, d in zip(powers, deletions)))
        maxima = tuple(max(sum(t % modulus == u for t in live) for u in range(modulus))
                       for modulus in powers)
        assert len(live) >= 14 and maxima[-1] == 1
        profile.setdefault((len(live), *maxima), deletions)
    return profile


def abstract_packing(top):
    records = []
    for (size, m1, m2, m3), deletions in sorted(live_profiles().items()):
        def weight(count):
            return min(m1, count) + min(m2, count) + min(m3, count)

        # Supports of zero extra count may be replaced by dummy vertices.
        # Any leftover capacity can be added to a part or assigned to dummies.
        # The weights are increasing in support size, so rearrangement orders the
        # distinct cofactors by decreasing support size.
        best, witness = max((sum(cap * weight(part)
                               for part, (_, cap) in zip(parts, top)), parts)
                            for parts in partitions(size, size))
        saving = (1 - F(m1+m2+m3, size)) / 3
        value = B_OCC - saving + best / size
        records.append((value, deletions, (size, m1, m2, m3), witness, best))
    return records



def equality_patterns():
    patterns = [(0,)]
    for _ in range(3):
        patterns = [pattern + (j,) for pattern in patterns
                    for j in range(max(pattern)+2)]
    assert len(patterns) == 15
    return patterns


def exact_packing(top, deletions):
    from functools import lru_cache
    from math import lcm

    powers = (1, 3, 9, 27)
    live = tuple(t for t in range(27)
                 if all(t % modulus != d for modulus, d in zip(powers[1:], deletions)))
    assert len(live) == 14
    support = {
        (modulus, digit): sum(1 << i for i, t in enumerate(live) if t % modulus == digit)
        for modulus in powers for digit in range(-1, modulus)
    }
    pattern_table = {}
    choices = 0
    for digits in product(*(range(-1, modulus) for modulus in powers)):
        masks = [support[modulus, digit] for modulus, digit in zip(powers, digits)]
        for equality in equality_patterns():
            choices += 1
            by_phase = [0, 0, 0, 0]
            for phase, mask in zip(equality, masks):
                by_phase[phase] |= mask
            union = repeats = 0
            for mask in by_phase:
                repeats |= union & mask
                union |= mask
            if not repeats:
                continue
            extras = sum(mask.bit_count() for mask in by_phase) - union.bit_count()
            old = pattern_table.get(repeats)
            if old is None or old[0] < extras:
                pattern_table[repeats] = (extras, digits, equality)
    print(f"EXACT PATTERNS {choices} choices; {len(pattern_table)} repeat masks", flush=True)

    den = lcm(*(cap.denominator for _, cap in top[:len(live)]))
    coeffs = [int(cap * den) for _, cap in top[:len(live)]]
    masks = tuple((mask, pattern[0]) for mask, pattern in pattern_table.items())

    @lru_cache(maxsize=None)
    def best(available, rank):
        value, chosen = 0, 0
        for mask, extra in masks:
            if available & mask == mask:
                candidate = coeffs[rank] * extra + best(available ^ mask, rank+1)[0]
                if candidate > value:
                    value, chosen = candidate, mask
        return value, chosen

    available, rank = (1 << len(live))-1, 0
    optimum = F(best(available, rank)[0], den)
    print(f"EXACT STATES {best.cache_info().currsize}", flush=True)
    counts, chosen_layout = [], []
    while best(available, rank)[1]:
        mask = best(available, rank)[1]
        extras, digits, equality = pattern_table[mask]
        label, cap = top[rank]
        indices = tuple(t for j, t in enumerate(live) if mask & (1 << j))
        counts.append(cap * extras)
        chosen_layout.append(dict(d=label, support=indices, extra=extras,
                                  ternary_digits=digits, exterior_phases=equality))
        available ^= mask
        rank += 1
    assert sum(counts) == optimum
    coarse = B_OCC - F(1,42) + optimum/len(live)
    print(f"EXACT OPTIMUM {optimum}; COARSE {coarse}; MARGIN {1-coarse}", flush=True)
    print("EXACT LAYOUT " + json.dumps(chosen_layout, sort_keys=True), flush=True)
    return coarse


def main():
    special = B_OCC - F(1,42) + F(13,14)*(F(2,35)+F(3,88))
    assert special < 1
    print(f"SPECIAL {special} MARGIN {1-special}", flush=True)
    top, passing_count = roster()
    print(f"ROSTER eligible labels {passing_count}", flush=True)
    for rank, (label, cap) in enumerate(top, 1):
        print(f"TOP {rank} {label} {cap}", flush=True)
    # Output between these markers is the portable checkpoint before the packing pass.
    checkpoint = {"special": str(special), "margin": str(1-special),
                  "top": [(d, str(c)) for d, c in top], "labels_above_floor": passing_count}
    text = json.dumps(checkpoint, sort_keys=True, separators=(",",":"))
    print(f"CHECKPOINT {sha256(text.encode()).hexdigest()} {text}", flush=True)

    records = abstract_packing(top)
    print(f"ABSTRACT profiles {len(records)}", flush=True)
    for value, deletions, profile, parts, best in sorted(records, reverse=True):
        print(f"PROFILE {profile} {deletions} {parts} {best} UPPER {value}", flush=True)
    critical = (14, 9, 3, 1)
    assert {row[2] for row in records if row[0] >= 1} == {critical}
    result = exact_packing(top, (0, 1, 4))
    expected = F(6252162055644847063219282766016137, 6324682864500000000000000000000000)
    assert result == expected < 1
    assert max(row[0] for row in records if row[2] != critical) < result
    print(f"All nine live profiles: upper at most {result} < 1")



if __name__ == "__main__":
    main()
