"""Independent all-orbit X81 verifier for the fixed anchor in public note 1437066.
Run with Python 3.11+. Integer bit sets represent subsets of Z/6237Z.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import prod
import json

M = 6237
ANCHORS = [(3, 1), (7, 0), (9, 2), (11, 0), (21, 8), (27, 5),
           (33, 23), (63, 44), (81, 14)]
FREE = [77, 99, 189, 231, 297, 567, 693, 891, 2079, 6237]
DIVISORS = [d for d in range(1, M+1) if M % d == 0]
DEPTHS = (1, 2, 1, 3, 1)  # internal depths inside x = 0 modulo 3
PUBLIC_DUAL_MIN = 12625927


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def cylinder(d, a):
    return (((1 << M)-1)//((1 << d)-1)) << a


def prime_canonical(seq, fixed):
    names = {k:k for k in range(fixed)}
    return tuple(names.setdefault(k, len(names)) for k in seq)


def tree_canonical(seq):
    # Relabel the three children at each *physical* prefix in order of first visit.
    tables = {}
    out = []
    for leaf, depth in zip(seq, DEPTHS, strict=True):
        encoded = 0
        for j in range(depth):
            scale = 3**j
            children = tables.setdefault((j, leaf % scale), {})
            code = children.setdefault((leaf//scale) % 3, len(children))
            encoded += scale*code
        out.append(encoded)
    return tuple(out)


def generators():
    ternary = Counter(tree_canonical(s) for s in product(*(range(3**j) for j in DEPTHS)))
    seven = Counter(prime_canonical(s, 3) for s in product(range(7), repeat=3))
    eleven = Counter(prime_canonical(s, 2) for s in product(range(11), repeat=3))
    require([len(ternary),len(seven),len(eleven)] == [55,77,37], "orbit catalogue sizes")
    require(sum(ternary.values()) == 3**sum(DEPTHS), "ternary coverage")
    require(sum(seven.values()) == 7**3 and sum(eleven.values()) == 11**3, "strip coverage")
    return ternary,seven,eleven


def old_data():
    require(sorted([d for d,_ in ANCHORS]+FREE) == DIVISORS[1:], "old class partition")
    old = [x for x in range(M) if all(x%d != a for d,a in ANCHORS)]
    roots = [sum(x%3 == i for x in old) for i in range(3)]
    caps = {d:max(Counter(x%d for x in old).values()) for d in DIVISORS}
    require(len(old)==2169 and roots==[1620,0,549], "fixed old geometry")
    require(sum(caps[d] for d in FREE)==199 and sum(caps[d] for d in DIVISORS[1:])==3740,
            "old marginal fibre caps")
    return sum(1 << x for x in old),roots,caps


def make_targets(t):
    # Coordinates are actual x = 3*(new digit) modulo 9,27,9,81,9.
    t9,t27,t63,t81,t99 = (3*a for a in t)
    pure = cylinder(9,t9) | cylinder(27,t27) | cylinder(81,t81)
    return pure,cylinder(9,t63),cylinder(9,t99)


def exterior(t,g,e):
    pure,at63,at99 = make_targets(t)
    s7,p7,d7 = (cylinder(7,a) for a in g)
    s11,p11,d11 = (cylinder(11,a) for a in e)
    return cylinder(3,0) & (s7 | s11) & (p7 | p11) & (pure | (at63 & d7) | (at99 & d11))


def check():
    old,roots,caps=old_data()
    ternary,seven,eleven=generators()
    masks={p:[cylinder(p,a) for a in range(p)] for p in (7,11)}
    base = old & cylinder(3,0)
    pairs = []
    for g,ng in seven.items():
        for e,ne in eleven.items():
            cross = base & (masks[7][g[0]]|masks[11][e[0]]) & (masks[7][g[1]]|masks[11][e[1]])
            pairs.append((cross,cross&masks[7][g[2]],cross&masks[11][e[2]],ng*ne))
    hist=Counter()
    weighted=0
    for t,nt in ternary.items():
        pure,g63,g99=make_targets(t)
        for cross,x7,x11,weight in pairs:
            removed=((cross&pure)|(x7&g63)|(x11&g99)).bit_count()
            hist[removed]+=1
            weighted+=nt*weight
    require(sum(hist.values())==156695 and weighted==3**sum(DEPTHS)*7**3*11**3,"complete enumeration")
    require(max(hist)==330,"maximum old intersection")
    # Two public witnesses exercise order, projection and coordinate units.
    U=exterior((0,1,2,4,2),(1,1,1),(1,1,1))
    require(U.bit_count()==374 and (old & U).bit_count()==330,"maximal intersection witness")
    # Board witnesses list the exterior labels in branch order [7,63,21]
    # and [11,99,33]. exterior() accepts [7,21,63] and [11,33,99].
    U2=exterior((0,0,1,0,1),(2,2,1),(1,1,2))
    require((old & U2).bit_count()==153,"published minimum-dual phase witness")

    # d=1 contributes exactly |H|. At d=3, unlike a generic marginal,
    # the removed points ALL came from the largest fibre. Deleting any free
    # old rows only lowers the fibre caps.
    n=old.bit_count()
    old_nonunit=sum(caps[d] for d in DIVISORS[1:])
    free_loss=sum(caps[d] for d in FREE)
    def bounds(u):
        h=n-u-free_loss
        require(h>0 and roots[0]-u >= max(roots[1:]), "positive holes and dominant ternary root")
        nonunit=old_nonunit-u
        ratio=1+Fraction(nonunit,h)
        five=(2128896-671837)*h-671837*nonunit
        eight=(86216787069-27661290617)*h-27661290617*nonunit
        return ratio,five,eight
    entries=[bounds(u) for u in hist]
    ratio=max(b[0] for b in entries)
    low5=min(b[1] for b in entries)
    low8=min(b[2] for b in entries)
    require(low5>=PUBLIC_DUAL_MIN and low8>0, "joint lower bounds")
    return dict(old_size=n,roots=roots,old_caps=caps,free_loss=free_loss,
                orbit_axes=[len(ternary),len(seven),len(eleven)],
                exterior_orbits=sum(hist.values()),raw_label_assignments=weighted,
                intersection_histogram=dict(sorted(hist.items())),
                max_intersection=max(hist), checked_witness_intersections=[330,153],
                old_unit_plus_nonunit_ratio_upper=str(ratio),
                min_five_margin=low5,comparison_to_reported_dual_min=low5-PUBLIC_DUAL_MIN,
                min_eight_margin=low8)

if __name__=="__main__":
    output=check()
    print(json.dumps(output,sort_keys=True))

