from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

def average(values, weights):
    return sum(a*b for a, b in zip(values, weights))

def hinge(x, threshold):
    return max(Q(0), x-threshold)

def gain_bound(bits, coeff, start, threshold):
    full = start
    gain = hinge(start, threshold)
    for bit, w in zip(bits, coeff):
        if bit:
            gain += hinge(full+w,threshold)-hinge(full,threshold)
        full += w
    return gain

def controls():
    points = (0, 1, 2)
    law = (Q(1,6), Q(2,6), Q(3,6))
    starts = (Q(-1,2), Q(0), Q(3,2))
    thresholds = (Q(0), Q(1), Q(2))
    checked = 0
    for n in range(4):
        for sizes in combinations_with_replacement(range(4), n):
            nested = tuple(tuple(p < s for s in reversed(sizes)) for p in points)
            # Rotations are selected only if each physical marginal fits its nested cap.
            for rotation in product(range(3), repeat=n):
                actual = tuple(tuple(nested[(p+r)%3][i] for i,r in enumerate(rotation)) for p in points)
                if any(average(col1,law)>average(col2,law) for col1,col2 in zip(zip(*actual),zip(*nested))):
                    continue
                for coeff in product((Q(0),Q(1,2),Q(1)), repeat=n):
                    for start in starts:
                        for threshold in thresholds:
                            def observed(bits):
                                return hinge(start+sum(w for w,b in zip(coeff,bits) if b), threshold)
                            a = tuple(observed(x) for x in actual)
                            b = tuple(observed(x) for x in nested)
                            assert all(x <= gain_bound(bits,coeff,start,threshold) for x,bits in zip(a,actual))
                            assert all(x == gain_bound(bits,coeff,start,threshold) for x,bits in zip(b,nested))
                            assert average(a,law) <= average(b,law)
                            checked += 1
    # Identical indicator marginals and reversed dependence give a false conclusion if nesting is omitted.
    assert average((0,1),(Q(1,2),Q(1,2))) > average((0,0),(Q(1,2),Q(1,2)))
    print(f'{checked} exact weighted comparisons passed; non-nested control fails at 1/2 versus 0.')

if __name__ == '__main__':
    controls()
