from fractions import Fraction as Q
from itertools import product

def main():
    count = 0
    for keep in product((False, True), repeat=3):
        if not any(keep):
            continue
        references = (Q(1,6),Q(2,6),Q(3,6))
        survival = sum(w for w,x in zip(references,keep) if x)
        law = tuple(w/survival if x else Q(0) for w,x in zip(references,keep))
        for a,b in product(range(8),repeat=2):
            cylinder = tuple(tuple(bool(t & (1<<i)) for i in range(3)) for t in (a,b))
            caps = tuple(sum(w for w,valid in zip(references,c) if valid)/survival for c in cylinder)
            for active in product((False,True),repeat=2):
                alpha = sum(w for i,w in enumerate(law) if any(act and c[i] for act,c in zip(active,cylinder)))
                upper = sum(c for c,t in zip(caps,active) if t)
                for delta in (Q(0),Q(1,3),Q(1,2),Q(5,6)):
                    assert max(0,alpha-delta)/(1-delta) <= max(0,upper-delta)/(1-delta)
                    count+=1
    print(f'{count} overlapping, inactive, and empty conditioned stage checks passed')

if __name__=='__main__':
    main()
