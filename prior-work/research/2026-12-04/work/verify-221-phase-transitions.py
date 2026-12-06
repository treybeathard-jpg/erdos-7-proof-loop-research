"""Enumerate phase profiles for four effective rows each at 187 and 221."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy

data=runpy.run_path(str(Path(__file__).with_name("independent-221-classification.py")))
def profiles(partition=()):
    if len(partition)==8:
        groups=[(partition[:4].count(i),partition[4:].count(i)) for i in set(partition)]
        yield tuple(sorted(groups))
    else:
        for label in range(max(partition,default=-1)+2):
            yield from profiles(partition+(label,))

all_partitions=list(profiles())
shapes=set(all_partitions)
assert len(all_partitions)==4140 and len(shapes)==109
hist=Counter(sum(a*b for a,b in shape) for shape in shapes)
if __name__=='__main__':
    for key in ('ordinary','square','cube'):
        row=data[key]
        cap,beta,U=map(F,(row['pure_union_cap'],row['beta_17'],row['total_upper']))
        debit=beta/(17*(1-cap))*F(3,26)*F(5,33)
        first_excluded=next(j for j in range(21) if U-j*debit<1)
        remaining=tuple(sum(ct for k,ct in hist.items() if k+4-b<first_excluded) for b in range(5))
        print(key,'minimum K+4-b2431 excluded',first_excluded,'surviving shapes',remaining,'of 109 per inventory; boundary bounds',float(U-(first_excluded-1)*debit),float(U-first_excluded*debit))
