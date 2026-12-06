from itertools import product
from math import prod

cases = 0
for axes in ([],[(5,5)],[(5,25),(7,7)],[(5,5),(11,11),(23,23)]):
    for i in range((max([p for p,_ in axes], default=0))+2):
        before = [m for p,m in axes if p < i]
        after = [m for p,m in axes if p <= i]
        fibers = set(product(*(range(n) for n in after)))
        if before == after:
            assert fibers == set(product(*(range(n) for n in before)))
        else:
            split = {(xs[:-1],xs[-1]) for xs in fibers}
            rhs = {(xs,y) for xs in product(*(range(n) for n in before))
                   for y in range(after[-1])}
            assert split == rhs
            assert all(xs+(y,) in fibers for xs,y in split)
        assert len(fibers) == prod(after)
        cases += 1
print(f'{cases} exact stage splits with empty, skipped and present CRT coordinates.')

