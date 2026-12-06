"""Count fully phased nine-anchor X81 orbits by unlabeled child partitions."""
from functools import cache
from math import prod
import json


@cache
def rooted(p, depths):
    labels=tuple(d for d in depths if d)
    if not labels:
        return 1
    def build(i,blocks):
        if i==len(labels):
            return prod(rooted(p,tuple(sorted(j-1 for j in block))) for block in blocks)
        # Existing blocks are distinguished by their first label; only creation
        # of a new block is unlabelled. This generates each set partition once.
        total=0
        for j in range(len(blocks)):
            total+=build(i+1,blocks[:j]+[blocks[j]+[labels[i]]]+blocks[j+1:])
        if len(blocks)<p:
            total+=build(i+1,blocks+[[labels[i]]])
        return total
    return build(0,[])


assert rooted(2,(1,1,1))==4 and rooted(3,(1,1,1))==5
triple=(rooted(3,(1,1,2,3,4,1,1,2)),rooted(7,(1,1,1)),rooted(11,(1,1)))
assert triple==(4910,5,2)
print(json.dumps(dict(rooted_axis_counts=triple,all=prod(triple),modules_present=9)))
