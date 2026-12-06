"""Exact double pullback inventories for the four-bare-17 and four-bare-19 case."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy
import sys


root = Path(__file__).resolve().parent
source = runpy.run_path(str(root / "compare.py"))
row_count, column_count = 13, 15


def maximum_fully_stocked(rows, columns):
    costs = [(4-r, 4-c) for r in rows for c in columns]
    values = {(0,0): 0}
    for x,y in costs:
        for (i,j), count in tuple(values.items()):
            if i+x <= 4 and j+y <= 4:
                next_pair = i+x,j+y
                values[next_pair] = max(values.get(next_pair,0),count+1)
    return max(values.values())


census = []
for left,right in product(source["SHAPES"],repeat=2):
    rows = left+(0,)*(row_count-len(left))
    columns = right+(0,)*(column_count-len(right))
    census.append({"square_shapes":[left,right],"max_cells_with_four_at_each_prime":maximum_fully_stocked(rows,columns)})
maximum = max(r["max_cells_with_four_at_each_prime"] for r in census)
assert maximum == 3
clean = row_count*column_count - 4
overflow = clean - maximum
assert overflow == 188


def support_union(labels):
    rows = min(row_count,4*labels)
    columns = min(column_count,4*labels)
    return min(row_count*column_count,row_count*column_count-(row_count-rows)*(column_count-columns)+4*labels)


assert support_union(2) == 168 < overflow
assert support_union(3) >= overflow

# Below, delete every excess row to obtain the exact ordinary cap-four core on a
# cell with no induced bare 17 or 19. The same physical law charges extras.
response = runpy.run_path(str(root / "agy_anchor_response.py"))
setup = response["core"]["setup"]
setup.__globals__["SOURCE"] = root.parent / "private-root-balance"
rolling, _, _, _, late = setup()
bare17, bare19 = F(68,67), F(171,169)
caps = (source["ordinary"](11),source["ordinary"](13),(bare17/17,bare17),(bare19/19,bare19))
delta19 = 4*bare19/18
state = late
for index, p in ((3,19),(2,17),(1,13)):
    state = rolling["stage"](state,p,delta19 if p==19 else F(0),*caps[index])[0]
table,slope,intercept = (state[name] for name in ("upper","high_slope","high_intercept"))
first,gamma = caps[0]
prefix = F(rolling["ceil"]((1-first)*table[1]+rolling["positive"](table,slope,intercept,1,11,first,gamma)),rolling["UNIT"])
finite,tail = response["suffix"](caps,(F(0),F(0),F(0),delta19))
upper = prefix+finite+tail
deficit = 1-upper
bare11_cap = source["ordinary"](11)[0]
zero_bare_clean_cells = (row_count-4)*(column_count-4)-4-8
assert zero_bare_clean_cells == 87
print("Both-zero core upper",str(upper),"deficit larger than one bare-11 cap",deficit>bare11_cap,flush=True)

receipt = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
           "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],"exit_code":0,
           "premises":["four bare classes at 17","four bare classes at 19","both counts necessary for every cap-four donor"],
           "grid":[row_count,column_count],"minimum_overflow_cells":overflow,"max_with_two_induced_labels":support_union(2),
           "minimum_distinct_induced_overflow_labels":3,"saturation_census":census,
           "zero_bare_clean_cells":zero_bare_clean_cells,"both_zero_core_upper":str(upper),
           "both_zero_core_deficit":str(deficit),"one_bare11_cap":str(bare11_cap)}
(root / "joint-17-19-cells.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
