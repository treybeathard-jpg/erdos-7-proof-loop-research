"""Map every physical ternary phase pair in the four missed cases to coefficient vectors."""
from collections import Counter, defaultdict
from pathlib import Path
from runpy import run_path
import json

import numpy as np

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
nine = run_path(str(WORK/"x81-uniform-critic/nine.py"))
previous = json.loads((WORK/"x81-ten-directed/result_coupled.json").read_bytes())
P, Q = map(int,previous["hardest_target"].split("/"))
tables = nine["profiles"]()
families = defaultdict(Counter)
for b in range(27):
    if b%3 == 0 or b%9 == 1:
        continue
    for c in range(81):
        if c%3 == 0 or c%9 == 1 or c%27 == b:
            continue
        live = [x for x in range(81) if x%3 and x%9 != 1 and x%27 != b and x != c]
        profile = tuple(tuple(max(sum(x%d == r for x in live) for r in range(j,d,9))
                              for j in range(9)) for d in [9,27,81])
        counts = Counter(x%27 for x in live)
        signature = tuple(tuple(sorted(counts[r] for r in range(j,27,9))) for j in range(9))
        families[tables.index(profile)][signature] += 1


def case_matrix(signature, s, e, g, depth, exact_q1=None):
    # Sorting the three children inside each fixed mod-9 fibre preserves every
    # ternary prefix equality. Inside each mod-27 class relabel the three leaves.
    live = [j+9*child+27*leaf for j,children in enumerate(signature)
            for child,count in enumerate(children) for leaf in range(count)]
    labels = sorted({x%depth for x in live})
    index = {x:i for i,x in enumerate(labels)}
    selected = np.arange(9)%3 == g
    a, b = s[0]-selected, e[0]-selected
    pair = s[1]*e[1]
    lower, upper = a*b-pair, a*b-pair*(~selected)
    if exact_q1 is not None:
        assert all(lo <= v <= hi for lo,v,hi in zip(lower,exact_q1,upper))
        lower = upper = exact_q1
    axis_bounds = [upper,b,a,[1]*9]
    mass = [0]*len(labels)
    for x in live:
        mass[index[x%depth]] += int(lower[x%9])
    blocks = []
    for level,k in enumerate([1,3,9,27,81]):
        for q_index,weights in enumerate(axis_bounds):
            block_id = level*4+q_index
            if not block_id:
                continue
            vectors = defaultdict(lambda:[0]*len(labels))
            for x in live:
                vectors[x%k][index[x%depth]] += int(weights[x%9])
            rows = sorted(set(map(tuple,vectors.values())))
            blocks.append([int(block_id in nine["free"]),rows])
    return dict(mass=mass,blocks=blocks)


def main():
    a, e = nine["axis"](7), nine["axis"](11)
    bad = []
    for row in previous["coupled_witnesses"]:
        _, n, h = row["after"]
        if n*Q >= h*P:
            bad.append((row["profile"],row["root"],row["axis_pair"]))
    assert len(bad) == 4
    control = (bad[0][0],bad[0][1],0)
    job = dict(target=[P,Q],cases={})
    manifest = {}
    for t,g,axis in [control]+bad:
        s,ei = a[axis//len(e)],e[axis%len(e)]
        for f,(signature,count) in enumerate(sorted(families[t].items())):
            for depth in (9,27):
                key = f"{len(job['cases']):03d}"
                mat = case_matrix(signature,s,ei,g,depth)
                job["cases"][key] = mat
                manifest[key] = dict(profile=t,root=g,axis_pair=axis,family=f,depth=depth,
                                     physical_phases=count,control=(t,g,axis)==control)
                if depth == 9:
                    labels = [j for j in range(9) if sum(signature[j])]
                    mass,caps = nine["data"](tables[t],s[None],ei[None],g,True)
                    for weights in ([2,3,5,7,11], [6]*len(labels)):
                        w = np.zeros((1,9), dtype=np.int64)
                        w[0,labels] = weights
                        n,h = nine["get_score"](mass,caps,w,0,g)
                        bounds = [max(sum(v*x for v,x in zip(row,weights))
                                  for row in block) for _,block in mat["blocks"]]
                        lo = sum(m*x for m,x in zip(mat["mass"],weights))
                        hh = lo-sum(v for v,(free,_) in zip(bounds,mat["blocks"]) if free)
                        assert hh == int(h[0]) and hh+sum(bounds) == int(n[0])
    refined = json.loads((WORK/"x81-77-refinement/result.json").read_bytes())
    assert [tuple(v["case"]) for v in refined["cases"]] == sorted(bad)
    for item in refined["cases"]:
        t,g,axis = item["case"]
        s,ei = a[axis//len(e)],e[axis%len(e)]
        for f,(signature,count) in enumerate(sorted(families[t].items())):
            for gid,geom in enumerate(item["geometries"]):
                depth = 27
                key = f"{len(job['cases']):03d}"
                job["cases"][key] = case_matrix(signature,s,ei,g,depth,geom["q1"])
                manifest[key] = dict(profile=t,root=g,axis_pair=axis,family=f,depth=depth,
                                     geometry=gid,physical_phases=count,
                                     strip_patterns=geom["pattern_count"],control=False)
    for filename,data in [("inputs.json",job),("manifest.json",manifest)]:
        (HERE/filename).write_text(json.dumps(data,separators=(",",":")),encoding="utf-8")
    print(len(manifest),len(bad),sum(sum(c.values()) for c in families.values()))


if __name__ == "__main__":
    main()
