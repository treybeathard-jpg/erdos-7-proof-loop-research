"""Selectable weights on one published integral configuration (LTS desk 1431126/1433219)."""
from fractions import Fraction
from collections import Counter
import json
import platform

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack


def run():
    period = 6237
    anchors = dict(zip((3,7,9,11,21,27,33,63,81), (1,0,2,0,8,5,23,44,14)))
    rows = dict(zip((77,99,189,231,297,567,693,891,2079,6237),
                    (26,71,23,20,212,527,125,311,1070,104)))
    divs = sorted(anchors.keys() | rows.keys())
    assert divs == [d for d in range(2,period+1) if period%d == 0]
    def kept(x):
        cross = x%7 == 1 or x%11 == 1
        exterior = (x%3 == 0 and cross and
                    (x%9 == 0 or x%27 == 3 or x%81 == 12 or x%9 == 6))
        return not exterior and all(x%d != r for d,r in (anchors | rows).items())
    holes = [x for x in range(period) if kept(x)]
    def ratio(weights, depth):
        total = sum(weights[x%depth] for x in holes)
        maxes = []
        for d in divs:
            by_residue = Counter()
            for x in holes:
                by_residue[x%d] += weights[x%depth]
            maxes.append(max(by_residue.values()))
        return Fraction(total + sum(maxes), total)
    assert len(holes) == 1682 and ratio([1],1) == Fraction(4879,1682)
    report = {}
    for depth in (1,3,9,27,81,567):
        active = sorted({x%depth for x in holes})
        index = {r:i for i,r in enumerate(active)}
        counts = Counter(x%depth for x in holes)
        multiplicities = [counts[r] for r in active]
        n = len(active)
        row_idx, col_idx, values = [], [], []
        row = 0
        for j,d in enumerate(divs):
            by_residue = {}
            for x in holes:
                by_residue.setdefault(x%d,Counter())[index[x%depth]] += 1
            unique = {tuple(sorted(v.items())) for v in by_residue.values()}
            for vector in sorted(unique):
                for i, coeff in vector:
                    row_idx.append(row); col_idx.append(i); values.append(coeff)
                row_idx.append(row); col_idx.append(n+j); values.append(-1)
                row += 1
        mat = coo_matrix((values,(row_idx,col_idx)),shape=(row,n+len(divs))).tocsr()
        lp = linprog([0]*n+[1]*len(divs), A_ub=mat,b_ub=np.zeros(row),
                     A_eq=[multiplicities+[0]*len(divs)], b_eq=[1], method='highs')
        assert lp.success, lp.message
        peak = max(lp.x[:n])
        weights = [0]*depth
        for r, value in zip(active,lp.x[:n]):
            weights[r] = max(1,round(1000000*value/peak))
        exact = ratio(weights,depth)
        report[str(depth)] = dict(ratio=str(exact),weights=weights,active=n)
    print(json.dumps(dict(runtime=platform.system(),holes=len(holes),models=report)))


if __name__ == "__main__":
    run()
