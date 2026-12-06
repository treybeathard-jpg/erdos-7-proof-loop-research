"""Propose primal weights or dual distributions and certify them using exact arithmetic."""
from fractions import Fraction
from math import gcd
import json
import platform
import sys
from pathlib import Path

import numpy as np


def score(mass,blocks,weights):
    caps = [max(sum(c*w for c,w in zip(row,weights)) for row in rows) for _,rows in blocks]
    h = sum(m*w for m,w in zip(mass,weights))-sum(v for v,(free,_) in zip(caps,blocks) if free)
    return h+sum(caps), h


def solve(case,target):
    from scipy.optimize import linprog
    mass,blocks = case["mass"], case["blocks"]
    p,q = target
    gap = (p-q)/q
    k,b = len(mass),len(blocks)
    matrix, costs = [], []
    for j,(free,rows) in enumerate(blocks):
        costs.append(1+gap*free)
        for row in rows:
            vector = list(row)+[0]*b
            vector[k+j] = -1
            matrix.append(vector)
    res = linprog([-gap*v for v in mass]+costs,A_ub=matrix,b_ub=np.zeros(len(matrix)),
                  A_eq=[[1]*k+[0]*b],b_eq=[1],method="highs")
    assert res.success,res.message
    for precision in [1000,100000,10000000]:
        peak = max(res.x[:k])
        weights = [max(1,round(v/peak*precision)) for v in res.x[:k]]
        factor = gcd(*weights)
        weights = [w//factor for w in weights]
        n,h = score(mass,blocks,weights)
        margin = p*h-q*n
        if h>0 and margin>0:
            return dict(status="strict",weights=weights,n=n,h=h,margin=margin)
    # A convex combination of fibre loads is bounded by their largest load.
    # If all exact column debits exceed their gains, no nonnegative weighting
    # in this coefficient model can attain the desired strict inequality.
    for denominator in [1000,100000,10000000]:
        debits = [Fraction(-(p-q)*v) for v in mass]
        distributions = []
        offset = 0
        for j,(free,rows) in enumerate(blocks):
            values = -res.ineqlin.marginals[offset:offset+len(rows)]
            offset += len(rows)
            assert min(values) >= -1e-8 and sum(values)>0
            probs = [Fraction(float(max(0,v)/sum(values))).limit_denominator(denominator) for v in values]
            norm = sum(probs)
            probs = [v/norm for v in probs]
            sparse = []
            for r,prob in enumerate(probs):
                if prob:
                    sparse.append([r,str(prob)])
                    for i,c in enumerate(rows[r]):
                        debits[i] += (q+(p-q)*free)*prob*c
            distributions.append(sparse)
        if min(debits)>=0:
            return dict(status="barrier",column_lower_bound=str(min(debits)),distributions=distributions)
    return dict(status="undecided",weights=weights,n=n,h=h,margin=margin)


def run(job):
    return dict(runtime=platform.system(),cases={key:solve(case,job["target"])
                for key,case in job["cases"].items()})


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    if (folder/"deps").is_dir():
        sys.path.insert(0,str(folder/"deps"))
    print(json.dumps(run(json.loads((folder/"inputs.json").read_bytes())),separators=(",",":")))
