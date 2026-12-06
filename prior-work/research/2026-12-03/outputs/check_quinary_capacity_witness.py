"""Verify a rational witness for the phase-free partial-tuple relaxation."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
base=run_path(str(HERE/'check_quinary_sixteen_independent.py'))


def verify(data):
    groups=data['groups']
    labels=[d for child in groups for d in child]
    assert len(groups)==5 and all(groups) and groups[0]==[1]
    assert len(set(labels))==len(labels) and all(d>=1 and gcd(d,70)==1 for d in labels)
    capacities={}
    total=F(0)
    seen=set()
    for labels_by_child, rational in data['mass']:
        assert len(labels_by_child)==4
        assert all(d in child for d,child in zip(labels_by_child,groups[1:]))
        whole=(1,*labels_by_child)
        assert whole not in seen
        seen.add(whole)
        mass=F(rational)
        assert mass>0
        total+=mass
        for k in range(1,6):
            for subtuple in combinations(whole,k):
                capacities[subtuple]=capacities.get(subtuple,F(0))+mass
    assert all(m<=base['cap'](lcm(*t)) for t,m in capacities.items())
    assert base['GAP']<total<=F(1,3)
    return len(labels),len(seen),total


if __name__=='__main__':
    data=json.loads((HERE/'quinary-phase-free-capacity-witness.json').read_text(encoding='utf-8'))
    rows,nonzero,total=verify(data)
    assert (rows,nonzero,total)==(43,273,F(37086691,312500000))
    print(rows,'labels,',nonzero,'positive tuple masses, exact covered mass',total,float(total))
