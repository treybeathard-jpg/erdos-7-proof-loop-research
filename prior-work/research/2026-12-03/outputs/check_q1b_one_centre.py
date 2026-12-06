"""Exact feasibility and dual checks for single-centre Q1b rescue caps."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
base=run_path(str(HERE/'check_agy_five_colour_lift.py'))
cases=run_path(str(HERE/'check_agy_terminal_total_deficit.py'))['cases']


def model(case,root):
    pure5,live9,live25,*_ = case
    constraints,budget,slack=base['model'](*case)
    out=[]
    for terms,right in constraints:
        terms=terms.copy()
        if terms.pop(slack,0):
            (a,b),=(v[1] for v,w in terms.items() if v[0]=='hole' and w==1)
            if a==root:
                # A ternary centre within the padded pure-9 row only helps less.
                cap=F(1,45)
                if pure5:
                    cap*=F(22,23)*F(28,29)
                    if live25 and b==1:
                        cap*=F(4,5)
                right+=cap
        out.append((terms,right))
    return out,budget


def check_primal(blob):
    constraints,budget=model(blob['case'],blob['root'])
    values=[F(s,blob['denominator']) for s in blob['numerators']]
    assert len(values)==len(budget) and all(v>=0 for v in values)
    value=dict(zip(budget,values,strict=True))
    return min(rhs-sum(value[var]*w for var,w in terms.items()) for terms,rhs in constraints)


def dual_cases():
    for case in cases():
        if case[0] and not case[1]:
            for root in (1,2):
                yield case,root


def check_dual(case,root,rows):
    constraints,budget=model(case,root)
    lhs=dict.fromkeys(budget,F(0))
    rhs=F(0)
    seen=set()
    for index,numerator,denominator in rows:
        assert 0<=index<len(constraints) and index not in seen
        seen.add(index)
        weight=F(numerator,denominator)
        assert weight>0
        terms,bound=constraints[index]
        rhs+=weight*bound
        for var,coef in terms.items():
            lhs[var]+=weight*coef
    assert min(lhs.values())>=0 and rhs<0
    return -rhs


def depth_two_gap():
    # Measure in units of 1/225 after conditioning on the two padded
    # pure rows at 23 and 29. The mask is four ternary by nineteen quinary leaves.
    low_caps=(57,20,19,15,4,5,3,1)
    assert sum(low_caps)==124
    suffix=(1+F(23,22**2))*(1+F(29,28**2))-1
    fragment=24+200*suffix-76*(F(1,22)+F(1,28))
    repair=124+200*suffix
    return 4*(76-fragment)-repair


def all_quinary_depths_gap():
    suffix=(1+F(23,22**2))*(1+F(29,28**2))-1
    lower_domain=F(1,3)
    overall_inventory=F(8,9)
    fragment_low_mixed_max=F(1,9)
    deleted_pure_suffix=F(1,22)+F(1,28)
    return (5+4*deleted_pure_suffix)*lower_domain-4*fragment_low_mixed_max-(1+5*suffix)*overall_inventory


def one_suffix_gap(p):
    suffix=F(p,(p-1)**2)
    domain=F(11,36)
    return (5+F(4,p-1))*domain-F(13,27)-(1+5*suffix)*F(8,9)


def two_centre_integer_reserve():
    labels=(1,3,5,9,15,25,45,75,225)
    e=(1+F(23,22**2))*(1+F(29,28**2))-1
    debit=F(1,22)+F(1,28)
    assert 36*e-3*debit < 3
    max_shared=max(sum(d>1 and delta%d==0 for d in labels) for delta in range(1,225))
    assert max_shared==5 and (30+3*max_shared)*e-4*debit < 4

    moduli={d:[sum(1<<x for x in range(r,225,d)) for r in range(d)] for d in labels}
    live=sum(1<<x for x in range(225) if x%9!=0 and not (x%3==1 and x%5==1))
    reserve=225
    for r3,r5,r9,r25 in product(range(3),range(5),range(9),range(25)):
        mask=live & ~(moduli[3][r3] | moduli[5][r5] | moduli[9][r9] | moduli[25][r25])
        caps={d:max((t&mask).bit_count() for t in moduli[d]) for d in labels}
        fragment=sum(caps[d] for d in (15,45,75,225))
        palettes=sum(caps[d] for d in labels if d>1)
        reserve=min(reserve,3*(mask.bit_count()-fragment)-1-palettes)
    return reserve


if __name__=='__main__':
    receipt=json.loads((HERE/'agy-one-centre-lp-receipts.json').read_text(encoding='utf-8'))
    primal=check_primal(receipt['primal'])
    assert primal>0
    weakest=min(check_dual(case,root,rows) for (case,root),rows in zip(dual_cases(),receipt['dual'],strict=True))
    assert len(receipt['dual'])==120
    assert depth_two_gap()==F(1062813,47432)
    assert all_quinary_depths_gap()==F(24821,426888)
    assert one_suffix_gap(23)==F(23,13068) and one_suffix_gap(29)==F(97,2646)
    assert 5*F(7,24)-F(1,2)-F(8,9)==F(5,72)
    assert two_centre_integer_reserve()==1
    print('Feasible template slack:',primal,float(primal))
    print('All 120 ineffective-9 dual contradictions, smallest gap:',weakest,float(weakest))
    print('Physical height-(2,2) repair shortfall, 1/225 units:',depth_two_gap(),float(depth_two_gap()))
    print('Physical ternary-height-two shortfall at all quinary heights:',all_quinary_depths_gap())
    print('Physical ternary-height-three shortfalls with only 23 or 29:',one_suffix_gap(23),one_suffix_gap(29))
    print('Physical two-centre depth-(2,2) reserve in low-row hits:',two_centre_integer_reserve())
