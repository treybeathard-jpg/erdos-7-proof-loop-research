"""Controls and exact budget for extracting marked late loads outside the physical 17 hit."""

import argparse
from fractions import Fraction as F
from functools import cache
import hashlib
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import platform
import runpy


INPUT_SHA = "23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794"
SCHEDULE_SHA = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
CONTROL_SHA = "97d3e8943e8dc519798049ad901f950639840d2e4e077e79c2e790eeb1100be2"
PRIMES = (19, 23, 29, 31)


def pin(path, sha):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data


def lipschitz_control():
    def evaluate(a, b, delta, beta):
        c = 1/(1-delta)
        kappa = 1/(1-min(a, delta))
        return beta*c*max(F(0), a-delta) - (c-kappa)*min(b,beta/c)

    checked = 0
    for p, v, gap, gain in product(PRIMES, range(13), range(13), range(19)):
        delta, beta = F(4, p-5), F(9, 10)
        a, add, b = F(v, 24), F(gap, 24), F(gain, 18)
        difference = evaluate(a+add, b, delta, beta) - evaluate(a, b, delta, beta)
        assert 0 <= difference <= beta/(1-delta)*add
        checked += 1
    return checked


def physical_edge_control():
    # Each graph with four edges lies in four labels on each axis. Label 4
    # represents any live digit unused by the graph. None means no pure loss.
    def weights(p, bare, allocated, i):
        pure = F(4, p*(p-1))
        numerator = F(1, p) - (pure if allocated == i else 0)
        denominator = F(p-bare,p) - (pure if allocated is not None else 0)
        return numerator/denominator

    mass11 = {i: [weights(11,4,i,j) for j in range(4)] for i in (None,*range(5))}
    mass17 = {i: [weights(17,3,i,j) for j in range(4)] for i in (None,*range(5))}
    minimum = F(1)
    winner = None
    for edges in combinations(list(product(range(4), repeat=2)), 4):
        for a, b in product(mass11, mass17):
            mass = sum(mass11[a][i]*mass17[b][j] for i,j in edges)
            if mass < minimum:
                minimum, winner = mass, (edges, a, b)
    assert minimum == F(3, 121)
    return minimum, winner


def virtual_control(helpers):
    stage_value, law = helpers["stage_value"], helpers["law"]
    beta, cut, stages = helpers["BETA"], helpers["THRESHOLDS"], helpers["P"]
    early = helpers["EARLY"]

    def recurse(remove):
        @cache
        def result(index, n, active13, active_exterior):
            if index == len(stages):
                return F(0)
            p = stages[index]
            a = F(4*(n-1), p-5)
            if p in PRIMES and remove and active13:
                before = a
                a -= 4*F(p-1,p*(p-5))*(2**active_exterior-1)
                if a < before:
                    assert a >= cut[p]
            next_values = [
                result(index+1,n*d,active13,active_exterior+(d>=2)) for d in (1, 2, 3)
            ]
            return stage_value(p,a,next_values)

        axis = [law(p,g) for p,g in early]
        return sum(
            prod(l[d-1] for l,d in zip(axis,state)) * result(0,prod(state),state[1]>=2,0)
            for state in product((1,2,3),repeat=3)
        )

    full, reduced = recurse(False), recurse(True)
    earlier = []
    stated = F(0)
    for p in PRIMES:
        gamma = F(p-1,p-9)
        stated += 4*beta[p]*gamma/p*F(3,26)*(prod(1+u for u in earlier)-1)
        earlier.append(gamma/p)
    assert full-reduced == stated > 0
    return str(stated)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("pure17", type=Path)
    parser.add_argument("schedule", type=Path)
    parser.add_argument("virtual_helper", type=Path)
    args = parser.parse_args()
    entries = [json.loads(line) for line in pin(args.pure17,INPUT_SHA).splitlines()]
    schedule = json.loads(pin(args.schedule,SCHEDULE_SHA))
    pin(args.virtual_helper,CONTROL_SHA)
    helper = runpy.run_path(str(args.virtual_helper))
    assert F(schedule["stages"]["13"]) == F(schedule["stages"]["17"]) == 0
    bound = next(row for row in entries if row.get("case") == "bare17_at_most_3")
    beta = {p:1-F(v) for p,v in bound["directed_trace"]["first_axes"]}
    pure_cap = F(bound["pure_union_cap"])
    missing221 = beta[17] / (1-pure_cap) /17 * F(3,26)
    initial = F(bound["total_upper"]) - missing221
    assert initial > 1
    all_weights = {}
    earlier = []
    for q in PRIMES:
        delta = F(schedule["stages"][str(q)])
        assert 1+F(q-5,4)*delta == 2
        gamma = F(q-1,q-5)/(1-delta)
        all_weights[q] = 4*beta[q]*gamma/q*F(3,26)*(prod(1+u for u in earlier)-1)
        earlier.append(gamma/q)
    extracted = sum(all_weights.values())
    head_mass, winner = physical_edge_control()
    strict = initial - head_mass*extracted
    assert strict < 1 and initial - F(12,605)*extracted > 1
    print(json.dumps({
        "status": "exact arithmetic conditional on the archived comparison and physical extraction",
        "system": platform.system(),"python": platform.python_version(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "pure17_receipt_sha256": INPUT_SHA,"schedule_sha256": SCHEDULE_SHA,
        "operator_lipschitz_controls": lipschitz_control(),
        "exact_finite_virtual_credit": virtual_control(helper),
        "minimum_187_mass": str(head_mass),"minimizing_edge_geometry": winner,
        "initial_upper_with_missing_221": str(initial),
        "weights_by_stage": {p:str(w) for p,w in all_weights.items()},
        "total_virtual_extraction": str(extracted),"physical_mask_credit": str(head_mass*extracted),
        "strict_upper": str(strict),"decimal": float(strict),
    },indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
