"""Exact conditional demand for extra source labels in the five/six clean fibres."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parent
source = root/"astra-pullback.json"
content = source.read_bytes()
source_hash = sha256(content).hexdigest()
assert source_hash == "88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933"
deficit3,deficit4 = map(F,json.loads(content)["deficits"])


def required_share(row):
    x,y,z,t = row
    complement = (1-F(3,26)*x)*(1-F(9,95)*z)
    missing3 = deficit3 - 1 + complement*(1-F(4,55)*y)
    missing4 = deficit4 - 1 + complement*(1-F(4,51)*(y-1)) if y else F(0)
    missing = max(F(0),missing3,missing4)
    if t:
        return missing/t
    return None if missing else F(0)


def certificate(fibres, number_of_extra_labels):
    budget = (4,4,4,4*number_of_extra_labels)
    rows = {}
    for row in product(*(range(k+1) for k in budget)):
        share = required_share(row)
        if share is not None:
            rows[row] = share

    @lru_cache(None)
    def pick(left, remaining):
        if left == 0:
            return F(0),()
        options = []
        for row in product(*(range(x+1) for x in remaining)):
            if row not in rows:
                continue
            next_budget = tuple(a-b for a,b in zip(remaining,row))
            prior = pick(left-1,next_budget)
            if prior is not None:
                cost, used = prior
                options.append((max(rows[row],cost),(row,)+used))
        return min(options) if options else None

    proposed = pick(fibres,budget)
    if proposed is None:
        return {"clean_fibres":fibres,"max_extra_labels":number_of_extra_labels,"feasible":False}
    at,witness = proposed
    # Check absence strictly below the threshold by building all possible additive
    # budget totals. This does not reuse the optimizing recurrence.
    strict_rows = [row for row, threshold in rows.items() if threshold < at]
    supports = {(0,0,0,0)}
    for _ in range(fibres):
        totals = set()
        for old,new in product(supports,strict_rows):
            s = tuple(a+b for a,b in zip(old,new))
            if all(a<=b for a,b in zip(s,budget)):
                totals.add(s)
        supports = totals
    assert not supports
    assert all(sum(c)<=b for c,b in zip(zip(*witness),budget))
    assert max(rows[row] for row in witness)==at
    return {"clean_fibres":fibres,"max_extra_labels":number_of_extra_labels,"feasible":True,
            "necessary_maximum_class_mass":str(at),"least_relaxed_witness":witness}


cases = [certificate(n,k) for n,k in ((5,0),(5,1),(6,0),(6,1),(6,2))]
one = F(cases[3]["necessary_maximum_class_mass"])
two = F(cases[4]["necessary_maximum_class_mass"])
assert one > F(1,12)
# At a prime q >= 29 use c <= 2 and the ordinary saturated survivor factor.
assert 2*F(70,71*66) < two < 2*F(66,67*62)
# Composite labels have either two upper depth-one factors or a depth-two
# factor. These inequalities are intentionally looser than the exact maxima.
assert F(1,8)**2 < two and F(3,13**2) < two
archive = root.parent/"private-root-balance"
schedule_data = (archive/"s4-k4-late-refined.json").read_bytes()
schedule_hash = sha256(schedule_data).hexdigest()
assert schedule_hash == "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
schedule = json.loads(schedule_data)
assert max(map(F,[schedule["default"],*schedule["stages"].values()])) <= F(1,2)
prime_core = archive/"check_s4_saturated_rolling.py"
assert sha256(prime_core.read_bytes()).hexdigest() == "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
sieve = runpy.run_path(str(prime_core))["primes_through"]


def candidate_labels(share):
    last = 29
    while F(2*(last-1),last*(last-5)) >= share:
        last += 1
    factors=[]
    for q in sieve(last):
        if q < 13:
            continue
        delta = F(schedule["stages"].get(str(q),schedule["default"]))
        gamma = F(q-1,q-5)/(1-delta)
        depth, vals = 1, []
        while gamma/q**depth >= share:
            vals.append((q**depth,gamma/q**depth))
            depth += 1
        if vals:
            factors.append(vals)
    labels={}

    def visit(i, m, bound):
        if m > 1 and m not in (13,17,19):
            labels[m]=str(bound)
        for j in range(i,len(factors)):
            for power,cap in factors[j]:
                if cap*bound >= share:
                    visit(j+1,m*power,bound*cap)
    visit(0,1,F(1))
    return dict(sorted(labels.items()))


cases[1]["permitted_induced_labels"] = candidate_labels(F(cases[1]["necessary_maximum_class_mass"]))
cases[4]["permitted_induced_labels"] = candidate_labels(two)
assert set(cases[4]["permitted_induced_labels"]) == {23,29,31,37,41,43,47}
payload = {"path":str(Path(__file__)),"sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
           "command":[sys.executable,"-B","-I","-X","utf8",str(Path(__file__))],
           "exit_code":0,"source_sha256":source_hash,"schedule_sha256":schedule_hash,"records":cases}
(root/"outside-source-thresholds.json").write_text(json.dumps(payload,indent=2)+"\n",encoding="utf-8")
for case in cases:
    print(case)
