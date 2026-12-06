"""Exact dual certificates for total terminal rescue in AGY Q1b."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import json
import sys

base = run_path(str(Path(__file__).with_name("check_agy_five_colour_lift.py")))
model = base["model"]
CERTIFICATES = Path(__file__).with_name("agy-terminal-total-duals.json")


def cases():
    for pure5 in (False, True):
        flags = tuple(product((False, True), repeat=2)) if pure5 else ((False, False),)
        for (live9, live25), same, phase3, phase5 in product(
            flags, (False, True), range(3), range(5)
        ):
            yield pure5, live9, live25, same, phase3, phase5


def total_model(case):
    constraints, budget_rows, slack = model(*case)
    variables = list(budget_rows)
    for var in budget_rows:
        if var[0] == "hole":
            variables.append(("terminal", var[1]))
    revised = []
    for terms, rhs in constraints:
        terms = terms.copy()
        if terms.pop(slack, 0):
            cell, = (var[1] for var, coef in terms.items()
                     if var[0] == "hole" and coef == 1)
            terms[("terminal", cell)] = F(-1)
        revised.append((terms, rhs))
    objective = {var: F(int(var[0] == "terminal")) for var in variables}
    return revised, budget_rows, objective


def column_sums(constraints, weights, objective):
    sums = objective.copy()
    for weight, (terms, _) in zip(weights, constraints, strict=True):
        for var, coef in terms.items():
            sums[var] += weight * coef
    return sums


def propose(case):
    from scipy.optimize import linprog

    constraints, budget_rows, objective = total_model(case)
    matrix = [[float(terms.get(var, 0)) for var in objective] for terms, _ in constraints]
    result = linprog(list(map(float, objective.values())), A_ub=matrix,
                     b_ub=[float(rhs) for _, rhs in constraints], bounds=(0, None),
                     method="highs")
    assert result.success, case
    weights = [max(F(0), F(-float(w)).limit_denominator(10**6))
               for w in result.ineqlin.marginals]

    sums = column_sums(constraints, weights, objective)
    repairs = {}
    for var, i in budget_rows.items():
        repairs[i] = max(repairs.get(i, F(0)), -sums[var])
    for i, repair in repairs.items():
        weights[i] += repair

    sums = column_sums(constraints, weights, objective)
    scale = max(F(1), *(1 - c for var, c in sums.items() if var[0] == "terminal"))
    weights = [w / scale for w in weights]
    return [[i, str(w)] for i, w in enumerate(weights) if w]


def verify(case, entries):
    constraints, _, objective = total_model(case)
    weights = [F(0) for _ in constraints]
    for i, weight in entries:
        assert 0 <= i < len(weights) and not weights[i]
        weights[i] = F(weight)
    assert all(w >= 0 for w in weights)
    assert min(column_sums(constraints, weights, objective).values()) >= 0
    lower = -sum(w * rhs for w, (_, rhs) in zip(weights, constraints, strict=True))
    assert lower >= F(53, 10000), (case, lower)
    return lower


def main():
    instances = list(cases())
    if sys.argv[1:] == ["--propose"]:
        proposed = [propose(case) for case in instances]
        CERTIFICATES.write_text(json.dumps(proposed, separators=(",", ":")) + "\n", encoding="utf-8")
    else:
        assert not sys.argv[1:]
    certificates = json.loads(CERTIFICATES.read_text(encoding="utf-8"))
    assert len(instances) == len(certificates) == 150
    weakest = min((verify(case, entries), case)
                  for case, entries in zip(instances, certificates, strict=True))
    print("Certified total rescue at least", weakest[0], float(weakest[0]),
          "in all", len(instances), "cases; a weakest case is", weakest[1])


if __name__ == "__main__":
    main()
