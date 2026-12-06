"""One root-balanced 17 law for at most two effective squares per live digit."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import platform
import runpy
import sys


CORE = "7539403a82516cdea2a37c662623c256751b1b34fff702eca3754e8e7c95ca27"
DRIVER = "3594025c1ecd894b2134aa73cc595d630bb44b5a5664899463f058fd8b77daf3"
HELPER = "97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7"
SCHEDULE = "1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a"
HOSTED = "177b0b88684735e7d710293c1bea0d94acd54041a4ccfeaec9b8674dc5f5fbf5"
P = 17
CAP = F(1156, 767)


def pin(folder, name, digest):
    path = folder/name
    assert sha256(path.read_bytes()).hexdigest() == digest
    return path


def test_roster(bare_digits, square_rows, higher_rows):
    period = P**4
    pure_rows = {(P, r) for r in bare_digits} | {(P**2, a) for a in square_rows} | higher_rows
    survivors = [n for n in range(period) if not any(n % m == a for m, a in pure_rows)]
    root = Counter(n % P for n in survivors)
    assert set(root) == set(range(P))-set(bare_digits)
    live = P-len(bare_digits)
    square_counts = Counter(n%P for n in square_rows if n%P in root)
    assert max(square_counts.values()) <= 2
    checks = 0
    for e in range(2, 5):
        modulus = P**e
        local = Counter(n % modulus for n in survivors)
        for a, count in local.items():
            assert F(count, live*root[a%P]) <= CAP/modulus
            checks += 1
    return checks


def main():
    folder = Path(__file__).resolve().parent
    out = Path(sys.argv[1])
    driver = runpy.run_path(str(pin(folder, "hosted-root-balance.py", DRIVER)))
    core = runpy.run_path(str(pin(folder, "check_s4_saturated_rolling.py", CORE)))
    helpers = runpy.run_path(str(pin(folder, "check-donor-221-branch-native.py", HELPER)))
    schedule = json.loads(pin(folder, "s4-k4-late-refined.json", SCHEDULE).read_bytes())
    baseline = json.loads(pin(folder, "colab-result.json", HOSTED).read_bytes())
    hosted_cases = {row["case"]: row for row in baseline["results"]}
    cases = [("ordinary", (), hosted_cases["ordinary_saturated_control"]),
             ("max1", (11,13,17), hosted_cases["balanced_11_13_17"]),
             ("max2", (11,13,17), None)]
    assert F(schedule["stages"]["13"])==F(schedule["stages"]["17"])==0
    relative_survival = 1-F(2,P)-F(4,P*(P-1))
    assert relative_survival == F(59,68) and CAP == F(P,13)/relative_survival
    disjoint = {(P**3, 2*P+j*P**2) for j in range(4)}
    disjoint |= {(P**4, 2*P+4*P**2+j*P**3) for j in range(4)}
    shadows = {(P**3, j*P**2) for j in range(4)}
    shadows |= {(P**4, j*P**3) for j in range(4)}
    rosters = [(set(), {0, P, 1, 1+P}, disjoint),
               ({14,15,16}, {0, P, 13, 14}, disjoint),
               ({13,14,15,16}, {0, P, 13, 13+P}, disjoint),
               ({13,14,15,16}, {0, P, 1, 2}, shadows)]
    checked = sum(test_roster(*r) for r in rosters)
    # Three squares in one live root and no deeper deletion already violate the cap.
    counter_mass = F(1,13*14)
    assert counter_mass > CAP/P**2

    caps_globals = driver["prefix"].__globals__
    original_caps = caps_globals["caps"]
    primes = core["primes_through"](300_000)
    stages = [(p,F(schedule["stages"].get(str(p),schedule["default"]))) for p in primes if p>=13]
    late = helpers["capture_tables"](core["centered_backward"],[(p,d) for p,d in stages if 23<=p<=16_000])

    results = []
    for name, balanced, expected in cases:
        def caps(p, axes):
            if p == P and name == "max2":
                return F(1, 13), CAP
            return original_caps(p, axes)

        caps_globals["caps"] = caps
        prefix, betas = driver["prefix"](late, dict(stages), balanced)
        finite, tail = driver["scalar_suffix"](primes, stages, balanced)
        upper = prefix+finite+tail
        if expected is not None:
            assert prefix == F(expected["rolling_prefix"])
            assert finite == F(expected["finite_suffix"])
            assert tail == F(expected["analytic_tail"])
            assert upper == F(expected["total"])
        first, gamma = caps(P, balanced)
        row = {
            "label": name, "balanced_axes": balanced, "first17_cap": str(first), "deeper17_gamma": str(gamma),
            "rolling_prefix": str(prefix), "finite_suffix": str(finite), "analytic_tail": str(tail),
            "upper": str(upper), "strict": upper<1, "early_betas": betas,
        }
        print(json.dumps(row, sort_keys=True), flush=True)
        results.append(row)

    out.write_text(json.dumps({
        "system":platform.system(), "python":platform.python_version(),
        "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(), "core_sha256":CORE,
        "driver_sha256":DRIVER, "helper_sha256":HELPER, "schedule_sha256":SCHEDULE,
        "hosted_control_sha256":HOSTED, "literal_rosters":len(rosters), "deeper_cylinder_checks":checked,
        "out_of_scope_triple_cluster_mass_control":str(counter_mass), "results":results,
    },sort_keys=True,indent=2)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
