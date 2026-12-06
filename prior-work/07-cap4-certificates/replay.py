"""Validate the archived square-phase inputs and replay either exact certificate."""

import argparse
from fractions import Fraction
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "sources"
REFERENCE = ROOT / "reference"
INPUTS = {
    "CORE_PATH": "check_s4_saturated_rolling.py",
    "SCHEDULE_PATH": "s4-k4-late-refined.json",
    "HELPERS_PATH": "check-donor-221-branch-native.py",
    "HOSTED_RB_PATH": "hosted-root-balance.py",
}
JOBS = {
    "32k": (
        "certify_32k_no3cluster_theorem.py",
        "certify_16k_no3cluster_theorem",
        "certify_32k_no3cluster_receipt.json",
    ),
    "64k": (
        "certify_64k_sniper_3targets.py",
        "certify_16k_two_cluster_primes",
        "certify_64k_sniper_3targets_receipt.json",
    ),
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def load_local_module(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def configure_driver(job, temp):
    driver_name, helper_name, _ = JOBS[job]
    helper = load_local_module(helper_name, SOURCE / (helper_name + ".py"))
    for name, filename in INPUTS.items():
        setattr(helper, name, SOURCE / filename)

    # The archived main function writes a receipt next to its own source. Run
    # an unchanged copy in a new directory, keeping the historical file hash.
    staged = Path(temp) / driver_name
    shutil.copyfile(SOURCE / driver_name, staged)
    saved_path = sys.path.copy()
    try:
        # The module named by the old machine-specific import was preloaded
        # above. No lookup in the historical folder is needed.
        driver = load_local_module("local_driver_" + job, staged)
    finally:
        sys.path[:] = saved_path
    for name, filename in INPUTS.items():
        assert getattr(driver, name) == SOURCE / filename
    return driver, helper


def audit():
    hashes = read_json(ROOT / "sha256.json")
    payload = {p.relative_to(ROOT).as_posix() for folder in (SOURCE, REFERENCE, ROOT / "proof")
               for p in folder.iterdir() if p.is_file()}
    assert set(hashes) == payload
    for relative, expected in hashes.items():
        assert digest(ROOT / relative) == expected, relative
    print(f"{len(hashes)} archived input, source and receipt hashes match.")

    baseline = {job: read_json(REFERENCE / (job + "-original.json"))
                for job in JOBS}
    second = read_json(REFERENCE / "64k-second-run.json")
    assert second["results"] == baseline["64k"]["results"]
    assert second["script_sha256"] == baseline["64k"]["script_sha256"]
    for job, receipt in baseline.items():
        assert receipt["script_sha256"] == digest(SOURCE / JOBS[job][0])
        assert receipt["limit"] == 300000
        assert receipt["prefix"] == {"32k": 32000, "64k": 64000}[job]
        with TemporaryDirectory() as temp:
            driver, helper = configure_driver(job, temp)
            assert driver.PREFIX == receipt["prefix"] and driver.LIMIT == receipt["limit"]
            assert helper.cube_val(11, Fraction(5, 33), Fraction(5, 3)) > 1
            if job == "64k":
                for prime in (19, 23, 29, 31):
                    first, multiplier = helper.balanced_p_params_closed_form(prime, 4)
                    actual, _ = helper.exact_global_dhi_gamma_and_min_w(
                        prime, 4, (1, 1, 1, 1), first
                    )
                    assert multiplier == actual
            else:
                for prime in (19, 23, 29, 31):
                    first, multiplier = helper.no3_envelope_params(prime, 4)
                    for partition in helper.NO3_PARTS:
                        actual, _ = helper.exact_global_dhi_gamma_and_min_w(
                            prime, 4, partition, first
                        )
                        assert actual <= multiplier
    assert len(baseline["64k"]["results"]) == 3
    for key, row in baseline["64k"]["results"].items():
        assert row["killed"] and row["mono_ok"]
        assert 0 < Fraction(row["u_eff_exact"]) < 1 < Fraction(row["u_roll_exact"])
        print(f"64k {key} exact gap {1 - Fraction(row['u_eff_exact'])}")
    root_balance = read_json(REFERENCE / "16k-root-balance.json")
    root_row = next(row for row in root_balance["results"]
                    if row["case"] == "balanced_11_13_17")
    for field, name in (("driver_sha256", "HOSTED_RB_PATH"), ("core_sha256", "CORE_PATH"),
                        ("helper_sha256", "HELPERS_PATH"), ("schedule_sha256", "SCHEDULE_PATH")):
        assert root_balance[field] == digest(SOURCE / INPUTS[name])
    assert root_balance["prefix"] == 16000 and root_balance["finite_scalar_limit"] == 300000
    bound = sum(Fraction(root_row[key]) for key in ("rolling_prefix", "finite_suffix", "analytic_tail"))
    assert root_row["strict"] and bound == Fraction(root_row["total"]) < 1
    finite = read_json(REFERENCE / "16k-finite-geometry.json")
    assert finite["checker_sha256"] == digest(SOURCE / "check-root-balance-physical.py")
    assert finite["hosted_receipt_sha256"] == digest(REFERENCE / "16k-root-balance.json")
    assert finite["physical_rosters"] == 144 and finite["deeper_cylinders_checked"] == 1516340
    assert Fraction(finite["strict_total"]) == bound
    targets = baseline["64k"]["results"]
    first = {13, 17} | set(targets["T1_S7_two_clusters"]["balanced_primes_ge19"])
    third = {11} | set(targets["T3_three_prime_11_23_29"]["balanced_primes_ge19"])
    assert first & third == {23, 29}
    assert set(root_row["balanced_axes"]) == {11, 13, 17}
    assert not (first & third & set(root_row["balanced_axes"]))
    print(f"16k three-axis balance bound {bound}. The three required prime sets have empty intersection.")
    for prime, row in baseline["32k"]["results"].items():
        assert prime in ("23", "29", "31")
        assert row["all_killed"] and row["killed_profiles_of_81"] == 81
        assert row["killed_triples_of_27"] == row["mono_checks"] == 27
        assert 0 < Fraction(row["worst_eff_exact"]) < 1
        print(f"32k through {prime} exact gap {1 - Fraction(row['worst_eff_exact'])}")
    assert set(baseline["32k"]["results"]) == {"23", "29", "31"}
    print("Both 64k runs agree in every mathematical result field.")
    return baseline


def replay(job, expected, save):
    with TemporaryDirectory() as temp:
        driver, _ = configure_driver(job, temp)
        driver.main()
        actual = read_json(Path(temp) / JOBS[job][2])
        for name in ("prefix", "limit", "script_sha256", "results"):
            assert actual[name] == expected[name], f"{job}: {name}"
        if save is not None:
            save.mkdir(parents=True, exist_ok=True)
            with (save / (job + "-replay.json")).open("x", encoding="utf-8") as out:
                json.dump(actual, out, indent=2)
                out.write("\n")
        print(f"Full {job} replay agrees with the archived receipt.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all arithmetic assertions are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", choices=("32k", "64k", "all"))
    parser.add_argument("--save", type=Path, help="write fresh receipts into this directory")
    args = parser.parse_args()
    if args.save is not None and args.run is None:
        parser.error("--save requires --run")
    expected = audit()
    if args.run is not None:
        for job in (JOBS if args.run == "all" else (args.run,)):
            replay(job, expected[job], args.save)


if __name__ == "__main__":
    main()
