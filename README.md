# Erdős #7 research archive

Can distinct odd moduli greater than one cover all the integers, using one residue class per modulus? The question remains open. This release gives necessary conditions that any solution must satisfy, reproducible exclusions for specified repair models, and the precise points where several approaches stopped. Start with the [research report](REPORT.md) and the [public problem page](https://lefttosolve.com/p/Erdos7.erdos_7).

## Reproduce the release

The December 6 follow-up for Krishiv gives the [11,720,634-hole lower bound for period 334,639,305, its proof and runnable verifiers](followups/period-334639305/README.md). It also explains how the repeated-cofactor theorem constrains the smooth 5-bearing search.

From the archive root, run these commands with Python 3.11 or newer. The first two use the standard library. The physical X81 replay uses NumPy.

```sh
python -B -I -X utf8 verify_archive.py
python -B -I -X utf8 closing_checks.py
python -B -I -X utf8 repairs/work/x81-77-refinement/physical_verify.py
```

The first command checks the SHA-256 digests of every source in the manifest and replays both closing checks. The physical replay checks four profiles with 162 literal periods each. Its worst ratio is 1914315/675704. The bound 6070/2141 in the report is the larger ratio from combining the refined profiles with the other 76,046 configurations.

Run either ZERO-7K implementation from the archive root. Both commands were replayed from the public distribution; all computed fields matched their respective archived results. Elapsed time varies.

```sh
python -B -I -c "from pathlib import Path; Path('replay-output').mkdir(exist_ok=True)"
python -B -I -X utf8 prime-powers/zero7/blind_arm1_openai_eval.py --schedule prime-powers/zero7/schedule.json --weights prime-powers/zero7/weights_only_zero7k.json --out replay-output/zero7-arm1.json
python -B -I -X utf8 prime-powers/zero7/blind_arm2_gemini_eval.py --schedule prime-powers/zero7/schedule.json --weights prime-powers/zero7/weights_only_zero7k.json --out replay-output/zero7-arm2.json
```

## Evidence by claim

| Claim or experiment | Evidence and limits |
| --- | --- |
| Prime-power disjunctions | [Five-power inputs and verifiers](prime-powers/five), [unrestricted powers of seven](prime-powers/zero7). Written reductions, two arithmetic implementations, frozen rational inputs and original result tables. |
| Shared-prime and squarefree-cofactor results | [Arguments and schedules](graphs), [Lean components](graphs/lean/Flights), [Flight 10 guest receipt extract](graphs/flight10-guest.json). Section 3 of the report distinguishes the reviewed XVII argument, the XVI claim and the unsealed multiplicity proposal. |
| X81 and earlier repairs | [Model, bounds and controls](repairs/work/x81-weight-lp/result-note.md), [literal residue verifier](repairs/work/x81-77-refinement/physical_verify.py), [guest receipt extract](repairs/x81-lean-guest.json), [earlier cores](repairs/earlier). |
| Eleven-prime X81 boundary and the graph-incidence control | [Executable calculation](closing_checks.py), [exact output](closing_checks.json). The tenth-to-eleventh-prime extension fixes the first ten primes and uses the specified X81 model. |
| Older exclusions and donor work | [Earlier research](prior-work/research), [Lean sources](prior-work/lean), [LCM floor project](prior-work/lcm), [original scope notes](prior-work/statements), [same-fibre argument](prior-work/SAME-FIBRE-ARGUMENT.md). Archived Lean projects have their own toolchain pins. |
| Negative experiments | [Search scripts and outputs](screens). Consult the report for failed calibrations, surviving branches and superseded certificates. |

The [source manifest](SOURCE-SHA256.tsv) gives original and distributed byte hashes for each archived file. Some distributed files have portable paths, and the Linux guest receipt extracts omit machine inventory. Each extract gives the original receipt digest and the named Lean declarations it covers. The Git commit also identifies the report, the two replay entry points and their expected output. Historical labels describe the evidence available when the work was done. The frozen statements and the public report give the scope of each result.
