# Ten fresh primes in the X81 repair model

**Private computational result, 5 December 2026.** All 76,050 normalized configurations in the X81 strip model admit the required strict bound. The previous finite calculation left four exceptions. Tracking the actual removed modulus-77 point and allowing different weights on residue classes modulo 27 clears all sixteen geometric configurations inside those four exceptions.

The proposed covering statement concerns Krishiv Thakuria's eleven-row first-5 X81 core. The old period is 6,237. Repairs may use one class per numerical modulus, with the old factor dividing 6,237 and the remaining factor supported on genuinely new primes. The new primes can occur to arbitrary finite powers. The argument allows up to ten new primes under the existing covering-to-strip and support-avoidance reductions. Extra powers of 5, deeper old prime powers, and other cores require their own argument. [Public description of the core](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1358600)

## Arithmetic and physical replay

| Quantity | Exact finding |
|---|---|
| Largest certified ratio in 76,046 previously cleared configurations | 6070/2141 |
| Largest certified ratio among the four refined configurations | 1914315/675704 |
| Positive margin between the ten-prime cutoff and the global bound | 14123529234040/123170501779567467 |
| Smallest of the 2,048 subset values for 13, 17, 19, 23, 29, 31, 37, 41, 43, 47 | 2824705846808/49738147648964775 |
| Literal residue-set check of the four exceptions | 648 period representatives, each on 6,237 sites, representing 479,001,600 normalized label assignments |

An optimizer proposed weights. Integer arithmetic recomputed the bound for each certificate. The original catalogue replay recovered exactly the same four misses. A separate verifier transported the weights to literal residue classes and checked all nineteen nonunit divisors. The hosted and Windows solvers returned identical certificates on all 26 submitted models, including strict and obstruction controls. The public phase-grid control independently agreed across platforms on all 6,237 pairs of phases.

The next mathematical review should trace an arbitrary admissible covering through the normalization, the choice of surviving strips, and the product avoidance argument. That review is distinct from replaying the finite tables. The prior-art search found related methods and different repair problems. Priority for the precise statement remains unestablished.

## Replay files

- The coefficient and case ledgers are [inputs.json](inputs.json) and [manifest.json](manifest.json). The exact native certificates are in [native.json](native.json).
- [reconcile.py](reconcile.py) replays the previous catalogue, all private certificates and the sign table. Its result is [closure.json](closure.json).
- [physical_verify.py](../x81-77-refinement/physical_verify.py) checks literal period representatives. Its output is [physical_verify.json](../x81-77-refinement/physical_verify.json).
- [replay_colab.py](replay_colab.py) verifies the authorized hosted results locally. Its output is [colab-replay.json](colab-replay.json).
- [Solution.lean](Solution.lean) states the sixteen integer coefficient checks at 6070/2141 and the complete eleven-coordinate subset-sign calculation.
- The pinned Linux guest accepted `X81TenStrip.x81_ten_strip_witnesses` with exit code 0. The [binding](guest-receipt.binding.json) matches the submitted files and the [receipt](guest-receipt.json), SHA-256 `aac5c5fc424a3a0fbadf26db8ba6158e2004d42d68a152b09ffeee3856cc06bf`. The native command was `python -B -I -X utf8 work/x81-weight-lp/judge.py` from the workspace root.
