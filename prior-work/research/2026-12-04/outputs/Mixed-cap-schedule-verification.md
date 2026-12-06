# Frozen saturated mixed-cylinder cap

The arithmetic theorem uses the original saturation schedule. For each exterior prime $p$ and depth $e$, it takes the local bound $c(p,e)=1/[pS_p(1-δ_p)p^{e-1}]$, where $S_p=1-a_p/p-b_p/[p(p-1)]$. Lean proves that $S_p$ is positive and $0 ≤ δ_p < 1$. Every first-depth bound is at most $4/15$, and at every prime other than 5 it is at most $3/14$. Adding an exponent or another prime factor can only decrease the product. Thus every product for a mixed exterior cofactor coprime to 6 is at most $2/35$, with equality at $d=35$. [Lean arithmetic source](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedCapSchedule.lean)

The kernel enumerates the scheduled head through 151. For $p>151$, it uses $16·\lfloor\log_2 p\rfloor≤p$ and $S_p≥1−1/16−1/(151·150)$ to give $c(p,1)<3/p$. For $p>60{,}000$, it additionally proves the source's stronger frozen tail bound $c(p,1)<11999800/395597406489$, using $100·\lfloor\log_2 p\rfloor≤p$ and $δ_p=89/200$ there. The proof of each logarithmic growth inequality is by induction from its own finite starting exponent.

## How the arithmetic fits the physical charge

The preserved [exception-count theorem](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedException.lean:294) already proves that a uniform cap on actual discarded mixed cylinders gives the same bound on their averaged union mass. To obtain the needed source hypothesis for the physical exterior law, use the following facts for each live fibre.

1. Partition the LCM exterior coordinate into its prime-power CRT coordinates. An actual discarded phase is the intersection of its congruences at the primes dividing its cofactor, with depth equal to the cofactor exponent at that prime.
2. Construct the same normalized law used for the retained and discarded parts of the covering inequality. At each prime, each history with positive mass must give conditional depth-$e$ cylinder mass at most $c(p,e)$ after conditioning away retained pure phases and applying the paper's distortion.
3. Multiply the local bounds by iterating the conditional inequality on the actual cylinder intersection, using zero contribution on zero-mass histories. The resulting same-law product is exactly the one bounded by this arithmetic file.

Follow-up Lean modules supply the signed coordinate intersections, finite disintegration, and transport from the actual CRT prefix cells to the averaged exceptional charge. The remaining step is constructing the specific distorted law and proving the history-cell inequalities in step 2 for its final marginals. [Physical history cap verification](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/Physical-history-caps-verification.md) · [CRT history transport verification](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/CRT-history-transport-verification.md)

## Replay and independent finite scan

Run from the session workspace `C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system`. The [Lean verifier](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/verify-mixed-cap-schedule.ps1) invokes native Windows Lean 4.34.0 with `--trust=0`, exit 0. All seven printed results use exactly `[propext, Classical.choice, Quot.sound]`.

| Artifact or command | SHA-256 |
| --- | --- |
| [Arithmetic source](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/MixedCapSchedule.lean) | `04e3cfe1f27c422492831825f2412ac957af46480bcb346df24981e679eae82c` |
| `pwsh -NoProfile -File work/verify-mixed-cap-schedule.ps1` | `d917932cc4c44f8f232166aa0b347230158d02fee25113a3b1c65c43f0dd91c3` |
| [Lean transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/mixed-cap-schedule-lean.log) | `df6eb59228cfe104df0ce09dae226f1b7223b1906ec1d068b580a9082cb4e2f7` |
| [Frozen schedule](C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/schedule_and_caps.py) | `dd0040d6d50bda443b94b408c1f9d0d2367cb0f2ab43eb4aac6c0226861a3830` |
| [Independent finite scan source](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-mixed-cap-schedule.py) | `d4649e7f1cf8a70654c4a14eb083bb5c0ddf430ef2e4caebcb612f56a8d73c97` |
| [Exact rational parameter table](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/mixed-cap-schedule-rational.csv) | `e2b414b6ff34115510ccb6b5f482e181f1529d488010c804576467a56f3db108` |
| [Finite scan transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/mixed-cap-schedule-finite.log) | `070348a0402121c5a0ef6a162dd1668a02423dedfb2b308ed2349d0c21bc3931` |
| [Focused prior-art receipt](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/mixed-cap-schedule-prior-art.txt) | `ede983317cca6e7a817efaf41e7a256d6d66002cca48816a99eb6b6e32f1db3c` |

The command `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-mixed-cap-schedule.py` exited 0. The independently implemented primality and rational calculation agree with the frozen file for all 6,055 exterior primes through 60,000. The test also checks five primes beyond the cutoff, first and higher exponents, and prime-power rejection. The prior-art command `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 C:/Users/researcher/code/ProofLoop-V3/tools/recall.py --brief --prior-art 'saturated conditional cylinder cap schedule finite 60000 mixed cofactor 2/35 analytic tail Lean'` exited 0. It identified adjacent cylinder frameworks. The pinned December 3 packet supplies the frozen arithmetic schedule and the numerical comparison; the native module supplies the all-height proof for that schedule.

Cross-family review of the new arithmetic declarations is pending. The mixed-repeat candidate and Erdős #7 retain their evidence grades.

