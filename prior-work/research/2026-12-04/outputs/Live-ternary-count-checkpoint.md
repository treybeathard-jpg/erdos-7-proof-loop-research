# Live ternary count checkpoint

**Superseded on December 4, 2026 after the campaign resumed.** The native Lean 4.34.0 replay now exits 0 with the allowlisted axioms for the live count and nonemptiness. The [final live and retention verification](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/Live-ternary-and-retention-verification.md) records the successful source hashes and commands. The failed replay and draft hashes below are preserved for historical traceability.

Paused at the user's sequencing boundary. The finite control passed. The Lean draft is pending, and no theorem from this module is currently eligible as a premise.

The [draft](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/LiveTernaryCount.lean:46) targets `(3^h+1)/2 ≤ live.card` for finite pairwise distinct numerical moduli greater than one, with the same `Row.ofCongruence`, LCM and live predicate as the previously verified CRT module. Its proof uses a class count of `3^(h-i)` for depth `i ≤ h`, an injective map from pure rows to the positive depths, and the identity `2 · Σ_{k<h} 3^k + 1 = 3^h`. The draft includes a nonemptiness corollary. Once the compilation succeeds, apply `lcm_liveFibres_nonempty` and `mem_liveFibres` to instantiate the averaging domain of `lcm_averaged_cover_load`.

The last native run of `pwsh -NoProfile -File work/verify-live-ternary.ps1` exited 1. It rebuilt the previously verified CRT dependency successfully. The follow-up file stopped at line 46 with unknown constant `Fin.map_valEmbedding_univ`. The Mathlib source defines this theorem in `Mathlib.Data.Fintype.Fin`, which the follow-up file has yet to import explicitly. Try that import when research resumes and recheck the equality between the mapped filter and the filtered interval. The current `#print axioms` lines for the follow-up contain `sorryAx` from the elaboration error. Require exit 0 and the allowlisted axiom dependencies before relying on the draft.

| Artifact | SHA-256 |
| --- | --- |
| [Lean draft](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/LiveTernaryCount.lean) | `96dacb2fd9750e566da29cf6cd87fde3a83fde8880595e8fab25bfd08c979edf` |
| [Native replay script](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/verify-live-ternary.ps1) | `5cf13006b293b52a1b3a9e35728abfa4a800eb1a27900a2bba067f9bdb5ab347` |
| [Python control](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/check-live-ternary-count.py) | `8657b838e56df9f90f0a5865d05c4cbf8414061a42ee81189ab0b42965f2eab2` |
| [Finite transcript](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/live-ternary-finite.log) | `4386a4b3d774e975e1c9d140b8c3478fa42f3775dffb094683d9b99844f8c9c0` |
| [Prior-art recall](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/work/live-ternary-prior-art.txt) | `e1bb8d5a323102e528d59c3378f2265011af636374aef956b193ad713e3a1035` |

The Python command was `C:/Users/researcher/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/python.exe -B -I -X utf8 work/check-live-ternary-count.py`, exit 0. All 1,165 signed phase and absence patterns at heights zero through three passed. Disjoint exclusions attain the lower count at every tested height from zero through eight. Controls include height zero, no pure rows, skipped depths, nested exclusions, repeated moduli and modulus one. Focused recall and nearby Lean modules identified the reusable Mathlib congruence count, plus different application-specific anchor budget formalizations. The [proof plan](C:/Users/researcher/Documents/Codex/2026-12-04/decide-the-best-host-operating-system/outputs/Live-ternary-count-plan.md) retains the exact intended scope.

