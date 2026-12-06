module

public import RequestProject.M5Run
public import RequestProject.M4M5Proposals

/-!
# PROPOSED generalized primary checker-to-M5 interface (Stage 5) — UNPROVED, review pending

This file contains **one** `def … : Prop` and nothing else. It is not asserted, assumed,
proved, or imported by any other module of the project; it is therefore outside every proof
closure. It is returned for independent statement review before any proof work.

It generalizes the reviewed and accepted `SchroederCovering.M5.m5Close_of_run`
(`RequestProject/M5Final.lean`, SHA256 `c85af1ca…1724e`) from the fixed instance
`B = 10^6, ℓ = 12, πB = 0` to an arbitrary cut-off `B` and real `ℓ`, keeping `πB = 0`.
Every other premise is kept verbatim:

* `hseed` — identical text (all valid schedules with `δ 3 = 0`, `δ 5 = 0`, every `H ≥ Hnum`);
* `hT5`   — identical text;
* `hrun`  — identical except that the end point `1000001` becomes `B + 1`;
* `hfin`  — identical except that the rational constant `23449 / 10 ^ 17` (an upper bound for
  `tailMultiplier 1000000 12 0`) is replaced by the exact real `tailMultiplier B ℓ 0`;
* new side conditions, all of which are premises of the accepted `M5Close` / `M4TailBound`
  or needed by the accepted `runBlocks_sound`: `286 ≤ B`, `5 ≤ ℓ`, `ℓ < log B`, and
  `B + 1 ≤ Bnd` (`Bnd = 1011²`, the range in which the checker's primality test is proved
  correct).

Conclusion: the already accepted `M5Close fam` (unchanged).

Intended instances (buffered targets from the frozen packet): T2 `B = 10000, ℓ = 8`;
T3 `B = 20000, ℓ = 9`; T1 `B = 600000, ℓ = 12`; all with `πB = 0`.

Remarks for the reviewer.
* `hrun` can only hold when `B + 1` is odd, i.e. `B` even (all three intended `B` are even);
  for odd `B` the statement is vacuously true, which is harmless but means it supplies nothing.
* The schedule witness the intended proof would use is
  `δ p = 1/2` for `p > B`, `δ p = Tof bl p / (p - 2)` if `Tof bl p + 3 ≤ p ≤ B`, `0` otherwise.
  It does not appear in the statement because `M5Close` is existential in `δ`.
* No numerical value (head, moment, tail, total) is assumed. The concrete `runBlocks` equality
  and the strict real inequality `hfin` remain obligations for each instance.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

/-- **PROPOSED (unproved) generalized primary interface.** For every family, block list,
seed state `st0`, final state `stF`, cut-off `B` and real `ℓ`: if the seed invariant holds for
every valid schedule vanishing at `3` and `5` and every truncation `H ≥ Hnum`, the block list
gives threshold `0` at `5`, the checker run from the family's first large prime ends exactly at
`B + 1` in state `stF`, `286 ≤ B`, `B + 1 ≤ Bnd`, `5 ≤ ℓ < log B`, and
`stF.acc / S + (stF.M3 / S) · tailMultiplier B ℓ 0 < 1`, then `M5Close fam`. -/
def M5CloseOfRunGen : Prop :=
  ∀ (fam : Family) (bl : List Blk) (st0 stF : St) (B : ℕ) (ℓ : ℝ),
    (∀ δ H, ValidSchedule δ → δ 3 = 0 → δ 5 = 0 → Hnum ≤ H →
      Inv fam δ H (M3.firstBig fam) st0) →
    Tof bl 5 = 0 →
    runBlocks F1010 bl (M3.firstBig fam) st0 = some (B + 1, stF) →
    286 ≤ B → B + 1 ≤ Bnd →
    5 ≤ ℓ → ℓ < Real.log B →
    (stF.acc : ℝ) / S + (stF.M3 : ℝ) / S * tailMultiplier B ℓ 0 < 1 →
    M5Close fam

end M5

end SchroederCovering
