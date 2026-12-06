module

public import Flights.FD121T3.M1Proposals

/-!
# Corrected later support declarations (PROPOSALS ONLY, review pending, nothing proved)

These replace or supplement the Stage 1 helper interfaces that review found defective:
* `heightSurvival C p 0 = min 1 C` (mass `1/2` when `C = 1/2`);
* `TailStageBound` false at `q = 1` (no domain);
* `CubicMomentBound` false for arbitrary `C` (for example `p = 5, C = 25, H = 2`);
* `MertensProductUpper`, a generic placeholder, replaced here by both exact Theorem 8 inputs.

The Stage 1 file `Statements.lean` is unchanged, byte for byte. Every claim below is a
`def … : Prop`. The two Rosser–Schoenfeld inequalities are external analytic inputs.
A theorem that takes them as hypotheses stays conditional on them.
-/

@[expose] public section

namespace SchroederCovering

open Finset

/-! ## Height law with survival `1` at depth `0` -/

/-- Corrected survival: `P(K ≥ 0) = 1`, and `P(K ≥ a) = min(1, C p^{-a})` for `a ≥ 1`. -/
noncomputable def heightSurvivalV2 (C : ℝ) (p a : ℕ) : ℝ :=
  if a = 0 then 1 else min 1 (C / (p : ℝ) ^ a)

/-- Truncated point masses for `heightSurvivalV2`. The top atom `H` keeps `P(K ≥ H)`. -/
noncomputable def truncHeightMassV2 (C : ℝ) (p H a : ℕ) : ℝ :=
  if a < H then heightSurvivalV2 C p a - heightSurvivalV2 C p (a + 1)
  else if a = H then heightSurvivalV2 C p H else 0

/-- **Proposed.** For `C ≥ 0` and `p ≥ 2`, the truncated V2 masses form a probability vector
on `{0,…,H}`. -/
def HeightLawV2Valid : Prop :=
  ∀ (C : ℝ) (p H : ℕ), 0 ≤ C → 2 ≤ p →
    (∀ a, 0 ≤ truncHeightMassV2 C p H a) ∧
    ∑ a ∈ range (H + 1), truncHeightMassV2 C p H a = 1

/-- **Proposed.** For `C ≥ 1` the corrected survival agrees with the Stage 1 helper. So the
accepted `M3Criterion` is unaffected at the schedules where `capConst ≥ 1` (next declaration). -/
def HeightSurvivalV2AgreesAboveOne : Prop :=
  ∀ (C : ℝ) (p a : ℕ), 1 ≤ C → heightSurvivalV2 C p a = heightSurvival C p a

/-- **Proposed.** For a valid schedule, every odd prime has `C_p = c_p/(1-δ_p) ≥ 1`. -/
def CapConstAtLeastOne (fam : Family) : Prop :=
  ∀ (δ : ℕ → ℝ) (p : ℕ), ValidSchedule δ → p.Prime → 3 ≤ p → 1 ≤ capConst fam δ p

/-! ## Tail-stage comparison with its domain -/

/-- **Proposed (replaces `TailStageBound`).** For a prime `q ≥ 3`, a valid schedule
(nonnegative height masses at every processed prime) and `δ_q = 1/2`:
`b_q ≤ (32/27) E N_q^3 / (q-2)^3`. -/
def TailStageBoundV2 (fam : Family) : Prop :=
  ∀ (δ : ℕ → ℝ) (H q : ℕ), q.Prime → 3 ≤ q → ValidSchedule δ → δ q = 1 / 2 →
    stageBound fam δ H q ≤
      32 / 27 * heightExpect fam δ H q (fun K => (cofactorCount fam q K : ℝ) ^ 3) /
        ((q : ℝ) - 2) ^ 3

/-! ## Cubic moment bound with the tail's actual constant -/

/-- **Proposed (replaces `CubicMomentBound` as a universal claim).** For a free prime
`p ≥ 5` under the `δ_p = 1/2` continuation, the cap constant is `C_p = 2(p-1)/(p-2)`.
For every truncation height `H`: `E(1+K_p)^3 ≤ (p/(p-1))^14`.
Head primes must use their actual schedule thresholds, not this bound. -/
def CubicMomentBoundTail : Prop :=
  ∀ (p H : ℕ), p.Prime → 5 ≤ p →
    CubicMomentBound (2 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) p H

/-! ## Rosser–Schoenfeld (1962) Theorem 8, both inequalities (external analytic inputs)

Source: Illinois J. Math. 6 (1962), printed page 70, equations (3.28)–(3.29). The constant
`C` in the source is Euler's constant, `Real.eulerMascheroniConstant` here. The product runs
over all primes `≤ x`, including `2`. Both inequalities are strict, as in the source. -/

/-- `∏_{p ≤ x, p prime} p/(p-1)`. -/
noncomputable def mertensProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))

/-- **External input (3.28):** `e^γ log x (1 - 1/(2 log² x)) < ∏_{p≤x} p/(p-1)` for `1 < x`. -/
def RosserSchoenfeldThm8Lower : Prop :=
  ∀ x : ℝ, 1 < x →
    Real.exp Real.eulerMascheroniConstant * Real.log x * (1 - 1 / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ SchroederCovering.baseCap._proof_2) * Real.log x ^ 2)) <
      mertensProduct x

/-- **External input (3.29):** `∏_{p≤x} p/(p-1) < e^γ log x (1 + 1/(2 log² x))` for `286 ≤ x`. -/
def RosserSchoenfeldThm8Upper : Prop :=
  ∀ x : ℝ, 286 ≤ x →
    mertensProduct x <
      Real.exp Real.eulerMascheroniConstant * Real.log x * (1 + 1 / (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ SchroederCovering.baseCap._proof_2) * Real.log x ^ 2))

/-- **Proposed bridge (conditional on both Theorem 8 inputs).** For `286 ≤ B ≤ T`:
`∏_{B < p ≤ T} p/(p-1) ≤ (log T / log B) · (2 log² B + 1)/(2 log² B - 1)`. -/
def MertensRatioFromThm8 : Prop :=
  RosserSchoenfeldThm8Lower → RosserSchoenfeldThm8Upper →
    ∀ B T : ℝ, 286 ≤ B → B ≤ T →
      ∏ p ∈ (range (⌊T⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        Real.log T / Real.log B *
          ((2 * Real.log B ^ 2 + 1) / (2 * Real.log B ^ 2 - 1))

end SchroederCovering
