module
public import Flights.FD121T3.CappedM5Inv
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5
lemma truncMass_nonneg (prof : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H : ℕ) (q : ℕ) :
    ∀ p ∈ capProcessed prof q, ∀ a,
      0 ≤ (fun p a => truncHeightMass (capConstC prof δ p) p H a) p a := by
  intro p hp a
  have h3 := (mem_filter.1 hp).2.2.1
  exact M3.truncHeightMass_nonneg (by linarith [capConst_ge_one prof δ hδ p h3]) (by omega) _ _

/-- Increasing functionals of the heights are nondecreasing in the truncation. -/
lemma capHeightExpect_mono_H (prof : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) {H H' : ℕ}
    (hHH : H ≤ H') (q : ℕ) (g : (ℕ → ℕ) → ℝ)
    (hg : ∀ K K' : ℕ → ℕ, (∀ p, K p ≤ K' p) → g K ≤ g K') :
    capHeightExpect prof δ H q g ≤ capHeightExpect prof δ H' q g := by
  rw [heightExpect_eq, heightExpect_eq,
    ← pexp_trunc (fun p => capConstC prof δ p) hHH]
  exact Ex.pexp_mono _ _ _ (truncMass_nonneg prof δ hδ H' q) fun K => hg _ _ fun p => min_le_left _ _

lemma capStageBound_mono_H (prof : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) {H H' : ℕ}
    (hHH : H ≤ H') (q : ℕ) (hq : 3 ≤ q) (hh : 1 ≤ prof q) :
    capStageBound prof δ H q ≤ capStageBound prof δ H' q := by
  unfold capStageBound
  have hd := capD_pos prof hq hh
  have := hδ q
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by linarith) (by linarith))
  refine capHeightExpect_mono_H prof δ hδ hHH q _ fun K K' hKK => ?_
  have := capCount_mono prof q hKK
  have : (capCount prof q K : ℝ) ≤ capCount prof q K' := by exact_mod_cast this
  exact max_le_max le_rfl (by linarith)

lemma capIncomingCubic_mono_H (prof : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) {H H' : ℕ}
    (hHH : H ≤ H') (B : ℕ) :
    capIncomingCubic prof δ H B ≤ capIncomingCubic prof δ H' B := by
  unfold capIncomingCubic
  refine capHeightExpect_mono_H prof δ hδ hHH _ _ fun K K' hKK => ?_
  have := capCount_mono prof (B + 1) hKK
  have : (capCount prof (B + 1) K : ℝ) ≤ capCount prof (B + 1) K' := by exact_mod_cast this
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 3

end SchroederCovering.Capped.M5C
