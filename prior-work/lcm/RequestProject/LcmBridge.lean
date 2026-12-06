module

public import RequestProject.CappedM5Trunc

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

/-- The accepted L2 monotonicity theorem, with no tail assumption. -/
theorem stage_mono_height (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    {H H' q : ℕ} (hHH : H ≤ H') (hq : 3 ≤ q) (hh : 1 ≤ h q) :
    capStageBound h δ H q ≤ capStageBound h δ H' q :=
  M5C.capStageBound_mono_H h δ hδ hHH q hq hh

/-- Once the truncation reaches all processed caps, every function of the capped count
has exactly the same expectation at every larger truncation. -/
theorem expect_stable (h : ℕ → ℕ) (δ : ℕ → ℝ) {H H' q : ℕ}
    (hHH : H ≤ H') (hcap : ∀ p ∈ capProcessed h q, h p ≤ H) (g : ℕ → ℝ) :
    capHeightExpect h δ H' q (fun K => g (capCount h q K)) =
      capHeightExpect h δ H q (fun K => g (capCount h q K)) := by
  rw [M5C.heightExpect_eq, M5C.heightExpect_eq,
    ← M5.pexp_trunc (fun p => capConstC h δ p) hHH]
  apply Ex.pexp_congr
  intro K _ _
  congr 1
  unfold capCount
  apply prod_congr rfl
  intro p hp
  rw [min_assoc, min_eq_right (hcap p hp)]

/-- Exact stabilization of the accepted stage bound. No schedule hypothesis is needed
for this identity; positivity is only needed for monotonicity. -/
theorem stage_stable (h : ℕ → ℕ) (δ : ℕ → ℝ) {H H' q : ℕ}
    (hHH : H ≤ H') (hcap : ∀ p ∈ capProcessed h q, h p ≤ H) :
    capStageBound h δ H' q = capStageBound h δ H q := by
  unfold capStageBound
  rw [expect_stable h δ hHH hcap (fun n => max 0 ((n : ℝ) - 1 - δ q * capD h q))]

/-- Every truncation is bounded by any height reaching all processed caps. -/
theorem stage_le_stable (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (H B q : ℕ) (hq : 3 ≤ q) (hh : 1 ≤ h q)
    (hcap : ∀ p ∈ capProcessed h q, h p ≤ B) :
    capStageBound h δ H q ≤ capStageBound h δ B q := by
  calc
    _ ≤ capStageBound h δ (max H B) q :=
      stage_mono_height h δ hδ (le_max_left _ _) hq hh
    _ = _ := stage_stable h δ (le_max_right _ _) hcap

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.stage_mono_height
#print axioms SchroederCovering.Capped.Lcm.expect_stable
#print axioms SchroederCovering.Capped.Lcm.stage_stable
#print axioms SchroederCovering.Capped.Lcm.stage_le_stable
