module

public import RequestProject.M5GenProof

/-!
# Stage 6 instance constants (internal helper lemmas)

`ℓ < log B` and rational upper bounds for the exact `tailMultiplier B ℓ 0` at the two reduced
instances T2 (`B = 10000`, `ℓ = 8`) and T3 (`B = 20000`, `ℓ = 9`). Proved by `norm_num` on the
exact definition; no numerical premise.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

lemma eight_lt_log_10000 : (8 : ℝ) < Real.log ((10000 : ℕ) : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h3 := Real.exp_one_lt_three
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 8 < 3 ^ 8 := by gcongr
    _ ≤ _ := by norm_num

lemma nine_lt_log_20000 : (9 : ℝ) < Real.log ((20000 : ℕ) : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h3 := Real.exp_one_lt_three
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 9 < 3 ^ 9 := by gcongr
    _ ≤ _ := by norm_num

lemma tailMultiplier_T2_le : tailMultiplier 10000 8 0 ≤ 53596 / 10 ^ 13 := by
  simp only [tailMultiplier, ratioCorr, tailP3, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.descFactorial]
  norm_num

lemma tailMultiplier_T3_le : tailMultiplier 20000 9 0 ≤ 1015592 / 10 ^ 15 := by
  simp only [tailMultiplier, ratioCorr, tailP3, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.descFactorial]
  norm_num

/-- Closing inequality from a rational bound on the tail multiplier. -/
lemma close_of_le {B : ℕ} {ℓ : ℝ} {τ : ℝ} (acc M3 : ℕ) (hτ : tailMultiplier B ℓ 0 ≤ τ)
    (h : (acc : ℝ) / S + (M3 : ℝ) / S * τ < 1) :
    (acc : ℝ) / S + (M3 : ℝ) / S * tailMultiplier B ℓ 0 < 1 := by
  have hM0 : (0 : ℝ) ≤ (M3 : ℝ) / S := div_nonneg (Nat.cast_nonneg _) S_pos.le
  have := mul_le_mul_of_nonneg_left hτ hM0
  linarith

end M5

end SchroederCovering
