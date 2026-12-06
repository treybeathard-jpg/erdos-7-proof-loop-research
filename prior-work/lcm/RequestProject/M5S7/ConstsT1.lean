module

public import RequestProject.M5S6.Consts

/-!
# Stage 7 instance constants for T1 (internal helper lemmas)

`12 < log 600000` and a rational upper bound for the exact `tailMultiplier 600000 12 0`
(the reduced T1 instance `B = 600000`, `ℓ = 12`, `πB = 0`). Proved by `norm_num` on the exact
definition; no numerical premise.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

lemma twelve_lt_log_600000 : (12 : ℝ) < Real.log ((600000 : ℕ) : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h3 := Real.exp_one_lt_three
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 12 < 3 ^ 12 := by gcongr
    _ ≤ _ := by norm_num

lemma tailMultiplier_T1_le : tailMultiplier 600000 12 0 ≤ 651346 / 10 ^ 18 := by
  simp only [tailMultiplier, ratioCorr, tailP3, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.descFactorial]
  norm_num

end M5

end SchroederCovering
