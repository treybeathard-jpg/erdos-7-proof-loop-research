module
public import Flights.FD121T3.TQ024UProduct
public import Flights.FD121T3.TQ024UIntegerTail20
public import Flights.FD121T3.CappedAssembly
public import Flights.FD121T3.Tau3HeadMoment
@[expose] public section
namespace SchroederCovering.Tau3
open Finset Capped Capped.M5C M5 M4 TQ024U

/-- A stage bound using only proved Chebyshev estimates. -/
theorem cap_stage_tail_unconditional (h : ℕ → ℕ) (hh : CapOneFromFive h)
    (δ : ℕ → ℝ) (B : ℕ) (M : ℝ) (hδv : ValidSchedule δ)
    (hB : 286 ≤ B) (hBfix : B = 600000) (hδB : ∀ p, B < p → δ p = 1 / 2)
    (hM : ∀ H, capIncomingCubic h δ H B ≤ M) (H q : ℕ) (hq : q.Prime) (hBq : B < q) :
    capStageBound h δ H q ≤ 32 / 27 * M * 3 * ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 *
      ((Real.log q / Real.log B) ^ 20 / (q : ℝ) ^ 3) := by
  have hBr : (286 : ℝ) ≤ B := by exact_mod_cast hB
  have hqr : (B : ℝ) < q := by exact_mod_cast hBq
  have hq3 : 5 ≤ q := by omega
  have h1 := cappedTailStageBound h δ H q hq hq3 (by rw [hh q (by omega)]) hδv (hδB q hBq)
  rw [capCubic_split h δ H B q hBq] at h1
  have hI0 : 0 ≤ capIncomingCubic h δ H B :=
    capHeightExpect_nonneg h δ hδv H (B + 1) _ (fun K => by positivity)
  have hM0 : 0 ≤ M := le_trans hI0 (hM H)
  -- product of cubic factors
  have hP0 : 0 ≤ ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p :=
    prod_nonneg fun p hp => capCubicFactor_nonneg h δ hδv H p (by
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp; omega)
  have hP1 : ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p ≤
      (∏ p ∈ capTailSet h B q, ((p : ℝ) / ((p : ℝ) - 1))) ^ 14 := by
    rw [← prod_pow]
    refine Finset.prod_le_prod (fun p hp => capCubicFactor_nonneg h δ hδv H p (by
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp; omega)) fun p hp => ?_
    simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp
    exact capCubicFactor_le h hh δ H p hp.1.2.1 (by omega) (hδB p hp.2)
  have hsub : ∏ p ∈ capTailSet h B q, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      tailPrimeProduct B q := by
    unfold tailPrimeProduct
    apply prod_le_prod_of_subset_one_le
    · intro p hp
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp
      simp only [mem_filter, mem_range]
      exact ⟨by omega, hp.1.2.1, hp.2⟩
    · intro p hp
      simp only [mem_filter, mem_range] at hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
      rw [le_div_iff₀ (by linarith)]; linarith
  have hPt0 : 0 ≤ ∏ p ∈ capTailSet h B q, ((p : ℝ) / ((p : ℝ) - 1)) :=
    prod_nonneg fun p hp => by
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.2.2.1
      apply div_nonneg <;> linarith
  have hprod : ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p ≤
      3 * (Real.log q / Real.log B) ^ 20 := by
    refine le_trans hP1 (le_trans (pow_le_pow_left₀ hPt0 hsub 14) ?_)
    subst B
    exact tailPrimeProduct_pow_le q (by omega)
  have hEN : capIncomingCubic h δ H B * ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p ≤
      M * (3 * (Real.log q / Real.log B) ^ 20) :=
    mul_le_mul (hM H) hprod hP0 hM0
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hB2 : (0 : ℝ) < (B : ℝ) - 2 := by linarith
  have hqq : 1 / ((q : ℝ) - 2) ^ 3 ≤ ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 / (q : ℝ) ^ 3 := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hineq : (B : ℝ) - 2 ≤ ((q : ℝ) - 2) * (B / q) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have : ((B : ℝ) - 2) * q ≤ ((q : ℝ) - 2) * B := by nlinarith
    calc ((B : ℝ) - 2) ^ 3 * (q : ℝ) ^ 3 = (((B : ℝ) - 2) * q) ^ 3 := by ring
      _ ≤ (((q : ℝ) - 2) * B) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = (B : ℝ) ^ 3 * ((q : ℝ) - 2) ^ 3 := by ring
  calc capStageBound h δ H q
      ≤ 32 / 27 * (capIncomingCubic h δ H B * ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p) /
          ((q : ℝ) - 2) ^ 3 := h1
    _ ≤ 32 / 27 * (M * (3 * (Real.log q / Real.log B) ^ 20)) / ((q : ℝ) - 2) ^ 3 := by
        gcongr
    _ = 32 / 27 * M * 3 * (Real.log q / Real.log B) ^ 20 *
          (1 / ((q : ℝ) - 2) ^ 3) := by ring
    _ ≤ 32 / 27 * M * 3 * (Real.log q / Real.log B) ^ 20 *
          (((B : ℝ) / ((B : ℝ) - 2)) ^ 3 / (q : ℝ) ^ 3) := by
        gcongr
    _ = _ := by ring

/-- Final multiplier: a product factor 3 and an integer-tail factor 13/6. -/
noncomputable def unconditionalMultiplier : ℝ :=
  32 / 27 * 3 * ((600000 : ℝ) / (600000 - 2)) ^ 3 *
    ((13 / 6) / (600000 : ℝ) ^ 2)

theorem cap_tail_unconditional (h : ℕ → ℕ) (hh : CapOneFromFive h)
    (δ : ℕ → ℝ) (M : ℝ) (hδv : ValidSchedule δ)
    (hδB : ∀ p, 600000 < p → δ p = 1 / 2)
    (hM : ∀ H, capIncomingCubic h δ H 600000 ≤ M) (Q H : ℕ) :
    ∑ q ∈ (capStagePrimes h Q).filter (fun q => 600000 < q), capStageBound h δ H q ≤
      M * unconditionalMultiplier := by
  rw [cap_stage_filter_eq h hh 600000 Q (by norm_num)]
  have hI0 : 0 ≤ capIncomingCubic h δ 0 600000 :=
    capHeightExpect_nonneg h δ hδv 0 (600000 + 1) _ (fun K => by positivity)
  have hM0 : 0 ≤ M := le_trans hI0 (hM 0)
  set K0 : ℝ := 32 / 27 * M * 3 * ((600000 : ℝ) / (600000 - 2)) ^ 3 with hK0
  have hK00 : 0 ≤ K0 := by
    dsimp [K0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) (by norm_num))
      (by norm_num)
  calc ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ 600000 < q), capStageBound h δ H q
      ≤ ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ 600000 < q),
          K0 * ((Real.log q / Real.log (600000 : ℕ)) ^ 20 / (q : ℝ) ^ 3) := by
        refine sum_le_sum fun q hq => ?_
        simp only [mem_filter, mem_range] at hq
        exact cap_stage_tail_unconditional h hh δ 600000 M hδv (by norm_num) rfl hδB
          hM H q hq.2.1 hq.2.2
    _ = K0 * ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ 600000 < q),
          (Real.log q / Real.log (600000 : ℕ)) ^ 20 / (q : ℝ) ^ 3 := by rw [mul_sum]
    _ ≤ K0 * ((13 / 6) / (600000 : ℕ) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (integer_tail_sum20 600000 (by norm_num) thirteen_lt_log_B.le Q) hK00
    _ = M * unconditionalMultiplier := by rw [hK0]; unfold unconditionalMultiplier; norm_num; ring


#print axioms cap_stage_tail_unconditional
#print axioms cap_tail_unconditional
end SchroederCovering.Tau3
