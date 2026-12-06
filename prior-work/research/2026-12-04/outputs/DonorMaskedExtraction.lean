import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DonorMaskedExtraction

private theorem splitAtThreshold (x δ : ℚ) :
    min x δ + max 0 (x - δ) = x := by
  by_cases h : x ≤ δ
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · have hh : δ ≤ x := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hh, max_eq_right (sub_nonneg.mpr hh)]
    ring

/-- The clipped positive hinge and its inverse-density compensation
have load Lipschitz constant beta divided by one minus δ. -/
theorem operatorLipschitz (a b δ beta creditSlope : ℚ)
    (hb : 0 ≤ b) (hδ : δ < 1)
    (hm0 : 0 ≤ creditSlope) (hm : creditSlope ≤ beta * (1 - δ)) :
    beta / (1 - δ) * (max 0 (a + b - δ) - max 0 (a - δ)) +
      creditSlope * ((1 - min (a + b) δ)⁻¹ - (1 - min a δ)⁻¹) ≤
        beta / (1 - δ) * b := by
  let t := min a δ
  let u := min (a + b) δ
  have hbase : 0 < 1 - δ := sub_pos.mpr hδ
  have htδ : t ≤ δ := min_le_right ..
  have huδ : u ≤ δ := min_le_right ..
  have ht : 0 < 1 - t := hbase.trans_le (sub_le_sub_left htδ 1)
  have hu : 0 < 1 - u := hbase.trans_le (sub_le_sub_left huδ 1)
  have htu : t ≤ u := min_le_min (by linarith) le_rfl
  have hgap : 0 ≤ u - t := sub_nonneg.mpr htu
  have hproduct : 0 < (1 - u) * (1 - t) := mul_pos hu ht
  have hbase_sq : 0 < (1 - δ) ^ 2 := pow_pos hbase 2
  have hdenominator : (1 - δ) ^ 2 ≤ (1 - u) * (1 - t) := by
    rw [pow_two]
    exact mul_le_mul (sub_le_sub_left huδ 1) (sub_le_sub_left htδ 1)
      hbase.le hu.le
  have hratio :
      (u - t) / ((1 - u) * (1 - t)) ≤ (u - t) / (1 - δ) ^ 2 := by
    rw [div_le_div_iff₀ hproduct hbase_sq]
    exact mul_le_mul_of_nonneg_left hdenominator hgap
  have hinv :
      (1 - u)⁻¹ - (1 - t)⁻¹ = (u - t) / ((1 - u) * (1 - t)) := by
    field_simp [hu.ne', ht.ne']
    ring
  have hcompensation :
      creditSlope * ((1 - u)⁻¹ - (1 - t)⁻¹) ≤ beta / (1 - δ) * (u - t) := by
    rw [hinv]
    calc
      creditSlope * ((u - t) / ((1 - u) * (1 - t))) ≤
          creditSlope * ((u - t) / (1 - δ) ^ 2) :=
        mul_le_mul_of_nonneg_left hratio hm0
      _ ≤ beta * (1 - δ) * ((u - t) / (1 - δ) ^ 2) :=
        mul_le_mul_of_nonneg_right hm (div_nonneg hgap hbase_sq.le)
      _ = beta / (1 - δ) * (u - t) := by
        field_simp [hbase.ne']
  have hsplit :
      (max 0 (a + b - δ) - max 0 (a - δ)) + (u - t) = b := by
    have h1 := splitAtThreshold a δ
    have h2 := splitAtThreshold (a + b) δ
    change t + max 0 (a - δ) = a at h1
    change u + max 0 (a + b - δ) = a + b at h2
    linarith
  change beta / (1 - δ) * (max 0 (a + b - δ) - max 0 (a - δ)) +
      creditSlope * ((1 - u)⁻¹ - (1 - t)⁻¹) ≤ beta / (1 - δ) * b
  calc
    _ ≤ beta / (1 - δ) * (max 0 (a + b - δ) - max 0 (a - δ)) +
          beta / (1 - δ) * (u - t) := add_le_add_right hcompensation _
    _ = beta / (1 - δ) * b := by rw [← mul_add, hsplit]

theorem extensionArithmetic :
    (893984907733871154740977 / 893750000000000000000000 : ℚ)
      - (12 / 605) * (59647229741830931534947196539953 / 3637616732750000000000000000000000)
      = 550155197559784361983883876873639591 / 550189530828437500000000000000000000 ∧
    (550155197559784361983883876873639591 / 550189530828437500000000000000000000 : ℚ) < 1 := by
  constructor <;> norm_num

#print axioms operatorLipschitz
#print axioms extensionArithmetic

end DonorMaskedExtraction
