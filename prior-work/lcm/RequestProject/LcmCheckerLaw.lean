module

public import RequestProject.LcmChecker
public import RequestProject.LcmPrime

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

theorem dDen_pos {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) : 0 < dDen p e := by
  have hpow : 1 < p ^ e := Nat.one_lt_pow (by omega) (by omega)
  unfold dDen
  omega

theorem dDen_cast {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    (dDen p e : ℝ) = (p : ℝ) ^ e - 1 := by
  have hpow : 1 ≤ p ^ e := by have := dDen_pos hp he; unfold dDen at this; omega
  simp [dDen, Nat.cast_sub hpow]

theorem dNum_cast {p e : ℕ} (hp : 3 ≤ p) :
    (dNum p e : ℝ) = (p : ℝ) ^ e * ((p : ℝ) - 2) + 1 := by
  simp [dNum, Nat.cast_sub (show 2 ≤ p by omega)]

theorem capD_integer (h : ℕ → ℕ) {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e) :
    capD h p = (dNum p e : ℝ) / dDen p e := by
  rw [capD_eq h hp (by omega), hpe, dNum_cast hp, dDen_cast hp he]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpow : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e hp0
  field_simp

theorem capBase_integer (h : ℕ → ℕ) {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e) :
    capBase h p = (p : ℝ) ^ e * ((p : ℝ) - 1) / dNum p e := by
  rw [capBase_eq h hp, hpe, dNum_cast hp]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  field_simp

theorem lawDen_pos {p e t : ℕ} (ht : t * dDen p e < dNum p e) : 0 < lawDen p e t := by
  unfold lawDen
  omega

theorem lawDen_cast {p e t : ℕ} (ht : t * dDen p e < dNum p e) :
    (lawDen p e t : ℝ) = (dNum p e : ℝ) - t * dDen p e := by
  simp [lawDen, Nat.cast_sub ht.le]

theorem threshold_valid (h : ℕ → ℕ) {p e t : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e)
    (hpe : h p = e) (ht : t * dDen p e < dNum p e) :
    0 ≤ (t : ℝ) / capD h p ∧ (t : ℝ) / capD h p < 1 := by
  have hdd : (0 : ℝ) < dDen p e := by exact_mod_cast dDen_pos hp he
  have hd := capD_pos h hp (by omega)
  constructor
  · positivity
  · rw [div_lt_one hd, capD_integer h hp he hpe, lt_div_iff₀ hdd]
    exact_mod_cast ht

theorem capConstC_integer (h : ℕ → ℕ) (δ : ℕ → ℝ) {p e t : ℕ}
    (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) :
    capConstC h δ p = (p : ℝ) ^ e * ((p : ℝ) - 1) / lawDen p e t := by
  have hdn : (0 : ℝ) < dNum p e := by exact_mod_cast (show 0 < dNum p e by omega)
  have hdd : (0 : ℝ) < dDen p e := by exact_mod_cast dDen_pos hp he
  unfold capConstC
  rw [hδp, capBase_integer h hp he hpe, capD_integer h hp he hpe, lawDen_cast ht]
  field_simp

theorem tailNum_antitone {p e t a b : ℕ} (hp : 1 ≤ p) (hab : a ≤ b) :
    tailNum p e t b ≤ tailNum p e t a := by
  unfold tailNum
  by_cases ha : a = 0
  · simp only [ha, ite_true]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ite_false]
    exact min_le_min_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by omega)))

theorem survival_integer (h : ℕ → ℕ) (δ : ℕ → ℝ) {p e t a : ℕ}
    (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) (ha : a ≤ e) :
    heightSurvival (capConstC h δ p) p a = (tailNum p e t a : ℝ) / lawDen p e t := by
  have hA : (0 : ℝ) < lawDen p e t := by exact_mod_cast lawDen_pos ht
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  by_cases ha0 : a = 0
  · subst ha0
    have hvalid := threshold_valid h hp he hpe ht
    have hC : 1 ≤ capConstC h δ p := by
      unfold capConstC
      rw [hδp, le_div_iff₀ (by linarith)]
      have := one_le_capBase h hp
      linarith
    rw [M3.heightSurvival_zero hC]
    simp [tailNum, ne_of_gt hA]
  · unfold heightSurvival
    rw [capConstC_integer h δ hp he hpe ht hδp]
    have hpow : (p : ℝ) ^ (e - a) * (p : ℝ) ^ a = (p : ℝ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    have hfrac : (p : ℝ) ^ e * ((p : ℝ) - 1) / lawDen p e t / (p : ℝ) ^ a =
        ((p : ℝ) ^ (e - a) * ((p : ℝ) - 1)) / lawDen p e t := by
      field_simp
      nlinarith [hpow]
    rw [hfrac]
    conv_lhs => lhs; rw [← div_self (ne_of_gt hA)]
    rw [min_div_div_right hA.le]
    congr 1
    simp [tailNum, ha0, Nat.cast_min, Nat.cast_sub (show 1 ≤ p by omega)]

/-- The executable integer law is exactly the accepted finite-height law. -/
theorem masses_real (h : ℕ → ℕ) (δ : ℕ → ℝ) {p e t : ℕ}
    (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) :
    (masses p e t).map (fun n : ℕ => (n : ℝ) / lawDen p e t) =
      (List.range (e + 1)).map (truncHeightMass (capConstC h δ p) p e) := by
  unfold masses
  rw [List.map_append, List.map_map, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro a ha
    have hae : a < e := List.mem_range.1 ha
    simp only [Function.comp_apply, truncHeightMass, if_pos hae]
    rw [Nat.cast_sub (tailNum_antitone (show 1 ≤ p by omega) (Nat.le_succ a)),
      sub_div, ← survival_integer h δ hp he hpe ht hδp hae.le,
      ← survival_integer h δ hp he hpe ht hδp (by omega)]
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [← survival_integer h δ hp he hpe ht hδp le_rfl]
    simp [truncHeightMass]

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.dDen_pos
#print axioms SchroederCovering.Capped.Lcm.Checker.dDen_cast
#print axioms SchroederCovering.Capped.Lcm.Checker.dNum_cast
#print axioms SchroederCovering.Capped.Lcm.Checker.capD_integer
#print axioms SchroederCovering.Capped.Lcm.Checker.capBase_integer
#print axioms SchroederCovering.Capped.Lcm.Checker.lawDen_pos
#print axioms SchroederCovering.Capped.Lcm.Checker.lawDen_cast
#print axioms SchroederCovering.Capped.Lcm.Checker.threshold_valid
#print axioms SchroederCovering.Capped.Lcm.Checker.capConstC_integer
#print axioms SchroederCovering.Capped.Lcm.Checker.tailNum_antitone
#print axioms SchroederCovering.Capped.Lcm.Checker.survival_integer
#print axioms SchroederCovering.Capped.Lcm.Checker.masses_real
