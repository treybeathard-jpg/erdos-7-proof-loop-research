module
public import Flights.FD121T3.CappedM3Count
public import Flights.FD121T3.M4Proof
public import Flights.FD121T3.M5Height
@[expose] public section
namespace SchroederCovering.Capped
open Finset

lemma capConstC_tail (h : ℕ → ℕ) (hh : CapOneFromFive h) (δ : ℕ → ℝ)
    (p : ℕ) (hp : 5 ≤ p) (hδ : δ p = 1 / 2) :
    capConstC h δ p = 2 * ((p : ℝ) / ((p : ℝ) - 1)) := by
  unfold capConstC
  rw [capBase_of_one h (by omega) (hh p hp) (by omega), hδ]
  ring

theorem cappedCubicMomentBoundTail : CappedCubicMomentBoundTail := by
  intro h hh δ p H hp h5 hδ
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp1 : 1 < (p : ℝ) := by linarith
  have hC1 : 1 ≤ capConstC h δ p := by
    rw [capConstC_tail h hh δ p h5 hδ]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    linarith
  have hCp : capConstC h δ p ≤ p := by
    rw [capConstC_tail h hh δ p h5 hδ, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  rw [hh p h5]
  by_cases hH : 1 ≤ H
  · rw [M5.trunc_push _ _ (fun a => (1 + (a : ℝ)) ^ 3) hH]
    norm_num [Finset.sum_range_succ, M5.mass_zero hC1 hCp (by omega),
      truncHeightMass, M3.heightSurvival_zero hC1, M5.surv_succ hCp (by omega)]
    rw [capConstC_tail h hh δ p h5 hδ]
    convert capOne_tail_cubic (p : ℝ) hp1 using 1 <;> norm_num
  · have hHz : H = 0 := by omega
    subst H
    simp only [Nat.zero_add, sum_range_one, Nat.min_eq_left (by omega : 0 ≤ 1),
      Nat.cast_zero, add_zero, one_pow, mul_one, truncHeightMass, lt_self_iff_false,
      if_false, M3.heightSurvival_zero hC1, if_true]
    have he := one_add_fourteen_div_le (p : ℝ) hp1
    have hx : 0 ≤ 14 / ((p : ℝ) - 1) := by positivity
    linarith

theorem cappedTailStageBound (h : ℕ → ℕ) : CappedTailStageBound h := by
  intro δ H q hq h3 hh hδ hhalf
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
  unfold capStageBound capHeightExpect
  rw [sum_div, mul_sum, sum_div]
  refine sum_le_sum (fun K _ => ?_)
  have hm : 0 ≤ ∏ p : capProcessed h q, truncHeightMass (capConstC h δ p.1) p.1 H (K p) := by
    apply prod_nonneg
    intro p _
    have hp3 := (mem_filter.1 p.2).2.2.1
    exact M3.truncHeightMass_nonneg
      (by linarith [capConst_ge_one h δ hδ p.1 hp3]) (by omega) _ _
  rw [hhalf]
  have ht := tail_hinge_transfer (capD h q) (q : ℝ)
    (capCount h q (fun p => if hp : p ∈ capProcessed h q then (K ⟨p, hp⟩ : ℕ) else 0) : ℝ)
    (by linarith) (sub_two_le_capD h h3 hh) (by exact_mod_cast capCount_pos h q _)
  convert mul_le_mul_of_nonneg_left ht hm using 1 <;> ring

end SchroederCovering.Capped
