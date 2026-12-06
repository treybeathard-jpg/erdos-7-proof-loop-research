module

public import RequestProject.CappedM5Trunc

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

theorem capS_prime_le (h h' : ℕ → ℕ) {p q : ℕ}
    (hp : 3 ≤ p) (hpq : p ≤ q) (he : h p = h' q) : capS h' q ≤ capS h p := by
  unfold capS
  rw [← he]
  apply sum_le_sum
  intro a _
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpq) a

theorem capBase_prime_le (h h' : ℕ → ℕ) {p q : ℕ}
    (hp : 3 ≤ p) (hpq : p ≤ q) (he : h p = h' q) : capBase h' q ≤ capBase h p := by
  have hs := capS_le_half h hp
  unfold capBase
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith)
    (sub_le_sub_left (capS_prime_le h h' hp hpq he) 1)

theorem capD_eq_inv_sub (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (he : 1 ≤ h p) :
    capD h p = 1 / capS h p - 1 := by
  have hs := capS_pos h (by omega) he
  have hhalf := capS_le_half h hp
  unfold capD capBase
  field_simp
  <;> ring

theorem capD_prime_le (h h' : ℕ → ℕ) {p q : ℕ}
    (hp : 3 ≤ p) (hpq : p ≤ q) (he : h p = h' q) (hpos : 1 ≤ h p) :
    capD h p ≤ capD h' q := by
  rw [capD_eq_inv_sub h hp hpos,
    capD_eq_inv_sub h' (by omega) (by omega)]
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left (by norm_num)
    (capS_pos h' (by omega) (by omega)) (capS_prime_le h h' hp hpq he)

theorem capConstC_prime_le (h h' : ℕ → ℕ) (δ δ' : ℕ → ℝ)
    (hδ : ValidSchedule δ) {p q : ℕ}
    (hp : 3 ≤ p) (hpq : p ≤ q) (he : h p = h' q) (hd : δ p = δ' q) :
    capConstC h' δ' q ≤ capConstC h δ p := by
  unfold capConstC
  rw [← hd]
  apply div_le_div_of_nonneg_right (capBase_prime_le h h' hp hpq he)
  have := hδ p
  linarith

theorem survival_prime_le (h h' : ℕ → ℕ) (δ δ' : ℕ → ℝ)
    (hδ : ValidSchedule δ) (hδ' : ValidSchedule δ') {p q : ℕ}
    (hp : 3 ≤ p) (hpq : p ≤ q) (he : h p = h' q) (hd : δ p = δ' q) (a : ℕ) :
    heightSurvival (capConstC h' δ' q) q a ≤ heightSurvival (capConstC h δ p) p a := by
  unfold heightSurvival
  apply min_le_min_left
  have hC := capConst_ge_one h' δ' hδ' q (by omega)
  calc
    _ ≤ capConstC h' δ' q / (p : ℝ) ^ a :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpq) a)
    _ ≤ _ := div_le_div_of_nonneg_right
      (capConstC_prime_le h h' δ δ' hδ hp hpq he hd) (by positivity)

/-- The stage hinge decreases when its positive denominator parameter increases,
at a fixed valid schedule value. -/
theorem hinge_denominator_le {d d' δ x : ℝ} (hd : 0 < d) (hdd : d ≤ d')
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    max 0 (x - 1 - δ * d') / (d' * (1 - δ)) ≤
      max 0 (x - 1 - δ * d) / (d * (1 - δ)) := by
  calc
    _ ≤ max 0 (x - 1 - δ * d) / (d' * (1 - δ)) := by
      apply div_le_div_of_nonneg_right
      · exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left hdd hδ0) _)
      · exact mul_nonneg (by linarith) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_left (le_max_left _ _)
      (mul_pos hd (by linarith)) (mul_le_mul_of_nonneg_right hdd (by linarith))

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.capS_prime_le
#print axioms SchroederCovering.Capped.Lcm.capBase_prime_le
#print axioms SchroederCovering.Capped.Lcm.capD_eq_inv_sub
#print axioms SchroederCovering.Capped.Lcm.capD_prime_le
#print axioms SchroederCovering.Capped.Lcm.capConstC_prime_le
#print axioms SchroederCovering.Capped.Lcm.survival_prime_le
#print axioms SchroederCovering.Capped.Lcm.hinge_denominator_le
