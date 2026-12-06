import CRTFiniteProductDP
import Mathlib.Algebra.Order.Floor.Ring

open scoped BigOperators

namespace CRTScaledRounding

open PhysicalConvex CRTFiniteProductDP

theorem le_scaled_ceiling (x S : ℚ) (hS : 0 < S) :
    x ≤ (⌈S * x⌉ : ℚ) / S :=
  (le_div_iff₀ hS).mpr (by simpa only [mul_comm] using Int.le_ceil (S * x))

/-- One component of a nonnegative propagation stays an upper bound after
accumulating exact kernel weights and rounding once at the original scale. -/
theorem weighted_sum_le_scaled_upper {α : Type*} (s : Finset α)
    (mass weight : α → ℚ) (upper : α → ℕ) (S : ℚ) (hS : 0 < S)
    (hmass : ∀ a ∈ s, mass a ≤ (upper a : ℚ) / S)
    (hweight : ∀ a ∈ s, 0 ≤ weight a) :
    (∑ a ∈ s, mass a * weight a) ≤
      (⌈∑ a ∈ s, (upper a : ℚ) * weight a⌉ : ℚ) / S := by
  calc
    _ ≤ ∑ a ∈ s, ((upper a : ℚ) / S) * weight a :=
      Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right (hmass a ha) (hweight a ha))
    _ = (∑ a ∈ s, (upper a : ℚ) * weight a) / S := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [div_mul_eq_mul_div]
    _ ≤ _ := div_le_div_of_nonneg_right (Int.le_ceil _) hS.le

/-- In the hinge split, rounded-up moments and put payoff increase the bound
when the fixed cutoff term is kept exact. -/
theorem affine_payoff_le_of_upper {a p A P z D : ℚ}
    (ha : a ≤ A) (hp : p ≤ P) (hD : 0 ≤ D) :
    (a - z + p) / D ≤ (A - z + P) / D :=
  div_le_div_of_nonneg_right (add_le_add (sub_le_sub_right ha z) hp) hD

/-- Read the stage hinge from the full first moment, a fixed normalized
subtraction, and a bound for the small-state payoff. -/
theorem stage_hinge_le_of_moment_and_put {α : Type*} [Fintype α]
    (u : α → ℚ) (hu : (∑ a, u a) = 1) (A : α → ℚ)
    {D δ M P : ℚ} (hD : 0 < D)
    (hM : expect u A ≤ M)
    (hP : expect u (fun a => max 0 ((1 + D*δ) - A a)) ≤ P) :
    expect u (fun a => hinge δ ((A a - 1)/D)) ≤ (M - (1+D*δ) + P)/D := by
  have hform : expect u (fun a => hinge δ ((A a - 1)/D)) =
      (expect u A - (1+D*δ) + expect u (fun a => max 0 ((1+D*δ) - A a)))/D := by
    unfold expect
    simp_rw [hinge_product_eq_linear_add_put D δ _ hD, ← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hu, one_mul]
  rw [hform]
  exact affine_payoff_le_of_upper hM hP hD.le

#print axioms weighted_sum_le_scaled_upper
#print axioms affine_payoff_le_of_upper
#print axioms stage_hinge_le_of_moment_and_put

end CRTScaledRounding
