import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Erdos7

private theorem positivePart_pair (b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max 0 (b + x) + max 0 (b + y) ≤ max 0 b + max 0 (b + x + y) := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_right hb, max_eq_right (by linarith : 0 ≤ b + x),
      max_eq_right (by linarith : 0 ≤ b + y),
      max_eq_right (by linarith : 0 ≤ b + x + y)]
    linarith
  · rw [max_eq_left (le_of_not_ge hb)]
    by_cases hbx : 0 ≤ b + x <;> by_cases hby : 0 ≤ b + y
    · rw [max_eq_right hbx, max_eq_right hby]
      linarith [le_max_right (0 : ℝ) (b + x + y)]
    · rw [max_eq_right hbx, max_eq_left (le_of_not_ge hby)]
      linarith [le_max_right (0 : ℝ) (b + x + y)]
    · rw [max_eq_left (le_of_not_ge hbx), max_eq_right hby]
      linarith [le_max_right (0 : ℝ) (b + x + y)]
    · rw [max_eq_left (le_of_not_ge hbx), max_eq_left (le_of_not_ge hby)]
      linarith [le_max_left (0 : ℝ) (b + x + y)]

private theorem positivePart_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (b : ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, max 0 (b + x i)) ≤
      ((s.card : ℝ) - 1) * max 0 b + max 0 (b + ∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
      have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
      have hpair := positivePart_pair b (x a) (∑ i ∈ s, x i) hxa hsum
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      rw [← add_assoc b (x a)]
      nlinarith [ih hxs, hpair]

/-- A fixed total budget maximizes the convex hinge sum when pooled in one cell. -/
theorem finite_hinge_pooling {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (B t S : ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (hS : (∑ i ∈ s, x i) ≤ S) :
    (∑ i ∈ s, max 0 (B + x i - t)) ≤
      ((s.card : ℝ) - 1) * max 0 (B - t) + max 0 (B + S - t) := by
  simp_rw [add_sub_right_comm B _ t]
  have hshift : B - t + (∑ i ∈ s, x i) ≤ B - t + S := by linarith
  exact (positivePart_sum s x (B - t) hx).trans
    (add_le_add (le_refl _) (max_le_max_left 0 hshift))

#print axioms finite_hinge_pooling

end Erdos7
