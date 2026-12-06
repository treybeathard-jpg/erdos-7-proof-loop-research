import CRTFiniteProductDP

open scoped BigOperators

namespace CRTStochasticTail

open PhysicalConvex

private theorem telescope_with_cutoff (N i : ℕ) (hi : i ≤ N) (F : ℕ → ℚ) :
    F i = F 0 + ∑ j ∈ Finset.range N, if j < i then F (j + 1) - F j else 0 := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range N).filter (fun j => j < i) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hj => ⟨hj.trans_le hi, hj⟩⟩
  rw [hset, Finset.sum_range_sub]
  ring

/-- Exact finite summation by parts for a monotone test function. Count
variables can be shifted by one before applying this zero-based form. -/
theorem expect_eq_tail_sum {α : Type*} [Fintype α]
    (u : α → ℚ) (hu : ∑ a, u a = 1) (A : α → ℕ) (N : ℕ)
    (hA : ∀ a, A a ≤ N) (F : ℕ → ℚ) :
    expect u (fun a => F (A a)) =
      F 0 + ∑ j ∈ Finset.range N, (F (j+1) - F j) * prob u (fun a => decide (j < A a)) := by
  classical
  unfold expect
  calc
    _ = (∑ a, u a * F 0) + ∑ a, ∑ j ∈ Finset.range N,
        u a * (if j < A a then F (j+1) - F j else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, ← mul_add, ← telescope_with_cutoff N (A a) (hA a) F]
    _ = _ := by
      rw [← Finset.sum_mul, hu, one_mul, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold prob
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hj : j < A a
      · simp [hj, mul_comm]
      · simp [hj]

/-- Replace the one-axis law only at the level of an increasing payoff.
The decreasing correction in a hinge decomposition needs its own bound. -/
theorem expect_le_of_tail_le {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℚ) (v : β → ℚ) (hu : ∑ a, u a = 1) (hv : ∑ b, v b = 1)
    (A : α → ℕ) (B : β → ℕ) (N : ℕ)
    (hA : ∀ a, A a ≤ N) (hB : ∀ b, B b ≤ N)
    (htail : ∀ j ∈ Finset.range N,
      prob u (fun a => decide (j < A a)) ≤ prob v (fun b => decide (j < B b)))
    (F : ℕ → ℚ) (hF : Monotone F) :
    expect u (fun a => F (A a)) ≤ expect v (fun b => F (B b)) := by
  rw [expect_eq_tail_sum u hu A N hA F, expect_eq_tail_sum v hv B N hB F]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (htail j hj) (sub_nonneg.mpr (hF (Nat.le_succ j)))

theorem point_mass_eq_tail_difference {α : Type*} [Fintype α]
    (u : α → ℚ) (A : α → ℕ) (k : ℕ) :
    prob u (fun a => decide (A a = k)) =
      prob u (fun a => decide (k ≤ A a)) - prob u (fun a => decide (k+1 ≤ A a)) := by
  unfold prob
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rcases lt_trichotomy (A a) k with hl | he | hg
  · have hnot : ¬k+1 ≤ A a := by omega
    simp [hl.ne, not_le_of_gt hl, hnot]
  · simp [he]
  · simp [hg.ne', hg.le, Nat.succ_le_of_lt hg]

#print axioms expect_eq_tail_sum
#print axioms expect_le_of_tail_le
#print axioms point_mass_eq_tail_difference

end CRTStochasticTail
