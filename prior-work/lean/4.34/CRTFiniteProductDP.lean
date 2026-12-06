import CRTLeafScore
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace CRTFiniteProductDP

/-- The distribution of the product of independent count factors can be
updated through the distribution of the prefix product. -/
theorem product_mass_step {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℚ) (v : β → ℚ) (A : α → ℕ) (B : β → ℕ)
    (states : Finset ℕ) (hstates : ∀ a, A a ∈ states) (n : ℕ) :
    (∑ z : α × β, if A z.1 * B z.2 = n then u z.1 * v z.2 else 0) =
    ∑ s ∈ states, (∑ a, if A a = s then u a else 0) *
      ∑ b, if s * B b = n then v b else 0 := by
  classical
  have hstep (a : α) (b : β) :
      (if A a * B b = n then u a * v b else 0) =
        ∑ s ∈ states, (if A a = s then u a else 0) * (if s * B b = n then v b else 0) := by
    symm
    rw [Finset.sum_eq_single_of_mem (A a) (hstates a)]
    · by_cases he : A a * B b = n <;> simp [he]
    · intro s _ hs
      simp [Ne.symm hs]
  rw [Fintype.sum_prod_type]
  simp_rw [hstep]
  calc
    _ = ∑ a, ∑ s ∈ states, ∑ b, (if A a = s then u a else 0) *
        (if s * B b = n then v b else 0) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

/-- A positive multiplier cannot move an omitted high state back into a
tracked low state. This keeps the forward recurrence exact below the cutoff. -/
theorem no_inflow_from_cutoff {a b cut n : ℕ}
    (hb : 1 ≤ b) (ha : cut ≤ a) (hn : n < cut) : a * b ≠ n := by
  have h : a ≤ a * b := by
    simpa using Nat.mul_le_mul_left a hb
  omega

/-- Exact moments multiply on the full independent product. The small-state
transition may omit states or clip large factors while these moments stay full. -/
theorem product_moment_step {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ℚ) (v : β → ℚ) (A : α → ℚ) (B : β → ℚ) (k : ℕ) :
    (∑ z : α × β, u z.1 * v z.2 * (A z.1 * B z.2) ^ k) =
      (∑ a, u a * A a ^ k) * (∑ b, v b * B b ^ k) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_pow]
  ring

theorem put_at_clipped_factor_upper (z x k cap : ℚ) (hx : 0 ≤ x) :
    max 0 (z - x * k) ≤ max 0 (z - x * min k cap) :=
  max_le_max_left 0 (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) _)

/-- Decompose the hinge into a first-moment term, a fixed subtraction,
and a nonnegative payoff supported only on the small product states. -/
theorem hinge_product_eq_linear_add_put (D delta n : ℚ) (hD : 0 < D) :
    PhysicalConvex.hinge delta ((n - 1) / D) =
      ((n - (1 + D * delta)) + max 0 ((1 + D * delta) - n)) / D := by
  unfold PhysicalConvex.hinge
  by_cases h : n ≤ 1 + D * delta
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have hle : (n - 1) / D - delta ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hD]
      linarith
    rw [max_eq_left hle]
    have heq : n - (1 + D * delta) + (1 + D * delta - n) = 0 := by ring
    simp [heq]
  · have h' : 1 + D * delta ≤ n := le_of_not_ge h
    rw [max_eq_left (sub_nonpos.mpr h'), add_zero]
    have hge : 0 ≤ (n - 1) / D - delta := by
      rw [sub_nonneg, le_div_iff₀ hD]
      linarith
    rw [max_eq_right hge]
    apply (eq_div_iff hD.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hD.ne']
    ring

#print axioms product_mass_step
#print axioms product_moment_step
#print axioms put_at_clipped_factor_upper
#print axioms hinge_product_eq_linear_add_put

end CRTFiniteProductDP
