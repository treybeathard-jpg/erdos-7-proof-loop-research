import PureCapSelector
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace CRTMixedSlotBudget

set_option maxHeartbeats 1200000

/-- After retaining at most one row per numerical label, encoding the
earlier nontrivial word and current depth injects the rows into a product
of independently bounded inventories. -/
theorem indexed_depth_sum_le_product {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset γ) (codes : Finset α) (zeroCode : α) (depths : Finset β)
    (key : γ → α × β) (w : β → ℚ)
    (hinj : ∀ x ∈ rows, ∀ y ∈ rows, key x = key y → x = y)
    (hkey : ∀ x ∈ rows, (key x).1 ∈ codes.erase zeroCode ∧ (key x).2 ∈ depths)
    (hnonneg : ∀ d ∈ depths, 0 ≤ w d) :
    (∑ x ∈ rows, w (key x).2) ≤ ((codes.erase zeroCode).card : ℚ) * ∑ d ∈ depths, w d := by
  classical
  have hsub : rows.image key ⊆ (codes.erase zeroCode).product depths := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr (hkey x hx)
  calc
    _ = ∑ z ∈ rows.image key, w z.2 := (Finset.sum_image hinj).symm
    _ ≤ ∑ z ∈ (codes.erase zeroCode).product depths, w z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hnonneg z.2 (Finset.mem_product.mp hz).2)
    _ = _ := by
      refine (Finset.sum_product (codes.erase zeroCode) depths (fun z => w z.2)).trans ?_
      simp [nsmul_eq_mul]

theorem positive_depth_geometric_sum_le {p : ℕ} (hp : 1 < p) (E : ℕ) :
    (∑ e ∈ Finset.Icc 1 E, (1 : ℚ) / (p : ℚ)^e) ≤ 1/((p : ℚ)-1) := by
  classical
  have hpq : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  by_cases hz : E = 0
  · subst E
    simpa using (div_nonneg zero_le_one (sub_pos.mpr hpq).le :
      (0 : ℚ) ≤ 1/((p : ℚ)-1))
  have hsets : Finset.Icc 1 E = insert 1 (Finset.Icc 2 E) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsets, Finset.sum_insert (by simp), pow_one]
  calc
    _ ≤ 1/(p : ℚ) + 1/((p : ℚ)*((p : ℚ)-1)) :=
      add_le_add_right (PureCapSelector.inv_pow_sum_Icc_two_le hp E) _
    _ = _ := by
      have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
      have hd : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr hpq
      rw [mul_comm (p : ℚ), ← div_div, ← add_div, div_eq_iff hp0.ne']
      rw [add_comm, ← eq_sub_iff_add_eq]
      symm
      rw [div_mul_eq_mul_div, one_mul, div_sub_one hd.ne']
      congr 1
      ring

/-- The geometric current-depth budget times the number of earlier words,
with the pure all-zero word excluded before any probability estimate. -/
theorem indexed_mixed_stage_budget {α γ : Type*} [DecidableEq α]
    (rows : Finset γ) (codes : Finset α) (zeroCode : α)
    (key : γ → α × ℕ) {p : ℕ} (hp : 1 < p) (E : ℕ) (S : ℚ) (hS : 0 < S)
    (hinj : ∀ x ∈ rows, ∀ y ∈ rows, key x = key y → x = y)
    (hkey : ∀ x ∈ rows, (key x).1 ∈ codes.erase zeroCode ∧ (key x).2 ∈ Finset.Icc 1 E) :
    (∑ x ∈ rows, 1/(S*(p : ℚ)^((key x).2))) ≤
      ((codes.erase zeroCode).card : ℚ) / (S*((p : ℚ)-1)) := by
  classical
  have hsum := indexed_depth_sum_le_product rows codes zeroCode (Finset.Icc 1 E) key
    (fun e => (1 : ℚ)/(p : ℚ)^e) hinj hkey (fun _ _ => by positivity)
  calc
    _ = (1/S) * ∑ x ∈ rows, (1 : ℚ)/(p : ℚ)^((key x).2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ (1/S) * (((codes.erase zeroCode).card : ℚ) * ∑ d ∈ Finset.Icc 1 E, (1 : ℚ)/(p : ℚ)^d) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1/S) * (((codes.erase zeroCode).card : ℚ) * (1/((p : ℚ)-1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (positive_depth_geometric_sum_le hp E) (by positivity))
        (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, one_mul, mul_one_div, div_div,
        mul_comm ((p : ℚ)-1)]

#print axioms indexed_depth_sum_le_product
#print axioms positive_depth_geometric_sum_le
#print axioms indexed_mixed_stage_budget

end CRTMixedSlotBudget
