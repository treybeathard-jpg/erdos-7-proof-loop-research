import Mathlib

namespace Physical221Slot

open scoped BigOperators

/-- A weighted union is bounded by the sum of its member weights. No disjointness is required. -/
theorem mass_biUnion_le {R X : Type*} [DecidableEq R] [DecidableEq X]
    (rows : Finset R) (event : R → Finset X) (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ rows.biUnion event, w x) ≤ ∑ r ∈ rows, ∑ x ∈ event r, w x := by
  induction rows using Finset.induction_on with
  | empty => simp
  | @insert r rows hr ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hr]
      have hsplit :=
        Finset.sum_union_inter (s₁ := event r) (s₂ := rows.biUnion event) (f := w)
      have hinter : 0 ≤ ∑ x ∈ event r ∩ rows.biUnion event, w x :=
        Finset.sum_nonneg (fun x _ => hw x)
      calc
        _ ≤ (∑ x ∈ event r, w x) + ∑ x ∈ rows.biUnion event, w x :=
          (le_add_of_nonneg_right hinter).trans hsplit.le
        _ ≤ _ := add_le_add le_rfl ih

/-- The actual product mass of at most three usable rows is at most three times the
product of the marginal caps. The row rectangles may overlap or be empty. -/
theorem three_rectangles_mass_le {R X Y : Type*}
    [DecidableEq R] [DecidableEq X] [DecidableEq Y]
    (rows : Finset R) (left : R → Finset X) (right : R → Finset Y)
    (w13 : X → ℚ) (w17 : Y → ℚ) (u13 u17 : ℚ)
    (hn13 : ∀ x, 0 ≤ w13 x) (hn17 : ∀ y, 0 ≤ w17 y)
    (hu13 : 0 ≤ u13) (hu17 : 0 ≤ u17) (hcount : rows.card ≤ 3)
    (hc13 : ∀ r ∈ rows, (∑ x ∈ left r, w13 x) ≤ u13)
    (hc17 : ∀ r ∈ rows, (∑ y ∈ right r, w17 y) ≤ u17) :
    (∑ z ∈ rows.biUnion (fun r => (left r).product (right r)), w13 z.1 * w17 z.2)
      ≤ 3 * (u13 * u17) := by
  have rowbound (r : R) (hr : r ∈ rows) :
      (∑ z ∈ (left r).product (right r), w13 z.1 * w17 z.2) ≤ u13 * u17 := by
    calc
      _ = (∑ x ∈ left r, w13 x) * ∑ y ∈ right r, w17 y :=
        (Finset.sum_product (left r) (right r) (fun z : X × Y => w13 z.1 * w17 z.2)).trans
          (Finset.sum_mul_sum (left r) (right r) w13 w17).symm
      _ ≤ _ := mul_le_mul (hc13 r hr) (hc17 r hr) (Finset.sum_nonneg (fun y _ => hn17 y)) hu13
  have hcountQ : (rows.card : ℚ) ≤ 3 := by exact_mod_cast hcount
  calc
    _ ≤ ∑ r ∈ rows, ∑ z ∈ (left r).product (right r), w13 z.1 * w17 z.2 :=
      mass_biUnion_le rows _ _ (fun z => mul_nonneg (hn13 z.1) (hn17 z.2))
    _ ≤ ∑ _r ∈ rows, u13 * u17 := Finset.sum_le_sum rowbound
    _ = (rows.card : ℚ) * (u13 * u17) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcountQ (mul_nonneg hu13 hu17)

#print axioms mass_biUnion_le
#print axioms three_rectangles_mass_le

end Physical221Slot
