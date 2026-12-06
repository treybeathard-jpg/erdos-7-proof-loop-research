import Mathlib

namespace FreshTowerBudget

/-- Capacity after conditioning away the pure fresh-prime rows.
The input list consists of the nonnegative bounds 1/(q-2). -/
def cost (r : ℚ) (xs : List ℚ) : ℚ :=
  r * ((xs.map (fun x => 1 + x)).prod - 1) - xs.sum

theorem cost_expand (r x : ℚ) (xs : List ℚ) :
    cost r (x :: xs) =
      cost r xs + x * (r * (xs.map (fun y => 1 + y)).prod - 1) := by
  simp [cost]
  ring

theorem cost_mono_one (r x y : ℚ) (xs : List ℚ) (hr : 1 ≤ r) (hxy : x ≤ y)
    (hprod : 1 ≤ (xs.map (fun z => 1 + z)).prod) :
    cost r (x :: xs) ≤ cost r (y :: xs) := by
  rw [cost_expand, cost_expand]
  have h : 1 ≤ r * (xs.map (fun z => 1 + z)).prod := by
    calc
      1 ≤ r := hr
      _ = r * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr h)
  linarith only [hmul]

def rates (qs : List ℚ) : List ℚ := qs.map (fun q => 1 / (q - 2))

/-- Arithmetic implication for the six-prime threshold under the old-anchor ratios. -/
theorem six_core_bounds :
    cost (6217/1579) (rates [17,19,23,29,31,37]) < 1 ∧
    cost (12198/3575) (rates [13,17,19,23,29,31]) < 1 ∧
    cost (97/29) (rates [13,17,19,23,29,31]) < 1 ∧
    cost (1773/544) (rates [13,17,19,23,29,31]) < 1 ∧
    cost (1777/548) (rates [13,17,19,23,29,31]) < 1 := by
  norm_num [cost, rates]

#print axioms cost_mono_one
#print axioms six_core_bounds

/-- The strengthened three families also pass at the seven smallest fresh primes. -/
theorem seven_core_bounds :
    cost (9159/2434) (rates [17,19,23,29,31,37,41]) < 1 ∧
    cost (1763/553) (rates [13,17,19,23,29,31,37]) < 1 ∧
    cost (1767/557) (rates [13,17,19,23,29,31,37]) < 1 := by
  norm_num [cost, rates]
#print axioms seven_core_bounds

/-- A single induction step of the disjoint-support avoidance bound.
The divisors are cross-multiplied so that both sides remain exact. -/
theorem support_induction_step {ι : Type*} (s : Finset ι)
    (actual previous zPrevious zNext : ℚ) (w actualSub zSub : ι → ℚ)
    (hz : 0 ≤ zPrevious) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hm : ∀ i ∈ s, actualSub i * zPrevious ≤ zSub i * previous)
    (hAvoid : previous - ∑ i ∈ s, w i * actualSub i ≤ actual)
    (hRec : zNext = zPrevious - ∑ i ∈ s, w i * zSub i) :
    zNext * previous ≤ actual * zPrevious := by
  classical
  have hsum : (∑ i ∈ s, w i * actualSub i) * zPrevious ≤
      (∑ i ∈ s, w i * zSub i) * previous := by
    simp only [Finset.sum_mul, mul_assoc]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hw i hi))
  have ha := mul_le_mul_of_nonneg_right hAvoid hz
  rw [hRec]
  linarith only [hsum, ha]
#print axioms support_induction_step
end FreshTowerBudget
