import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

namespace CRTFiniteOccupancy

/-- At a fixed ternary height, the excess cap and the joint occupancy/excess
cap need not have the infinite-height ratio. Put the higher charge into
excess first, then spend the remaining joint budget on occupancy. -/
theorem occupancy_le_allocate_excess_first (α C q e E T : ℚ)
    (ha : 0 ≤ α) (hC : α ≤ C) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (heE : e ≤ E) (hT : q+e ≤ T) :
    let eMax := min E T
    let qMax := min 1 (T-eMax)
    α*q + C*e ≤ α*qMax + C*eMax := by
  dsimp only
  let E' := min E T
  let Q' := min (1 : ℚ) (T-E')
  have he : e ≤ E' := le_min heE (by linarith)
  have hC0 : 0 ≤ C := ha.trans hC
  change α*q + C*e ≤ α*Q' + C*E'
  by_cases hq : q ≤ Q'
  · exact add_le_add (mul_le_mul_of_nonneg_left hq ha) (mul_le_mul_of_nonneg_left he hC0)
  · have hq' : T-E' ≤ 1 := by
      by_contra! hcontra
      have hmin : Q' = 1 := min_eq_left hcontra.le
      exact hq (hmin ▸ hq1)
    have hQ' : Q' = T-E' := min_eq_right hq'
    have hshift : q-Q' ≤ E'-e := by linarith
    have hm := mul_le_mul_of_nonneg_left hshift ha
    have hn := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr he)
    linarith

#print axioms occupancy_le_allocate_excess_first

end CRTFiniteOccupancy
