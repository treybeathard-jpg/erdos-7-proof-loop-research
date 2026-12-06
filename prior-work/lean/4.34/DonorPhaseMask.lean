import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DonorPhaseMask

/-- A row-count deficit can be removed from the virtual charge of a single stage. -/
theorem chargeWithOverlap (hit load overlap continuation baseline : ℚ)
    (nonnegativeHit : 0 ≤ hit) (baselineAtMostOne : baseline ≤ 1)
    (lowerContinuation : baseline ≤ continuation)
    (deficit : hit ≤ load - overlap) :
    hit + (1 - hit) * continuation ≤ continuation + (1 - baseline) * (load - overlap) := by
  calc
    hit + (1 - hit) * continuation = continuation + (1 - continuation) * hit := by ring
    _ ≤ continuation + (1 - baseline) * hit :=
      add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left lowerContinuation 1)
        nonnegativeHit) _
    _ ≤ continuation + (1 - baseline) * (load - overlap) :=
      add_le_add_right (mul_le_mul_of_nonneg_left deficit (sub_nonneg.mpr baselineAtMostOne)) _

/-- Earlier hits mask the debit while the original padded baseline stays available. -/
theorem maskedEarlierCharge (head baseline padded subsequent beta overlap : ℚ)
    (nonnegativeHead : 0 ≤ head) (headAtMostOne : head ≤ 1)
    (lowerPadded : baseline ≤ padded)
    (subsequentUpper : subsequent ≤ padded - beta * overlap) :
    head + (1 - head) * subsequent ≤
      padded + (1 - baseline) * head - beta * (1 - head) * overlap := by
  calc
    head + (1 - head) * subsequent ≤ head + (1 - head) * (padded - beta * overlap) :=
      add_le_add_right (mul_le_mul_of_nonneg_left subsequentUpper (sub_nonneg.mpr headAtMostOne)) _
    _ ≤ padded + (1 - baseline) * head - beta * (1 - head) * overlap := by
      have gap := mul_nonneg nonnegativeHead (sub_nonneg.mpr lowerPadded)
      nlinarith

theorem phaseArithmetic :
    (130781226504295195534543 / 130000000000000000000000 : ℚ)
      - (4542134268109687578037 / 5000000000000000000000) * (313 / 42840)
      = 2782851927385064769594878507 / 2784600000000000000000000000 ∧
    (2782851927385064769594878507 / 2784600000000000000000000000 : ℚ) < 1 := by
  constructor <;> norm_num

#print axioms chargeWithOverlap
#print axioms maskedEarlierCharge
#print axioms phaseArithmetic

end DonorPhaseMask
