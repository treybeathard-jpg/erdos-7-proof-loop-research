import Flights.F20261205CapAnalytic.Target

namespace E7

theorem universal_mixed_cap_reduction
    (c1 : ℕ → ℚ)
    (h_fin_unit : ∀ p, Nat.Prime p → 5 ≤ p → p ≤ 60000 → 0 < c1 p ∧ c1 p ≤ 4 / 15)
    (h_fin_pair : ∀ p q, Nat.Prime p → Nat.Prime q → 5 ≤ p → 5 ≤ q →
      p ≤ 60000 → q ≤ 60000 → p ≠ q → c1 p * c1 q ≤ 2 / 35)
    (h_tail_eq : ∀ p, Nat.Prime p → 60000 < p → c1 p = tailC1 p) :
    (∀ k : ℕ, 15 ≤ k → 100 * k ≤ 2 ^ k) ∧
    (∀ p : ℕ, 60000 < p →
      survivorTailLB ≤ tailSurvivor p ∧ 0 < tailC1 p ∧ tailC1 p < tailC1UB ∧ tailC1UB < 45 / 352) ∧
    (∀ (x : ℚ) (p e : ℕ), 0 ≤ x → 1 ≤ p → 1 ≤ e → x / (p : ℚ) ^ (e - 1) ≤ x) ∧
    (∀ factors : List (ℕ × ℕ), ValidMixedFactorization factors →
      factorProductCap c1 factors ≤ 2 / 35) := by
  sorry

end E7
