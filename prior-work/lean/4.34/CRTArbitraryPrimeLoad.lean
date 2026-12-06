import CRTSharedPrimeLoad

open scoped BigOperators

namespace CRTArbitraryPrimeLoad

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad

/-! ## Section 1: Dual-Price Pair Domination (`π(5) = a*b - b^2/2`, `π(p) = c_p^2/2`) -/

/-- Dual price per exterior prime: `π(5) = c_5 * c_7 - c_7^2 / 2` and `π(p) = c_p^2 / 2` for `p ≠ 5`. -/
def dualPrice (c_prime : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p = 5 then c_prime 5 * c_prime 7 - (c_prime 7) ^ 2 / 2 else (c_prime p) ^ 2 / 2

theorem dualPrice_nonneg {c_prime : ℕ → ℚ}
    (h57 : c_prime 7 ≤ c_prime 5) (h7 : 0 ≤ c_prime 7) (p : ℕ) :
    0 ≤ dualPrice c_prime p := by
  unfold dualPrice
  split_ifs
  · nlinarith
  · positivity

/-- For `q ≠ 5` with `0 ≤ c_q ≤ c_7 ≤ c_5`, `c_5 * c_q ≤ π(5) + π(q)` via
`(c_7 - c_q) * (c_5 - (c_7 + c_q) / 2) ≥ 0`. -/
theorem dualPrice_five_ge_prod {c_prime : ℕ → ℚ} {q : ℕ} (hq5 : q ≠ 5)
    (h57 : c_prime 7 ≤ c_prime 5) (hq7 : c_prime q ≤ c_prime 7) :
    c_prime 5 * c_prime q ≤ dualPrice c_prime 5 + dualPrice c_prime q := by
  unfold dualPrice
  rw [ite_eq_left rfl, ite_eq_right hq5]
  have hfact :
      (c_prime 5 * c_prime 7 - (c_prime 7) ^ 2 / 2 + (c_prime q) ^ 2 / 2) -
        c_prime 5 * c_prime q =
      (c_prime 7 - c_prime q) * (c_prime 5 - (c_prime 7 + c_prime q) / 2) := by ring
  have hnonneg :
      0 ≤ (c_prime 7 - c_prime q) * (c_prime 5 - (c_prime 7 + c_prime q) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- For `p, q ≠ 5`, `c_p * c_q ≤ π(p) + π(q)` by AM-GM (`(c_p - c_q)^2 / 2 ≥ 0`). -/
theorem dualPrice_amgm_ge_prod {c_prime : ℕ → ℚ} {p q : ℕ} (hp5 : p ≠ 5) (hq5 : q ≠ 5) :
    c_prime p * c_prime q ≤ dualPrice c_prime p + dualPrice c_prime q := by
  unfold dualPrice
  rw [ite_eq_right hp5, ite_eq_right hq5]
  nlinarith [sq_nonneg (c_prime p - c_prime q)]

/-- Unified pair domination for any two distinct primes `p ≠ q`. -/
theorem dualPrice_pair_ge_prod {c_prime : ℕ → ℚ} {p q : ℕ} (hpq : p ≠ q)
    (h57 : c_prime 7 ≤ c_prime 5)
    (hp_le : p ≠ 5 → c_prime p ≤ c_prime 7) (hq_le : q ≠ 5 → c_prime q ≤ c_prime 7) :
    c_prime p * c_prime q ≤ dualPrice c_prime p + dualPrice c_prime q := by
  by_cases hp5 : p = 5
  · subst hp5
    exact dualPrice_five_ge_prod hpq.symm h57 (hq_le hpq.symm)
  · by_cases hq5 : q = 5
    · subst hq5
      rw [mul_comm, add_comm]
      exact dualPrice_five_ge_prod hp5 h57 (hp_le hp5)
    · exact dualPrice_amgm_ge_prod hp5 hq5

/-! ## Section 2: Arbitrary-Count Weighted Prime-Load Bound -/

/-- Total extra-phase load attached to exterior prime `p` across repeating set `R`. -/
def primeLoad (R : Finset ℕ) (A : ℕ → ℚ) (p : ℕ) : ℚ :=
  ∑ d ∈ R.filter (p ∣ ·), A d

/-- **Arbitrary-Count Dual Sum Bound**:
for ANY finite set `R` (no cardinality restriction!), ANY nonnegative `A : ℕ → ℚ`, and ANY
distinct-prime-divisor selector `(p₁ d, p₂ d)` in `P_supp`,
`∑ d ∈ R, c d * A d ≤ ∑ p ∈ P_supp, dualPrice c_prime p * primeLoad R A p`. -/
theorem arbitrary_count_dual_sum_le (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (h57 : c_prime 7 ≤ c_prime 5) (h7 : 0 ≤ c_prime 7)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → c_prime p ≤ c_prime 7) :
    ∑ d ∈ R, c d * A d ≤ ∑ p ∈ P_supp, dualPrice c_prime p * primeLoad R A p := by
  have hpt : ∀ d ∈ R, c d ≤ ∑ p ∈ P_supp, if p ∣ d then dualPrice c_prime p else 0 := by
    intro d hd
    obtain ⟨hne, hp1_mem, hp2_mem, hp1_dvd, hp2_dvd⟩ := hpair d hd
    have hdom := dualPrice_pair_ge_prod hne h57
      (fun h => hcp_le (p₁ d) hp1_mem h) (fun h => hcp_le (p₂ d) hp2_mem h)
    have hsub : ({p₁ d, p₂ d} : Finset ℕ) ⊆ P_supp := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_le :
        ∑ p ∈ ({p₁ d, p₂ d} : Finset ℕ), (if p ∣ d then dualPrice c_prime p else 0) ≤
          ∑ p ∈ P_supp, (if p ∣ d then dualPrice c_prime p else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by
        by_cases h : p ∣ d
        · rw [ite_eq_left h]; exact dualPrice_nonneg h57 h7 p
        · rw [ite_eq_right h]
    rw [Finset.sum_pair hne, ite_eq_left hp1_dvd, ite_eq_left hp2_dvd] at hsum_le
    exact (hc d hd).trans (hdom.trans hsum_le)
  calc
    ∑ d ∈ R, c d * A d
        ≤ ∑ d ∈ R, (∑ p ∈ P_supp, if p ∣ d then dualPrice c_prime p else 0) * A d :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hpt d hd) (hA0 d hd)
    _ = ∑ d ∈ R, ∑ p ∈ P_supp, if p ∣ d then dualPrice c_prime p * A d else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          by_cases h : p ∣ d <;> simp [h]
    _ = ∑ p ∈ P_supp, ∑ d ∈ R, if p ∣ d then dualPrice c_prime p * A d else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ P_supp, dualPrice c_prime p * primeLoad R A p := by
          apply Finset.sum_congr rfl
          intro p _
          unfold primeLoad
          rw [← Finset.sum_filter, ← Finset.mul_sum]

/-- **Arbitrary-Count Prime-Load Lower Bound**:
if `∑ p ∈ P_supp, dualPrice c_prime p ≤ U_dual` (`0 < U_dual`) and
`B_def < ∑ d ∈ R, c d * A d` (`0 ≤ B_def`), then `∃ p ∈ P_supp, B_def / U_dual < primeLoad R A p`. -/
theorem arbitrary_count_dual_load_bound (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ) (U_dual B_def : ℚ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (h57 : c_prime 7 ≤ c_prime 5) (h7 : 0 ≤ c_prime 7)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → c_prime p ≤ c_prime 7)
    (hU_pos : 0 < U_dual) (hB0 : 0 ≤ B_def)
    (hU : ∑ p ∈ P_supp, dualPrice c_prime p ≤ U_dual)
    (hdef : B_def < ∑ d ∈ R, c d * A d) :
    ∃ p ∈ P_supp, B_def / U_dual < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  have hsum := arbitrary_count_dual_sum_le R P_supp A c c_prime p₁ p₂
    hA0 hpair hc h57 h7 hcp_le
  have hbound : ∑ p ∈ P_supp, dualPrice c_prime p * primeLoad R A p ≤ B_def := by
    calc
      ∑ p ∈ P_supp, dualPrice c_prime p * primeLoad R A p
          ≤ ∑ p ∈ P_supp, dualPrice c_prime p * (B_def / U_dual) :=
            Finset.sum_le_sum fun p hp =>
              mul_le_mul_of_nonneg_left (hnot p hp) (dualPrice_nonneg h57 h7 p)
      _ = (∑ p ∈ P_supp, dualPrice c_prime p) * (B_def / U_dual) := (Finset.sum_mul _ _ _).symm
      _ ≤ U_dual * (B_def / U_dual) :=
            mul_le_mul_of_nonneg_right hU (div_nonneg hB0 hU_pos.le)
      _ = B_def := mul_div_cancel₀ B_def hU_pos.ne'
  linarith

/-! ## Section 3: Concrete `S13` Instantiation & Simultaneous Fibre-Collision Theorem -/

/-- Exact audited `S13` dual-price sum upper bound from `s13-shared-prime-load.json` (`45fb674d...`). -/
def s13DualPriceUpper : ℚ :=
  235314077534927 / 2500000000000000

/-- **Concrete `S13` Arbitrary-Count Load Theorem (`1.021462 < L_p`)**:
with ZERO restriction on `R.card`, some exterior prime `p ∈ P_supp` carries mean extra-phase load
strictly exceeding `1021462 / 1000000`. -/
theorem arbitrary_count_exists_prime_load_gt_1021462 (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (h57 : c_prime 7 ≤ c_prime 5) (h7 : 0 ≤ c_prime 7)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → c_prime p ≤ c_prime 7)
    (hU : ∑ p ∈ P_supp, dualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ p ∈ P_supp, (1021462 / 1000000 : ℚ) < primeLoad R A p := by
  have hU_pos : 0 < s13DualPriceUpper := by unfold s13DualPriceUpper; norm_num
  have hB0 : 0 ≤ s13Deficit := by unfold s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hload⟩ := arbitrary_count_dual_load_bound R P_supp A c c_prime p₁ p₂
    s13DualPriceUpper s13Deficit hA0 hpair hc h57 h7 hcp_le hU_pos hB0 hU hdef
  have hratio : (1021462 / 1000000 : ℚ) ≤ s13Deficit / s13DualPriceUpper := by
    rw [le_div_iff₀ hU_pos]
    unfold s13Deficit s13Background s13DualPriceUpper
    norm_num
  exact ⟨p, hp, hratio.trans_lt hload⟩

/-- **Concrete `S13` Arbitrary-Count Load Strictly Exceeds `1` (`∃ p ∈ P_supp, 1 < L_p`)**. -/
theorem arbitrary_count_exists_prime_load_gt_one (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (h57 : c_prime 7 ≤ c_prime 5) (h7 : 0 ≤ c_prime 7)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → c_prime p ≤ c_prime 7)
    (hU : ∑ p ∈ P_supp, dualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ p ∈ P_supp, 1 < primeLoad R A p := by
  obtain ⟨p, hp, hload⟩ := arbitrary_count_exists_prime_load_gt_1021462
    R P_supp A c c_prime p₁ p₂ hA0 hpair hc h57 h7 hcp_le hU hdef
  exact ⟨p, hp, (by norm_num : (1 : ℚ) < 1021462 / 1000000).trans hload⟩

/-- **End-to-End Simultaneous Fibre-Collision Theorem (Arbitrary `|R|`)**:
composes `arbitrary_count_exists_prime_load_gt_one` with `exists_fibre_two_extras_of_mean_gt_one`:
if `primeLoad R A p` equals the average extra-phase count `(∑ t ∈ T, E p t) / T.card` over a
nonempty set `T` of live ternary fibres, then SOME exterior prime `p ∈ P_supp` and SOME live
fibre `t ∈ T` simultaneously carry at least `2` extra phases (`2 ≤ E p t`)! -/
theorem arbitrary_count_exists_prime_and_fibre_two_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c c_prime : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (h57 : c_prime 7 ≤ c_prime 5) (h7 : 0 ≤ c_prime 7)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → c_prime p ≤ c_prime 7)
    (hU : ∑ p ∈ P_supp, dualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, ∃ t ∈ T, 2 ≤ E p t := by
  obtain ⟨p, hp, hload⟩ := arbitrary_count_exists_prime_load_gt_one
    R P_supp A c c_prime p₁ p₂ hA0 hpair hc h57 h7 hcp_le hU hdef
  rw [hE p hp] at hload
  obtain ⟨t, ht, h2⟩ := exists_fibre_two_extras_of_mean_gt_one T hT (E p) hload
  exact ⟨p, hp, t, ht, h2⟩

#print axioms dualPrice_nonneg
#print axioms dualPrice_five_ge_prod
#print axioms dualPrice_amgm_ge_prod
#print axioms dualPrice_pair_ge_prod
#print axioms arbitrary_count_dual_sum_le
#print axioms arbitrary_count_dual_load_bound
#print axioms arbitrary_count_exists_prime_load_gt_1021462
#print axioms arbitrary_count_exists_prime_load_gt_one
#print axioms arbitrary_count_exists_prime_and_fibre_two_extras

end CRTArbitraryPrimeLoad
