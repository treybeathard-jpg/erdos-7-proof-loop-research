import CRTMod6TailSharpening

open scoped BigOperators

namespace CRTSameFibreDensity

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTMod6TailSharpening

/-! ## Section 1: Master Linearized Simultaneous-Fibre Density Inequalities -/

/-- **Master Linearized Good-Fibre Density Upper Bound (`same_fibre_good_density_le`)**:
if `x ≤ B_rho + k * S * (x + U * rho)` and `k * S < 1`, then
`x ≤ (B_rho + k * S * U * rho) / (1 - k * S)`. -/
theorem same_fibre_good_density_le {x B_rho U rho S : ℚ} {k : ℕ}
    (hx : x ≤ B_rho + (k : ℚ) * S * (x + U * rho))
    (hkS : (k : ℚ) * S < 1) :
    x ≤ (B_rho + (k : ℚ) * S * U * rho) / (1 - (k : ℚ) * S) := by
  have hden : (0 : ℚ) < 1 - (k : ℚ) * S := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- **Master Linearized Simultaneous-Overlap Density Lower Bound (`same_fibre_bad_density_ge`)**:
if `x ≤ B_rho + k * S * (x + U * rho)` and `k * S < 1`, then
`(1 - B_rho - k * S * (1 + U * rho)) / (1 - k * S) ≤ 1 - x`. -/
theorem same_fibre_bad_density_ge {x B_rho U rho S : ℚ} {k : ℕ}
    (hx : x ≤ B_rho + (k : ℚ) * S * (x + U * rho))
    (hkS : (k : ℚ) * S < 1) :
    (1 - B_rho - (k : ℚ) * S * (1 + U * rho)) / (1 - (k : ℚ) * S) ≤ 1 - x := by
  have hden : (0 : ℚ) < 1 - (k : ℚ) * S := by linarith
  have hgood := same_fibre_good_density_le hx hkS
  have hrew : (1 - B_rho - (k : ℚ) * S * (1 + U * rho)) / (1 - (k : ℚ) * S) =
      1 - (B_rho + (k : ℚ) * S * U * rho) / (1 - (k : ℚ) * S) := by
    field_simp [hden.ne']
    ring
  linarith

/-- **Monotone Relaxation to an Upper Bound `S_hi` on `S`**:
if `x ≤ B_rho + k * S * (x + U * rho)`, `0 ≤ x`, `0 ≤ U`, `0 ≤ rho`, `S ≤ S_hi`, and
`k * S_hi < 1`, then `(1 - B_rho - k * S_hi * (1 + U * rho)) / (1 - k * S_hi) ≤ 1 - x`. -/
theorem same_fibre_bad_density_ge_of_upper {x B_rho U rho S S_hi : ℚ} {k : ℕ}
    (hx0 : 0 ≤ x) (hU0 : 0 ≤ U) (hrho0 : 0 ≤ rho)
    (hx : x ≤ B_rho + (k : ℚ) * S * (x + U * rho))
    (hS_le : S ≤ S_hi) (hkS : (k : ℚ) * S_hi < 1) :
    (1 - B_rho - (k : ℚ) * S_hi * (1 + U * rho)) / (1 - (k : ℚ) * S_hi) ≤ 1 - x := by
  have hnonneg : 0 ≤ x + U * rho := by nlinarith
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hx' : x ≤ B_rho + (k : ℚ) * S_hi * (x + U * rho) := by
    have hmul : (k : ℚ) * S * (x + U * rho) ≤ (k : ℚ) * S_hi * (x + U * rho) := by
      have h1 : (k : ℚ) * S ≤ (k : ℚ) * S_hi := mul_le_mul_of_nonneg_left hS_le hk0
      exact mul_le_mul_of_nonneg_right h1 hnonneg
    linarith
  exact same_fibre_bad_density_ge hx' hkS

/-! ## Section 2: Zero-Table `mod 6` Prime-Sum Bridges (`S < 95121 / 10^6`) -/

/-- **Zero-Table Prime-Sum Bridge (`same_fibre_bad_density_ge_of_prime_sum`)**:
for ANY finite set `P_supp` of primes `≥ 5` (ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound!),
substituting `S = ∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 10^6` yields an explicit
rational lower bound on the simultaneous-overlap density `1 - x`. -/
theorem same_fibre_bad_density_ge_of_prime_sum
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    {x B_rho U rho : ℚ} {k : ℕ}
    (hx0 : 0 ≤ x) (hU0 : 0 ≤ U) (hrho0 : 0 ≤ rho)
    (hx : x ≤ B_rho + (k : ℚ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho))
    (hkS : (k : ℚ) * (95121 / 1000000) < 1) :
    (1 - B_rho - (k : ℚ) * (95121 / 1000000) * (1 + U * rho)) /
        (1 - (k : ℚ) * (95121 / 1000000)) ≤ 1 - x := by
  have hS_lt := s13_mod6_infinite_symDualPrice_sum_lt P_supp hP
  exact same_fibre_bad_density_ge_of_upper hx0 hU0 hrho0 hx hS_lt.le hkS

/-- **Simultaneous Prime-Sharing Pair Density (`k = 1`, `1 - S > 904879 / 10^6`)**:
for any finite set `P_supp` of primes `≥ 5`,
`(1 - B_rho - (95121 / 10^6) * (1 + U * rho)) / (904879 / 10^6) ≤ 1 - x`. -/
theorem same_fibre_pair_density_ge_mod6
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    {x B_rho U rho : ℚ}
    (hx0 : 0 ≤ x) (hU0 : 0 ≤ U) (hrho0 : 0 ≤ rho)
    (hx : x ≤ B_rho + (1 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho)) :
    (1 - B_rho - (95121 / 1000000) * (1 + U * rho)) / (904879 / 1000000) ≤ 1 - x := by
  have h := same_fibre_bad_density_ge_of_prime_sum P_supp hP hx0 hU0 hrho0 hx (by norm_num)
  have hrew : (1 - B_rho - ((1 : ℕ) : ℚ) * (95121 / 1000000) * (1 + U * rho)) /
      (1 - ((1 : ℕ) : ℚ) * (95121 / 1000000)) =
      (1 - B_rho - (95121 / 1000000) * (1 + U * rho)) / (904879 / 1000000) := by norm_num
  linarith

/-- **Simultaneous Prime-Sharing Triple Density (`k = 2`, `1 - 2*S > 809758 / 10^6`)**:
for any finite set `P_supp` of primes `≥ 5`,
`(1 - B_rho - (190242 / 10^6) * (1 + U * rho)) / (809758 / 10^6) ≤ 1 - x`. -/
theorem same_fibre_triple_density_ge_mod6
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    {x B_rho U rho : ℚ}
    (hx0 : 0 ≤ x) (hU0 : 0 ≤ U) (hrho0 : 0 ≤ rho)
    (hx : x ≤ B_rho + (2 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho)) :
    (1 - B_rho - (190242 / 1000000) * (1 + U * rho)) / (809758 / 1000000) ≤ 1 - x := by
  have h := same_fibre_bad_density_ge_of_prime_sum P_supp hP hx0 hU0 hrho0 hx (by norm_num)
  have hrew : (1 - B_rho - ((2 : ℕ) : ℚ) * (95121 / 1000000) * (1 + U * rho)) /
      (1 - ((2 : ℕ) : ℚ) * (95121 / 1000000)) =
      (1 - B_rho - (190242 / 1000000) * (1 + U * rho)) / (809758 / 1000000) := by norm_num
  linarith

/-! ## Section 3: Asymptotic Positive-Density Simultaneous `(k + 1)`-Star Theorem -/

/-- **Asymptotic Positive-Density Simultaneous `(k + 1)`-Star Theorem
(`forbid_le_mod6_same_fibre_k_star_density`)**:
for ANY `a ≥ 25` (`P_0 = 6 * a + 3 ≥ 153`) and ANY finite set `P_supp` of primes `> 6 * a + 3`,
if `1 ≤ k`, `0 ≤ B_rho < 1`, `0 ≤ x`, `0 ≤ U`, `0 ≤ rho`, and
`2 * k * (1 + U * rho) < 3 * (6 * a + 3) * (1 - B_rho)`, then the fraction `1 - x` of live
fibres carrying `k + 1` distinct simultaneous repeating mixed labels divisible by a single prime
`p > 6 * a + 3` satisfies:
`0 < (1 - B_rho) - (2 * k * (1 + U * rho)) / (3 * (6 * a + 3)) < 1 - x`! -/
theorem forbid_le_mod6_same_fibre_k_star_density
    (a k : ℕ) (ha : 25 ≤ a) (hk1 : 1 ≤ k)
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime ∧ 6 * a + 3 < p)
    {x B_rho U rho : ℚ}
    (hx0 : 0 ≤ x) (hB0 : 0 ≤ B_rho) (hU0 : 0 ≤ U) (hrho0 : 0 ≤ rho)
    (hx : x ≤ B_rho + (k : ℚ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho))
    (hgap : 2 * (k : ℚ) * (1 + U * rho) < 3 * ((6 * a + 3 : ℕ) : ℚ) * (1 - B_rho)) :
    (0 : ℚ) < (1 - B_rho) - (2 * (k : ℚ) * (1 + U * rho)) / (3 * ((6 * a + 3 : ℕ) : ℚ)) ∧
      (1 - B_rho) - (2 * (k : ℚ) * (1 + U * rho)) / (3 * ((6 * a + 3 : ℕ) : ℚ)) < 1 - x := by
  have hP5 : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hfilter_eq : P_supp.filter (6 * a + 3 < ·) = P_supp := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun hp => ⟨hp, (hP p hp).2.2⟩⟩
  have hS_lt := s13_mod6_tail_symDualPrice_sum_lt a ha P_supp hP5
  rw [hfilter_eq] at hS_lt
  set P0 : ℚ := ((6 * a + 3 : ℕ) : ℚ)
  have hP0_pos : (0 : ℚ) < P0 := by
    have h0 : 0 < 6 * a + 3 := by omega
    dsimp only [P0]
    exact_mod_cast h0
  have h3P0_pos : (0 : ℚ) < 3 * P0 := by positivity
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
  have hUr_ge1 : (1 : ℚ) ≤ 1 + U * rho := by nlinarith
  have h1B_le1 : 1 - B_rho ≤ 1 := by linarith
  have hkS_lt1 : (k : ℚ) * (2 / (3 * P0)) < 1 := by
    have hrew : (k : ℚ) * (2 / (3 * P0)) = (2 * (k : ℚ)) / (3 * P0) := by ring
    rw [hrew, div_lt_one h3P0_pos]
    nlinarith
  have hkS_pos : (0 : ℚ) < (k : ℚ) * (2 / (3 * P0)) := by positivity
  have hD_pos : (0 : ℚ) < 1 - (k : ℚ) * (2 / (3 * P0)) := by linarith
  have hD_lt1 : 1 - (k : ℚ) * (2 / (3 * P0)) < 1 := by linarith
  have hN_eq : 1 - B_rho - (k : ℚ) * (2 / (3 * P0)) * (1 + U * rho) =
      (1 - B_rho) - (2 * (k : ℚ) * (1 + U * rho)) / (3 * P0) := by ring
  have hN_pos : (0 : ℚ) < (1 - B_rho) - (2 * (k : ℚ) * (1 + U * rho)) / (3 * P0) := by
    rw [sub_pos, div_lt_iff₀ h3P0_pos]
    linarith
  have hbound := same_fibre_bad_density_ge_of_upper hx0 hU0 hrho0 hx hS_lt.le hkS_lt1
  rw [hN_eq] at hbound
  have hstrict : (1 - B_rho) - (2 * (k : ℚ) * (1 + U * rho)) / (3 * P0) <
      ((1 - B_rho) - (2 * (k : ℚ) * (1 + U * rho)) / (3 * P0)) /
        (1 - (k : ℚ) * (2 / (3 * P0))) := by
    rw [lt_div_iff₀ hD_pos]
    nlinarith
  exact ⟨hN_pos, hstrict.trans_le hbound⟩

/-! ## Section 4: Concrete `3`-Absent Benchmark Corollary (`U = 1`, `rho = 1/2`, `B_rho ≤ 7/10`) -/

/-- **Concrete `3`-Absent Benchmark (`same_fibre_three_absent_benchmark`)**:
for any finite set `P_supp` of primes `≥ 5`, at `U = 1`, `rho = 1 / 2`, and `B_rho ≤ 7 / 10`:
1. `k = 1` (simultaneous prime-sharing pair density) satisfies `17 / 100 < 1 - x_1`, and
2. `k = 2` (simultaneous prime-sharing triple density) satisfies `18 / 1000 < 1 - x_2`! -/
theorem same_fibre_three_absent_benchmark
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    {x₁ x₂ B_rho : ℚ}
    (hx₁0 : 0 ≤ x₁) (hx₂0 : 0 ≤ x₂) (hB : B_rho ≤ 7 / 10)
    (hx₁ : x₁ ≤ B_rho + (1 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x₁ + 1 * (1 / 2)))
    (hx₂ : x₂ ≤ B_rho + (2 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x₂ + 1 * (1 / 2))) :
    (17 : ℚ) / 100 < 1 - x₁ ∧ (18 : ℚ) / 1000 < 1 - x₂ := by
  have h1 := same_fibre_pair_density_ge_mod6 P_supp hP hx₁0 (by norm_num) (by norm_num) hx₁
  have h2 := same_fibre_triple_density_ge_mod6 P_supp hP hx₂0 (by norm_num) (by norm_num) hx₂
  constructor
  · linarith
  · linarith

#print axioms same_fibre_good_density_le
#print axioms same_fibre_bad_density_ge
#print axioms same_fibre_bad_density_ge_of_upper
#print axioms same_fibre_bad_density_ge_of_prime_sum
#print axioms same_fibre_pair_density_ge_mod6
#print axioms same_fibre_triple_density_ge_mod6
#print axioms forbid_le_mod6_same_fibre_k_star_density
#print axioms same_fibre_three_absent_benchmark

end CRTSameFibreDensity
