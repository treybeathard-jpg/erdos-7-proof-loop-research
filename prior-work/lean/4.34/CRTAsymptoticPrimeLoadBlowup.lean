import CRTS13InfiniteTail

open scoped BigOperators

namespace CRTAsymptoticPrimeLoadBlowup

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail

/-! ## Section 1: Exact Positive `S13` Margin `δ = s13Deficit - 95790 / 10^6` -/

/-- Exact positive margin between `s13Deficit` and the unconditional `< 95790 / 10^6` infinite
prime-sum upper bound (`s13Margin ≈ 0.000355832 > 1 / 3000`). -/
def s13Margin : ℚ :=
  s13Deficit - 95790 / 1000000

theorem s13Margin_pos : 0 < s13Margin := by
  unfold s13Margin s13Deficit s13Background
  norm_num

theorem one_div_3000_lt_s13Margin : (1 / 3000 : ℚ) < s13Margin := by
  unfold s13Margin s13Deficit s13Background
  norm_num

/-! ## Section 2: Linear-in-`P_0` Asymptotic Prime-Load Blowup Theorem -/

/-- **Linear-in-`P_0` Prime-Load Blowup (`s13_asymptotic_prime_load_blowup`)**:
for ANY even cutoff `P_0 = 2 * a ≥ 152`, ANY finite set `R` of ANY size, and ANY finite set
`P_supp` of primes `≥ 5`: if NO prime `p ≤ 2 * a` has `primeLoad R A p > 1`, then there MUST
exist a prime `p ∈ P_supp` with `2 * a < p` and
`1 + s13Margin * (2 * a) < primeLoad R A p`! -/
theorem s13_asymptotic_prime_load_blowup (a : ℕ) (ha : 76 ≤ a)
    (R P_supp : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsmall : ∀ p ∈ P_supp, p ≤ 2 * a → primeLoad R A p ≤ 1) :
    ∃ p ∈ P_supp, 2 * a < p ∧ 1 + s13Margin * ((2 * a : ℕ) : ℚ) < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  have hc5 : s13FirstCap 5 = 4 / 15 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
  have hc7 : s13FirstCap 7 = 3 / 14 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
  have hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
    fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hP p hp).1 (hP p hp).2 hne5 hne7
  have hsum := arbitrary_count_symDual_sum_le R P_supp A c s13FirstCap p₁ p₂
    hA0 hpair hc hc5 hc7 hcp_le
  have hsplit_load : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * primeLoad R A p =
      ∑ p ∈ P_supp.filter (· ≤ 2 * a), symDualPrice s13FirstCap p * primeLoad R A p +
      ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p * primeLoad R A p := by
    have h := (Finset.sum_filter_add_sum_filter_not P_supp (· ≤ 2 * a)
      (fun p => symDualPrice s13FirstCap p * primeLoad R A p)).symm
    have hneg : P_supp.filter (fun p => ¬p ≤ 2 * a) = P_supp.filter (2 * a < ·) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at h
    exact h
  have hsplit_pi : ∑ p ∈ P_supp, symDualPrice s13FirstCap p =
      ∑ p ∈ P_supp.filter (· ≤ 2 * a), symDualPrice s13FirstCap p +
      ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p := by
    have h := (Finset.sum_filter_add_sum_filter_not P_supp (· ≤ 2 * a)
      (symDualPrice s13FirstCap)).symm
    have hneg : P_supp.filter (fun p => ¬p ≤ 2 * a) = P_supp.filter (2 * a < ·) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at h
    exact h
  have hle_part : ∑ p ∈ P_supp.filter (· ≤ 2 * a), symDualPrice s13FirstCap p * primeLoad R A p ≤
      ∑ p ∈ P_supp.filter (· ≤ 2 * a), symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hL := hsmall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have hgt_part : ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p * primeLoad R A p ≤
      (1 + s13Margin * ((2 * a : ℕ) : ℚ)) *
        ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hL := hnot p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have htail := s13_tail_symDualPrice_sum_lt a ha P_supp hP
  have h2a_pos : (0 : ℚ) < ((2 * a : ℕ) : ℚ) := by
    have : 0 < 2 * a := by omega
    exact Nat.cast_pos.mpr this
  have hmargin_tail : s13Margin * ((2 * a : ℕ) : ℚ) *
      ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p ≤ s13Margin := by
    have hmul : s13Margin * ((2 * a : ℕ) : ℚ) *
        ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p ≤
        s13Margin * ((2 * a : ℕ) : ℚ) * (1 / ((2 * a : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left htail.le (mul_nonneg s13Margin_pos.le h2a_pos.le)
    have hcancel : s13Margin * ((2 * a : ℕ) : ℚ) * (1 / ((2 * a : ℕ) : ℚ)) = s13Margin := by
      field_simp [h2a_pos.ne']
    linarith
  have htot := s13_infinite_symDualPrice_sum_lt P_supp hP
  have hdef_eq : (95790 / 1000000 : ℚ) + s13Margin = s13Deficit := by
    unfold s13Margin; ring
  linarith

/-! ## Section 3: Quantitative Corollaries & Bounded-Tail Finite-Window Theorem -/

/-- **Concrete `P_0 = 3000` Corollary**:
if no prime `p ≤ 3000` has `primeLoad R A p > 1`, then some prime `p > 3000` has
`primeLoad R A p > 2`, forcing at least `3` simultaneous extra phases on a single live fibre! -/
theorem forbid_le_3000_forces_load_gt_two {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsmall : ∀ p ∈ P_supp, p ≤ 3000 → primeLoad R A p ≤ 1)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, 3000 < p ∧ 2 < primeLoad R A p ∧ ∃ t ∈ T, 3 ≤ E p t := by
  obtain ⟨p, hp, hgt, hload⟩ := s13_asymptotic_prime_load_blowup 1500 (by decide)
    R P_supp A c p₁ p₂ hP hA0 hpair hc hdef hsmall
  have h2 : (2 : ℚ) < 1 + s13Margin * ((2 * 1500 : ℕ) : ℚ) := by
    have := one_div_3000_lt_s13Margin
    push_cast
    linarith
  have hload2 : (2 : ℚ) < primeLoad R A p := h2.trans hload
  have hmean : ((2 : ℕ) : ℚ) < (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ) := by
    rw [← hE p hp]; simpa using hload2
  obtain ⟨t, ht, h3⟩ := exists_fibre_ge_of_mean_gt 2 T hT (E p) hmean
  exact ⟨p, hp, hgt, hload2, t, ht, h3⟩

/-- **Unbounded Simultaneous Extra Phases on a Large Prime (`unbounded_extra_phases_on_large_prime`)**:
for EVERY `k : ℕ`, with explicit cutoff `P_0(k) = 2 * (k * 1500 + 76) = 3000 * k + 152`,
if no prime `p ≤ P_0(k)` has `primeLoad R A p > 1`, then SOME prime `p > P_0(k)` and SOME live
ternary fibre `t ∈ T` MUST carry at least `k + 2` simultaneous extra phases (`k + 2 ≤ E p t`)! -/
theorem unbounded_extra_phases_on_large_prime {α : Type*} (k : ℕ)
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsmall : ∀ p ∈ P_supp, p ≤ 2 * (k * 1500 + 76) → primeLoad R A p ≤ 1)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, 2 * (k * 1500 + 76) < p ∧ ∃ t ∈ T, k + 2 ≤ E p t := by
  let a : ℕ := k * 1500 + 76
  obtain ⟨p, hp, hgt, hload⟩ := s13_asymptotic_prime_load_blowup a (by omega)
    R P_supp A c p₁ p₂ hP hA0 hpair hc hdef hsmall
  have hk1 : ((k + 1 : ℕ) : ℚ) < 1 + s13Margin * ((2 * a : ℕ) : ℚ) := by
    have hmar := one_div_3000_lt_s13Margin
    have hmpos := s13Margin_pos
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have h2a_eq : ((2 * a : ℕ) : ℚ) = (k : ℚ) * 3000 + 152 := by
      dsimp only [a]; push_cast; ring
    rw [h2a_eq, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hmean : ((k + 1 : ℕ) : ℚ) < (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ) := by
    rw [← hE p hp]; exact hk1.trans hload
  obtain ⟨t, ht, hk2⟩ := exists_fibre_ge_of_mean_gt (k + 1) T hT (E p) hmean
  exact ⟨p, hp, hgt, t, ht, hk2⟩

/-- **Bounded-Tail Finite-Window Theorem**:
if all primes `p > 2 * a` (`a ≥ 76`) have load bounded by `M ≤ 1 + s13Margin * (2 * a)`,
then some SMALL prime `p ≤ 2 * a` MUST carry `1 < primeLoad R A p`! -/
theorem bounded_tail_forces_small_prime_load_gt_one (a : ℕ) (ha : 76 ≤ a) (M : ℚ)
    (R P_supp : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (htail : ∀ p ∈ P_supp, 2 * a < p → primeLoad R A p ≤ M)
    (hM : M ≤ 1 + s13Margin * ((2 * a : ℕ) : ℚ)) :
    ∃ p ∈ P_supp, p ≤ 2 * a ∧ 1 < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  obtain ⟨p, hp, hgt, hload⟩ := s13_asymptotic_prime_load_blowup a ha
    R P_supp A c p₁ p₂ hP hA0 hpair hc hdef hnot
  have hle := (htail p hp hgt).trans hM
  linarith

#print axioms s13Margin_pos
#print axioms one_div_3000_lt_s13Margin
#print axioms s13_asymptotic_prime_load_blowup
#print axioms forbid_le_3000_forces_load_gt_two
#print axioms unbounded_extra_phases_on_large_prime
#print axioms bounded_tail_forces_small_prime_load_gt_one

end CRTAsymptoticPrimeLoadBlowup
