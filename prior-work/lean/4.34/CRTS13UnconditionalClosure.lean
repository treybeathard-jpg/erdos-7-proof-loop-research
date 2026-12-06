import CRTS13InfiniteTail

open scoped BigOperators

namespace CRTS13UnconditionalClosure

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail

/-! ## Section 1: Zero-`hU` Arbitrary-Count Pairwise-Coprime Impossibility & Shared-Prime Theorem -/

/-- If `R` is pairwise coprime and `p.Prime`, at most one `d ∈ R` is divisible by `p`,
so `(R.filter (p ∣ ·)).card ≤ 1` and `primeLoad R A p ≤ 1` whenever `A d ≤ 1`. -/
theorem primeLoad_le_one_of_pairwise_coprime {R : Finset ℕ} {A : ℕ → ℚ} {p : ℕ}
    (hp : p.Prime)
    (hcop : Set.Pairwise (R : Set ℕ) Nat.Coprime)
    (hA1 : ∀ d ∈ R, A d ≤ 1) :
    primeLoad R A p ≤ 1 := by
  unfold primeLoad
  have hsub : (R.filter (p ∣ ·)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d₁ hd₁ d₂ hd₂
    by_contra hne
    have hd1_mem := (Finset.mem_filter.mp hd₁).1
    have hd2_mem := (Finset.mem_filter.mp hd₂).1
    have hd1_dvd := (Finset.mem_filter.mp hd₁).2
    have hd2_dvd := (Finset.mem_filter.mp hd₂).2
    have hgcd : Nat.Coprime d₁ d₂ := hcop hd1_mem hd2_mem hne
    have hdvd1 : p ∣ 1 := hgcd.gcd_eq_one ▸ Nat.dvd_gcd hd1_dvd hd2_dvd
    exact hp.not_dvd_one hdvd1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsub with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    norm_num
  · obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp h1
    have hd_mem : d ∈ R := by
      have : d ∈ R.filter (p ∣ ·) := by rw [hd_eq]; exact Finset.mem_singleton_self d
      exact (Finset.mem_filter.mp this).1
    rw [hd_eq, Finset.sum_singleton]
    exact hA1 d hd_mem

/-- **Zero-`hU` Arbitrary-Count Pairwise-Coprime Impossibility (`ZERO 60k table`)**:
for ANY finite set `R` of ANY size, if `R` is pairwise coprime and each `d ∈ R` has two distinct
prime divisors `p₁ d, p₂ d ≥ 5` with `c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d)` and
`0 ≤ A d ≤ 1`, then `∑ d ∈ R, c d * A d < s13Deficit`! -/
theorem s13_unconditional_pairwise_coprime_sum_lt_deficit (R : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hcop : Set.Pairwise (R : Set ℕ) Nat.Coprime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d)) :
    ∑ d ∈ R, c d * A d < s13Deficit := by
  let P_supp : Finset ℕ := R.image p₁ ∪ R.image p₂
  have hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨(hpair d hd).2.1, (hpair d hd).2.2.1⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨(hpair d hd).2.2.2.1, (hpair d hd).2.2.2.2.1⟩
  have hpair_supp : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d := by
    intro d hd
    refine ⟨(hpair d hd).1,
      Finset.mem_union_left _ (Finset.mem_image_of_mem p₁ hd),
      Finset.mem_union_right _ (Finset.mem_image_of_mem p₂ hd),
      (hpair d hd).2.2.2.2.2.1, (hpair d hd).2.2.2.2.2.2⟩
  have hc5 : s13FirstCap 5 = 4 / 15 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
  have hc7 : s13FirstCap 7 = 3 / 14 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
  have hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
    fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hP p hp).1 (hP p hp).2 hne5 hne7
  have hsum := arbitrary_count_symDual_sum_le R P_supp A c s13FirstCap p₁ p₂
    hA0 hpair_supp hc hc5 hc7 hcp_le
  have hle : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * primeLoad R A p ≤
      ∑ p ∈ P_supp, symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hL1 := primeLoad_le_one_of_pairwise_coprime (hP p hp).2 hcop hA1
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have hU := s13_infinite_symDualPrice_sum_lt_deficit P_supp hP
  linarith

/-- **Zero-`hU` Pairwise-Coprime Impossibility (Contradiction Form)**. -/
theorem s13_unconditional_pairwise_coprime_impossible (R : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hcop : Set.Pairwise (R : Set ℕ) Nat.Coprime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d)) :
    ¬ (s13Deficit < ∑ d ∈ R, c d * A d) :=
  not_lt_of_ge (s13_unconditional_pairwise_coprime_sum_lt_deficit R A c p₁ p₂ hcop hA0 hA1 hpair hc).le

/-- **Zero-`hU` Shared-Prime Forcing Theorem (Arbitrary `|R|`)**:
any finite set `R` of odd mixed labels covering `s13Deficit` MUST contain two distinct labels
`d₁ ≠ d₂` that are NOT coprime (i.e., share a prime factor `p ≥ 5`)! -/
theorem s13_unconditional_exists_shared_prime (R : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ d₁ ∈ R, ∃ d₂ ∈ R, d₁ ≠ d₂ ∧ ¬ Nat.Coprime d₁ d₂ := by
  by_contra hnot
  push Not at hnot
  have hcop : Set.Pairwise (R : Set ℕ) Nat.Coprime := fun d₁ hd₁ d₂ hd₂ hne =>
    hnot d₁ hd₁ d₂ hd₂ hne
  exact s13_unconditional_pairwise_coprime_impossible R A c p₁ p₂ hcop hA0 hA1 hpair hc hdef

/-! ## Section 2: Zero-`hU` Bounded-Small-Primes & Forbidden-Prime Multi-Extra Cascade -/

/-- **Zero-`hU` Bounded Small Primes Force a Third Prime (`L_5 ≤ 1 ∧ L_7 ≤ 1 ⇒ ∃ p ∉ {5, 7}, 1 < L_p`)**. -/
theorem s13_unconditional_bounded_small_primes_force_third_prime (R P_supp : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hL5 : primeLoad R A 5 ≤ 1) (hL7 : primeLoad R A 7 ≤ 1) :
    ∃ p ∈ P_supp, p ≠ 5 ∧ p ≠ 7 ∧ 1 < primeLoad R A p := by
  rcases s13_unconditional_dichotomy_L5_L7_or_ge11 R P_supp A c p₁ p₂ hP h5 h7 hA0 hpair hc hdef with
    h57 | h11
  · linarith
  · exact h11

/-- Unified zero-`hU` forbidden-subset helper using the unconditional `< 95790 / 1000000` bound. -/
theorem s13_unconditional_forbid_subset_exists_load_gt (R P_supp F : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ) (k : ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hFsub : F ⊆ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hzero : ∀ p ∈ F, primeLoad R A p = 0)
    (hgap : (k : ℚ) * (95790 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p) ≤ s13Deficit) :
    ∃ p ∈ P_supp, p ∉ F ∧ (k : ℚ) < primeLoad R A p := by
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
  have hU := s13_infinite_symDualPrice_sum_lt P_supp hP
  rw [← Finset.sum_sdiff hFsub] at hsum hU
  have hFzero : ∑ p ∈ F, symDualPrice s13FirstCap p * primeLoad R A p = 0 := by
    apply Finset.sum_eq_zero; intro p hp; rw [hzero p hp, mul_zero]
  rw [hFzero, add_zero] at hsum
  have hrest_le : ∑ p ∈ P_supp \ F, symDualPrice s13FirstCap p * primeLoad R A p ≤
      (k : ℚ) * (∑ p ∈ P_supp \ F, symDualPrice s13FirstCap p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hp_not := (Finset.mem_sdiff.mp hp).2
    have hL := hnot p hp_mem hp_not
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have hrest_U : ∑ p ∈ P_supp \ F, symDualPrice s13FirstCap p ≤
      95790 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p := by linarith
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hmul : (k : ℚ) * (∑ p ∈ P_supp \ F, symDualPrice s13FirstCap p) ≤
      (k : ℚ) * (95790 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p) :=
    mul_le_mul_of_nonneg_left hrest_U hk0
  linarith

/-- **Zero-`hU` Forbidding `{5, 7}` Forces `≥ 3` Simultaneous Extras (`∃ p ∉ {5, 7}, ∃ t ∈ T, 3 ≤ E p t`)**. -/
theorem s13_unconditional_forbid_5_7_forces_three_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hL5 : primeLoad R A 5 = 0) (hL7 : primeLoad R A 7 = 0)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, p ∉ ({5, 7} : Finset ℕ) ∧ ∃ t ∈ T, 3 ≤ E p t := by
  have hFsub : ({5, 7} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hzero : ∀ p ∈ ({5, 7} : Finset ℕ), primeLoad R A p = 0 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hFsum : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  have hgap : ((2 : ℕ) : ℚ) * (95790 / 1000000 - ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p) ≤
      s13Deficit := by
    rw [hFsum]; unfold s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hpnot, hload⟩ := s13_unconditional_forbid_subset_exists_load_gt
    R P_supp {5, 7} A c p₁ p₂ 2 hP hFsub hA0 hpair hc hdef hzero hgap
  rw [hE p hp] at hload
  obtain ⟨t, ht, h3⟩ := exists_fibre_ge_of_mean_gt 2 T hT (E p) hload
  exact ⟨p, hp, hpnot, t, ht, h3⟩

/-- **Zero-`hU` Forbidding `{5, 7, 11}` Forces `≥ 4` Simultaneous Extras (`∃ p ∉ {5, 7, 11}, ∃ t ∈ T, 4 ≤ E p t`)**. -/
theorem s13_unconditional_forbid_5_7_11_forces_four_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp) (h11 : 11 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hL5 : primeLoad R A 5 = 0) (hL7 : primeLoad R A 7 = 0) (hL11 : primeLoad R A 11 = 0)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, p ∉ ({5, 7, 11} : Finset ℕ) ∧ ∃ t ∈ T, 4 ≤ E p t := by
  have hFsub : ({5, 7, 11} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hzero : ∀ p ∈ ({5, 7, 11} : Finset ℕ), primeLoad R A p = 0 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hFsum : ∑ p ∈ ({5, 7, 11} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 + 225 / 21632 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice s13FirstCap; norm_num
  have hgap : ((3 : ℕ) : ℚ) * (95790 / 1000000 - ∑ p ∈ ({5, 7, 11} : Finset ℕ), symDualPrice s13FirstCap p) ≤
      s13Deficit := by
    rw [hFsum]; unfold s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hpnot, hload⟩ := s13_unconditional_forbid_subset_exists_load_gt
    R P_supp {5, 7, 11} A c p₁ p₂ 3 hP hFsub hA0 hpair hc hdef hzero hgap
  rw [hE p hp] at hload
  obtain ⟨t, ht, h4⟩ := exists_fibre_ge_of_mean_gt 3 T hT (E p) hload
  exact ⟨p, hp, hpnot, t, ht, h4⟩

/-- **Zero-`hU` Forbidding `{5, 7, 11, 13}` Forces `≥ 5` Simultaneous Extras (`∃ p ∉ {5, 7, 11, 13}, ∃ t ∈ T, 5 ≤ E p t`)**. -/
theorem s13_unconditional_forbid_5_7_11_13_forces_five_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp) (h11 : 11 ∈ P_supp) (h13 : 13 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hL5 : primeLoad R A 5 = 0) (hL7 : primeLoad R A 7 = 0)
    (hL11 : primeLoad R A 11 = 0) (hL13 : primeLoad R A 13 = 0)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, p ∉ ({5, 7, 11, 13} : Finset ℕ) ∧ ∃ t ∈ T, 5 ≤ E p t := by
  have hFsub : ({5, 7, 11, 13} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hzero : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), primeLoad R A p = 0 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hFsum : ∑ p ∈ ({5, 7, 11, 13} : Finset ℕ), symDualPrice s13FirstCap p =
      2 / 35 + 225 / 21632 + 968 / 123201 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice s13FirstCap
    norm_num [firstCap_13]
  have hgap : ((4 : ℕ) : ℚ) * (95790 / 1000000 - ∑ p ∈ ({5, 7, 11, 13} : Finset ℕ), symDualPrice s13FirstCap p) ≤
      s13Deficit := by
    rw [hFsum]; unfold s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hpnot, hload⟩ := s13_unconditional_forbid_subset_exists_load_gt
    R P_supp {5, 7, 11, 13} A c p₁ p₂ 4 hP hFsub hA0 hpair hc hdef hzero hgap
  rw [hE p hp] at hload
  obtain ⟨t, ht, h5'⟩ := exists_fibre_ge_of_mean_gt 4 T hT (E p) hload
  exact ⟨p, hp, hpnot, t, ht, h5'⟩

#print axioms primeLoad_le_one_of_pairwise_coprime
#print axioms s13_unconditional_pairwise_coprime_sum_lt_deficit
#print axioms s13_unconditional_pairwise_coprime_impossible
#print axioms s13_unconditional_exists_shared_prime
#print axioms s13_unconditional_bounded_small_primes_force_third_prime
#print axioms s13_unconditional_forbid_subset_exists_load_gt
#print axioms s13_unconditional_forbid_5_7_forces_three_extras
#print axioms s13_unconditional_forbid_5_7_11_forces_four_extras
#print axioms s13_unconditional_forbid_5_7_11_13_forces_five_extras

end CRTS13UnconditionalClosure
