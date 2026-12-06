import CRTArbitraryPrimeLoad

open scoped BigOperators

namespace CRTPrimeLoadCascade

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad

/-! ## Section 1: Generalized Mean-Load Pigeonhole (`mean > k ⇒ ∃ t, k + 1 ≤ E t`) -/

/-- **Generalized Mean-Load Pigeonhole**: for any `k : ℕ`, nonempty finite fibre set `T`, and
integer extra-phase count `E : α → ℕ`, if `(k : ℚ) < (∑ t ∈ T, (E t : ℚ)) / T.card`, then
some fibre `t ∈ T` carries at least `k + 1` extra phases (`k + 1 ≤ E t`). -/
theorem exists_fibre_ge_of_mean_gt {α : Type*} (k : ℕ) (T : Finset α)
    (hT : T.Nonempty) (E : α → ℕ)
    (hmean : (k : ℚ) < (∑ t ∈ T, (E t : ℚ)) / (T.card : ℚ)) :
    ∃ t ∈ T, k + 1 ≤ E t := by
  by_contra hnot
  push Not at hnot
  have hcard_pos : (0 : ℚ) < (T.card : ℚ) := Nat.cast_pos.mpr hT.card_pos
  have hsum : ∑ t ∈ T, (E t : ℚ) ≤ (T.card : ℚ) * (k : ℚ) := by
    calc
      ∑ t ∈ T, (E t : ℚ) ≤ ∑ _t ∈ T, (k : ℚ) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hlek : E t ≤ k := Nat.lt_succ_iff.mp (hnot t ht)
        exact_mod_cast hlek
      _ = (T.card : ℚ) * (k : ℚ) := by simp
  have hdiv : (∑ t ∈ T, (E t : ℚ)) / (T.card : ℚ) ≤ (k : ℚ) := by
    rw [div_le_iff₀ hcard_pos]
    linarith
  linarith

/-! ## Section 2: Symmetric Dual Prices (`π(5) = π(7) = 1/35`, `π(p) = c_p^2 / 2`) -/

/-- Symmetric dual price: assigns `1 / 35` equally to primes `5` and `7`, and `(c_prime p)^2 / 2`
to all other primes `p ∉ {5, 7}`. -/
def symDualPrice (c_prime : ℕ → ℚ) (p : ℕ) : ℚ :=
  if p = 5 ∨ p = 7 then 1 / 35 else (c_prime p) ^ 2 / 2

theorem symDualPrice_nonneg (c_prime : ℕ → ℚ) (p : ℕ) :
    0 ≤ symDualPrice c_prime p := by
  unfold symDualPrice
  split_ifs <;> positivity

/-- Exact total-price preservation: whenever `5, 7 ∈ P_supp` and `c_5 = 4/15`, `c_7 = 3/14`,
`∑ p ∈ P_supp, symDualPrice c_prime p = ∑ p ∈ P_supp, dualPrice c_prime p`. -/
theorem sum_symDualPrice_eq_sum_dualPrice (P_supp : Finset ℕ) (c_prime : ℕ → ℚ)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14) :
    ∑ p ∈ P_supp, symDualPrice c_prime p = ∑ p ∈ P_supp, dualPrice c_prime p := by
  have hsub : ({5, 7} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
  have hrest : ∑ p ∈ P_supp \ {5, 7}, symDualPrice c_prime p =
      ∑ p ∈ P_supp \ {5, 7}, dualPrice c_prime p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hnot : p ≠ 5 ∧ p ≠ 7 := by
      have := (Finset.mem_sdiff.mp hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact this
    unfold symDualPrice dualPrice
    rw [ite_eq_right (by intro h; rcases h with rfl | rfl <;> omega), ite_eq_right hnot.1]
  have hpair : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice c_prime p =
      ∑ p ∈ ({5, 7} : Finset ℕ), dualPrice c_prime p := by
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice dualPrice
    norm_num [hc5, hc7]
  rw [hrest, hpair]

/-- **Symmetric Dual-Price Pair Domination**:
for `c_5 = 4/15`, `c_7 = 3/14`, and `0 ≤ c_q ≤ 15/104` for `q ∉ {5, 7}`,
every distinct pair `p ≠ q` satisfies `c_p * c_q ≤ symDualPrice c_prime p + symDualPrice c_prime q`. -/
theorem symDualPrice_pair_ge_prod {c_prime : ℕ → ℚ} {p q : ℕ} (hpq : p ≠ q)
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hp_le : p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hq_le : q ≠ 5 → q ≠ 7 → 0 ≤ c_prime q ∧ c_prime q ≤ 15 / 104) :
    c_prime p * c_prime q ≤ symDualPrice c_prime p + symDualPrice c_prime q := by
  have haux : ∀ x : ℚ, 0 ≤ x → x ≤ 15 / 104 → (4 / 15 : ℚ) * x ≤ 1 / 35 + x ^ 2 / 2 := by
    intro x hx0 hx11
    have hfact : (1 / 35 + x ^ 2 / 2) - (4 / 15) * x =
        (15 / 104 - x) * (4 / 15 - (15 / 104 + x) / 2) + 387 / 757120 := by ring
    have hnonneg : 0 ≤ (15 / 104 - x) * (4 / 15 - (15 / 104 + x) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  by_cases hp5 : p = 5
  · subst hp5
    by_cases hq7 : q = 7
    · subst hq7; unfold symDualPrice; norm_num [hc5, hc7]
    · obtain ⟨hq0, hq11⟩ := hq_le hpq.symm hq7
      unfold symDualPrice
      rw [ite_eq_left (Or.inl rfl), ite_eq_right (by intro h; rcases h with rfl | rfl <;> contradiction), hc5]
      exact haux (c_prime q) hq0 hq11
  · by_cases hp7 : p = 7
    · subst hp7
      by_cases hq5 : q = 5
      · subst hq5; unfold symDualPrice; norm_num [hc5, hc7]
      · obtain ⟨hq0, hq11⟩ := hq_le hq5 hpq.symm
        unfold symDualPrice
        rw [ite_eq_left (Or.inr rfl), ite_eq_right (by intro h; rcases h with rfl | rfl <;> contradiction), hc7]
        have hle : (3 / 14 : ℚ) * c_prime q ≤ (4 / 15) * c_prime q :=
          mul_le_mul_of_nonneg_right (by norm_num) hq0
        exact hle.trans (haux (c_prime q) hq0 hq11)
    · by_cases hq5 : q = 5
      · subst hq5
        obtain ⟨hp0, hp11⟩ := hp_le hp5 hp7
        unfold symDualPrice
        rw [ite_eq_right (by intro h; rcases h with rfl | rfl <;> contradiction), ite_eq_left (Or.inl rfl), hc5]
        rw [mul_comm, add_comm]
        exact haux (c_prime p) hp0 hp11
      · by_cases hq7 : q = 7
        · subst hq7
          obtain ⟨hp0, hp11⟩ := hp_le hp5 hp7
          unfold symDualPrice
          rw [ite_eq_right (by intro h; rcases h with rfl | rfl <;> contradiction), ite_eq_left (Or.inr rfl), hc7]
          rw [mul_comm, add_comm]
          have hle : (3 / 14 : ℚ) * c_prime p ≤ (4 / 15) * c_prime p :=
            mul_le_mul_of_nonneg_right (by norm_num) hp0
          exact hle.trans (haux (c_prime p) hp0 hp11)
        · unfold symDualPrice
          rw [ite_eq_right (by intro h; rcases h with rfl | rfl <;> contradiction),
            ite_eq_right (by intro h; rcases h with rfl | rfl <;> contradiction)]
          nlinarith [sq_nonneg (c_prime p - c_prime q)]

/-- Symmetric arbitrary-count dual sum bound:
`∑ d ∈ R, c d * A d ≤ ∑ p ∈ P_supp, symDualPrice c_prime p * primeLoad R A p`. -/
theorem arbitrary_count_symDual_sum_le (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104) :
    ∑ d ∈ R, c d * A d ≤ ∑ p ∈ P_supp, symDualPrice c_prime p * primeLoad R A p := by
  have hpt : ∀ d ∈ R, c d ≤ ∑ p ∈ P_supp, if p ∣ d then symDualPrice c_prime p else 0 := by
    intro d hd
    obtain ⟨hne, hp1_mem, hp2_mem, hp1_dvd, hp2_dvd⟩ := hpair d hd
    have hdom := symDualPrice_pair_ge_prod hne hc5 hc7
      (hcp_le (p₁ d) hp1_mem) (hcp_le (p₂ d) hp2_mem)
    have hsub : ({p₁ d, p₂ d} : Finset ℕ) ⊆ P_supp := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_le :
        ∑ p ∈ ({p₁ d, p₂ d} : Finset ℕ), (if p ∣ d then symDualPrice c_prime p else 0) ≤
          ∑ p ∈ P_supp, (if p ∣ d then symDualPrice c_prime p else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by
        by_cases h : p ∣ d
        · rw [ite_eq_left h]; exact symDualPrice_nonneg c_prime p
        · rw [ite_eq_right h]
    rw [Finset.sum_pair hne, ite_eq_left hp1_dvd, ite_eq_left hp2_dvd] at hsum_le
    exact (hc d hd).trans (hdom.trans hsum_le)
  calc
    ∑ d ∈ R, c d * A d
        ≤ ∑ d ∈ R, (∑ p ∈ P_supp, if p ∣ d then symDualPrice c_prime p else 0) * A d :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hpt d hd) (hA0 d hd)
    _ = ∑ d ∈ R, ∑ p ∈ P_supp, if p ∣ d then symDualPrice c_prime p * A d else 0 := by
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
          by_cases h : p ∣ d <;> simp [h]
    _ = ∑ p ∈ P_supp, ∑ d ∈ R, if p ∣ d then symDualPrice c_prime p * A d else 0 :=
          Finset.sum_comm
    _ = ∑ p ∈ P_supp, symDualPrice c_prime p * primeLoad R A p := by
          apply Finset.sum_congr rfl; intro p _
          unfold primeLoad; rw [← Finset.sum_filter, ← Finset.mul_sum]

/-! ## Section 3: Global Arbitrary-`|R|` Dichotomy & Bounded-Small-Primes Theorem -/

/-- **Global Arbitrary-`|R|` Dichotomy**:
with ZERO restriction on `R.card`, EITHER `2 < L_5 + L_7` OR some prime `p ∈ P_supp \ {5, 7}`
carries `1 < L_p`! -/
theorem arbitrary_count_dichotomy_L5_L7_or_ge11 (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hU : ∑ p ∈ P_supp, symDualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    2 < primeLoad R A 5 + primeLoad R A 7 ∨
      ∃ p ∈ P_supp, p ≠ 5 ∧ p ≠ 7 ∧ 1 < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h57, hge11⟩ := hnot
  have hsub : ({5, 7} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := arbitrary_count_symDual_sum_le R P_supp A c c_prime p₁ p₂
    hA0 hpair hc hc5 hc7 hcp_le
  rw [← Finset.sum_sdiff hsub] at hsum hU
  have hpair_val : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice c_prime p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  have hpair_load : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice c_prime p * primeLoad R A p =
      (1 / 35 : ℚ) * (primeLoad R A 5 + primeLoad R A 7) := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num; ring
  have hrest_le : ∑ p ∈ P_supp \ {5, 7}, symDualPrice c_prime p * primeLoad R A p ≤
      ∑ p ∈ P_supp \ {5, 7}, symDualPrice c_prime p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hp_not := (Finset.mem_sdiff.mp hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
    have hL1 := hge11 p hp_mem hp_not.1 hp_not.2
    have hpi0 := symDualPrice_nonneg c_prime p
    nlinarith
  have hrest_U : ∑ p ∈ P_supp \ {5, 7}, symDualPrice c_prime p ≤ s13DualPriceUpper - 2 / 35 := by
    linarith
  have hnum : (1 / 35 : ℚ) * 2 + (s13DualPriceUpper - 2 / 35) ≤ s13Deficit := by
    unfold s13DualPriceUpper s13Deficit s13Background
    norm_num
  linarith

/-- **Bounded Small Primes Force a Third Prime (`L_5 ≤ 1 ∧ L_7 ≤ 1 ⇒ ∃ p ∉ {5, 7}, 1 < L_p`)**. -/
theorem bounded_small_primes_force_third_prime (R P_supp : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hU : ∑ p ∈ P_supp, symDualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hL5 : primeLoad R A 5 ≤ 1) (hL7 : primeLoad R A 7 ≤ 1) :
    ∃ p ∈ P_supp, p ≠ 5 ∧ p ≠ 7 ∧ 1 < primeLoad R A p := by
  rcases arbitrary_count_dichotomy_L5_L7_or_ge11 R P_supp A c c_prime p₁ p₂
      h5 h7 hA0 hpair hc hc5 hc7 hcp_le hU hdef with h57 | h11
  · linarith
  · exact h11

/-! ## Section 4: Forbidden-Prime Multi-Extra Cascade (`≥ 3`, `≥ 4`, `≥ 6` Simultaneous Extras!) -/

/-- General forbidden-subset load lower bound: if `primeLoad R A p = 0` on `F ⊆ P_supp`,
then some prime `p ∈ P_supp \ F` has `primeLoad R A p > k` whenever
`k * (s13DualPriceUpper - ∑ p ∈ F, symDualPrice c_prime p) ≤ s13Deficit`. -/
theorem forbid_subset_exists_load_gt (R P_supp F : Finset ℕ) (A c c_prime : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ) (k : ℕ)
    (hFsub : F ⊆ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hU : ∑ p ∈ P_supp, symDualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hzero : ∀ p ∈ F, primeLoad R A p = 0)
    (hgap : (k : ℚ) * (s13DualPriceUpper - ∑ p ∈ F, symDualPrice c_prime p) ≤ s13Deficit) :
    ∃ p ∈ P_supp, p ∉ F ∧ (k : ℚ) < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  have hsum := arbitrary_count_symDual_sum_le R P_supp A c c_prime p₁ p₂
    hA0 hpair hc hc5 hc7 hcp_le
  rw [← Finset.sum_sdiff hFsub] at hsum hU
  have hFzero : ∑ p ∈ F, symDualPrice c_prime p * primeLoad R A p = 0 := by
    apply Finset.sum_eq_zero; intro p hp; rw [hzero p hp, mul_zero]
  rw [hFzero, add_zero] at hsum
  have hrest_le : ∑ p ∈ P_supp \ F, symDualPrice c_prime p * primeLoad R A p ≤
      (k : ℚ) * (∑ p ∈ P_supp \ F, symDualPrice c_prime p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hp_not := (Finset.mem_sdiff.mp hp).2
    have hL := hnot p hp_mem hp_not
    have hpi0 := symDualPrice_nonneg c_prime p
    nlinarith
  have hrest_U : ∑ p ∈ P_supp \ F, symDualPrice c_prime p ≤
      s13DualPriceUpper - ∑ p ∈ F, symDualPrice c_prime p := by linarith
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  have hmul : (k : ℚ) * (∑ p ∈ P_supp \ F, symDualPrice c_prime p) ≤
      (k : ℚ) * (s13DualPriceUpper - ∑ p ∈ F, symDualPrice c_prime p) :=
    mul_le_mul_of_nonneg_left hrest_U hk0
  linarith

/-- **Forbidding `{5, 7}` Forces `≥ 3` Simultaneous Extras (`2 < L_p` & `∃ t, 3 ≤ E p t`)**. -/
theorem forbid_5_7_forces_three_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c c_prime : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hU : ∑ p ∈ P_supp, symDualPrice c_prime p ≤ s13DualPriceUpper)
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
  have hFsum : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice c_prime p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  have hgap : ((2 : ℕ) : ℚ) * (s13DualPriceUpper - ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice c_prime p) ≤
      s13Deficit := by
    rw [hFsum]; unfold s13DualPriceUpper s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hpnot, hload⟩ := forbid_subset_exists_load_gt R P_supp {5, 7} A c c_prime p₁ p₂ 2
    hFsub hA0 hpair hc hc5 hc7 hcp_le hU hdef hzero hgap
  rw [hE p hp] at hload
  obtain ⟨t, ht, h3⟩ := exists_fibre_ge_of_mean_gt 2 T hT (E p) hload
  exact ⟨p, hp, hpnot, t, ht, h3⟩

/-- **Forbidding `{5, 7, 11}` Forces `≥ 4` Simultaneous Extras (`3 < L_p` & `∃ t, 4 ≤ E p t`)**. -/
theorem forbid_5_7_11_forces_four_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c c_prime : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp) (h11 : 11 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14) (hc11 : c_prime 11 = 15 / 104)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hU : ∑ p ∈ P_supp, symDualPrice c_prime p ≤ s13DualPriceUpper)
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
  have hFsum : ∑ p ∈ ({5, 7, 11} : Finset ℕ), symDualPrice c_prime p = 2 / 35 + 225 / 21632 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice; norm_num [hc11]
  have hgap : ((3 : ℕ) : ℚ) * (s13DualPriceUpper - ∑ p ∈ ({5, 7, 11} : Finset ℕ), symDualPrice c_prime p) ≤
      s13Deficit := by
    rw [hFsum]; unfold s13DualPriceUpper s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hpnot, hload⟩ := forbid_subset_exists_load_gt R P_supp {5, 7, 11} A c c_prime p₁ p₂ 3
    hFsub hA0 hpair hc hc5 hc7 hcp_le hU hdef hzero hgap
  rw [hE p hp] at hload
  obtain ⟨t, ht, h4⟩ := exists_fibre_ge_of_mean_gt 3 T hT (E p) hload
  exact ⟨p, hp, hpnot, t, ht, h4⟩

/-- **Forbidding `{5, 7, 11, 13}` Forces `≥ 6` Simultaneous Extras (`5 < L_p` & `∃ t, 6 ≤ E p t`)**. -/
theorem forbid_5_7_11_13_forces_six_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c c_prime : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp) (h11 : 11 ∈ P_supp) (h13 : 13 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ c_prime (p₁ d) * c_prime (p₂ d))
    (hc5 : c_prime 5 = 4 / 15) (hc7 : c_prime 7 = 3 / 14)
    (hc11 : c_prime 11 = 15 / 104) (hc13 : c_prime 13 = 44 / 351)
    (hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ c_prime p ∧ c_prime p ≤ 15 / 104)
    (hU : ∑ p ∈ P_supp, symDualPrice c_prime p ≤ s13DualPriceUpper)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hL5 : primeLoad R A 5 = 0) (hL7 : primeLoad R A 7 = 0)
    (hL11 : primeLoad R A 11 = 0) (hL13 : primeLoad R A 13 = 0)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, p ∉ ({5, 7, 11, 13} : Finset ℕ) ∧ ∃ t ∈ T, 6 ≤ E p t := by
  have hFsub : ({5, 7, 11, 13} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hzero : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), primeLoad R A p = 0 := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hFsum : ∑ p ∈ ({5, 7, 11, 13} : Finset ℕ), symDualPrice c_prime p =
      2 / 35 + 225 / 21632 + 968 / 123201 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice; norm_num [hc11, hc13]
  have hgap : ((5 : ℕ) : ℚ) * (s13DualPriceUpper - ∑ p ∈ ({5, 7, 11, 13} : Finset ℕ), symDualPrice c_prime p) ≤
      s13Deficit := by
    rw [hFsum]; unfold s13DualPriceUpper s13Deficit s13Background; norm_num
  obtain ⟨p, hp, hpnot, hload⟩ := forbid_subset_exists_load_gt R P_supp {5, 7, 11, 13} A c c_prime p₁ p₂ 5
    hFsub hA0 hpair hc hc5 hc7 hcp_le hU hdef hzero hgap
  rw [hE p hp] at hload
  obtain ⟨t, ht, h6⟩ := exists_fibre_ge_of_mean_gt 5 T hT (E p) hload
  exact ⟨p, hp, hpnot, t, ht, h6⟩

#print axioms exists_fibre_ge_of_mean_gt
#print axioms sum_symDualPrice_eq_sum_dualPrice
#print axioms symDualPrice_pair_ge_prod
#print axioms arbitrary_count_symDual_sum_le
#print axioms arbitrary_count_dichotomy_L5_L7_or_ge11
#print axioms bounded_small_primes_force_third_prime
#print axioms forbid_subset_exists_load_gt
#print axioms forbid_5_7_forces_three_extras
#print axioms forbid_5_7_11_forces_four_extras
#print axioms forbid_5_7_11_13_forces_six_extras

end CRTPrimeLoadCascade
