import CRTTop52CapTable

open scoped BigOperators

namespace CRTTwoRepeatElimination

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable

/-! ## Section 1: Exact Cofactor Cap Hierarchy Directly from `MixedCapSchedule.cofactorCap` -/

private theorem cofactorCap_nonneg_of_coprime_six {d : ℕ} (hc : d.Coprime 6) :
    0 ≤ cofactorCap d := by
  unfold cofactorCap
  refine Finset.prod_nonneg fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpc := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  have hp5 : 5 ≤ p := by
    by_contra hn
    have h2 := hprime.two_le
    interval_cases p
    · exact (by decide : ¬ Nat.Coprime 2 6) hpc
    · exact (by decide : ¬ Nat.Coprime 3 6) hpc
    · exact (by decide : ¬ Nat.Prime 4) hprime
  exact (depthCap_le_firstCap p (d.factorization p) hp5 hprime).1

/-- Universal exterior mixed cofactor cap ceiling: `cofactorCap d ≤ 2 / 35`. -/
theorem cofactorCap_le_35 {d : ℕ} (hc : d.Coprime 6) (hmix : d.primeFactors.Nontrivial) :
    cofactorCap d ≤ 2 / 35 :=
  coprime_mixed_cofactor_cap_le d hc hmix

/-- Second-largest exterior mixed cofactor cap: for `d ≠ 35`, `cofactorCap d ≤ 3 / 88` (`= cofactorCap 55`). -/
theorem cofactorCap_le_of_ne_35 {d : ℕ} (hc : d.Coprime 6) (hmix : d.primeFactors.Nontrivial)
    (hne35 : d ≠ 35) :
    cofactorCap d ≤ 3 / 88 := by
  by_cases hd : d ∈ top52Set
  · rw [cofactorCap_eq_leadingCaps hd]
    have hget := top52Index_getElem hd
    have hne0 : (top52Index d).val ≠ 0 := by
      intro h0
      have : top52List[0] = d := by simpa [h0] using hget
      exact hne35 this.symm
    have h1le : 1 ≤ (top52Index d).val := by omega
    have hle := list_pairwise_ge_getElem leadingCaps_pairwise_ge h1le (top52Index d).isLt
    exact hle.trans (show leadingCaps[1]'(by decide) ≤ 3 / 88 from le_refl _)
  · exact (cofactorCap_le_tailCapU_of_not_mem_top52 hc hmix hd).trans (by unfold tailCapU; norm_num)

/-- Third-largest exterior mixed cofactor cap: for `d ≠ 35, 55`, `cofactorCap d ≤ 176 / 5265` (`= cofactorCap 65`). -/
theorem cofactorCap_le_of_ne_35_55 {d : ℕ} (hc : d.Coprime 6) (hmix : d.primeFactors.Nontrivial)
    (hne35 : d ≠ 35) (hne55 : d ≠ 55) :
    cofactorCap d ≤ 176 / 5265 := by
  by_cases hd : d ∈ top52Set
  · rw [cofactorCap_eq_leadingCaps hd]
    have hget := top52Index_getElem hd
    have hne0 : (top52Index d).val ≠ 0 := by
      intro h0
      have : top52List[0] = d := by simpa [h0] using hget
      exact hne35 this.symm
    have hne1 : (top52Index d).val ≠ 1 := by
      intro h1
      have : top52List[1] = d := by simpa [h1] using hget
      exact hne55 this.symm
    have h2le : 2 ≤ (top52Index d).val := by omega
    have hle := list_pairwise_ge_getElem leadingCaps_pairwise_ge h2le (top52Index d).isLt
    exact hle.trans (show leadingCaps[2]'(by decide) ≤ 176 / 5265 from le_refl _)
  · exact (cofactorCap_le_tailCapU_of_not_mem_top52 hc hmix hd).trans (by unfold tailCapU; norm_num)

/-- Fourth-largest exterior mixed cofactor cap: for `d ≠ 35, 55, 65`, `cofactorCap d ≤ 135 / 4928` (`= cofactorCap 77`). -/
theorem cofactorCap_le_of_ne_35_55_65 {d : ℕ} (hc : d.Coprime 6) (hmix : d.primeFactors.Nontrivial)
    (hne35 : d ≠ 35) (hne55 : d ≠ 55) (hne65 : d ≠ 65) :
    cofactorCap d ≤ 135 / 4928 := by
  by_cases hd : d ∈ top52Set
  · rw [cofactorCap_eq_leadingCaps hd]
    have hget := top52Index_getElem hd
    have hne0 : (top52Index d).val ≠ 0 := by
      intro h0
      have : top52List[0] = d := by simpa [h0] using hget
      exact hne35 this.symm
    have hne1 : (top52Index d).val ≠ 1 := by
      intro h1
      have : top52List[1] = d := by simpa [h1] using hget
      exact hne55 this.symm
    have hne2 : (top52Index d).val ≠ 2 := by
      intro h2
      have : top52List[2] = d := by simpa [h2] using hget
      exact hne65 this.symm
    have h3le : 3 ≤ (top52Index d).val := by omega
    have hle := list_pairwise_ge_getElem leadingCaps_pairwise_ge h3le (top52Index d).isLt
    exact hle.trans (show leadingCaps[3]'(by decide) ≤ 135 / 4928 from le_refl _)
  · exact (cofactorCap_le_tailCapU_of_not_mem_top52 hc hmix hd).trans (by unfold tailCapU; norm_num)

/-! ## Section 2: Exact One-Repeat and Two-Repeat Sum Ceilings -/

theorem one_repeat_sum_le {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 1) :
    ∑ d ∈ R, cofactorCap d ≤ 2 / 35 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton]
    have ha := hR a (Finset.mem_singleton_self a)
    exact cofactorCap_le_35 ha.1 ha.2

theorem two_repeat_sum_le {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 2) :
    ∑ d ∈ R, cofactorCap d ≤ 2 / 35 + 3 / 88 := by
  by_cases h1 : R.card ≤ 1
  · exact (one_repeat_sum_le hR h1).trans (by norm_num)
  · have h2 : R.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hab]
    have ha := hR a (by simp)
    have hb := hR b (by simp)
    by_cases ha35 : a = 35
    · have hb35 : b ≠ 35 := fun h => hab (ha35.trans h.symm)
      linarith [cofactorCap_le_35 ha.1 ha.2, cofactorCap_le_of_ne_35 hb.1 hb.2 hb35]
    · linarith [cofactorCap_le_of_ne_35 ha.1 ha.2 ha35, cofactorCap_le_35 hb.1 hb.2]

theorem two_repeat_sum_le_without_35 {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 2) (h35 : 35 ∉ R) :
    ∑ d ∈ R, cofactorCap d ≤ 3 / 88 + 176 / 5265 := by
  by_cases h1 : R.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1'
      rw [Finset.sum_singleton]
      have ha := hR a (Finset.mem_singleton_self a)
      have ha35 : a ≠ 35 := fun h => h35 (by simp [h])
      exact (cofactorCap_le_of_ne_35 ha.1 ha.2 ha35).trans (by norm_num)
  · have h2 : R.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hab]
    have ha := hR a (by simp)
    have hb := hR b (by simp)
    have ha35 : a ≠ 35 := fun h => h35 (by simp [h])
    have hb35 : b ≠ 35 := fun h => h35 (by simp [h])
    by_cases ha55 : a = 55
    · have hb55 : b ≠ 55 := fun h => hab (ha55.trans h.symm)
      linarith [cofactorCap_le_of_ne_35 ha.1 ha.2 ha35,
        cofactorCap_le_of_ne_35_55 hb.1 hb.2 hb35 hb55]
    · linarith [cofactorCap_le_of_ne_35_55 ha.1 ha.2 ha35 ha55,
        cofactorCap_le_of_ne_35 hb.1 hb.2 hb35]

/-- **Sharp Two-Repeat Sum Ceiling Outside `35 ∈ R` and `R = {55, 65}`**:
any set `R` of at most 2 odd mixed cofactors with `35 ∉ R` and `R ≠ {55, 65}` satisfies
`∑ d ∈ R, cofactorCap d ≤ 3 / 88 + 135 / 4928 = 303 / 4928`. -/
theorem two_repeat_sum_le_without_35_55_65 {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 2) (h35 : 35 ∉ R) (hne5565 : R ≠ ({55, 65} : Finset ℕ)) :
    ∑ d ∈ R, cofactorCap d ≤ 3 / 88 + 135 / 4928 := by
  by_cases h1 : R.card ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; norm_num
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1'
      rw [Finset.sum_singleton]
      have ha := hR a (Finset.mem_singleton_self a)
      have ha35 : a ≠ 35 := fun h => h35 (by simp [h])
      exact (cofactorCap_le_of_ne_35 ha.1 ha.2 ha35).trans (by norm_num)
  · have h2 : R.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    rw [Finset.sum_pair hab]
    have ha := hR a (by simp)
    have hb := hR b (by simp)
    have ha35 : a ≠ 35 := fun h => h35 (by simp [h])
    have hb35 : b ≠ 35 := fun h => h35 (by simp [h])
    by_cases ha_in : a = 55 ∨ a = 65
    · have hb_not : b ≠ 55 ∧ b ≠ 65 := by
        rcases ha_in with rfl | rfl
        · refine ⟨hab.symm, fun hb65 => hne5565 ?_⟩
          subst hb65; rfl
        · refine ⟨fun hb55 => hne5565 ?_, hab.symm⟩
          subst hb55; ext x; simp [or_comm]
      linarith [cofactorCap_le_of_ne_35 ha.1 ha.2 ha35,
        cofactorCap_le_of_ne_35_55_65 hb.1 hb.2 hb35 hb_not.1 hb_not.2]
    · push Not at ha_in
      linarith [cofactorCap_le_of_ne_35_55_65 ha.1 ha.2 ha35 ha_in.1 ha_in.2,
        cofactorCap_le_of_ne_35 hb.1 hb.2 hb35]

/-! ## Section 3: Unconditional `120k` Occupancy Impossibility & `35 ∈ R ∨ R = {55, 65}` Dichotomy -/

/-- Exact audited `120k` occupancy from `repeat-cutoff-120000.json` (`48f15ebc...`). -/
def occupancy120k : ℚ :=
  1687738631863731744051541157081443 / 1807052247000000000000000000000000

/-- Exact audited `120k` repeating-cofactor deficit `1 - occupancy120k ≈ 0.066026655`. -/
def deficit120k : ℚ :=
  1 - occupancy120k

/-- **Zero-Repeat Impossibility at `120k`**: `R = ∅` cannot exceed `deficit120k`. -/
theorem zero_repeat_impossible_at_120k :
    ¬ (deficit120k < ∑ d ∈ (∅ : Finset ℕ), cofactorCap d) := by
  rw [Finset.sum_empty]
  unfold deficit120k occupancy120k
  norm_num

/-- **One-Repeat Impossibility at `120k`**:
no set `R` of at most 1 odd mixed cofactor can exceed `deficit120k` (`2/35 < 0.066027`). -/
theorem one_repeat_impossible_at_120k {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 1) :
    ¬ (deficit120k < ∑ d ∈ R, cofactorCap d) := by
  intro hdef
  have hle := one_repeat_sum_le hR hcard
  have hgap : (2 / 35 : ℚ) ≤ deficit120k := by
    unfold deficit120k occupancy120k
    norm_num
  linarith

/-- **Two-Repeat Cardinality Forced to 2 at `120k`**. -/
theorem two_repeat_card_eq_two_at_120k {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 2)
    (hdef : deficit120k < ∑ d ∈ R, cofactorCap d) :
    R.card = 2 := by
  by_contra hne
  exact one_repeat_impossible_at_120k hR (by omega) hdef

/-- **Unconditional `35 ∈ R ∨ R = {55, 65}` Dichotomy Theorem at `120k` Occupancy**:
any finite set `R` of at most 2 odd mixed cofactors (`d.Coprime 6 ∧ d.primeFactors.Nontrivial`)
whose `MixedCapSchedule.cofactorCap` sum exceeds `deficit120k` must satisfy `35 ∈ R ∨ R = {55, 65}`! -/
theorem two_repeat_forces_35_or_55_65 {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 2)
    (hdef : deficit120k < ∑ d ∈ R, cofactorCap d) :
    35 ∈ R ∨ R = ({55, 65} : Finset ℕ) := by
  by_contra hnot
  push Not at hnot
  have hle := two_repeat_sum_le_without_35_55_65 hR hcard hnot.1 hnot.2
  have hgap : (3 / 88 + 135 / 4928 : ℚ) ≤ deficit120k := by
    unfold deficit120k occupancy120k
    norm_num
  linarith

#print axioms cofactorCap_le_35
#print axioms cofactorCap_le_of_ne_35
#print axioms cofactorCap_le_of_ne_35_55
#print axioms cofactorCap_le_of_ne_35_55_65
#print axioms one_repeat_sum_le
#print axioms two_repeat_sum_le
#print axioms two_repeat_sum_le_without_35
#print axioms two_repeat_sum_le_without_35_55_65
#print axioms zero_repeat_impossible_at_120k
#print axioms one_repeat_impossible_at_120k
#print axioms two_repeat_card_eq_two_at_120k
#print axioms two_repeat_forces_35_or_55_65

end CRTTwoRepeatElimination
