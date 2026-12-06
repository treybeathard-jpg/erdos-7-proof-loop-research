import CRT3AdicBallNesting

open scoped BigOperators

namespace CRTSameFibreAllHeads

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTMod6TailSharpening CRTSameFibreDensity CRT3AdicBallNesting

/-! ## Section 1: Zero-Table `mod 6` Forbidden-Small-Prime Dual-Price Sum Bounds -/

/-- **Zero-Table `{5, 7}`-Forbidden Infinite Dual-Price Sum Bound
(`s13_mod6_forbid_5_7_symDualPrice_sum_lt`)**:
for ANY finite set `P_supp` of primes `≥ 5` avoiding `5` and `7`,
`∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 1000000 - 2 / 35`. -/
theorem s13_mod6_forbid_5_7_symDualPrice_sum_lt (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∉ P_supp) (h7 : 7 ∉ P_supp) :
    ∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 1000000 - 2 / 35 := by
  let P' : Finset ℕ := P_supp ∪ {5, 7}
  have hP' : ∀ p ∈ P', 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hp57
    · exact hP p hpS
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp57
      rcases hp57 with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hdisj : Disjoint P_supp {5, 7} := by
    rw [Finset.disjoint_left]
    intro p hpS hp57
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp57
    rcases hp57 with rfl | rfl
    · exact h5 hpS
    · exact h7 hpS
  have htot := s13_mod6_infinite_symDualPrice_sum_lt P' hP'
  rw [Finset.sum_union hdisj] at htot
  have h57 : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  linarith

/-- **Zero-Table `{5, 7, 11}`-Forbidden Infinite Dual-Price Sum Bound
(`s13_mod6_forbid_5_7_11_symDualPrice_sum_lt`)**:
for ANY finite set `P_supp` of primes `≥ 5` avoiding `5, 7, 11`,
`∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 1000000 - 2 / 35 - 225 / 21632`. -/
theorem s13_mod6_forbid_5_7_11_symDualPrice_sum_lt (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∉ P_supp) (h7 : 7 ∉ P_supp) (h11 : 11 ∉ P_supp) :
    ∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 1000000 - 2 / 35 - 225 / 21632 := by
  let P' : Finset ℕ := P_supp ∪ {5, 7, 11}
  have hP' : ∀ p ∈ P', 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpF
    · exact hP p hpS
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpF
      rcases hpF with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hdisj : Disjoint P_supp {5, 7, 11} := by
    rw [Finset.disjoint_left]
    intro p hpS hpF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpF
    rcases hpF with rfl | rfl | rfl
    · exact h5 hpS
    · exact h7 hpS
    · exact h11 hpS
  have htot := s13_mod6_infinite_symDualPrice_sum_lt P' hP'
  rw [Finset.sum_union hdisj] at htot
  have hFsum : ∑ p ∈ ({5, 7, 11} : Finset ℕ), symDualPrice s13FirstCap p =
      2 / 35 + 225 / 21632 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice s13FirstCap; norm_num
  linarith

/-! ## Section 2: Closing Codex L214's Disjoint `3/9` Head Gap Across ALL Ternary Heads -/

/-- **All-Heads Simultaneous Pair Density (`forbid_5_7_all_heads_pair_density_gt`)**:
even at the worst-case disjoint `3/9` head (`B_rho ≤ s13Background`, `U = 2/3`, `rho = 1`,
`k = 1`), forbidding `{5, 7}` from `P_supp` proves `34 / 1000 < 1 - x` (`> 3.4%` of ALL live
ternary fibres carry a simultaneous prime-sharing pair — closing Codex L214's disjoint `3/9`
head gap unconditionally across all ternary heads!). -/
theorem forbid_5_7_all_heads_pair_density_gt
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∉ P_supp) (h7 : 7 ∉ P_supp)
    {x B_rho : ℚ} (hx0 : 0 ≤ x) (hB : B_rho ≤ s13Background)
    (hx : x ≤ B_rho + (1 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + (2 / 3) * 1)) :
    (34 : ℚ) / 1000 < 1 - x := by
  have hS := s13_mod6_forbid_5_7_symDualPrice_sum_lt P_supp hP h5 h7
  have hbound := same_fibre_bad_density_ge_of_upper hx0 (by norm_num) (by norm_num) hx hS.le
    (by norm_num)
  have hnum : (34 : ℚ) / 1000 <
      (1 - s13Background - ((1 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35) * (1 + (2 / 3) * 1)) /
        (1 - ((1 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35)) := by
    unfold s13Background; norm_num
  have hmono :
      (1 - s13Background - ((1 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35) * (1 + (2 / 3) * 1)) /
        (1 - ((1 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35)) ≤
      (1 - B_rho - ((1 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35) * (1 + (2 / 3) * 1)) /
        (1 - ((1 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35)) := by
    apply div_le_div_of_nonneg_right (by linarith) (by norm_num)
  linarith

/-- **All-Heads Simultaneous Triple Density (`forbid_5_7_11_all_heads_triple_density_gt`)**:
even at the worst-case disjoint `3/9` head (`B_rho ≤ s13Background`, `U = 2/3`, `rho = 1`,
`k = 2`), forbidding `{5, 7, 11}` from `P_supp` proves `4 / 1000 < 1 - x` (`> 0.4%` of ALL live
ternary fibres carry a simultaneous prime-sharing TRIPLE of 3 distinct repeating mixed labels!). -/
theorem forbid_5_7_11_all_heads_triple_density_gt
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∉ P_supp) (h7 : 7 ∉ P_supp) (h11 : 11 ∉ P_supp)
    {x B_rho : ℚ} (hx0 : 0 ≤ x) (hB : B_rho ≤ s13Background)
    (hx : x ≤ B_rho + (2 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + (2 / 3) * 1)) :
    (4 : ℚ) / 1000 < 1 - x := by
  have hS := s13_mod6_forbid_5_7_11_symDualPrice_sum_lt P_supp hP h5 h7 h11
  have hbound := same_fibre_bad_density_ge_of_upper hx0 (by norm_num) (by norm_num) hx hS.le
    (by norm_num)
  have hnum : (4 : ℚ) / 1000 <
      (1 - s13Background -
          ((2 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35 - 225 / 21632) * (1 + (2 / 3) * 1)) /
        (1 - ((2 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35 - 225 / 21632)) := by
    unfold s13Background; norm_num
  have hmono :
      (1 - s13Background -
          ((2 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35 - 225 / 21632) * (1 + (2 / 3) * 1)) /
        (1 - ((2 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35 - 225 / 21632)) ≤
      (1 - B_rho -
          ((2 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35 - 225 / 21632) * (1 + (2 / 3) * 1)) /
        (1 - ((2 : ℕ) : ℚ) * (95121 / 1000000 - 2 / 35 - 225 / 21632)) := by
    apply div_le_div_of_nonneg_right (by linarith) (by norm_num)
  linarith

/-! ## Section 3: `3`-Absent Quintuple Simultaneous Prime-Sharing Cascade (`k = 1, 2, 3, 4`) -/

/-- **`3`-Absent `{5, 7}`-Forbidden Simultaneous Pair/Triple/Quadruple/Quintuple Density Cascade
(`forbid_5_7_no3_quintuple_density_gt`)**:
when `3` is absent (`B_rho ≤ 7 / 10`, `U = 1`, `rho = 3 / 5`), forbidding `{5, 7}` from `P_supp`
simultaneously forces:
- `24 / 100 < 1 - x₁` (`> 24%` simultaneous prime-sharing pairs),
- `19 / 100 < 1 - x₂` (`> 19%` simultaneous prime-sharing triples),
- `13 / 100 < 1 - x₃` (`> 13%` simultaneous prime-sharing quadruples), AND
- `6 / 100 < 1 - x₄` (`> 6%` simultaneous prime-sharing **quintuples** — 5 distinct repeating
  mixed labels on the SAME live fibre sharing one prime `p ≥ 11`!)! -/
theorem forbid_5_7_no3_quintuple_density_gt
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∉ P_supp) (h7 : 7 ∉ P_supp)
    {x₁ x₂ x₃ x₄ B_rho : ℚ}
    (hx₁0 : 0 ≤ x₁) (hx₂0 : 0 ≤ x₂) (hx₃0 : 0 ≤ x₃) (hx₄0 : 0 ≤ x₄)
    (hB : B_rho ≤ 7 / 10)
    (hx₁ : x₁ ≤ B_rho + (1 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x₁ + 1 * (3 / 5)))
    (hx₂ : x₂ ≤ B_rho + (2 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x₂ + 1 * (3 / 5)))
    (hx₃ : x₃ ≤ B_rho + (3 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x₃ + 1 * (3 / 5)))
    (hx₄ : x₄ ≤ B_rho + (4 : ℕ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x₄ + 1 * (3 / 5))) :
    (24 : ℚ) / 100 < 1 - x₁ ∧
      (19 : ℚ) / 100 < 1 - x₂ ∧
      (13 : ℚ) / 100 < 1 - x₃ ∧
      (6 : ℚ) / 100 < 1 - x₄ := by
  have hS := s13_mod6_forbid_5_7_symDualPrice_sum_lt P_supp hP h5 h7
  have h1 := same_fibre_bad_density_ge_of_upper hx₁0 (by norm_num) (by norm_num) hx₁ hS.le
    (by norm_num)
  have h2 := same_fibre_bad_density_ge_of_upper hx₂0 (by norm_num) (by norm_num) hx₂ hS.le
    (by norm_num)
  have h3 := same_fibre_bad_density_ge_of_upper hx₃0 (by norm_num) (by norm_num) hx₃ hS.le
    (by norm_num)
  have h4 := same_fibre_bad_density_ge_of_upper hx₄0 (by norm_num) (by norm_num) hx₄ hS.le
    (by norm_num)
  norm_num at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms s13_mod6_forbid_5_7_symDualPrice_sum_lt
#print axioms s13_mod6_forbid_5_7_11_symDualPrice_sum_lt
#print axioms forbid_5_7_all_heads_pair_density_gt
#print axioms forbid_5_7_11_all_heads_triple_density_gt
#print axioms forbid_5_7_no3_quintuple_density_gt

end CRTSameFibreAllHeads
