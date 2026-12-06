import CRTS13UnconditionalClosure
import CRTMod6TailSharpening

open scoped BigOperators

namespace CRTPrimeGraphChromatic

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening

/-! ## Section 1: Proper `k`-Colorings of the Prime-Sharing Graph `G(R)` -/

/-- A proper `k`-coloring of the prime-sharing graph `G(R)` assigns a color `col d : Fin k` to
each `d ∈ R` such that distinct elements of the same color are pairwise coprime (no shared prime). -/
def IsProperPrimeColoring (R : Finset ℕ) (k : ℕ) (col : ℕ → Fin k) : Prop :=
  ∀ d₁ ∈ R, ∀ d₂ ∈ R, d₁ ≠ d₂ → col d₁ = col d₂ → Nat.Coprime d₁ d₂

/-- Each color class `R.filter (fun d => col d = j)` of a proper coloring is pairwise coprime. -/
theorem colorClass_pairwise_coprime {R : Finset ℕ} {k : ℕ} {col : ℕ → Fin k}
    (hcol : IsProperPrimeColoring R k col) (j : Fin k) :
    Set.Pairwise ((R.filter (fun d => col d = j) : Finset ℕ) : Set ℕ) Nat.Coprime := by
  intro d₁ hd₁ d₂ hd₂ hne
  have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)
  have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)
  exact hcol d₁ h1.1 d₂ h2.1 hne (h1.2.trans h2.2.symm)

/-- **Color-Class Sum Bound Avoiding Forbidden Prime Set `F`**:
if `R_j` is pairwise coprime and no prime in `F` divides any `d ∈ R_j`, then
`∑ d ∈ R_j, c d * A d ≤ 95121 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p`. -/
theorem pairwise_coprime_sum_le_forbid (R_j F : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hF : ∀ p ∈ F, 5 ≤ p ∧ p.Prime)
    (hcop : Set.Pairwise (R_j : Set ℕ) Nat.Coprime)
    (hA0 : ∀ d ∈ R_j, 0 ≤ A d) (hA1 : ∀ d ∈ R_j, A d ≤ 1)
    (hpair : ∀ d ∈ R_j, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R_j, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hforbid : ∀ d ∈ R_j, ∀ p ∈ F, ¬(p ∣ d)) :
    ∑ d ∈ R_j, c d * A d ≤ 95121 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p := by
  let P_j : Finset ℕ := R_j.image p₁ ∪ R_j.image p₂
  have hPj : ∀ p ∈ P_j, 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨(hpair d hd).2.1, (hpair d hd).2.2.1⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨(hpair d hd).2.2.2.1, (hpair d hd).2.2.2.2.1⟩
  have hdisj : Disjoint P_j F := by
    rw [Finset.disjoint_left]
    intro p hpPj hpF
    rcases Finset.mem_union.mp hpPj with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      exact hforbid d hd (p₁ d) hpF (hpair d hd).2.2.2.2.2.1
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      exact hforbid d hd (p₂ d) hpF (hpair d hd).2.2.2.2.2.2
  have hP_all : ∀ p ∈ P_j ∪ F, 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact hPj p h1
    · exact hF p h2
  have hpair_supp : ∀ d ∈ R_j, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_j ∧ p₂ d ∈ P_j ∧ p₁ d ∣ d ∧ p₂ d ∣ d := by
    intro d hd
    refine ⟨(hpair d hd).1,
      Finset.mem_union_left _ (Finset.mem_image_of_mem p₁ hd),
      Finset.mem_union_right _ (Finset.mem_image_of_mem p₂ hd),
      (hpair d hd).2.2.2.2.2.1, (hpair d hd).2.2.2.2.2.2⟩
  have hc5 : s13FirstCap 5 = 4 / 15 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
  have hc7 : s13FirstCap 7 = 3 / 14 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
  have hcp_le : ∀ p ∈ P_j, p ≠ 5 → p ≠ 7 → 0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
    fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hPj p hp).1 (hPj p hp).2 hne5 hne7
  have hsum := arbitrary_count_symDual_sum_le R_j P_j A c s13FirstCap p₁ p₂
    hA0 hpair_supp hc hc5 hc7 hcp_le
  have hle : ∑ p ∈ P_j, symDualPrice s13FirstCap p * primeLoad R_j A p ≤
      ∑ p ∈ P_j, symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hL1 := primeLoad_le_one_of_pairwise_coprime (hPj p hp).2 hcop hA1
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have htot := s13_mod6_infinite_symDualPrice_sum_lt (P_j ∪ F) hP_all
  rw [Finset.sum_union hdisj] at htot
  linarith

/-! ## Section 2: General Chromatic-Number Lower Bound (`χ(G(R)) ≥ k + 1`) -/

/-- **General Prime-Graph Chromatic Lower Bound (`primeGraph_forbid_subset_no_coloring`)**:
if no prime in `F` divides any `d ∈ R`, `s13Deficit < ∑ d ∈ R, c d * A d`, and
`k * (95121 / 10^6 - ∑ p ∈ F, symDualPrice s13FirstCap p) ≤ s13Deficit`, then
NO proper `k`-coloring of the prime-sharing graph `G(R)` exists (`χ(G(R)) ≥ k + 1`)! -/
theorem primeGraph_forbid_subset_no_coloring (R F : Finset ℕ) (k : ℕ)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hF : ∀ p ∈ F, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hforbid : ∀ d ∈ R, ∀ p ∈ F, ¬(p ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hgap : (k : ℚ) * (95121 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p) ≤ s13Deficit) :
    ¬ ∃ col : ℕ → Fin k, IsProperPrimeColoring R k col := by
  rintro ⟨col, hcol⟩
  have hpart : ∑ d ∈ R, c d * A d =
      ∑ j : Fin k, ∑ d ∈ R.filter (fun d => col d = j), c d * A d := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun d _ => Finset.mem_univ (col d)) (fun d => c d * A d)
  have hbound : ∑ j : Fin k, ∑ d ∈ R.filter (fun d => col d = j), c d * A d ≤
      (k : ℚ) * (95121 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p) := by
    calc
      ∑ j : Fin k, ∑ d ∈ R.filter (fun d => col d = j), c d * A d
          ≤ ∑ _j : Fin k, (95121 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsub : ∀ d ∈ R.filter (fun d => col d = j), d ∈ R := fun d hd =>
              (Finset.mem_filter.mp hd).1
            exact pairwise_coprime_sum_le_forbid (R.filter (fun d => col d = j)) F A c p₁ p₂ hF
              (colorClass_pairwise_coprime hcol j)
              (fun d hd => hA0 d (hsub d hd))
              (fun d hd => hA1 d (hsub d hd))
              (fun d hd => hpair d (hsub d hd))
              (fun d hd => hc d (hsub d hd))
              (fun d hd => hforbid d (hsub d hd))
      _ = (k : ℚ) * (95121 / 1000000 - ∑ p ∈ F, symDualPrice s13FirstCap p) := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
  linarith

/-! ## Section 3: Concrete Unconditional Chromatic-Number Cascade (`χ ≥ 2, 3, 4, 5`) -/

/-- **Unconditional `χ(G(R)) ≥ 2` (`primeGraph_chromatic_ge_two`)**:
NO proper `1`-coloring of `G(R)` exists (ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound!). -/
theorem primeGraph_chromatic_ge_two (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ¬ ∃ col : ℕ → Fin 1, IsProperPrimeColoring R 1 col := by
  apply primeGraph_forbid_subset_no_coloring R ∅ 1 A c p₁ p₂
    (by simp) hA0 hA1 hpair hc (by simp) hdef
  simp only [Finset.sum_empty, sub_zero, Nat.cast_one, one_mul]
  unfold s13Deficit s13Background
  norm_num

/-- **Forbidding `{5, 7}` Forces `χ(G(R)) ≥ 3` (`forbid_5_7_no_2coloring`)**:
if no `d ∈ R` is divisible by `5` or `7`, `G(R)` CANNOT be `2`-colored (non-bipartite: MUST
contain an odd cycle of repeating mixed cofactors!). -/
theorem forbid_5_7_no_2coloring (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ¬ ∃ col : ℕ → Fin 2, IsProperPrimeColoring R 2 col := by
  have hF : ∀ p ∈ ({5, 7} : Finset ℕ), 5 ≤ p ∧ p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hforb : ∀ d ∈ R, ∀ p ∈ ({5, 7} : Finset ℕ), ¬(p ∣ d) := by
    intro d hd p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h5 d hd
    · exact h7 d hd
  have hFsum : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  apply primeGraph_forbid_subset_no_coloring R {5, 7} 2 A c p₁ p₂ hF hA0 hA1 hpair hc hforb hdef
  rw [hFsum]; unfold s13Deficit s13Background; norm_num

/-- **Forbidding `{5, 7, 11}` Forces `χ(G(R)) ≥ 4` (`forbid_5_7_11_no_3coloring`)**. -/
theorem forbid_5_7_11_no_3coloring (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d)) (h11 : ∀ d ∈ R, ¬(11 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ¬ ∃ col : ℕ → Fin 3, IsProperPrimeColoring R 3 col := by
  have hF : ∀ p ∈ ({5, 7, 11} : Finset ℕ), 5 ≤ p ∧ p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hforb : ∀ d ∈ R, ∀ p ∈ ({5, 7, 11} : Finset ℕ), ¬(p ∣ d) := by
    intro d hd p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h5 d hd
    · exact h7 d hd
    · exact h11 d hd
  have hFsum : ∑ p ∈ ({5, 7, 11} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 + 225 / 21632 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice s13FirstCap; norm_num
  apply primeGraph_forbid_subset_no_coloring R {5, 7, 11} 3 A c p₁ p₂ hF hA0 hA1 hpair hc hforb hdef
  rw [hFsum]; unfold s13Deficit s13Background; norm_num

/-- **Forbidding `{5, 7, 11, 13}` Forces `χ(G(R)) ≥ 5` (`forbid_5_7_11_13_no_4coloring`)**. -/
theorem forbid_5_7_11_13_no_4coloring (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (h11 : ∀ d ∈ R, ¬(11 ∣ d)) (h13 : ∀ d ∈ R, ¬(13 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ¬ ∃ col : ℕ → Fin 4, IsProperPrimeColoring R 4 col := by
  have hF : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), 5 ≤ p ∧ p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hforb : ∀ d ∈ R, ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), ¬(p ∣ d) := by
    intro d hd p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h5 d hd
    · exact h7 d hd
    · exact h11 d hd
    · exact h13 d hd
  have hFsum : ∑ p ∈ ({5, 7, 11, 13} : Finset ℕ), symDualPrice s13FirstCap p =
      2 / 35 + 225 / 21632 + 968 / 123201 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    unfold symDualPrice s13FirstCap
    norm_num [firstCap_13]
  apply primeGraph_forbid_subset_no_coloring R {5, 7, 11, 13} 4 A c p₁ p₂ hF hA0 hA1 hpair hc hforb hdef
  rw [hFsum]; unfold s13Deficit s13Background; norm_num

#print axioms colorClass_pairwise_coprime
#print axioms pairwise_coprime_sum_le_forbid
#print axioms primeGraph_forbid_subset_no_coloring
#print axioms primeGraph_chromatic_ge_two
#print axioms forbid_5_7_no_2coloring
#print axioms forbid_5_7_11_no_3coloring
#print axioms forbid_5_7_11_13_no_4coloring

end CRTPrimeGraphChromatic
