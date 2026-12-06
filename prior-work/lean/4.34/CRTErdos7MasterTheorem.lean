import CRTFinalReduction
import CRTTop52CapTable
import CRTTwoRepeatElimination
import CRTS13UnconditionalClosure
import CRTMod6TailSharpening
import CRTPrimeGraphAsymptotic
import CRT3AdicBallNesting

open scoped BigOperators

namespace CRTErdos7MasterTheorem

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening
  CRTPrimeGraphChromatic CRTPrimeGraphCore CRTPrimeGraphCycle CRTPrimeGraphOddCycle
  CRTPrimeGraphMatching CRTPrimeGraphAsymptotic CRTSameFibreDensity CRT3AdicBallNesting

/-! ## Section 1: Unconditional Master Structural Obstruction (ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound) -/

/-- **Unconditional Master Structural Obstruction (`er7_unconditional_master_obstruction`)**:
for ANY finite repeating-label set `R` of ANY size, ANY prime support `P_supp` of primes `≥ 5`,
and ANY nonempty live ternary fibre set `T`, the `S13` deficit `s13Deficit < ∑ d ∈ R, c d * A d`
simultaneously forces:
1. `¬ Set.Pairwise (R : Set ℕ) Nat.Coprime` (shared prime between two distinct labels in `R`),
2. `∃ p ∈ P_supp, 1 < primeLoad R A p ∧ ∃ t ∈ T, 2 ≤ E p t` (some prime `p` carries `≥ 2`
   simultaneous extra phases on a live fibre `t ∈ T`),
3. `χ(G(R)) ≥ 2` (NO proper `1`-coloring of `G(R)`), AND
4. a nonempty `1`-core `H ⊆ R` with `2 ≤ H.card` and `1 ≤ (primeEdges H).card`. -/
theorem er7_unconditional_master_obstruction {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    (¬ Set.Pairwise (R : Set ℕ) Nat.Coprime) ∧
      (∃ p ∈ P_supp, 1 < primeLoad R A p ∧ ∃ t ∈ T, 2 ≤ E p t) ∧
      (¬ ∃ col : ℕ → Fin 1, IsProperPrimeColoring R 1 col) ∧
      (∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 1 ≤ (primeNeighbors H d).card) ∧
        2 ≤ H.card ∧ 1 ≤ (primeEdges H).card) := by
  have hpair5 : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d := fun d hd =>
    let ⟨hne, hp1, hp2, hd1, hd2⟩ := hpair d hd
    ⟨hne, (hP _ hp1).1, (hP _ hp1).2, (hP _ hp2).1, (hP _ hp2).2, hd1, hd2⟩
  have hnotcop : ¬ Set.Pairwise (R : Set ℕ) Nat.Coprime := fun hcop =>
    s13_unconditional_pairwise_coprime_impossible R A c p₁ p₂ hcop hA0 hA1 hpair5 hc hdef
  have hload : ∃ p ∈ P_supp, 1 < primeLoad R A p ∧ ∃ t ∈ T, 2 ≤ E p t := by
    have hgt1 : ∃ p ∈ P_supp, 1 < primeLoad R A p := by
      by_contra hnot
      push Not at hnot
      have hc5 : s13FirstCap 5 = 4 / 15 := by
        unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
      have hc7 : s13FirstCap 7 = 3 / 14 := by
        unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
      have hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 →
          0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
        fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hP p hp).1 (hP p hp).2 hne5 hne7
      have hsum := arbitrary_count_symDual_sum_le R P_supp A c s13FirstCap p₁ p₂
        hA0 hpair hc hc5 hc7 hcp_le
      have hle : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * primeLoad R A p ≤
          ∑ p ∈ P_supp, symDualPrice s13FirstCap p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpi0 := symDualPrice_nonneg s13FirstCap p
        nlinarith [hnot p hp]
      have hU := s13_infinite_symDualPrice_sum_lt_deficit P_supp hP
      linarith
    obtain ⟨p, hp, hL1⟩ := hgt1
    have hmean : ((1 : ℕ) : ℚ) < (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ) := by
      rw [← hE p hp]; simpa using hL1
    obtain ⟨t, ht, h2⟩ := exists_fibre_ge_of_mean_gt 1 T hT (E p) hmean
    exact ⟨p, hp, hL1, t, ht, h2⟩
  have hno1 := primeGraph_chromatic_ge_two R A c p₁ p₂ hA0 hA1 hpair5 hc hdef
  obtain ⟨H, hHR, hHne, hcore, hHcard, _, hHedges⟩ :=
    primeGraph_has_1_core R A c p₁ p₂ hA0 hA1 hpair5 hc hdef
  exact ⟨hnotcop, hload, hno1, ⟨H, hHR, hHne, hcore, hHcard, hHedges⟩⟩

/-! ## Section 2: Forbidding `{5, 7}` Master Structural Obstruction -/

/-- **Forbidding `{5, 7}` Master Structural Obstruction (`er7_forbid_5_7_master_obstruction`)**:
when neither `5` nor `7` divides any `d ∈ R`, the `S13` deficit simultaneously forces:
1. `χ(G(R)) ≥ 3` (NO proper `2`-coloring),
2. a nonempty `2`-core `H ⊆ R` with `|H| ≥ 3` and `≥ 3` internal prime-sharing edges,
3. an explicit **odd-length simple prime-sharing cycle** (`IsPrimeCycle R cyc ∧ Odd cyc.length`),
4. EVERY vertex cover `C` of `G(R)` satisfies `3 ≤ C.card` (`τ(G(R)) ≥ 3`),
5. an explicit vertex-disjoint prime-sharing matching `M` with `2 ≤ M.card` (`ν(G(R)) ≥ 2`), AND
6. `∃ p ∈ P_supp, 2 < primeLoad R A p ∧ ∃ t ∈ T, 3 ≤ E p t`! -/
theorem er7_forbid_5_7_master_obstruction {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    (¬ ∃ col : ℕ → Fin 2, IsProperPrimeColoring R 2 col) ∧
      (∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 2 ≤ (primeNeighbors H d).card) ∧
        3 ≤ H.card ∧ 3 ≤ (primeEdges H).card) ∧
      (∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ Odd cyc.length) ∧
      (∀ C : Finset ℕ, IsPrimeVertexCover R C → 3 ≤ C.card) ∧
      (∃ M : Finset (ℕ × ℕ), IsPrimeMatching R M ∧ 2 ≤ M.card) ∧
      (∃ p ∈ P_supp, 2 < primeLoad R A p ∧ ∃ t ∈ T, 3 ≤ E p t) := by
  have hpair5 : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d := fun d hd =>
    let ⟨hne, hp1, hp2, hd1, hd2⟩ := hpair d hd
    ⟨hne, (hP _ hp1).1, (hP _ hp1).2, (hP _ hp2).1, (hP _ hp2).2, hd1, hd2⟩
  have hno2 := forbid_5_7_no_2coloring R A c p₁ p₂ hA0 hA1 hpair5 hc h5 h7 hdef
  obtain ⟨H, hHR, hHne, hcore, hHcard, _, hHedges⟩ :=
    forbid_5_7_has_2_core R A c p₁ p₂ hA0 hA1 hpair5 hc h5 h7 hdef
  have hocyc := forbid_5_7_exists_odd_prime_sharing_cycle R A c p₁ p₂ hA0 hA1 hpair5 hc h5 h7 hdef
  have hvc : ∀ C : Finset ℕ, IsPrimeVertexCover R C → 3 ≤ C.card := fun C hC =>
    forbid_5_7_vertex_cover_ge_three R C A c p₁ p₂ hC hA0 hA1 hpair5 hc h5 h7 hdef
  have hmatch := forbid_5_7_exists_two_disjoint_prime_pairs R A c p₁ p₂ hA0 hA1 hpair5 hc h5 h7 hdef
  have hload3 : ∃ p ∈ P_supp, 2 < primeLoad R A p ∧ ∃ t ∈ T, 3 ≤ E p t := by
    let P' : Finset ℕ := P_supp ∪ {5, 7}
    have hP' : ∀ p ∈ P', 5 ≤ p ∧ p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpS | hp57
      · exact hP p hpS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hp57
        rcases hp57 with rfl | rfl <;> exact ⟨by decide, by decide⟩
    have hFsub : ({5, 7} : Finset ℕ) ⊆ P' := Finset.subset_union_right
    have hpair' : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P' ∧ p₂ d ∈ P' ∧ p₁ d ∣ d ∧ p₂ d ∣ d := fun d hd =>
      let ⟨hne, hp1, hp2, hd1, hd2⟩ := hpair d hd
      ⟨hne, Finset.mem_union_left _ hp1, Finset.mem_union_left _ hp2, hd1, hd2⟩
    have hzero : ∀ p ∈ ({5, 7} : Finset ℕ), primeLoad R A p = 0 := by
      intro p hp
      unfold primeLoad
      have hempty : R.filter (p ∣ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact h5 d hd
        · exact h7 d hd
      rw [hempty, Finset.sum_empty]
    have hFsum : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 := by
      rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
    have hgap : ((2 : ℕ) : ℚ) * (95790 / 1000000 - ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p) ≤
        s13Deficit := by
      rw [hFsum]; unfold s13Deficit s13Background; norm_num
    obtain ⟨p, hpP', hpnot57, hL2⟩ := s13_unconditional_forbid_subset_exists_load_gt
      R P' {5, 7} A c p₁ p₂ 2 hP' hFsub hA0 hpair' hc hdef hzero hgap
    have hpS : p ∈ P_supp := by
      rcases Finset.mem_union.mp hpP' with h1 | h2
      · exact h1
      · exact (hpnot57 h2).elim
    have hL2' : (2 : ℚ) < primeLoad R A p := by simpa using hL2
    have hmean : ((2 : ℕ) : ℚ) < (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ) := by
      rw [← hE p hpS]; exact hL2
    obtain ⟨t, ht, h3⟩ := exists_fibre_ge_of_mean_gt 2 T hT (E p) hmean
    exact ⟨p, hpS, hL2', t, ht, h3⟩
  exact ⟨hno2, ⟨H, hHR, hHne, hcore, hHcard, hHedges⟩, hocyc, hvc, hmatch, hload3⟩

/-! ## Section 3: Asymptotic `P_0 = 6a + 3` Master Structural Obstruction -/

/-- **Asymptotic `mod 6` Master Structural Obstruction (`er7_asymptotic_mod6_master_obstruction`)**:
for EVERY `a ≥ 25` (`P_0 = 6 * a + 3 ≥ 153`) and EVERY `2 ≤ k` with `7 * k ≤ 6 * a + 3`, if every
prime in `P_supp` exceeds `6 * a + 3`, then the `S13` deficit simultaneously forces:
1. `χ(G(R)) ≥ k + 1` (NO proper `k`-coloring),
2. a nonempty `k`-core `H ⊆ R` with `|H| ≥ k + 1` and `≥ k * (k + 1) / 2` internal edges,
3. an explicit simple prime-sharing cycle `cyc` of length `≥ k + 1`,
4. an explicit odd-length simple prime-sharing cycle `ocyc`,
5. EVERY vertex cover `C` of `G(R)` satisfies `(6 * a + 3)^2 < 44 * C.card`,
6. an explicit vertex-disjoint prime-sharing matching `M` with `(6 * a + 3)^2 < 88 * M.card`, AND
7. linear prime-load blowup `∃ p ∈ P_supp, 1 + (3/2) * s13MarginMod6 * (6*a + 3) < primeLoad R A p`! -/
theorem er7_asymptotic_mod6_master_obstruction (a k : ℕ) (ha : 25 ≤ a) (hk2 : 2 ≤ k)
    (hk : 7 * k ≤ 6 * a + 3)
    (R P_supp : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime ∧ 6 * a + 3 < p)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    (¬ ∃ col : ℕ → Fin k, IsProperPrimeColoring R k col) ∧
      (∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, k ≤ (primeNeighbors H d).card) ∧
        k + 1 ≤ H.card ∧ k * (k + 1) / 2 ≤ (primeEdges H).card) ∧
      (∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ k + 1 ≤ cyc.length) ∧
      (∃ ocyc : List ℕ, IsPrimeCycle R ocyc ∧ Odd ocyc.length) ∧
      (∀ C : Finset ℕ, IsPrimeVertexCover R C → (6 * a + 3) ^ 2 < 44 * C.card) ∧
      (∃ M : Finset (ℕ × ℕ), IsPrimeMatching R M ∧ (6 * a + 3) ^ 2 < 88 * M.card) ∧
      (∃ p ∈ P_supp, 1 + (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) < primeLoad R A p) := by
  have hP5 : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hpair5 : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d := fun d hd =>
    let ⟨hne, hp1, hp2, hd1, hd2⟩ := hpair d hd
    ⟨hne, (hP _ hp1).1, (hP _ hp1).2.1, (hP _ hp2).1, (hP _ hp2).2.1, hd1, hd2⟩
  have hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d := fun d hd =>
    ⟨(hP _ (hpair d hd).2.1).2.2, (hP _ (hpair d hd).2.2.1).2.2⟩
  have hnok := forbid_le_mod6_no_k_coloring a k ha hk R A c p₁ p₂ hA0 hA1 hpair5 hgt hc hdef
  obtain ⟨H, hHR, hHne, hcore, hHcard, _, hHedges⟩ :=
    forbid_le_mod6_exists_k_core a k ha (by omega) hk R A c p₁ p₂ hA0 hA1 hpair5 hgt hc hdef
  have hcyc := forbid_le_mod6_exists_long_simple_cycle a k ha hk2 hk R A c p₁ p₂
    hA0 hA1 hpair5 hgt hc hdef
  have hocyc := forbid_le_mod6_exists_odd_simple_cycle a ha R A c p₁ p₂ hA0 hA1 hpair5 hgt hc hdef
  have hvc : ∀ C : Finset ℕ, IsPrimeVertexCover R C → (6 * a + 3) ^ 2 < 44 * C.card := fun C hC =>
    forbid_le_mod6_vertex_cover_quadratic a ha R C A c p₁ p₂ hC hA0 hA1 hpair5 hgt hc hdef
  have hmatch := forbid_le_mod6_matching_quadratic a ha R A c p₁ p₂ hA0 hA1 hpair5 hgt hc hdef
  have hsmall : ∀ p ∈ P_supp, p ≤ 6 * a + 3 → primeLoad R A p ≤ 1 := fun p hp hle => by
    have := (hP p hp).2.2; omega
  obtain ⟨p, hp, _, hload⟩ := s13_mod6_asymptotic_blowup a ha R P_supp A c p₁ p₂
    hP5 hA0 hpair hc hdef hsmall
  exact ⟨hnok, ⟨H, hHR, hHne, hcore, hHcard, hHedges⟩, hcyc, hocyc, hvc, hmatch, ⟨p, hp, hload⟩⟩

/-! ## Section 4: End-to-End `3`-Adic Ball-Nesting → Same-Fibre Simultaneous Density -/

/-- **End-to-End `3`-Adic Ball-Nesting Same-Fibre Density Master Theorem
(`er7_3adic_same_fibre_master_density`)**:
re-exports the complete ultrametric `3`-adic witness-ball nesting → zero-table `mod 6` prime-sum
same-fibre simultaneous prime-sharing density lower bound (`adic3_multi_prime_same_fibre_density_ge`). -/
theorem er7_3adic_same_fibre_master_density {ι : Type*} [DecidableEq ι]
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (H k : ℕ) (G U_set : Finset ℕ)
    (D : ℕ → Finset ι) (j r : ℕ → ι → ℕ) (e : ℕ → ι → ℕ → ℚ)
    (L B_rho : ℚ) (hL : 0 < L)
    (hW_sub : ∀ p ∈ P_supp, ∀ d ∈ D p, adic3Ball H (j p d) (r p d) ⊆ U_set)
    (hhit : ∀ p ∈ P_supp, ∀ d ∈ D p, ∃ t ∈ G, t ∈ adic3Ball H (j p d) (r p d))
    (hG_mult : ∀ p ∈ P_supp, ∀ t ∈ G,
      ((D p).filter (fun d => t ∈ adic3Ball H (j p d) (r p d))).card ≤ k)
    (he : ∀ p ∈ P_supp, ∀ d ∈ D p, ∑ t ∈ G, e p d t ≤
      ((G.filter (fun t => t ∈ adic3Ball H (j p d) (r p d))).card : ℚ) +
        ((adic3Ball H (j p d) (r p d)).card : ℚ) / 2)
    (hbal : (G.card : ℚ) / L ≤ B_rho +
      ∑ p ∈ P_supp, symDualPrice s13FirstCap p * ((∑ d ∈ D p, ∑ t ∈ G, e p d t) / L))
    (hkS : (k : ℚ) * (95121 / 1000000) < 1) :
    (1 - B_rho - (k : ℚ) * (95121 / 1000000) *
        (1 + ((U_set.card : ℚ) / ((3 ^ H : ℕ) : ℚ)) * (1 / (2 * (L / ((3 ^ H : ℕ) : ℚ)))))) /
      (1 - (k : ℚ) * (95121 / 1000000)) ≤ 1 - (G.card : ℚ) / L :=
  adic3_multi_prime_same_fibre_density_ge P_supp hP H k G U_set D j r e L B_rho hL
    hW_sub hhit hG_mult he hbal hkS

#print axioms er7_unconditional_master_obstruction
#print axioms er7_forbid_5_7_master_obstruction
#print axioms er7_asymptotic_mod6_master_obstruction
#print axioms er7_3adic_same_fibre_master_density

end CRTErdos7MasterTheorem
