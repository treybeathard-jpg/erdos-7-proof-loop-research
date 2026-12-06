import CRTPrimeGraphChromatic

open scoped BigOperators

namespace CRTPrimeGraphCore

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening CRTPrimeGraphChromatic

/-! ## Section 1: Prime-Sharing Neighborhood, Undirected Edges, & Greedy Coloring -/

/-- Prime-sharing neighbors of `d` inside a subset `H ⊆ R` of the prime-sharing graph `G(R)`. -/
def primeNeighbors (H : Finset ℕ) (d : ℕ) : Finset ℕ :=
  (H.erase d).filter (fun e => ¬ Nat.Coprime d e)

/-- Undirected prime-sharing edges inside `H`, represented canonically as ordered pairs `(a, b)`
with `a ∈ H`, `b ∈ H`, `a < b`, and `¬ Nat.Coprime a b`. -/
def primeEdges (H : Finset ℕ) : Finset (ℕ × ℕ) :=
  (H.offDiag).filter (fun p => p.1 < p.2 ∧ ¬ Nat.Coprime p.1 p.2)

/-- Handshaking identity on the prime-sharing graph `G(H)`:
`2 * |E(H)| = ∑ d ∈ H, deg_H(d)`. -/
theorem two_mul_primeEdges_card_eq_sum_deg (H : Finset ℕ) :
    2 * (primeEdges H).card = ∑ d ∈ H, (primeNeighbors H d).card := by
  let D : Finset (ℕ × ℕ) := H.offDiag.filter (fun p => ¬ Nat.Coprime p.1 p.2)
  let L : Finset (ℕ × ℕ) := H.offDiag.filter (fun p => p.1 < p.2 ∧ ¬ Nat.Coprime p.1 p.2)
  let U : Finset (ℕ × ℕ) := H.offDiag.filter (fun p => p.2 < p.1 ∧ ¬ Nat.Coprime p.1 p.2)
  have hD_eq : D = L ∪ U := by
    ext ⟨a, b⟩
    simp only [D, L, U, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨ha, hb, hne⟩, hnc⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb, hne⟩, hlt, hnc⟩
      · exact Or.inr ⟨⟨ha, hb, hne⟩, hgt, hnc⟩
    · rintro (⟨hmem, _, hnc⟩ | ⟨hmem, _, hnc⟩) <;> exact ⟨hmem, hnc⟩
  have hdisj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hL hU
    have h1 := (Finset.mem_filter.mp hL).2.1
    have h2 := (Finset.mem_filter.mp hU).2.1
    omega
  have hLU_card : L.card = U.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [L, U, Finset.mem_filter, Finset.mem_offDiag, Prod.swap] at hp ⊢
      refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2.1, ?_⟩
      intro hcop
      exact hp.2.2 hcop.symm
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.swap, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [L, U, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2.1, ?_⟩
      intro hcop
      exact hp.2.2 hcop.symm
  have hD_card : D.card = ∑ d ∈ H, (primeNeighbors H d).card := by
    have hbi : D = H.biUnion (fun d => (primeNeighbors H d).map ⟨fun e => (d, e), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨a, b⟩
      simp only [D, primeNeighbors, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨⟨ha, hb, hne⟩, hnc⟩
        exact ⟨a, ha, b, ⟨⟨hne.symm, hb⟩, hnc⟩, rfl⟩
      · rintro ⟨d, hd, e, ⟨⟨hne, he⟩, hnc⟩, hEq⟩
        cases hEq
        exact ⟨⟨hd, he, hne.symm⟩, hnc⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      exact Finset.card_map _
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, h1eq⟩
      rcases h2 with ⟨_, _, h2eq⟩
      exact hne ((Prod.mk.inj h1eq).1.trans (Prod.mk.inj h2eq).1.symm)
  change 2 * L.card = _
  rw [← hD_card, hD_eq, Finset.card_union_of_disjoint hdisj, ← hLU_card]
  omega

/-- **Greedy Degeneracy Coloring Theorem (`exists_properPrimeColoring_of_degenerate`)**:
for any `k > 0`, if every nonempty subset `H ⊆ R` contains a vertex `v ∈ H` with strictly fewer
than `k` prime-sharing neighbors in `H` (`G(R)` is `(k - 1)`-degenerate), then `G(R)` admits a
proper `k`-coloring. -/
theorem exists_properPrimeColoring_of_degenerate (R : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ H ⊆ R, H.Nonempty → ∃ v ∈ H, (primeNeighbors H v).card < k) :
    ∃ col : ℕ → Fin k, IsProperPrimeColoring R k col := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨v, hvR, hvdeg⟩ := hdeg R (Finset.Subset.refl R) hR
      let R' : Finset ℕ := R.erase v
      have hcard_lt : R'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hvR
      have hdeg' : ∀ H ⊆ R', H.Nonempty → ∃ w ∈ H, (primeNeighbors H w).card < k := by
        intro H hH hHne
        exact hdeg H (hH.trans (Finset.erase_subset v R)) hHne
      obtain ⟨col', hcol'⟩ := ih R'.card hcard_lt R' hdeg' rfl
      let used : Finset (Fin k) := (primeNeighbors R v).image col'
      have hused_lt : used.card < (Finset.univ : Finset (Fin k)).card := by
        calc
          used.card ≤ (primeNeighbors R v).card := Finset.card_image_le
          _ < k := hvdeg
          _ = (Finset.univ : Finset (Fin k)).card := by simp
      obtain ⟨c, _, hc_not_used⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      refine ⟨fun d => if d = v then c else col' d, ?_⟩
      intro d₁ hd₁ d₂ hd₂ hne hceq
      by_cases h1 : d₁ = v
      · have h2 : d₂ ≠ v := fun h => hne (h1.trans h.symm)
        simp only [h1, ↓reduceIte, h2] at hceq
        by_contra hnc
        have hnc' : ¬ Nat.Coprime v d₂ := by rwa [← h1]
        have hmem : d₂ ∈ primeNeighbors R v :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hd₂⟩, hnc'⟩
        have hc_in : c ∈ used := by
          rw [hceq]
          exact Finset.mem_image_of_mem col' hmem
        exact hc_not_used hc_in
      · by_cases h2 : d₂ = v
        · simp only [h1, h2, ↓reduceIte] at hceq
          by_contra hnc
          have hnc' : ¬ Nat.Coprime v d₁ := fun h => hnc (by rw [h2]; exact h.symm)
          have hmem : d₁ ∈ primeNeighbors R v :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1, hd₁⟩, hnc'⟩
          have hc_in : c ∈ used := by
            rw [← hceq]
            exact Finset.mem_image_of_mem col' hmem
          exact hc_not_used hc_in
        · simp only [h1, h2, ↓reduceIte] at hceq
          exact hcol' d₁ (Finset.mem_erase.mpr ⟨h1, hd₁⟩) d₂ (Finset.mem_erase.mpr ⟨h2, hd₂⟩) hne hceq
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      subst hR
      refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
      intro d₁ hd₁
      exact (Finset.notMem_empty d₁ hd₁).elim

/-! ## Section 2: `k`-Core Existence, Minimum Order, & Edge-Count Lower Bounds -/

/-- **Nonempty `k`-Core Theorem (`exists_k_core_of_no_coloring`)**:
if `k > 0` and `G(R)` has no proper `k`-coloring, then `G(R)` contains a nonempty `k`-core
`H ⊆ R` in which every vertex shares a prime with at least `k` other vertices of `H`. -/
theorem exists_k_core_of_no_coloring {R : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hno : ¬ ∃ col : ℕ → Fin k, IsProperPrimeColoring R k col) :
    ∃ H ⊆ R, H.Nonempty ∧ ∀ d ∈ H, k ≤ (primeNeighbors H d).card := by
  by_contra h
  push Not at h
  exact hno (exists_properPrimeColoring_of_degenerate R k hk h)

/-- Every nonempty `k`-core `H` has at least `k + 1` vertices, degree sum at least `k * (k + 1)`,
and at least `k * (k + 1) / 2` undirected prime-sharing edges. -/
theorem k_core_size_and_edges {H : Finset ℕ} {k : ℕ}
    (hHne : H.Nonempty) (hcore : ∀ d ∈ H, k ≤ (primeNeighbors H d).card) :
    k + 1 ≤ H.card ∧
      k * (k + 1) ≤ ∑ d ∈ H, (primeNeighbors H d).card ∧
      k * (k + 1) / 2 ≤ (primeEdges H).card := by
  obtain ⟨d₀, hd₀⟩ := hHne
  have hcard1 : 1 ≤ H.card := Finset.one_le_card.mpr ⟨d₀, hd₀⟩
  have hdeg0 : k ≤ (primeNeighbors H d₀).card := hcore d₀ hd₀
  have hsub : (primeNeighbors H d₀).card ≤ (H.erase d₀).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have herase : (H.erase d₀).card = H.card - 1 := Finset.card_erase_of_mem hd₀
  have hHcard : k + 1 ≤ H.card := by omega
  have hsum : k * (k + 1) ≤ ∑ d ∈ H, (primeNeighbors H d).card := by
    calc
      k * (k + 1) ≤ k * H.card := Nat.mul_le_mul_left k hHcard
      _ = H.card * k := Nat.mul_comm k H.card
      _ = ∑ _d ∈ H, k := by simp [Finset.sum_const]
      _ ≤ ∑ d ∈ H, (primeNeighbors H d).card := Finset.sum_le_sum hcore
  have hedges : k * (k + 1) / 2 ≤ (primeEdges H).card := by
    have hshake := two_mul_primeEdges_card_eq_sum_deg H
    omega
  exact ⟨hHcard, hsum, hedges⟩

/-! ## Section 3: Concrete Unconditional `k`-Core & Edge-Count Cascade on `G(R)` -/

/-- **Unconditional `1`-Core (`primeGraph_has_1_core`)**:
without any `60k` table, `hU`, or `|R|` bound, `G(R)` contains a nonempty `1`-core `H ⊆ R`
(`∀ d ∈ H, 1 ≤ deg_H(d)`, `|H| ≥ 2`, `∑ deg_H ≥ 2`, `|E(H)| ≥ 1`). -/
theorem primeGraph_has_1_core (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 1 ≤ (primeNeighbors H d).card) ∧
      2 ≤ H.card ∧ 2 ≤ ∑ d ∈ H, (primeNeighbors H d).card ∧ 1 ≤ (primeEdges H).card := by
  have hno := primeGraph_chromatic_ge_two R A c p₁ p₂ hA0 hA1 hpair hc hdef
  obtain ⟨H, hHR, hHne, hcore⟩ := exists_k_core_of_no_coloring (by decide : 0 < 1) hno
  obtain ⟨hcard, hsum, hedges⟩ := k_core_size_and_edges hHne hcore
  exact ⟨H, hHR, hHne, hcore, hcard, hsum, hedges⟩

/-- **Forbidding `{5, 7}` Forces a Nonempty `2`-Core (`forbid_5_7_has_2_core`)**:
if no `d ∈ R` is divisible by `5` or `7`, `G(R)` contains a nonempty `2`-core `H ⊆ R`
(`∀ d ∈ H, 2 ≤ deg_H(d)`, `|H| ≥ 3`, `∑ deg_H ≥ 6`, `|E(H)| ≥ 3`, forcing a cycle in `G(R)`). -/
theorem forbid_5_7_has_2_core (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 2 ≤ (primeNeighbors H d).card) ∧
      3 ≤ H.card ∧ 6 ≤ ∑ d ∈ H, (primeNeighbors H d).card ∧ 3 ≤ (primeEdges H).card := by
  have hno := forbid_5_7_no_2coloring R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 hdef
  obtain ⟨H, hHR, hHne, hcore⟩ := exists_k_core_of_no_coloring (by decide : 0 < 2) hno
  obtain ⟨hcard, hsum, hedges⟩ := k_core_size_and_edges hHne hcore
  exact ⟨H, hHR, hHne, hcore, hcard, hsum, hedges⟩

/-- **Forbidding `{5, 7, 11}` Forces a Nonempty `3`-Core (`forbid_5_7_11_has_3_core`)**:
if no `d ∈ R` is divisible by `5, 7, 11`, `G(R)` contains a nonempty `3`-core `H ⊆ R`
(`∀ d ∈ H, 3 ≤ deg_H(d)`, `|H| ≥ 4`, `∑ deg_H ≥ 12`, `|E(H)| ≥ 6`). -/
theorem forbid_5_7_11_has_3_core (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d)) (h11 : ∀ d ∈ R, ¬(11 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 3 ≤ (primeNeighbors H d).card) ∧
      4 ≤ H.card ∧ 12 ≤ ∑ d ∈ H, (primeNeighbors H d).card ∧ 6 ≤ (primeEdges H).card := by
  have hno := forbid_5_7_11_no_3coloring R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 h11 hdef
  obtain ⟨H, hHR, hHne, hcore⟩ := exists_k_core_of_no_coloring (by decide : 0 < 3) hno
  obtain ⟨hcard, hsum, hedges⟩ := k_core_size_and_edges hHne hcore
  exact ⟨H, hHR, hHne, hcore, hcard, hsum, hedges⟩

/-- **Forbidding `{5, 7, 11, 13}` Forces a Nonempty `4`-Core (`forbid_5_7_11_13_has_4_core`)**:
if no `d ∈ R` is divisible by `5, 7, 11, 13`, `G(R)` contains a nonempty `4`-core `H ⊆ R`
(`∀ d ∈ H, 4 ≤ deg_H(d)`, `|H| ≥ 5`, `∑ deg_H ≥ 20`, `|E(H)| ≥ 10`). -/
theorem forbid_5_7_11_13_has_4_core (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (h11 : ∀ d ∈ R, ¬(11 ∣ d)) (h13 : ∀ d ∈ R, ¬(13 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 4 ≤ (primeNeighbors H d).card) ∧
      5 ≤ H.card ∧ 20 ≤ ∑ d ∈ H, (primeNeighbors H d).card ∧ 10 ≤ (primeEdges H).card := by
  have hno := forbid_5_7_11_13_no_4coloring R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 h11 h13 hdef
  obtain ⟨H, hHR, hHne, hcore⟩ := exists_k_core_of_no_coloring (by decide : 0 < 4) hno
  obtain ⟨hcard, hsum, hedges⟩ := k_core_size_and_edges hHne hcore
  exact ⟨H, hHR, hHne, hcore, hcard, hsum, hedges⟩

#print axioms two_mul_primeEdges_card_eq_sum_deg
#print axioms exists_properPrimeColoring_of_degenerate
#print axioms exists_k_core_of_no_coloring
#print axioms k_core_size_and_edges
#print axioms primeGraph_has_1_core
#print axioms forbid_5_7_has_2_core
#print axioms forbid_5_7_11_has_3_core
#print axioms forbid_5_7_11_13_has_4_core

end CRTPrimeGraphCore
