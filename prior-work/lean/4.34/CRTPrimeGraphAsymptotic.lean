import CRTPrimeGraphMatching

open scoped BigOperators

namespace CRTPrimeGraphAsymptotic

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening
  CRTPrimeGraphChromatic CRTPrimeGraphCore CRTPrimeGraphCycle CRTPrimeGraphOddCycle
  CRTPrimeGraphMatching

/-! ## Section 1: Asymptotic Unbounded Chromatic Number (`χ(G(R)) > (6a + 3) / 7`) -/

/-- Helper: any pairwise-coprime subset `I ⊆ R` whose prime witnesses exceed `6 * a + 3` (`a ≥ 25`)
has weighted sum strictly less than `2 / (3 * (6 * a + 3))`. -/
theorem pairwise_coprime_sum_lt_mod6_tail (a : ℕ) (ha : 25 ≤ a)
    (I : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hcop : Set.Pairwise (I : Set ℕ) Nat.Coprime)
    (hA0 : ∀ d ∈ I, 0 ≤ A d) (hA1 : ∀ d ∈ I, A d ≤ 1)
    (hpair : ∀ d ∈ I, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ I, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ I, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d)) :
    ∑ d ∈ I, c d * A d < 2 / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by
  let P_I : Finset ℕ := I.image p₁ ∪ I.image p₂
  have hPI : ∀ p ∈ P_I, 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨(hpair d hd).2.1, (hpair d hd).2.2.1⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨(hpair d hd).2.2.2.1, (hpair d hd).2.2.2.2.1⟩
  have hPI_gt : ∀ p ∈ P_I, 6 * a + 3 < p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      exact (hgt d hd).1
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      exact (hgt d hd).2
  have hpair_I : ∀ d ∈ I, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_I ∧ p₂ d ∈ P_I ∧ p₁ d ∣ d ∧ p₂ d ∣ d := by
    intro d hd
    refine ⟨(hpair d hd).1,
      Finset.mem_union_left _ (Finset.mem_image_of_mem p₁ hd),
      Finset.mem_union_right _ (Finset.mem_image_of_mem p₂ hd),
      (hpair d hd).2.2.2.2.2.1, (hpair d hd).2.2.2.2.2.2⟩
  have hle := independent_set_sum_le_symDual I P_I A c p₁ p₂ hPI hcop hA0 hA1 hpair_I hc
  have hfilter_eq : P_I.filter (6 * a + 3 < ·) = P_I := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun hp => ⟨hp, hPI_gt p hp⟩⟩
  have htail := s13_mod6_tail_symDualPrice_sum_lt a ha P_I hPI
  rw [hfilter_eq] at htail
  exact hle.trans_lt htail

/-- **Asymptotic Unbounded Chromatic Number (`forbid_le_mod6_no_k_coloring`)**:
for any `a ≥ 25` (`P_0 = 6 * a + 3 ≥ 153`) and any `k : ℕ` with `7 * k ≤ 6 * a + 3`, if every
prime witness of every `d ∈ R` exceeds `6 * a + 3`, then `G(R)` has NO proper `k`-coloring
(`χ(G(R)) ≥ k + 1`; ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound!). -/
theorem forbid_le_mod6_no_k_coloring (a k : ℕ) (ha : 25 ≤ a) (hk : 7 * k ≤ 6 * a + 3)
    (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ¬ ∃ col : ℕ → Fin k, IsProperPrimeColoring R k col := by
  rintro ⟨col, hcol⟩
  have hpart : ∑ d ∈ R, c d * A d =
      ∑ j : Fin k, ∑ d ∈ R.filter (fun d => col d = j), c d * A d := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun d _ => Finset.mem_univ (col d)) (fun d => c d * A d)
  have hbound : ∑ j : Fin k, ∑ d ∈ R.filter (fun d => col d = j), c d * A d ≤
      (k : ℚ) * (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) := by
    calc
      ∑ j : Fin k, ∑ d ∈ R.filter (fun d => col d = j), c d * A d
          ≤ ∑ _j : Fin k, (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsub : ∀ d ∈ R.filter (fun d => col d = j), d ∈ R := fun d hd =>
              (Finset.mem_filter.mp hd).1
            exact (pairwise_coprime_sum_lt_mod6_tail a ha (R.filter (fun d => col d = j))
              A c p₁ p₂ (colorClass_pairwise_coprime hcol j)
              (fun d hd => hA0 d (hsub d hd))
              (fun d hd => hA1 d (hsub d hd))
              (fun d hd => hpair d (hsub d hd))
              (fun d hd => hgt d (hsub d hd))
              (fun d hd => hc d (hsub d hd))).le
      _ = (k : ℚ) * (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) := by
            simp [Finset.sum_const, Fintype.card_fin]
  have hP0_pos : (0 : ℚ) < ((6 * a + 3 : ℕ) : ℚ) := by
    have : 0 < 6 * a + 3 := by omega
    exact_mod_cast this
  have hkQ : 7 * (k : ℚ) ≤ ((6 * a + 3 : ℕ) : ℚ) := by exact_mod_cast hk
  have hle_2_21 : (k : ℚ) * (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) ≤ 2 / 21 := by
    have hrew : (k : ℚ) * (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) =
        (2 * (k : ℚ)) / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgap : (2 : ℚ) / 21 < s13Deficit := by
    unfold s13Deficit s13Background; norm_num
  linarith

/-! ## Section 2: Asymptotic Unbounded `k`-Core, Core Edges, Long Cycles, & Odd Cycles -/

/-- **Asymptotic Unbounded `k`-Core & Quadratic Core Edges (`forbid_le_mod6_exists_k_core`)**:
for any `a ≥ 25` and `1 ≤ k` with `7 * k ≤ 6 * a + 3`, `G(R)` contains a nonempty `k`-core `H ⊆ R`
with `k + 1 ≤ H.card`, `k * (k + 1) ≤ ∑ d ∈ H, deg_H(d)`, and `k * (k + 1) / 2 ≤ |E(H)|`. -/
theorem forbid_le_mod6_exists_k_core (a k : ℕ) (ha : 25 ≤ a) (hk1 : 1 ≤ k) (hk : 7 * k ≤ 6 * a + 3)
    (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, k ≤ (primeNeighbors H d).card) ∧
      k + 1 ≤ H.card ∧ k * (k + 1) ≤ ∑ d ∈ H, (primeNeighbors H d).card ∧
      k * (k + 1) / 2 ≤ (primeEdges H).card := by
  have hno := forbid_le_mod6_no_k_coloring a k ha hk R A c p₁ p₂ hA0 hA1 hpair hgt hc hdef
  obtain ⟨H, hHR, hHne, hcore⟩ := exists_k_core_of_no_coloring (by omega) hno
  obtain ⟨hcard, hsum, hedges⟩ := k_core_size_and_edges hHne hcore
  exact ⟨H, hHR, hHne, hcore, hcard, hsum, hedges⟩

/-- **Asymptotic Unbounded Simple Cycle Length (`forbid_le_mod6_exists_long_simple_cycle`)**:
for any `a ≥ 25` and `2 ≤ k` with `7 * k ≤ 6 * a + 3`, `G(R)` contains an explicit simple
prime-sharing cycle `cyc` of length `≥ k + 1`. -/
theorem forbid_le_mod6_exists_long_simple_cycle (a k : ℕ) (ha : 25 ≤ a) (hk2 : 2 ≤ k)
    (hk : 7 * k ≤ 6 * a + 3)
    (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ k + 1 ≤ cyc.length := by
  obtain ⟨H, hHR, hHne, hcore, _, _, _⟩ :=
    forbid_le_mod6_exists_k_core a k ha (by omega) hk R A c p₁ p₂ hA0 hA1 hpair hgt hc hdef
  obtain ⟨cyc, hcyc, hlen⟩ := exists_simple_cycle_of_k_core hk2 hHne hcore
  exact ⟨cyc, isPrimeCycle_mono hHR hcyc, hlen⟩

/-- **Asymptotic Odd Simple Cycle (`forbid_le_mod6_exists_odd_simple_cycle`)**:
for any `a ≥ 25`, `G(R)` contains an explicit odd-length simple cycle. -/
theorem forbid_le_mod6_exists_odd_simple_cycle (a : ℕ) (ha : 25 ≤ a)
    (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ Odd cyc.length :=
  exists_odd_simple_cycle_of_not_2colorable
    (forbid_le_mod6_no_k_coloring a 2 ha (by omega) R A c p₁ p₂ hA0 hA1 hpair hgt hc hdef)

/-! ## Section 3: Concrete Benchmark Corollary at `P_0 = 153` (`a = 25`) -/

/-- **Concrete Benchmark Corollary (`forbid_le_153_21core_and_cycle_22`)**:
already at `a = 25` (`P_0 = 153`), forbidding primes `≤ 153` simultaneously forces:
1. NO proper `21`-coloring (`χ(G(R)) ≥ 22`),
2. a nonempty `21`-core `H ⊆ R` with `|H| ≥ 22` and `≥ 231` prime-sharing edges inside `H`,
3. an explicit simple prime-sharing cycle of length `≥ 22`,
4. an explicit odd-length simple prime-sharing cycle, AND
5. a vertex-disjoint prime-sharing matching `M` with `267 ≤ M.card` (`≥ 534` distinct labels)! -/
theorem forbid_le_153_21core_and_cycle_22
    (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 153 < p₁ d ∧ 153 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    (¬ ∃ col : ℕ → Fin 21, IsProperPrimeColoring R 21 col) ∧
      (∃ H ⊆ R, H.Nonempty ∧ (∀ d ∈ H, 21 ≤ (primeNeighbors H d).card) ∧
        22 ≤ H.card ∧ 231 ≤ (primeEdges H).card) ∧
      (∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ 22 ≤ cyc.length) ∧
      (∃ ocyc : List ℕ, IsPrimeCycle R ocyc ∧ Odd ocyc.length) ∧
      (∃ M : Finset (ℕ × ℕ), IsPrimeMatching R M ∧ 267 ≤ M.card) := by
  have hgt25 : ∀ d ∈ R, 6 * 25 + 3 < p₁ d ∧ 6 * 25 + 3 < p₂ d := hgt
  have hno21 := forbid_le_mod6_no_k_coloring 25 21 (by decide) (by decide)
    R A c p₁ p₂ hA0 hA1 hpair hgt25 hc hdef
  obtain ⟨H, hHR, hHne, hcore, hHcard, _, hHedges⟩ :=
    forbid_le_mod6_exists_k_core 25 21 (by decide) (by decide) (by decide)
      R A c p₁ p₂ hA0 hA1 hpair hgt25 hc hdef
  have hcyc22 := forbid_le_mod6_exists_long_simple_cycle 25 21 (by decide) (by decide) (by decide)
    R A c p₁ p₂ hA0 hA1 hpair hgt25 hc hdef
  have hocyc := forbid_le_mod6_exists_odd_simple_cycle 25 (by decide)
    R A c p₁ p₂ hA0 hA1 hpair hgt25 hc hdef
  obtain ⟨M, hM, hMquad⟩ :=
    forbid_le_mod6_matching_quadratic 25 (by decide) R A c p₁ p₂ hA0 hA1 hpair hgt25 hc hdef
  exact ⟨hno21, ⟨H, hHR, hHne, hcore, hHcard, hHedges⟩, hcyc22, hocyc, ⟨M, hM, by omega⟩⟩

#print axioms pairwise_coprime_sum_lt_mod6_tail
#print axioms forbid_le_mod6_no_k_coloring
#print axioms forbid_le_mod6_exists_k_core
#print axioms forbid_le_mod6_exists_long_simple_cycle
#print axioms forbid_le_mod6_exists_odd_simple_cycle
#print axioms forbid_le_153_21core_and_cycle_22

end CRTPrimeGraphAsymptotic
