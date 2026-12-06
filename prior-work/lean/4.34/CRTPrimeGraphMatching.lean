import CRTPrimeGraphOddCycle
import CRTMod6TailSharpening

open scoped BigOperators

namespace CRTPrimeGraphMatching

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening
  CRTPrimeGraphChromatic CRTPrimeGraphCore CRTPrimeGraphCycle CRTPrimeGraphOddCycle

/-! ## Section 1: Vertex Covers and Vertex-Disjoint Matchings on `G(R)` -/

/-- A vertex cover `C` of the prime-sharing graph `G(R)`: a subset `C ⊆ R` whose deletion leaves
a pairwise-coprime (independent) subset `R \ C`. -/
def IsPrimeVertexCover (R C : Finset ℕ) : Prop :=
  C ⊆ R ∧ Set.Pairwise ((R \ C : Finset ℕ) : Set ℕ) Nat.Coprime

/-- A vertex-disjoint matching `M` of prime-sharing edges in `G(R)`: each `(u, v) ∈ M` is a
`PrimeEdge` in `R`, and distinct pairs in `M` share no endpoint. -/
def IsPrimeMatching (R : Finset ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ R ∧ PrimeEdge e.1 e.2) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- **Maximal-Matching 2-Approximation Lemma (`exists_prime_matching_and_vertex_cover_le_two_mul`)**:
for any finite set `R : Finset ℕ`, there exist a vertex-disjoint prime-sharing matching `M` and a
vertex cover `C` of `G(R)` with `C.card ≤ 2 * M.card`. -/
theorem exists_prime_matching_and_vertex_cover_le_two_mul (R : Finset ℕ) :
    ∃ M : Finset (ℕ × ℕ), ∃ C : Finset ℕ,
      IsPrimeMatching R M ∧ IsPrimeVertexCover R C ∧ C.card ≤ 2 * M.card := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hcop : Set.Pairwise (R : Set ℕ) Nat.Coprime
    · refine ⟨∅, ∅, ?_, ?_, by simp⟩
      · exact ⟨by simp, by simp⟩
      · refine ⟨Finset.empty_subset R, ?_⟩
        simpa only [Finset.sdiff_empty] using hcop
    · unfold Set.Pairwise at hcop
      push Not at hcop
      obtain ⟨u, huR, v, hvR, huv_ne, huv_nc⟩ := hcop
      have huR' : u ∈ R := Finset.mem_coe.mp huR
      have hvR' : v ∈ R := Finset.mem_coe.mp hvR
      let R' : Finset ℕ := (R.erase u).erase v
      have hv_in_eu : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv_ne.symm, hvR'⟩
      have hcard_lt : R'.card < n := by
        rw [← hn]
        calc
          R'.card < (R.erase u).card := Finset.card_erase_lt_of_mem hv_in_eu
          _ < R.card := Finset.card_erase_lt_of_mem huR'
      obtain ⟨M', C', hM', hC', hle'⟩ := ih R'.card hcard_lt R' rfl
      have hR'_sub : R' ⊆ R :=
        (Finset.erase_subset v (R.erase u)).trans (Finset.erase_subset u R)
      have hu_not_R' : u ∉ R' := fun h =>
        (Finset.notMem_erase u R) (Finset.mem_of_mem_erase h)
      have hv_not_R' : v ∉ R' := Finset.notMem_erase v (R.erase u)
      have huv_not_M' : (u, v) ∉ M' := fun h => hu_not_R' (hM'.1 (u, v) h).1
      let M : Finset (ℕ × ℕ) := insert (u, v) M'
      let C : Finset ℕ := insert u (insert v C')
      have hM : IsPrimeMatching R M := by
        refine ⟨?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact ⟨huR', hvR', huv_ne, huv_nc⟩
          · obtain ⟨h1, h2, h3⟩ := hM'.1 e he'
            exact ⟨hR'_sub h1, hR'_sub h2, h3⟩
        · intro e₁ he₁ e₂ he₂ hne
          rcases Finset.mem_insert.mp he₁ with rfl | he₁'
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
            · exact (hne rfl).elim
            · obtain ⟨h1, h2, _⟩ := hM'.1 e₂ he₂'
              dsimp only
              exact ⟨fun h => hu_not_R' (h ▸ h1), fun h => hu_not_R' (h ▸ h2),
                fun h => hv_not_R' (h ▸ h1), fun h => hv_not_R' (h ▸ h2)⟩
          · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
            · obtain ⟨h1, h2, _⟩ := hM'.1 e₁ he₁'
              dsimp only
              exact ⟨fun h => hu_not_R' (h ▸ h1), fun h => hv_not_R' (h ▸ h1),
                fun h => hu_not_R' (h ▸ h2), fun h => hv_not_R' (h ▸ h2)⟩
            · exact hM'.2 e₁ he₁' e₂ he₂' hne
      have hC : IsPrimeVertexCover R C := by
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [C, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx'
          · exact huR'
          · exact hvR'
          · exact hR'_sub (hC'.1 hx')
        · have hsdiff : R \ C = R' \ C' := by
            ext x
            simp only [R', C, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [hsdiff]
          exact hC'.2
      have hcard_le : C.card ≤ 2 * M.card := by
        have hMcard : M.card = M'.card + 1 := Finset.card_insert_of_notMem huv_not_M'
        have hC1 : C.card ≤ (insert v C').card + 1 := Finset.card_insert_le u (insert v C')
        have hC2 : (insert v C').card ≤ C'.card + 1 := Finset.card_insert_le v C'
        omega
      exact ⟨M, C, hM, hC, hcard_le⟩

/-! ## Section 2: Independent-Set Weight Ceiling & Vertex-Cover Weight Floor -/

/-- **Independent-Set Weight Ceiling (`independent_set_sum_le_symDual`)**:
for any pairwise-coprime subset `I` whose labels are witnessed by prime pairs in `P_supp`,
`∑ d ∈ I, c d * A d ≤ ∑ p ∈ P_supp, symDualPrice s13FirstCap p`. -/
theorem independent_set_sum_le_symDual (I P_supp : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hcop : Set.Pairwise (I : Set ℕ) Nat.Coprime)
    (hA0 : ∀ d ∈ I, 0 ≤ A d) (hA1 : ∀ d ∈ I, A d ≤ 1)
    (hpair : ∀ d ∈ I, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ I, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d)) :
    ∑ d ∈ I, c d * A d ≤ ∑ p ∈ P_supp, symDualPrice s13FirstCap p := by
  have hc5 : s13FirstCap 5 = 4 / 15 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
  have hc7 : s13FirstCap 7 = 3 / 14 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
  have hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
    fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hP p hp).1 (hP p hp).2 hne5 hne7
  have hsum := arbitrary_count_symDual_sum_le I P_supp A c s13FirstCap p₁ p₂
    hA0 hpair hc hc5 hc7 hcp_le
  have hle : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * primeLoad I A p ≤
      ∑ p ∈ P_supp, symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hL1 := primeLoad_le_one_of_pairwise_coprime (hP p hp).2 hcop hA1
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  exact hsum.trans hle

/-- **Vertex-Cover Weight Floor (`vertex_cover_sum_gt_of_sdiff_le`)**:
if `C ⊆ R`, `s13Deficit < ∑ d ∈ R, c d * A d`, and `∑ d ∈ R \ C, c d * A d ≤ B`, then
`s13Deficit - B < ∑ d ∈ C, c d * A d`. -/
theorem vertex_cover_sum_gt_of_sdiff_le {R C : Finset ℕ} {A c : ℕ → ℚ} {B : ℚ}
    (hCR : C ⊆ R)
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsdiff : ∑ d ∈ R \ C, c d * A d ≤ B) :
    s13Deficit - B < ∑ d ∈ C, c d * A d := by
  have hpart : ∑ d ∈ R \ C, c d * A d + ∑ d ∈ C, c d * A d = ∑ d ∈ R, c d * A d :=
    Finset.sum_sdiff hCR
  linarith

/-! ## Section 3: Finite-Regime Vertex-Cover (`τ ≥ 3`) & Disjoint-Pair (`ν ≥ 2`) Theorems -/

/-- **Forbidding `{5, 7}` Forces Vertex Cover Size `≥ 3` (`forbid_5_7_vertex_cover_ge_three`)**:
every vertex cover `C` of `G(R)` satisfies `3 ≤ C.card` (strictly stronger than `χ ≥ 3 ⇒ τ ≥ 2`,
ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound!). -/
theorem forbid_5_7_vertex_cover_ge_three (R C : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hC : IsPrimeVertexCover R C)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    3 ≤ C.card := by
  have hF : ∀ p ∈ ({5, 7} : Finset ℕ), 5 ≤ p ∧ p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hforb : ∀ d ∈ R \ C, ∀ p ∈ ({5, 7} : Finset ℕ), ¬(p ∣ d) := by
    intro d hd p hp
    have hdR : d ∈ R := (Finset.mem_sdiff.mp hd).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h5 d hdR
    · exact h7 d hdR
  have hsdiff : ∑ d ∈ R \ C, c d * A d ≤
      95121 / 1000000 - ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p :=
    pairwise_coprime_sum_le_forbid (R \ C) {5, 7} A c p₁ p₂ hF hC.2
      (fun d hd => hA0 d (Finset.mem_sdiff.mp hd).1)
      (fun d hd => hA1 d (Finset.mem_sdiff.mp hd).1)
      (fun d hd => hpair d (Finset.mem_sdiff.mp hd).1)
      (fun d hd => hc d (Finset.mem_sdiff.mp hd).1)
      hforb
  have hFsum : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  rw [hFsum] at hsdiff
  have hfloor := vertex_cover_sum_gt_of_sdiff_le hC.1 hdef hsdiff
  have hC_upper : ∑ d ∈ C, c d * A d ≤ (C.card : ℚ) * (225 / 10816) := by
    calc
      ∑ d ∈ C, c d * A d ≤ ∑ _d ∈ C, (225 / 10816 : ℚ) := by
        refine Finset.sum_le_sum fun d hdC => ?_
        have hdR : d ∈ R := hC.1 hdC
        obtain ⟨_, h5_1, hp1, h5_2, hp2, hdvd1, hdvd2⟩ := hpair d hdR
        have hne5_1 : p₁ d ≠ 5 := fun h => h5 d hdR (h ▸ hdvd1)
        have hne7_1 : p₁ d ≠ 7 := fun h => h7 d hdR (h ▸ hdvd1)
        have hne5_2 : p₂ d ≠ 5 := fun h => h5 d hdR (h ▸ hdvd2)
        have hne7_2 : p₂ d ≠ 7 := fun h => h7 d hdR (h ▸ hdvd2)
        obtain ⟨h0_1, hle_1⟩ := s13FirstCap_le_15_104 h5_1 hp1 hne5_1 hne7_1
        obtain ⟨h0_2, hle_2⟩ := s13FirstCap_le_15_104 h5_2 hp2 hne5_2 hne7_2
        have hcd : c d ≤ 225 / 10816 := by
          have hmul : s13FirstCap (p₁ d) * s13FirstCap (p₂ d) ≤ (15 / 104) * (15 / 104) :=
            mul_le_mul hle_1 hle_2 h0_2 (by norm_num)
          linarith [hc d hdR]
        have hA0d := hA0 d hdR
        have hA1d := hA1 d hdR
        nlinarith
      _ = (C.card : ℚ) * (225 / 10816) := by simp [Finset.sum_const]
  have hgap : (2 : ℚ) * (225 / 10816) < s13Deficit - (95121 / 1000000 - 2 / 35) := by
    unfold s13Deficit s13Background; norm_num
  have hgt2 : (2 : ℚ) < (C.card : ℚ) := by nlinarith
  have hgt2N : 2 < C.card := by exact_mod_cast hgt2
  omega

/-- **Forbidding `{5, 7}` Forces at Least 2 Vertex-Disjoint Prime-Sharing Pairs
(`forbid_5_7_exists_two_disjoint_prime_pairs`)**:
`∃ M, IsPrimeMatching R M ∧ 2 ≤ M.card` (at least 4 distinct labels forming 2 disjoint edges!). -/
theorem forbid_5_7_exists_two_disjoint_prime_pairs (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ M : Finset (ℕ × ℕ), IsPrimeMatching R M ∧ 2 ≤ M.card := by
  obtain ⟨M, C, hM, hC, hle⟩ := exists_prime_matching_and_vertex_cover_le_two_mul R
  have h3 := forbid_5_7_vertex_cover_ge_three R C A c p₁ p₂ hC hA0 hA1 hpair hc h5 h7 hdef
  exact ⟨M, hM, by omega⟩

/-! ## Section 4: Quadratic `Ω(P_0^2)` Asymptotic Vertex-Cover & Matching Blowup -/

/-- **Quadratic `Ω(P_0^2)` Vertex-Cover Blowup (`forbid_le_mod6_vertex_cover_quadratic`)**:
for EVERY `a ≥ 25` (`P_0 = 6 * a + 3 ≥ 153`), if every prime witness of every `d ∈ R` exceeds
`6 * a + 3`, then EVERY vertex cover `C` of `G(R)` satisfies `(6 * a + 3)^2 < 44 * C.card`! -/
theorem forbid_le_mod6_vertex_cover_quadratic (a : ℕ) (ha : 25 ≤ a)
    (R C : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hC : IsPrimeVertexCover R C)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    (6 * a + 3) ^ 2 < 44 * C.card := by
  let P_I : Finset ℕ := (R \ C).image p₁ ∪ (R \ C).image p₂
  have hPI : ∀ p ∈ P_I, 5 ≤ p ∧ p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      have hdR := (Finset.mem_sdiff.mp hd).1
      exact ⟨(hpair d hdR).2.1, (hpair d hdR).2.2.1⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      have hdR := (Finset.mem_sdiff.mp hd).1
      exact ⟨(hpair d hdR).2.2.2.1, (hpair d hdR).2.2.2.2.1⟩
  have hPI_gt : ∀ p ∈ P_I, 6 * a + 3 < p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
      exact (hgt d (Finset.mem_sdiff.mp hd).1).1
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h2
      exact (hgt d (Finset.mem_sdiff.mp hd).1).2
  have hpair_I : ∀ d ∈ R \ C,
      p₁ d ≠ p₂ d ∧ p₁ d ∈ P_I ∧ p₂ d ∈ P_I ∧ p₁ d ∣ d ∧ p₂ d ∣ d := by
    intro d hd
    have hdR := (Finset.mem_sdiff.mp hd).1
    refine ⟨(hpair d hdR).1,
      Finset.mem_union_left _ (Finset.mem_image_of_mem p₁ hd),
      Finset.mem_union_right _ (Finset.mem_image_of_mem p₂ hd),
      (hpair d hdR).2.2.2.2.2.1, (hpair d hdR).2.2.2.2.2.2⟩
  have hI_le : ∑ d ∈ R \ C, c d * A d ≤ ∑ p ∈ P_I, symDualPrice s13FirstCap p :=
    independent_set_sum_le_symDual (R \ C) P_I A c p₁ p₂ hPI hC.2
      (fun d hd => hA0 d (Finset.mem_sdiff.mp hd).1)
      (fun d hd => hA1 d (Finset.mem_sdiff.mp hd).1)
      hpair_I
      (fun d hd => hc d (Finset.mem_sdiff.mp hd).1)
  have hfilter_eq : P_I.filter (6 * a + 3 < ·) = P_I := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun hp => ⟨hp, hPI_gt p hp⟩⟩
  have htail := s13_mod6_tail_symDualPrice_sum_lt a ha P_I hPI
  rw [hfilter_eq] at htail
  have hP0_ge : (153 : ℚ) ≤ ((6 * a + 3 : ℕ) : ℚ) := by
    have : 153 ≤ 6 * a + 3 := by omega
    exact_mod_cast this
  have hP0_pos : (0 : ℚ) < ((6 * a + 3 : ℕ) : ℚ) := by linarith
  have htail_le : (2 : ℚ) / (3 * ((6 * a + 3 : ℕ) : ℚ)) ≤ 2 / 459 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsdiff : ∑ d ∈ R \ C, c d * A d ≤ 2 / 459 := by linarith
  have hfloor := vertex_cover_sum_gt_of_sdiff_le hC.1 hdef hsdiff
  have h11 : (1 : ℚ) / 11 < s13Deficit - 2 / 459 := by
    unfold s13Deficit s13Background; norm_num
  have hC_gt : (1 : ℚ) / 11 < ∑ d ∈ C, c d * A d := by linarith
  have hC_upper : ∑ d ∈ C, c d * A d ≤
      (C.card : ℚ) * (4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2) := by
    calc
      ∑ d ∈ C, c d * A d ≤ ∑ _d ∈ C, (4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2) := by
        refine Finset.sum_le_sum fun d hdC => ?_
        have hdR : d ∈ R := hC.1 hdC
        obtain ⟨hgt1, hgt2⟩ := hgt d hdR
        obtain ⟨hpos1, hlt1⟩ := s13FirstCap_lt_two_div (p₁ d) (by omega)
        obtain ⟨hpos2, hlt2⟩ := s13FirstCap_lt_two_div (p₂ d) (by omega)
        have hp1_gt : ((6 * a + 3 : ℕ) : ℚ) < (p₁ d : ℚ) := by exact_mod_cast hgt1
        have hp2_gt : ((6 * a + 3 : ℕ) : ℚ) < (p₂ d : ℚ) := by exact_mod_cast hgt2
        have h1_le : s13FirstCap (p₁ d) ≤ 2 / ((6 * a + 3 : ℕ) : ℚ) := by
          have hdiv : (2 : ℚ) / (p₁ d : ℚ) ≤ 2 / ((6 * a + 3 : ℕ) : ℚ) := by
            rw [div_le_div_iff₀ (by linarith) hP0_pos]; linarith
          linarith
        have h2_le : s13FirstCap (p₂ d) ≤ 2 / ((6 * a + 3 : ℕ) : ℚ) := by
          have hdiv : (2 : ℚ) / (p₂ d : ℚ) ≤ 2 / ((6 * a + 3 : ℕ) : ℚ) := by
            rw [div_le_div_iff₀ (by linarith) hP0_pos]; linarith
          linarith
        have hcd : c d ≤ 4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2 := by
          have hmul : s13FirstCap (p₁ d) * s13FirstCap (p₂ d) ≤
              (2 / ((6 * a + 3 : ℕ) : ℚ)) * (2 / ((6 * a + 3 : ℕ) : ℚ)) :=
            mul_le_mul h1_le h2_le hpos2.le (by positivity)
          have hrew : (2 / ((6 * a + 3 : ℕ) : ℚ)) * (2 / ((6 * a + 3 : ℕ) : ℚ)) =
              4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2 := by ring
          linarith [hc d hdR]
        have hA0d := hA0 d hdR
        have hA1d := hA1 d hdR
        have h4nonneg : (0 : ℚ) ≤ 4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2 := by positivity
        nlinarith
      _ = (C.card : ℚ) * (4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2) := by simp [Finset.sum_const]
  have hltQ : ((6 * a + 3 : ℕ) : ℚ) ^ 2 < 44 * (C.card : ℚ) := by
    have h1 : (1 : ℚ) / 11 < (C.card : ℚ) * (4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2) := by linarith
    have hsq_pos : (0 : ℚ) < ((6 * a + 3 : ℕ) : ℚ) ^ 2 := by positivity
    have h2 : (1 : ℚ) / 11 * (11 * ((6 * a + 3 : ℕ) : ℚ) ^ 2) <
        ((C.card : ℚ) * (4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2)) * (11 * ((6 * a + 3 : ℕ) : ℚ) ^ 2) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have hL : (1 : ℚ) / 11 * (11 * ((6 * a + 3 : ℕ) : ℚ) ^ 2) =
        ((6 * a + 3 : ℕ) : ℚ) ^ 2 := by ring
    have hR : ((C.card : ℚ) * (4 / ((6 * a + 3 : ℕ) : ℚ) ^ 2)) *
        (11 * ((6 * a + 3 : ℕ) : ℚ) ^ 2) = 44 * (C.card : ℚ) := by
      field_simp [hsq_pos.ne']
      ring
    linarith
  exact_mod_cast hltQ

/-- **Quadratic `Ω(P_0^2)` Disjoint Matching Blowup (`forbid_le_mod6_matching_quadratic`)**:
for EVERY `a ≥ 25` (`P_0 = 6 * a + 3 ≥ 153`), if every prime witness of every `d ∈ R` exceeds
`6 * a + 3`, then `G(R)` contains a vertex-disjoint prime-sharing matching `M` with
`(6 * a + 3)^2 < 88 * M.card` (hence `|R| ≥ 2 * |M| > (6 * a + 3)^2 / 44`!). -/
theorem forbid_le_mod6_matching_quadratic (a : ℕ) (ha : 25 ≤ a)
    (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hgt : ∀ d ∈ R, 6 * a + 3 < p₁ d ∧ 6 * a + 3 < p₂ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ M : Finset (ℕ × ℕ), IsPrimeMatching R M ∧ (6 * a + 3) ^ 2 < 88 * M.card := by
  obtain ⟨M, C, hM, hC, hle⟩ := exists_prime_matching_and_vertex_cover_le_two_mul R
  have hvc := forbid_le_mod6_vertex_cover_quadratic a ha R C A c p₁ p₂ hC hA0 hA1 hpair hgt hc hdef
  exact ⟨M, hM, by omega⟩

#print axioms exists_prime_matching_and_vertex_cover_le_two_mul
#print axioms independent_set_sum_le_symDual
#print axioms vertex_cover_sum_gt_of_sdiff_le
#print axioms forbid_5_7_vertex_cover_ge_three
#print axioms forbid_5_7_exists_two_disjoint_prime_pairs
#print axioms forbid_le_mod6_vertex_cover_quadratic
#print axioms forbid_le_mod6_matching_quadratic

end CRTPrimeGraphMatching
