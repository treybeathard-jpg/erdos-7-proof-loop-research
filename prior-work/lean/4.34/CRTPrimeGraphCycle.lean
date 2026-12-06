import CRTPrimeGraphCore

open scoped BigOperators

namespace CRTPrimeGraphCycle

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTS13UnconditionalClosure CRTMod6TailSharpening
  CRTPrimeGraphChromatic CRTPrimeGraphCore

/-! ## Section 1: Simple Paths and Simple Cycles in the Prime-Sharing Graph `G(H)` -/

/-- A simple path in the prime-sharing graph `G(H)`: a duplicate-free list of vertices in `H`
where every consecutive pair shares a prime factor (`¬ Nat.Coprime`). -/
def IsPrimePath (H : Finset ℕ) (P : List ℕ) : Prop :=
  P.Nodup ∧ (∀ x ∈ P, x ∈ H) ∧
    ∀ i : ℕ, (hi : i + 1 < P.length) → ¬ Nat.Coprime P[i] P[i + 1]

/-- An explicit simple cycle in the prime-sharing graph `G(H)`: a duplicate-free list `cyc` of
length `≥ 3` of vertices in `H` where every consecutive pair (wrapping around mod `cyc.length`)
shares a prime factor (`¬ Nat.Coprime`). -/
def IsPrimeCycle (H : Finset ℕ) (cyc : List ℕ) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧ (∀ x ∈ cyc, x ∈ H) ∧
    ∀ i : Fin cyc.length,
      ¬ Nat.Coprime cyc[i.val]
        (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

/-- A simple cycle in `H` is also a simple cycle in any superset `R ⊇ H`. -/
theorem isPrimeCycle_mono {H R : Finset ℕ} {cyc : List ℕ}
    (hHR : H ⊆ R) (hcyc : IsPrimeCycle H cyc) : IsPrimeCycle R cyc :=
  ⟨hcyc.1, hcyc.2.1, fun x hx => hHR (hcyc.2.2.1 x hx), hcyc.2.2.2⟩

/-- Every simple path in a finite set `H` has length at most `H.card`. -/
theorem isPrimePath_length_le {H : Finset ℕ} {P : List ℕ} (hP : IsPrimePath H P) :
    P.length ≤ H.card := by
  have hsub : P.toFinset ⊆ H := by
    intro x hx
    exact hP.2.1 x (List.mem_toFinset.mp hx)
  calc
    P.length = P.toFinset.card := (List.toFinset_card_of_nodup hP.1).symm
    _ ≤ H.card := Finset.card_le_card hsub

/-- Every nonempty finite set `H` admits a maximum-length simple path in `G(H)`. -/
theorem exists_max_primePath {H : Finset ℕ} (hHne : H.Nonempty) :
    ∃ P : List ℕ, IsPrimePath H P ∧ 1 ≤ P.length ∧
      ∀ Q : List ℕ, IsPrimePath H Q → Q.length ≤ P.length := by
  classical
  let S : Finset ℕ :=
    (Finset.range (H.card + 1)).filter (fun n => ∃ P : List ℕ, IsPrimePath H P ∧ P.length = n)
  have h1mem : 1 ∈ S := by
    obtain ⟨d₀, hd₀⟩ := hHne
    have hcard1 : 1 ≤ H.card := Finset.one_le_card.mpr ⟨d₀, hd₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨[d₀], ?_, rfl⟩⟩
    refine ⟨List.nodup_singleton d₀, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      rwa [hx]
    · intro i hi
      simp only [List.length_singleton] at hi
      omega
  have hSne : S.Nonempty := ⟨1, h1mem⟩
  let m : ℕ := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨P, hP, hPlen⟩ := (Finset.mem_filter.mp hm_mem).2
  have h1le : 1 ≤ P.length := by
    rw [hPlen]
    exact Finset.le_max' S 1 h1mem
  refine ⟨P, hP, h1le, ?_⟩
  intro Q hQ
  have hQmem : Q.length ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨Q, hQ, rfl⟩⟩
    have hle := isPrimePath_length_le hQ
    omega
  rw [hPlen]
  exact Finset.le_max' S Q.length hQmem

/-! ## Section 2: Longest-Path Simple Cycle Extraction for `k`-Cores (`k ≥ 2`) -/

/-- **Dirac Longest-Path Cycle Theorem on `k`-Cores (`exists_simple_cycle_of_k_core`)**:
every finite nonempty `k`-core `H` with `k ≥ 2` (`∀ d ∈ H, k ≤ deg_H(d)`) contains an explicit
simple cycle `cyc` in `G(H)` of length `≥ k + 1`. -/
theorem exists_simple_cycle_of_k_core {H : Finset ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hHne : H.Nonempty) (hcore : ∀ d ∈ H, k ≤ (primeNeighbors H d).card) :
    ∃ cyc : List ℕ, IsPrimeCycle H cyc ∧ k + 1 ≤ cyc.length := by
  obtain ⟨P, hP, hP1, hPmax⟩ := exists_max_primePath hHne
  set m : ℕ := P.length with hm_def
  have hm_pos : 0 < m := by omega
  let u : ℕ := P[m - 1]'(by omega)
  have huH : u ∈ H := hP.2.1 u (List.getElem_mem (by omega))
  -- Step 1: By maximality of `P`, every prime-sharing neighbor `w` of `u` in `H` lies in `P`.
  have hnbr_mem_P : ∀ w ∈ primeNeighbors H u, w ∈ P := by
    intro w hw
    by_contra hw_not
    have hwH : w ∈ H := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
    have hnc_uw : ¬ Nat.Coprime u w := (Finset.mem_filter.mp hw).2
    let Q : List ℕ := P ++ [w]
    have hQ : IsPrimePath H Q := by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hP.1, List.nodup_singleton w, ?_⟩
        intro a ha b hb hEq
        simp only [List.mem_singleton] at hb
        subst hb
        subst hEq
        exact hw_not ha
      · intro x hx
        rcases List.mem_append.mp hx with hxP | hxw
        · exact hP.2.1 x hxP
        · simp only [List.mem_singleton] at hxw
          rwa [hxw]
      · intro i hi
        have hi' : i + 1 < m + 1 := by
          simpa only [Q, List.length_append, List.length_singleton, hm_def] using hi
        by_cases hlt : i + 1 < m
        · have h1 : Q[i] = P[i]'(by omega) := List.getElem_append_left (by omega)
          have h2 : Q[i + 1] = P[i + 1]'(by omega) := List.getElem_append_left (by omega)
          rw [h1, h2]
          exact hP.2.2 i hlt
        · have hi_eq : i = m - 1 := by omega
          have h1 : Q[i] = u := by
            have hleft : Q[i] = P[i]'(by omega) := List.getElem_append_left (by omega)
            rw [hleft]
            simp only [u, hi_eq]
          have h2 : Q[i + 1] = w := by
            have hge : P.length ≤ i + 1 := by omega
            have hright : Q[i + 1] =
                ([w] : List ℕ)[i + 1 - P.length]'(by simp only [List.length_singleton]; omega) :=
              List.getElem_append_right hge
            rw [hright]
            have hsub0 : i + 1 - P.length = 0 := by omega
            simp only [hsub0, List.getElem_cons_zero]
          rw [h1, h2]
          exact hnc_uw
    have hle := hPmax Q hQ
    have hQlen : Q.length = m + 1 := by simp [Q, hm_def]
    omega
  -- Step 2: Collect the indices `i < m - 1` of neighbors of `u` inside `P`.
  let idxSet : Finset ℕ :=
    (Finset.range (m - 1)).filter (fun i => P.getD i 0 ∈ primeNeighbors H u)
  have hnbr_sub : primeNeighbors H u ⊆ idxSet.image (fun i => P.getD i 0) := by
    intro w hw
    have hwP : w ∈ P := hnbr_mem_P w hw
    obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp hwP
    have hne_wu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
    have hi_ne : i ≠ m - 1 := by
      intro hEq
      apply hne_wu
      rw [← hPi]
      simp only [u, hEq]
    have hi_lt : i < m - 1 := by omega
    have hgetD : P.getD i 0 = w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hPi
    refine Finset.mem_image.mpr ⟨i, ?_, hgetD⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, by rwa [hgetD]⟩
  have hidx_card : k ≤ idxSet.card := by
    calc
      k ≤ (primeNeighbors H u).card := hcore u huH
      _ ≤ (idxSet.image (fun i => P.getD i 0)).card := Finset.card_le_card hnbr_sub
      _ ≤ idxSet.card := Finset.card_image_le
  -- Step 3: Let `i₀` be the earliest neighbor index in `P`; then `i₀ + k ≤ m - 1`.
  have hidx_ne : idxSet.Nonempty := Finset.card_pos.mp (by omega)
  let i₀ : ℕ := idxSet.min' hidx_ne
  have hi₀_mem : i₀ ∈ idxSet := Finset.min'_mem idxSet hidx_ne
  have hi₀_lt : i₀ < m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₀_mem).1
  have hi₀_nbr : P.getD i₀ 0 ∈ primeNeighbors H u := (Finset.mem_filter.mp hi₀_mem).2
  have hidx_sub_Ico : idxSet ⊆ Finset.Ico i₀ (m - 1) := by
    intro j hj
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le idxSet j hj,
      Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
  have hi₀_gap : i₀ + k ≤ m - 1 := by
    have h1 : k ≤ (Finset.Ico i₀ (m - 1)).card :=
      hidx_card.trans (Finset.card_le_card hidx_sub_Ico)
    rw [Nat.card_Ico] at h1
    omega
  -- Step 4: The suffix `cyc := P.drop i₀` is a simple cycle of length `m - i₀ ≥ k + 1`.
  let cyc : List ℕ := P.drop i₀
  have hcyc_len : cyc.length = m - i₀ := by simp [cyc, hm_def]
  have hcyc_ge : k + 1 ≤ cyc.length := by omega
  refine ⟨cyc, ⟨by omega, hP.1.drop, ?_, ?_⟩, hcyc_ge⟩
  · intro x hx
    exact hP.2.1 x (List.mem_of_mem_drop hx)
  · intro j
    by_cases hlast : j.val + 1 < cyc.length
    · have hmod : (j.val + 1) % cyc.length = j.val + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod, cyc, List.getElem_drop]
      have hidx : i₀ + j.val + 1 < P.length := by omega
      have hassoc : i₀ + (j.val + 1) = (i₀ + j.val) + 1 := by omega
      simpa only [hassoc] using hP.2.2 (i₀ + j.val) hidx
    · have hj_eq : j.val + 1 = cyc.length := by omega
      have hmod : (j.val + 1) % cyc.length = 0 := by rw [hj_eq, Nat.mod_self]
      simp only [hmod, cyc, List.getElem_drop, Nat.add_zero]
      have hlast_idx : i₀ + j.val = m - 1 := by omega
      have hPi₀_eq : P[i₀]'(by omega) = P.getD i₀ 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      have hnc : ¬ Nat.Coprime u (P[i₀]'(by omega)) := by
        rw [hPi₀_eq]
        exact (Finset.mem_filter.mp hi₀_nbr).2
      simpa only [u, hlast_idx] using hnc

/-- Corollary for `k = 2`: every nonempty `2`-core contains an explicit simple cycle (`≥ 3`). -/
theorem exists_simple_cycle_of_two_core {H : Finset ℕ}
    (hHne : H.Nonempty) (hcore : ∀ d ∈ H, 2 ≤ (primeNeighbors H d).card) :
    ∃ cyc : List ℕ, IsPrimeCycle H cyc := by
  obtain ⟨cyc, hcyc, _⟩ := exists_simple_cycle_of_k_core (k := 2) (by decide) hHne hcore
  exact ⟨cyc, hcyc⟩

/-! ## Section 3: Unconditional Erdős #7 Simple-Cycle Length Cascade on `G(R)` -/

/-- **Forbidding `{5, 7}` Forces an Explicit Simple Cycle of Length `≥ 3`
(`forbid_5_7_exists_prime_sharing_cycle`)**:
ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound! -/
theorem forbid_5_7_exists_prime_sharing_cycle (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc := by
  obtain ⟨H, hHR, hHne, hcore, _, _, _⟩ :=
    forbid_5_7_has_2_core R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 hdef
  obtain ⟨cyc, hcyc⟩ := exists_simple_cycle_of_two_core hHne hcore
  exact ⟨cyc, isPrimeCycle_mono hHR hcyc⟩

/-- **Forbidding `{5, 7, 11}` Forces an Explicit Simple Cycle of Length `≥ 4`
(`forbid_5_7_11_exists_cycle_of_len_ge_4`)**:
ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound! -/
theorem forbid_5_7_11_exists_cycle_of_len_ge_4 (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d)) (h11 : ∀ d ∈ R, ¬(11 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ 4 ≤ cyc.length := by
  obtain ⟨H, hHR, hHne, hcore, _, _, _⟩ :=
    forbid_5_7_11_has_3_core R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 h11 hdef
  obtain ⟨cyc, hcyc, hlen⟩ := exists_simple_cycle_of_k_core (k := 3) (by decide) hHne hcore
  exact ⟨cyc, isPrimeCycle_mono hHR hcyc, hlen⟩

/-- **Forbidding `{5, 7, 11, 13}` Forces an Explicit Simple Cycle of Length `≥ 5`
(`forbid_5_7_11_13_exists_cycle_of_len_ge_5`)**:
ZERO `60k` table, ZERO `hU`, ZERO `|R|` bound! -/
theorem forbid_5_7_11_13_exists_cycle_of_len_ge_5 (R : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ 5 ≤ p₁ d ∧ (p₁ d).Prime ∧ 5 ≤ p₂ d ∧ (p₂ d).Prime ∧
      p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (h5 : ∀ d ∈ R, ¬(5 ∣ d)) (h7 : ∀ d ∈ R, ¬(7 ∣ d))
    (h11 : ∀ d ∈ R, ¬(11 ∣ d)) (h13 : ∀ d ∈ R, ¬(13 ∣ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ cyc : List ℕ, IsPrimeCycle R cyc ∧ 5 ≤ cyc.length := by
  obtain ⟨H, hHR, hHne, hcore, _, _, _⟩ :=
    forbid_5_7_11_13_has_4_core R A c p₁ p₂ hA0 hA1 hpair hc h5 h7 h11 h13 hdef
  obtain ⟨cyc, hcyc, hlen⟩ := exists_simple_cycle_of_k_core (k := 4) (by decide) hHne hcore
  exact ⟨cyc, isPrimeCycle_mono hHR hcyc, hlen⟩

#print axioms isPrimeCycle_mono
#print axioms isPrimePath_length_le
#print axioms exists_max_primePath
#print axioms exists_simple_cycle_of_k_core
#print axioms exists_simple_cycle_of_two_core
#print axioms forbid_5_7_exists_prime_sharing_cycle
#print axioms forbid_5_7_11_exists_cycle_of_len_ge_4
#print axioms forbid_5_7_11_13_exists_cycle_of_len_ge_5

end CRTPrimeGraphCycle
