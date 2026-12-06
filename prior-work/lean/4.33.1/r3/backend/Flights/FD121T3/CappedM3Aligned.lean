module
public import Flights.FD121T3.CappedM3Labels
@[expose] public section
namespace SchroederCovering.Capped
open Finset M1 M3 MeasureTheory
variable (h : ℕ → ℕ) (F : CongruenceFamily)

noncomputable def capTmass (δ : ℕ → ℝ) (H : ℕ) (k : Fin (numCoords F))
    (v : Fin (H + 1)) : ℝ :=
  truncHeightMass (capConstC h δ (coordPrime F k)) (coordPrime F k) H v

open Classical in
noncomputable def capHeightLoad (j : Fin (numCoords F)) {H : ℕ}
    (a : Fin (numCoords F) → Fin (H + 1)) : ℝ :=
  ∑ i, capLabWeight h F j i * if ∀ k, labDepth F j i k ≤ (a k : ℕ) then 1 else 0

noncomputable def capCoordHeight (δ : ℕ → ℝ) (H : ℕ) (k : Fin (numCoords F)) :
    unitInterval → Fin (H + 1) :=
  heightFin (capConstC h δ (coordPrime F k)) (coordPrime F k) H

lemma cap_cof_elig (hF : OddDistinct F) (hcap : CapRestriction h F) (j : Fin (numCoords F)) {H : ℕ}
    (a : Fin (numCoords F) → Fin (H + 1)) (i : Fin F.size) (hm : IsMixedAt F i j)
    (hc : ∀ k, labDepth F j i k ≤ (a k : ℕ)) :
    CapElig h (coordPrime F j) (Kof F (fun k : Before F j => a k.1)) (cof F (coordPrime F j) i) := by
  set q := coordPrime F j
  have hne : F.m i ≠ 0 := m_ne_zero F j i
  have hdvd : cof F q i ∣ F.m i := Nat.ordCompl_dvd _ _
  have hfact : ∀ p, p ≠ q → (cof F q i).factorization p = (F.m i).factorization p := by
    intro p hp
    unfold cof
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Nat.ordCompl_pos q hne).ne'
  · exact Odd.of_dvd_nat (hF.2.2 i) hdvd
  · intro p hp hpd
    have hle := hm.2.1 p hp (dvd_trans hpd hdvd)
    have hne' : p ≠ q := by
      rintro rfl
      exact Nat.not_dvd_ordCompl (coordPrime_prime F j) hne hpd
    omega
  · intro p hp hpq
    rw [hfact p (by omega)]
    apply le_min
    swap
    · exact hcap i p hp
    by_cases h0 : (F.m i).factorization p = 0
    · rw [h0]; exact Nat.zero_le _
    · have hpd : p ∣ F.m i := Nat.dvd_of_factorization_pos h0
      have hpQ : p ∈ (lcmModuli F).primeFactors :=
        Nat.mem_primeFactors.2 ⟨hp, dvd_trans hpd (m_dvd_lcm F i), lcm_ne_zero F j⟩
      obtain ⟨k, rfl⟩ := exists_coord_of_mem F hpQ
      have hkj : k < j := (coordPrime_strictMono F).lt_iff_lt.1 hpq
      rw [Kof_apply F _ ⟨k, hkj⟩]
      have := hc k
      unfold labDepth at this
      rwa [if_pos hkj] at this
lemma cap_heightLoad_le (hF : OddDistinct F) (hcap : CapRestriction h F) (j : Fin (numCoords F))
    {H : ℕ} (a : Fin (numCoords F) → Fin (H + 1)) :
    capHeightLoad h F j a ≤
      (capCount h (coordPrime F j) (Kof F (fun k : Before F j => a k.1)) : ℝ) - 1 := by
  classical
  set q := coordPrime F j
  set G := univ.filter (fun i => IsMixedAt F i j ∧ ∀ k, labDepth F j i k ≤ (a k : ℕ))
  have hload : capHeightLoad h F j a = ∑ i ∈ G, (capBase h q * capD h q) / (q : ℝ) ^ (F.m i).factorization q := by
    unfold capHeightLoad
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    unfold capLabWeight
    by_cases hm : IsMixedAt F i j
    · by_cases hc : ∀ k, labDepth F j i k ≤ (a k : ℕ)
      · rw [if_pos hm, if_pos hc, if_pos ⟨hm, hc⟩, mul_one]
      · simp [hm, hc]
    · simp [hm]
  have hmaps : ∀ i ∈ G, cof F q i ∈ G.image (cof F q) := fun i hi => mem_image_of_mem _ hi
  have hgroup : ∑ i ∈ G, (capBase h q * capD h q) / (q : ℝ) ^ (F.m i).factorization q ≤
      ((G.image (cof F q)).card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ ∑ _d ∈ G.image (cof F q), (1 : ℝ) := by
          refine sum_le_sum (fun d _ => ?_)
          exact cap_fiber_weight_le_one h F hF hcap j _
            (fun i hi => (mem_filter.1 (mem_filter.1 hi).1).2.1) d
            (fun i hi => (mem_filter.1 hi).2)
      _ = _ := by simp
  have hcard := cappedM3_cofactorCount h q (Kof F (fun k : Before F j => a k.1)) (G.image (cof F q))
    (by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
      exact ⟨cof_ne_one F j i (mem_filter.1 hi).2.1,
        cap_cof_elig h F hF hcap j a i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2⟩)
  rw [hload]
  refine hgroup.trans ?_
  have : ((G.image (cof F q)).card : ℝ) + 1 ≤
      (capCount h q (Kof F (fun k : Before F j => a k.1)) : ℝ) := by exact_mod_cast hcard
  linarith


end SchroederCovering.Capped
