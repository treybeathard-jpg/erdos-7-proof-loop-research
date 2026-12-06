module
public import Flights.FD121T3.CappedProposals
public import Flights.FD121T3.M1Kernel
@[expose] public section
namespace SchroederCovering.Capped
open Finset M1

lemma capConst_ge_one (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (p : ℕ) (hp : 3 ≤ p) : 1 ≤ capConstC h δ p := by
  have hb := one_le_capBase h hp
  obtain ⟨h0, h1⟩ := hδ p
  unfold capConstC
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma coord_cap_pos (h : ℕ → ℕ) (F : CongruenceFamily) (hcap : CapRestriction h F)
    (j : Fin (numCoords F)) : 1 ≤ h (coordPrime F j) := by
  obtain ⟨i, hi⟩ := coordPrime_dvd_m F j
  have hpos := (coordPrime_prime F j).factorization_pos_of_dvd (m_ne_zero F j i) hi
  exact Nat.succ_le_of_lt (hpos.trans_le (hcap i _ (coordPrime_prime F j)))

/-- FORK (tau_3). The pure classes remove at most `s_p` of the coordinate; `s₃ = 2/3` when the modulus `3`
is used twice (`pureSum_le_image3`). -/
lemma pureSum_le_capS (h : ℕ → ℕ) (F : CongruenceFamily) (hF : OddDistinct F)
    (hcap : CapRestriction h F) (j : Fin (numCoords F)) :
    pureSum F j ≤ capS h (coordPrime F j) := by
  classical
  refine (pureSum_le_image3 F hF.2.1 j).trans ?_
  have hh := coord_cap_pos h F hcap j
  unfold capS
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      exact mem_Icc.2 ⟨(pure_fact F (mem_filter.1 hi).2).2,
        hcap i _ (coordPrime_prime F j)⟩
    · intro a _ _
      positivity
  · by_cases h3 : coordPrime F j = 3
    · rw [if_pos h3, if_pos ⟨h3, hh⟩]
    · rw [if_neg h3]; split_ifs <;> norm_num

theorem cappedM1_pureRemoval (h : ℕ → ℕ) : CappedM1_PureRemoval h := by
  intro F hF hcap j
  exact (card_removed_le_pureSum F j).trans
    (mul_le_mul_of_nonneg_left (pureSum_le_capS h F hF hcap j) (by positivity))

theorem cappedM1_baseLawDepthCap (h : ℕ → ℕ) : CappedM1_BaseLawDepthCap h := by
  intro F hF hcap j a t ha
  have hp3 := three_le_coordPrime F hF.2.2 j
  have hc1 := one_le_capBase h hp3
  have hs := capS_le_five_sixths h hp3
  set c := capBase h (coordPrime F j)
  set N : ℝ := ((coordPrime F j ^ coordExp F j : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 (coordPow_pos F j)
  have hden := baseDen_pos F hF j
  have hR := cappedM1_pureRemoval h F hF hcap j
  have hD := card_depthEvent_le F j a t ha
  have hpa : (0 : ℝ) < (coordPrime F j : ℝ) ^ a := by
    exact_mod_cast pow_pos (coordPrime_prime F j).pos a
  have hden' : N / c ≤ baseDen F j := by
    have he : N / c = N * (1 - capS h (coordPrime F j)) := by
      simp [c, capBase, div_div]
    rw [he]
    unfold baseDen
    dsimp [N] at *
    nlinarith
  calc ∑ z ∈ depthEvent F j a t, baseLaw F j z
      ≤ ((depthEvent F j a t).card : ℝ) / baseDen F j := baseLaw_set_le F hF j _
    _ ≤ (N / (coordPrime F j : ℝ) ^ a) / (N / c) := by
        apply div_le_div₀ (by positivity) hD (by positivity) hden'
    _ = c / (coordPrime F j : ℝ) ^ a := by field_simp

theorem cappedM1_finalPrefixCaps (h : ℕ → ℕ) : CappedM1_FinalPrefixCaps h := by
  intro F δ hF hcap hδ j y a t ha
  have hOD : OddDistinct F := hF
  rw [prefixEventMass_eq F hOD δ hδ, prefixMass_eq F hOD δ hδ, mul_comm (min _ _)]
  apply mul_le_mul_of_nonneg_left _ (stageWeight_nonneg F hOD δ hδ j y)
  obtain ⟨hd0, hd1⟩ := hδ (coordPrime F j)
  have hpos : 0 < 1 - δ (coordPrime F j) := by linarith
  apply le_min
  · calc ∑ z ∈ depthEvent F j a t, baseLaw F j z * kernel F δ j y z
        ≤ ∑ z, baseLaw F j z * kernel F δ j y z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun z _ _ => stageFactor_nonneg F hOD δ hδ j y z)
      _ = 1 := kernel_sum F hOD δ hδ j y
  · calc ∑ z ∈ depthEvent F j a t, baseLaw F j z * kernel F δ j y z
        ≤ ∑ z ∈ depthEvent F j a t, baseLaw F j z * (1 / (1 - δ (coordPrime F j))) :=
          sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
            (kernel_bounds F hOD δ hδ j y z).2 (baseLaw_nonneg F hOD j z))
      _ = (∑ z ∈ depthEvent F j a t, baseLaw F j z) * (1 / (1 - δ (coordPrime F j))) := by
          rw [sum_mul]
      _ ≤ (capBase h (coordPrime F j) / (coordPrime F j : ℝ) ^ a) *
            (1 / (1 - δ (coordPrime F j))) :=
          mul_le_mul_of_nonneg_right (cappedM1_baseLawDepthCap h F hF hcap j a t ha) (by positivity)
      _ = capConstC h δ (coordPrime F j) / (coordPrime F j : ℝ) ^ a := by
          unfold capConstC; field_simp

/-- **M1.10, PROVED** (for each family). -/
theorem cappedM1_suppliesM2Caps (h : ℕ → ℕ) : CappedM1_SuppliesM2Caps h := by
  intro F δ hF hcap hδ L _ depth res hdepth
  refine ⟨fun c j y => cappedM1_finalPrefixCaps h F δ hF hcap hδ j y (depth c j) (res c j) (hdepth c j),
    fun c j => ⟨le_min zero_le_one ?_, min_le_left _ _⟩⟩
  have := capConst_ge_one h δ hδ _ (three_le_coordPrime F hF.2.2 j)
  have : (0 : ℝ) < (coordPrime F j : ℝ) ^ depth c j := by
    exact_mod_cast pow_pos (coordPrime_prime F j).pos _
  positivity


end SchroederCovering.Capped
