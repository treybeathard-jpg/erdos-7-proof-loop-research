module

public import RequestProject.M1Basic

/-!
# M1: base law and its depth caps (proofs of M1.3 and M1.4)
-/

@[expose] public section

namespace SchroederCovering

namespace M1

open Finset

variable (F : CongruenceFamily)

open Classical in
/-- `∑_{i pure at j} 1/m_i`. -/
@[expose] noncomputable def pureSum (j : Fin (numCoords F)) : ℝ :=
  ∑ i ∈ univ.filter (fun i => IsPureAt F i j), 1 / (F.m i : ℝ)

lemma card_removed_le_pureSum (j : Fin (numCoords F)) :
    ((removedSet F j).card : ℝ) ≤ ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) * pureSum F j := by
  classical
  refine (card_removed_le F j).trans (le_of_eq ?_)
  unfold pureSum
  rw [mul_sum]
  refine sum_congr (by congr) (fun i _ => ?_)
  rw [mul_one_div]

lemma pureSum_nonneg (j : Fin (numCoords F)) : 0 ≤ pureSum F j := by
  unfold pureSum; exact sum_nonneg (fun _ _ => by positivity)

open Classical in
/-- `pureSum` as a sum over the set of pure exponents. -/
lemma pureSum_eq_image (hdist : F.DistinctModuli) (j : Fin (numCoords F)) :
    pureSum F j = ∑ a ∈ (univ.filter (fun i => IsPureAt F i j)).image
        (fun i => (F.m i).factorization (coordPrime F j)),
      1 / (coordPrime F j : ℝ) ^ a := by
  unfold pureSum
  rw [sum_image]
  · refine sum_congr rfl (fun i hi => ?_)
    have h := (pure_fact F (mem_filter.1 hi).2).1
    conv_lhs => rw [h]
    push_cast; rfl
  · intro i hi i' hi' h
    apply hdist
    simp only at h
    have hi1 : IsPureAt F i j := (mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hi2 : IsPureAt F i' j := (mem_filter.1 (Finset.mem_coe.1 hi')).2
    rw [(pure_fact F hi1).1, (pure_fact F hi2).1, h]

/-- Generic bound `pureSum ≤ 1/(p-1)` for distinct moduli. -/
lemma pureSum_le_generic (hdist : F.DistinctModuli) (j : Fin (numCoords F)) :
    pureSum F j ≤ 1 / ((coordPrime F j : ℝ) - 1) := by
  classical
  rw [pureSum_eq_image F hdist]
  apply sum_inv_pow_le
  · exact_mod_cast (coordPrime_prime F j).one_lt
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact (pure_fact F (mem_filter.1 hi).2).2

/-- A pure class at `3` with `9 ∤ m` has exponent `1`. -/
lemma pure_exp_le_of_not_dvd {i : Fin F.size} {j : Fin (numCoords F)} (h : IsPureAt F i j)
    {b : ℕ} (hb : ¬ coordPrime F j ^ (b + 1) ∣ F.m i) :
    (F.m i).factorization (coordPrime F j) ≤ b := by
  by_contra hlt
  apply hb
  rw [(pure_fact F h).1]
  exact pow_dvd_pow _ (by omega)

/-- T1 at `p = 3`: `pureSum ≤ 1/3`. -/
lemma pureSum_le_T1 (hdist : F.DistinctModuli) (h9 : F.NoModulusDivisibleBy 9)
    (j : Fin (numCoords F)) (hp : coordPrime F j = 3) : pureSum F j ≤ 1 / 3 := by
  classical
  rw [pureSum_eq_image F hdist]
  have hsub : (univ.filter (fun i => IsPureAt F i j)).image
      (fun i => (F.m i).factorization (coordPrime F j)) ⊆ {1} := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    have hpure := (mem_filter.1 hi).2
    have h1 := (pure_fact F hpure).2
    have h2 := pure_exp_le_of_not_dvd F hpure (b := 1) (by rw [hp]; exact h9 i)
    simp only [mem_singleton]; omega
  calc _ ≤ ∑ a ∈ ({1} : Finset ℕ), 1 / (coordPrime F j : ℝ) ^ a :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 1 / 3 := by rw [hp]; norm_num

/-- T3 at `p = 3`: `pureSum ≤ 4/9`. -/
lemma pureSum_le_T3 (hdist : F.DistinctModuli) (h : F.NoModulusDivisibleBy15Or27)
    (j : Fin (numCoords F)) (hp : coordPrime F j = 3) : pureSum F j ≤ 4 / 9 := by
  classical
  rw [pureSum_eq_image F hdist]
  have hsub : (univ.filter (fun i => IsPureAt F i j)).image
      (fun i => (F.m i).factorization (coordPrime F j)) ⊆ {1, 2} := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    have hpure := (mem_filter.1 hi).2
    have h1 := (pure_fact F hpure).2
    have h2 := pure_exp_le_of_not_dvd F hpure (b := 2) (by rw [hp]; exact (h i).2)
    simp only [mem_insert, mem_singleton]; omega
  calc _ ≤ ∑ a ∈ ({1, 2} : Finset ℕ), 1 / (coordPrime F j : ℝ) ^ a :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 4 / 9 := by rw [hp]; norm_num

lemma baseCap_generic (fam : Family) (p : ℕ) (h : ¬ (p = 3 ∧ (fam = .T1 ∨ fam = .T3))) :
    baseCap fam p = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  cases fam <;> unfold baseCap <;> split <;> simp_all

/-- For the family's hypotheses: `pureSum ≤ 1 - 1/c_p`, and `c_p > 1`. -/
lemma pureSum_le_baseCap (fam : Family) (hF : FamilyHyp fam F) (j : Fin (numCoords F)) :
    1 < baseCap fam (coordPrime F j) ∧
      pureSum F j ≤ 1 - 1 / baseCap fam (coordPrime F j) := by
  obtain ⟨⟨_, hdist, hodd⟩, hres⟩ := hF
  have hp3 := three_le_coordPrime F hodd j
  by_cases hspec : coordPrime F j = 3 ∧ (fam = .T1 ∨ fam = .T3)
  · obtain ⟨hp, hfam | hfam⟩ := hspec
    · subst hfam
      rw [hp]
      refine ⟨by simp [baseCap]; norm_num, ?_⟩
      have := pureSum_le_T1 F hdist hres j hp
      simp [baseCap]; linarith
    · subst hfam
      rw [hp]
      refine ⟨by simp [baseCap]; norm_num, ?_⟩
      have := pureSum_le_T3 F hdist hres j hp
      simp [baseCap]; linarith
  · rw [baseCap_generic fam _ hspec]
    have hp : (3 : ℝ) ≤ coordPrime F j := by exact_mod_cast hp3
    refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    have := pureSum_le_generic F hdist j
    have e : 1 - 1 / (((coordPrime F j : ℝ) - 1) / ((coordPrime F j : ℝ) - 2)) =
        1 / ((coordPrime F j : ℝ) - 1) := by
      have h1 : (coordPrime F j : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (coordPrime F j : ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    rw [e]; exact this

/-- Under `OddDistinct`, the removed set has fewer than `p^e / ... ` points: `R ≤ N/2`. -/
lemma card_removed_le_half (hF : OddDistinct F) (j : Fin (numCoords F)) :
    ((removedSet F j).card : ℝ) ≤ ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) / 2 := by
  obtain ⟨_, hdist, hodd⟩ := hF
  have hp3 : (3 : ℝ) ≤ coordPrime F j := by exact_mod_cast three_le_coordPrime F hodd j
  have h1 := card_removed_le_pureSum F j
  have h2 := pureSum_le_generic F hdist j
  have h3 : 1 / ((coordPrime F j : ℝ) - 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hN : (0 : ℝ) ≤ ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) := by positivity
  nlinarith

lemma removed_lt (hF : OddDistinct F) (j : Fin (numCoords F)) :
    (removedSet F j).card < coordPrime F j ^ coordExp F j := by
  have h := card_removed_le_half F hF j
  have hN : (0 : ℝ) < ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) := by
    exact_mod_cast coordPow_pos F j
  have : ((removedSet F j).card : ℝ) < ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- Denominator of the base law. -/
@[expose] noncomputable def baseDen (j : Fin (numCoords F)) : ℝ :=
  ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) - ((removedSet F j).card : ℝ)

lemma baseDen_pos (hF : OddDistinct F) (j : Fin (numCoords F)) : 0 < baseDen F j := by
  unfold baseDen
  have := removed_lt F hF j
  have : ((removedSet F j).card : ℝ) < ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) := by
    exact_mod_cast this
  linarith

lemma baseLaw_eq (j : Fin (numCoords F)) (z : Coord F j) :
    baseLaw F j z = if z ∈ removedSet F j then 0 else 1 / baseDen F j := rfl

lemma baseLaw_nonneg (hF : OddDistinct F) (j : Fin (numCoords F)) (z : Coord F j) :
    0 ≤ baseLaw F j z := by
  rw [baseLaw_eq]; have := baseDen_pos F hF j; split_ifs <;> positivity

lemma baseLaw_le (hF : OddDistinct F) (j : Fin (numCoords F)) (z : Coord F j) :
    baseLaw F j z ≤ 1 / baseDen F j := by
  rw [baseLaw_eq]; have := baseDen_pos F hF j; split_ifs
  · positivity
  · exact le_rfl

lemma baseLaw_sum (hF : OddDistinct F) (j : Fin (numCoords F)) :
    ∑ z, baseLaw F j z = 1 := by
  classical
  simp_rw [baseLaw_eq]
  rw [Finset.sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hcard : ((univ.filter (fun z : Coord F j => z ∉ removedSet F j)).card : ℝ) =
      baseDen F j := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (filter_subset _ _)]
    rw [Finset.filter_mem_eq_inter, univ_inter, card_univ, card_coord]
    unfold baseDen
    rw [Nat.cast_sub (removed_lt F hF j).le]
  rw [hcard, mul_one_div_cancel (baseDen_pos F hF j).ne']

/-- **M1.3, PROVED.** -/
theorem m1_baseLawIsLaw : M1_BaseLawIsLaw := by
  intro F hF j
  refine ⟨removed_lt F hF j, baseLaw_nonneg F hF j, baseLaw_sum F hF j, fun z hz => ?_⟩
  rw [baseLaw_eq, if_pos hz]

/-- Depth events have `p^{e-a}` points at most. -/
lemma card_depthEvent_le (j : Fin (numCoords F)) (a : ℕ) (t : Coord F j)
    (ha : a ≤ coordExp F j) :
    ((depthEvent F j a t).card : ℝ) ≤
      ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) / (coordPrime F j : ℝ) ^ a := by
  have h := card_le_of_sameMod_real (N := coordPrime F j ^ coordExp F j)
    (d := coordPrime F j ^ a) (pow_pos (coordPrime_prime F j).pos a) (pow_dvd_pow _ ha)
    (depthEvent F j a t) (fun z hz z' hz' => by
      unfold depthEvent at hz hz'
      rw [(mem_filter.1 hz).2, (mem_filter.1 hz').2])
  simpa using h

/-- Mass of any set under the base law is at most `card / baseDen`. -/
lemma baseLaw_set_le (hF : OddDistinct F) (j : Fin (numCoords F)) (S : Finset (Coord F j)) :
    ∑ z ∈ S, baseLaw F j z ≤ (S.card : ℝ) / baseDen F j := by
  calc ∑ z ∈ S, baseLaw F j z ≤ ∑ _z ∈ S, 1 / baseDen F j :=
        sum_le_sum (fun z _ => baseLaw_le F hF j z)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one_div]

/-- **M1.4, PROVED** (for each family). -/
theorem m1_baseLawDepthCap (fam : Family) : M1_BaseLawDepthCap fam := by
  intro F hF j a t ha
  have hOD : OddDistinct F := hF.1
  obtain ⟨hc1, hps⟩ := pureSum_le_baseCap F fam hF j
  set c := baseCap fam (coordPrime F j)
  set N : ℝ := ((coordPrime F j ^ coordExp F j : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 (coordPow_pos F j)
  have hden := baseDen_pos F hOD j
  have hR := card_removed_le_pureSum F j
  have hD := card_depthEvent_le F j a t ha
  have hpa : (0 : ℝ) < (coordPrime F j : ℝ) ^ a := by
    exact_mod_cast pow_pos (coordPrime_prime F j).pos a
  -- baseDen ≥ N / c
  have hden' : N / c ≤ baseDen F j := by
    unfold baseDen
    have hc0 : 0 < c := by linarith
    rw [div_le_iff₀ hc0]
    have : ((removedSet F j).card : ℝ) ≤ N * (1 - 1 / c) :=
      hR.trans (mul_le_mul_of_nonneg_left hps hN.le)
    have e : N * (1 - 1 / c) * c = N * c - N := by field_simp
    nlinarith
  calc ∑ z ∈ depthEvent F j a t, baseLaw F j z
      ≤ ((depthEvent F j a t).card : ℝ) / baseDen F j := baseLaw_set_le F hOD j _
    _ ≤ (N / (coordPrime F j : ℝ) ^ a) / (N / c) := by
        apply div_le_div₀ (by positivity) hD (by positivity) hden'
    _ = c / (coordPrime F j : ℝ) ^ a := by
        field_simp

end M1

end SchroederCovering
