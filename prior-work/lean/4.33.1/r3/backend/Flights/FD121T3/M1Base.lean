module

public import Flights.FD121T3.M1Basic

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
/-- FORK (tau_3). Group the pure classes at `j` by exponent: every exponent carries at most one class, except the
modulus `3`, which may carry two (`DistinctExceptThree`). The extra copy of `3` costs `1/3`. -/
lemma pureSum_le_image3 (hdist : F.DistinctExceptThree ∧ F.AtMostTwoThrees) (j : Fin (numCoords F)) :
    pureSum F j ≤ (∑ a ∈ (univ.filter (fun i => IsPureAt F i j)).image
        (fun i => (F.m i).factorization (coordPrime F j)), 1 / (coordPrime F j : ℝ) ^ a)
      + (if coordPrime F j = 3 then 1 / 3 else 0) := by
  classical
  set p := coordPrime F j with hp
  set P := univ.filter (fun i => IsPureAt F i j) with hP
  set e : Fin F.size → ℕ := fun i => (F.m i).factorization p with he
  have hpp : p.Prime := coordPrime_prime F j
  have hmaps : ∀ i ∈ P, e i ∈ P.image e := fun i hi => mem_image_of_mem _ hi
  have hval : ∀ i ∈ P, 1 / (F.m i : ℝ) = 1 / (p : ℝ) ^ e i := by
    intro i hi
    have h := (pure_fact F (mem_filter.1 hi).2).1
    conv_lhs => rw [h]
    push_cast; rfl
  have hpow3 : ∀ a, p ^ a = 3 → 1 ≤ a → p = 3 ∧ a = 1 := by
    intro a h ha
    have hd : p ∣ 3 := by rw [← h]; exact dvd_pow_self p (by omega)
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).1 hd
    refine ⟨hp3, ?_⟩
    rw [hp3] at h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using h)
  have hfib : ∀ a, ((P.filter (fun i => e i = a)).card : ℝ) ≤ 1 + (if p = 3 ∧ a = 1 then 1 else 0) := by
    intro a
    by_cases h3 : p = 3 ∧ a = 1
    · rw [if_pos h3]
      have hc : (P.filter (fun i => e i = a)).card ≤ 2 := by
        refine le_trans (card_le_card ?_) hdist.2
        intro i hi
        have hi1 := mem_filter.1 hi
        have hm := (pure_fact F (mem_filter.1 hi1.1).2).1
        have hea : (F.m i).factorization p = 1 := hi1.2.trans h3.2
        simp only [mem_filter, mem_univ, true_and]
        calc F.m i = p ^ (F.m i).factorization p := hm
          _ = 3 := by rw [hea, h3.1]; norm_num
      have : ((P.filter (fun i => e i = a)).card : ℝ) ≤ 2 := by exact_mod_cast hc
      linarith
    · rw [if_neg h3]
      have hc : (P.filter (fun i => e i = a)).card ≤ 1 := by
        rw [card_le_one]
        intro i hi i' hi'
        by_contra hne
        have hi1 := mem_filter.1 hi
        have hi1' := mem_filter.1 hi'
        have hmi := (pure_fact F (mem_filter.1 hi1.1).2).1
        have hmi' := (pure_fact F (mem_filter.1 hi1'.1).2).1
        have hea : (F.m i).factorization p = a := hi1.2
        have hea' : (F.m i').factorization p = a := hi1'.2
        have heq : F.m i = F.m i' := by
          calc F.m i = p ^ (F.m i).factorization p := hmi
            _ = p ^ (F.m i').factorization p := by rw [hea, hea']
            _ = F.m i' := hmi'.symm
        have h3' : F.m i = 3 := by
          by_contra h3n
          exact hne (hdist.1 i i' heq h3n)
        have ha1 : 1 ≤ a := by rw [← hea]; exact (pure_fact F (mem_filter.1 hi1.1).2).2
        have hpa : p ^ a = 3 := by rw [← h3']; rw [← hea]; exact hmi.symm
        exact h3 (hpow3 a hpa ha1)
      have : ((P.filter (fun i => e i = a)).card : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith
  unfold pureSum
  calc ∑ i ∈ P, 1 / (F.m i : ℝ) = ∑ i ∈ P, 1 / (p : ℝ) ^ e i := sum_congr rfl hval
    _ = ∑ a ∈ P.image e, ∑ i ∈ P.filter (fun i => e i = a), 1 / (p : ℝ) ^ e i :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ a ∈ P.image e, ((P.filter (fun i => e i = a)).card : ℝ) * (1 / (p : ℝ) ^ a) := by
        refine sum_congr rfl (fun a _ => ?_)
        rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2])]
        simp
    _ ≤ ∑ a ∈ P.image e, (1 + (if p = 3 ∧ a = 1 then (1 : ℝ) else 0)) * (1 / (p : ℝ) ^ a) := by
        refine sum_le_sum (fun a _ => ?_)
        exact mul_le_mul_of_nonneg_right (hfib a) (by positivity)
    _ = ∑ a ∈ P.image e, 1 / (p : ℝ) ^ a +
          ∑ a ∈ P.image e, (if p = 3 ∧ a = 1 then 1 / (p : ℝ) ^ a else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun a _ => ?_)
        split_ifs <;> ring
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        by_cases hp3 : p = 3
        · rw [if_pos hp3]
          simp only [hp3, true_and]
          rw [sum_ite_eq' (P.image e) 1 (fun a => 1 / ((3 : ℕ) : ℝ) ^ a)]
          split_ifs <;> norm_num
        · rw [if_neg hp3]
          simp [hp3]

/-- FORK (tau_3). `pureSum ≤ 1/(p-1)`, plus `1/3` at `p = 3`. -/
lemma pureSum_le_generic3 (hdist : F.DistinctExceptThree ∧ F.AtMostTwoThrees) (j : Fin (numCoords F)) :
    pureSum F j ≤ 1 / ((coordPrime F j : ℝ) - 1) + (if coordPrime F j = 3 then 1 / 3 else 0) := by
  classical
  refine (pureSum_le_image3 F hdist j).trans (add_le_add ?_ le_rfl)
  apply sum_inv_pow_le
  · exact_mod_cast (coordPrime_prime F j).one_lt
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact (pure_fact F (mem_filter.1 hi).2).2

/-- FORK (tau_3). Every coordinate prime has `pureSum ≤ 5/6` (`1/2 + 1/3` at `p = 3`, at most `1/4` above). -/
lemma pureSum_le_five_sixths (hF : OddDistinct F) (j : Fin (numCoords F)) : pureSum F j ≤ 5 / 6 := by
  obtain ⟨_, hdist, hodd⟩ := hF
  have hp3 : 3 ≤ coordPrime F j := three_le_coordPrime F hodd j
  have h := pureSum_le_generic3 F hdist j
  by_cases h3 : coordPrime F j = 3
  · rw [if_pos h3, h3] at h
    norm_num at h
    linarith
  · rw [if_neg h3] at h
    have h4 : (4 : ℝ) ≤ coordPrime F j := by
      have : 4 ≤ coordPrime F j := by omega
      exact_mod_cast this
    have : 1 / ((coordPrime F j : ℝ) - 1) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith

lemma card_removed_le_five_sixths (hF : OddDistinct F) (j : Fin (numCoords F)) :
    ((removedSet F j).card : ℝ) ≤ ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) * (5 / 6) :=
  (card_removed_le_pureSum F j).trans
    (mul_le_mul_of_nonneg_left (pureSum_le_five_sixths F hF j) (by positivity))

lemma removed_lt (hF : OddDistinct F) (j : Fin (numCoords F)) :
    (removedSet F j).card < coordPrime F j ^ coordExp F j := by
  have h := card_removed_le_five_sixths F hF j
  have hN : (0 : ℝ) < ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) := by
    exact_mod_cast coordPow_pos F j
  have : ((removedSet F j).card : ℝ) < ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) := by linarith
  exact_mod_cast this

lemma baseCap_generic (fam : Family) (p : ℕ) (h : ¬ (p = 3 ∧ (fam = .T1 ∨ fam = .T3))) :
    baseCap fam p = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  cases fam <;> unfold baseCap <;> split <;> simp_all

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


end M1

end SchroederCovering