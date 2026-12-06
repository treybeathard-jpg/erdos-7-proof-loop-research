module
public import Flights.FD121T3.CappedM3Count
@[expose] public section
namespace SchroederCovering.Capped
open Finset M1 M3 MeasureTheory

noncomputable def capLabCap (h : ℕ → ℕ) (F : CongruenceFamily) (δ : ℕ → ℝ)
    (j : Fin (numCoords F)) (i : Fin F.size) (k : Fin (numCoords F)) : ℝ :=
  min 1 (capConstC h δ (coordPrime F k) / (coordPrime F k : ℝ) ^ labDepth F j i k)

open Classical in
noncomputable def capLabWeight (h : ℕ → ℕ) (F : CongruenceFamily)
    (j : Fin (numCoords F)) (i : Fin F.size) : ℝ :=
  if IsMixedAt F i j then (capBase h (coordPrime F j) * capD h (coordPrime F j)) /
    (coordPrime F j : ℝ) ^ (F.m i).factorization (coordPrime F j) else 0

noncomputable def capHinge (h : ℕ → ℕ) (δ : ℕ → ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  max 0 (s - δ q * capD h q) / (capD h q * (1 - δ q))

lemma capHinge_mono (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (q : ℕ)
    (hq : 3 ≤ q) (hh : 1 ≤ h q) : Monotone (capHinge h δ q) := by
  intro x y hxy
  unfold capHinge
  have hd := capD_pos h hq hh
  have := hδ q
  apply div_le_div_of_nonneg_right _ (mul_nonneg hd.le (by linarith))
  exact max_le_max le_rfl (by linarith)

lemma capHinge_nonneg (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (q : ℕ)
    (hq : 3 ≤ q) (hh : 1 ≤ h q) (s : ℝ) : 0 ≤ capHinge h δ q s := by
  unfold capHinge
  have hd := capD_pos h hq hh
  have := hδ q
  exact div_nonneg (le_max_left _ _) (mul_nonneg hd.le (by linarith))

lemma capHinge_convex (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (q : ℕ)
    (hq : 3 ≤ q) (hh : 1 ≤ h q) (S : Set ℝ) (hS : Convex ℝ S) :
    ConvexOn ℝ S (capHinge h δ q) := by
  have hd := capD_pos h hq hh
  have := hδ q
  have hD : 0 < capD h q * (1 - δ q) := mul_pos hd (by linarith)
  have h1 : ConvexOn ℝ S (fun s : ℝ => max 0 (s - δ q * capD h q)) := by
    exact (convexOn_const 0 hS).sup ((convexOn_id hS).sub (concaveOn_const _ hS))
  have h2 := h1.smul (c := 1 / (capD h q * (1 - δ q))) (by positivity)
  refine h2.congr (fun s _ => ?_)
  simp only [smul_eq_mul, capHinge]
  ring

variable (h : ℕ → ℕ) (F : CongruenceFamily)

lemma cap_mixedLoad_le_original (hF : OddDistinct F) (hcap : CapRestriction h F)
    (j : Fin (numCoords F)) (ω : CRTSpace F) :
    mixedLoad F j ω ≤ originalLoad (capLabWeight h F j) (labEvent F j) ω /
      capD h (coordPrime F j) := by
  classical
  have hOD := hF
  set q := coordPrime F j
  have hd := capD_pos h (three_le_coordPrime F hF.2.2 j) (coord_cap_pos h F hcap j)
  unfold mixedLoad originalLoad
  calc ∑ y, baseLaw F j y * (if MixedCovered F j (Function.update ω j y) then 1 else 0)
      ≤ ∑ y, baseLaw F j y * ∑ i,
          (if IsMixedAt F i j ∧ ClassMem F i (Function.update ω j y) then (1 : ℝ) else 0) := by
        refine sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (baseLaw_nonneg F hOD j y))
        split_ifs with hc
        · obtain ⟨i, hi⟩ := hc
          exact single_le_sum (f := fun i => if IsMixedAt F i j ∧
            ClassMem F i (Function.update ω j y) then (1 : ℝ) else 0)
            (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ i) |>.trans' (by simp [hi])
        · exact sum_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl)
    _ = ∑ i, ∑ y, baseLaw F j y *
          (if IsMixedAt F i j ∧ ClassMem F i (Function.update ω j y) then (1 : ℝ) else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ i, (capLabWeight h F j i * if ∀ k, ω k ∈ labEvent F j i k then 1 else 0) /
          capD h q := by
        refine sum_le_sum (fun i _ => ?_)
        by_cases hm : IsMixedAt F i j
        · simp_rw [hm, true_and, classMem_update_iff F hm ω]
          unfold capLabWeight
          rw [if_pos hm]
          by_cases hall : ∀ k, ω k ∈ labEvent F j i k
          · simp only [hall, implies_true, true_and, if_true, mul_one, mul_ite, mul_zero]
            rw [← sum_filter]
            have hfil : univ.filter (fun y => y ∈ depthEvent F j
                ((F.m i).factorization q) (labRes F i j)) =
                depthEvent F j ((F.m i).factorization q) (labRes F i j) := by
              ext y; simp
            rw [hfil]
            have := cappedM1_baseLawDepthCap h F hF hcap j _ (labRes F i j) (fact_le_coordExp F j i)
            refine this.trans (le_of_eq ?_)
            have : capD h q ≠ 0 := by linarith
            field_simp
            rfl

          · simp only [hall, false_and, if_false, mul_zero, sum_const_zero, zero_div,
              le_refl]
        · simp only [hm, false_and, if_false, mul_zero, sum_const_zero]
          unfold capLabWeight; rw [if_neg hm]; simp
    _ = _ := by rw [sum_div]

lemma cap_charge_le_hinge (hF : OddDistinct F) (hcap : CapRestriction h F)
    (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (j : Fin (numCoords F)) (ω : CRTSpace F) :
    stageCharge F δ j ω ≤ capHinge h δ (coordPrime F j)
      (originalLoad (capLabWeight h F j) (labEvent F j) ω) := by
  have hload := cap_mixedLoad_le_original h F hF hcap j ω
  set q := coordPrime F j
  have hq2 := capD_pos h (three_le_coordPrime F hF.2.2 j) (coord_cap_pos h F hcap j)
  have hpos : 0 < 1 - δ q := by have := hδ q; linarith
  unfold stageCharge capHinge
  rw [div_le_div_iff₀ hpos (mul_pos hq2 hpos)]
  have : max 0 (mixedLoad F j ω - δ q) * capD h q ≤
      max 0 (originalLoad (capLabWeight h F j) (labEvent F j) ω - δ q * capD h q) := by
    rw [le_div_iff₀ hq2] at hload
    rcases le_total (mixedLoad F j ω - δ q) 0 with h0 | h0
    · rw [max_eq_left h0, zero_mul]; exact le_max_left _ _
    · rw [max_eq_right h0]
      exact le_max_of_le_right (by nlinarith)
  nlinarith [le_max_left 0 (originalLoad (capLabWeight h F j) (labEvent F j) ω - δ q * capD h q)]

/-- FORK (tau_3). A class mixed at `j` never has modulus `3` (that class is pure at `j = 3`). -/
lemma mixed_ne_three {i : Fin F.size} {j : Fin (numCoords F)} (hm : IsMixedAt F i j) :
    F.m i ≠ 3 := by
  intro h3
  have hd : coordPrime F j ∣ 3 := h3 ▸ hm.1
  have hp3 : coordPrime F j = 3 :=
    (Nat.prime_dvd_prime_iff_eq (coordPrime_prime F j) Nat.prime_three).1 hd
  exact hm.2.2 ⟨1, le_rfl, by rw [h3, hp3]; norm_num⟩

lemma cap_fiber_weight_le_one (hF : OddDistinct F) (hcap : CapRestriction h F) (j : Fin (numCoords F)) (S : Finset (Fin F.size))
    (hS : ∀ i ∈ S, IsMixedAt F i j) (d : ℕ) (hd : ∀ i ∈ S, cof F (coordPrime F j) i = d) :
    ∑ i ∈ S, (capBase h (coordPrime F j) * capD h (coordPrime F j)) / (coordPrime F j : ℝ) ^
      (F.m i).factorization (coordPrime F j) ≤ 1 := by
  classical
  set q := coordPrime F j
  have hq : (1 : ℝ) < q := by exact_mod_cast (coordPrime_prime F j).one_lt
  have hinj : Set.InjOn (fun i => (F.m i).factorization q) (S : Set (Fin F.size)) := by
    intro i hi i' hi' h
    by_contra hne
    simp only at h
    have e1 := hd i hi
    have e2 := hd i' hi'
    unfold cof at e1 e2
    have e : F.m i / q ^ (F.m i).factorization q = F.m i' / q ^ (F.m i').factorization q :=
      e1.trans e2.symm
    have heq : F.m i = F.m i' := by
      rw [← Nat.ordProj_mul_ordCompl_eq_self (F.m i) q,
        ← Nat.ordProj_mul_ordCompl_eq_self (F.m i') q, e, h]
    exact hne (hF.2.1.1 i i' heq (mixed_ne_three F (hS i hi)))
  calc ∑ i ∈ S, (capBase h q * capD h q) / (q : ℝ) ^ (F.m i).factorization q
      = (capBase h q * capD h q) * ∑ b ∈ S.image (fun i => (F.m i).factorization q), 1 / (q : ℝ) ^ b := by
        rw [sum_image hinj, mul_sum]
        refine sum_congr rfl (fun i _ => ?_)
        rw [mul_one_div]
    _ ≤ (capBase h q * capD h q) * capS h q := by
        apply mul_le_mul_of_nonneg_left
        · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => by positivity))
            (capS_base_le h q)
          intro b hb
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
          exact mem_Icc.2 ⟨(coordPrime_prime F j).factorization_pos_of_dvd
            (m_ne_zero F j i) (hS i hi).1, hcap i q (coordPrime_prime F j)⟩
        · have hb := one_le_capBase h (three_le_coordPrime F hF.2.2 j)
          have hd := capD_pos h (three_le_coordPrime F hF.2.2 j) (coord_cap_pos h F hcap j)
          positivity
    _ = 1 := by
        have hb := one_le_capBase h (three_le_coordPrime F hF.2.2 j)
        have hs := capS_pos h (coordPrime_prime F j).two_le (coord_cap_pos h F hcap j)
        have hb0 : capBase h q ≠ 0 := by dsimp [q]; linarith
        have hs0 : capS h q ≠ 0 := hs.ne'
        unfold capD
        field_simp

lemma activeBefore_iff (j : Fin (numCoords F)) (i : Fin F.size) (ω : CRTSpace F) :
    ActiveBefore F j i ω ↔ ∀ k, ω k ∈ labEvent F j i k := by
  constructor
  · intro ha k
    unfold labEvent labDepth
    split_ifs with hk
    · exact (mem_depthEvent_iff F k i _ (fact_le_coordExp F k i) _).2 (ha k hk)
    · exact mem_depthEvent_zero F k _ _
  · intro ha k hk
    have := ha k
    simpa only [labEvent, labDepth, if_pos hk,
      mem_depthEvent_iff F k i _ (fact_le_coordExp F k i)] using this

theorem cappedM3_mixedLoadBound : CappedM3_MixedLoadBound h := by
  classical
  intro F hF hcap j ω
  set q := coordPrime F j
  set G := univ.filter (fun i => IsMixedAt F i j ∧ ActiveBefore F j i ω)
  have hload : originalLoad (capLabWeight h F j) (labEvent F j) ω =
      ∑ i ∈ G, (capBase h q * capD h q) / (q : ℝ) ^ (F.m i).factorization q := by
    unfold originalLoad
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    unfold capLabWeight
    rw [activeBefore_iff F]
    by_cases hm : IsMixedAt F i j <;>
      by_cases hc : ∀ k, ω k ∈ labEvent F j i k <;> simp [hm, hc, q]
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
  have hd := capD_pos h (three_le_coordPrime F hF.2.2 j) (coord_cap_pos h F hcap j)
  exact (cap_mixedLoad_le_original h F hF hcap j ω).trans
    (div_le_div_of_nonneg_right (hload ▸ hgroup) hd.le)

end SchroederCovering.Capped
