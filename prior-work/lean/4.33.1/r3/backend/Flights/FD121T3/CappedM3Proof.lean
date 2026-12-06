module
public import Flights.FD121T3.CappedM3Aligned
@[expose] public section
namespace SchroederCovering.Capped
open Finset M1 M3 MeasureTheory
variable (h : ℕ → ℕ) (F : CongruenceFamily)

lemma cap_coordPrime_mem_processed (hF : OddDistinct F) (hcap : CapRestriction h F)
    (j k : Fin (numCoords F)) (hk : k < j) :
    coordPrime F k ∈ capProcessed h (coordPrime F j) := by
  exact mem_filter.2 ⟨mem_range.2 (coordPrime_strictMono F hk), coordPrime_prime F k,
    three_le_coordPrime F hF.2.2 k, coord_cap_pos h F hcap k⟩

lemma cap_aligned_eq (hF : OddDistinct F) (hcap : CapRestriction h F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (H : ℕ) (hH : ∀ k, coordExp F k ≤ H) :
    alignedExpectation (capHinge h δ (coordPrime F j)) (capLabWeight h F j) (capLabCap h F δ j) =
      ∑ a : Fin (numCoords F) → Fin (H + 1),
        (∏ k, capTmass h F δ H k (a k)) * capHinge h δ (coordPrime F j) (capHeightLoad h F j a) := by
  classical
  have hC : ∀ k, 1 ≤ capConstC h δ (coordPrime F k) := fun k =>
    capConst_ge_one h δ hδ _ (three_le_coordPrime F hF.2.2 k)
  have hp1 : ∀ k, 1 ≤ coordPrime F k := fun k => (coordPrime_prime F k).one_lt.le
  have hpt : ∀ u : Fin (numCoords F) → unitInterval,
      alignedLoad (capLabWeight h F j) (capLabCap h F δ j) u =
        capHeightLoad h F j (fun k => capCoordHeight h F δ H k (u k)) := by
    intro u
    unfold alignedLoad capHeightLoad
    refine sum_congr rfl (fun i _ => ?_)
    congr 1
    apply if_congr _ rfl rfl
    refine forall_congr' (fun k => ?_)
    unfold capLabCap capCoordHeight heightFin
    exact le_heightOf_iff (hC k) (hp1 k) (u k).2.2 ((labDepth_le F j i k).trans (hH k))
  unfold alignedExpectation
  simp_rw [hpt]
  rw [integral_discrete (fun k => capCoordHeight h F δ H k)
    (fun k v => heightFin_measurable _ (hC k) _ (hp1 k) H v)
    (fun a => capHinge h δ (coordPrime F j) (capHeightLoad h F j a))]
  refine sum_congr rfl (fun a _ => ?_)
  congr 1
  refine prod_congr rfl (fun k _ => ?_)
  exact heightFin_volume _ (hC k) _ (hp1 k) H (a k)

/-- The height-sum side is at most the truncated stage bound. -/
lemma cap_heightSum_le (hF : OddDistinct F) (hcap : CapRestriction h F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (H : ℕ) :
    ∑ a : Fin (numCoords F) → Fin (H + 1),
        (∏ k, capTmass h F δ H k (a k)) * capHinge h δ (coordPrime F j) (capHeightLoad h F j a) ≤
      capStageBound h δ H (coordPrime F j) := by
  classical
  set q := coordPrime F j with hqdef
  have hq3 : 3 ≤ q := three_le_coordPrime F hF.2.2 j
  have hC : ∀ k, 1 ≤ capConstC h δ (coordPrime F k) := fun k =>
    capConst_ge_one h δ hδ _ (three_le_coordPrime F hF.2.2 k)
  have hp1 : ∀ k, 1 ≤ coordPrime F k := fun k => (coordPrime_prime F k).one_lt.le
  have htm_nn : ∀ k v, 0 ≤ capTmass h F δ H k v := fun k v =>
    truncHeightMass_nonneg (by linarith [hC k]) (hp1 k) _ _
  have htm_sum : ∀ k, ∑ v, capTmass h F δ H k v = 1 := fun k =>
    truncHeightMass_sum_fin (hC k) _ _
  set g : (Before F j → Fin (H + 1)) → ℝ :=
    fun b => capHinge h δ q ((capCount h q (Kof F b) : ℝ) - 1)
  -- step 1: grouping
  have step1 : ∑ a : Fin (numCoords F) → Fin (H + 1),
      (∏ k, capTmass h F δ H k (a k)) * capHinge h δ q (capHeightLoad h F j a) ≤
      ∑ a : Fin (numCoords F) → Fin (H + 1),
        (∏ k, capTmass h F δ H k (a k)) * g (a ∘ Subtype.val) := by
    refine sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg (fun k _ => htm_nn k _)))
    exact capHinge_mono h δ hδ q hq3 (coord_cap_pos h F hcap j) (cap_heightLoad_le h F hF hcap j a)
  -- step 2: marginalise the coordinates at and after `j`
  have step2 := sum_prod_marg (Subtype.val : Before F j → Fin (numCoords F)) Subtype.val_injective
    (capTmass h F δ H) htm_sum g
  -- step 3: the height-expectation side
  set P := capProcessed h q
  let e' : Before F j → P := fun k => ⟨coordPrime F k.1, cap_coordPrime_mem_processed h F hF hcap j k.1 k.2⟩
  have he' : Function.Injective e' := by
    intro k k' h
    have h' : coordPrime F k.1 = coordPrime F k'.1 := by
      simpa [e'] using congrArg Subtype.val h
    exact Subtype.ext (coordPrime_injective F h')
  let mP : P → Fin (H + 1) → ℝ := fun p v => truncHeightMass (capConstC h δ p.1) p.1 H v
  have hP3 : ∀ p : P, 3 ≤ p.1 := fun p => (mem_filter.1 p.2).2.2.1
  have hmP_sum : ∀ p, ∑ v, mP p v = 1 := fun p =>
    truncHeightMass_sum_fin (capConst_ge_one h δ hδ _ (hP3 p)) _ _
  have hmP_nn : ∀ p v, 0 ≤ mP p v := fun p v =>
    truncHeightMass_nonneg (by linarith [capConst_ge_one h δ hδ _ (hP3 p)]) (by linarith [hP3 p]) _ _
  set f : (ℕ → ℕ) → ℝ := fun K => max 0 ((capCount h q K : ℝ) - 1 - δ q * (capD h q))
  set f' : (Before F j → Fin (H + 1)) → ℝ := fun b => f (Kof F b)
  have step3 : ∑ K : P → Fin (H + 1), (∏ p, mP p (K p)) * f' (K ∘ e') ≤
      capHeightExpect h δ H q f := by
    unfold capHeightExpect
    refine sum_le_sum (fun K _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg (fun p _ => hmP_nn p _)))
    simp only [f', f]
    apply max_le_max le_rfl
    have hmono : capCount h q (Kof F (K ∘ e')) ≤ capCount h q
        (fun p => if hp : p ∈ capProcessed h q then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0) := by
      apply capCount_mono
      intro p
      by_cases h : ∃ k : Before F j, coordPrime F k.1 = p
      · obtain ⟨k, rfl⟩ := h
        rw [Kof_apply, dif_pos (cap_coordPrime_mem_processed h F hF hcap j k.1 k.2)]
        exact le_rfl
      · rw [Kof_none F _ p h]; exact Nat.zero_le _
    have : (capCount h q (Kof F (K ∘ e')) : ℝ) ≤ (capCount h q
        (fun p => if hp : p ∈ capProcessed h q then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0) : ℝ) := by
      exact_mod_cast hmono
    linarith
  have step4 := sum_prod_marg e' he' mP hmP_sum f'
  -- combine
  have hD : 0 < (capD h q) * (1 - δ q) := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have := hδ q
    exact mul_pos (capD_pos h hq3 (coord_cap_pos h F hcap j)) (by linarith)
  have hg : ∀ b, g b = f' b / ((capD h q) * (1 - δ q)) := by
    intro b
    simp only [g, f', f, capHinge]
  refine step1.trans ?_
  rw [step2]
  have e5 : ∑ b : Before F j → Fin (H + 1), (∏ k, capTmass h F δ H k.1 (b k)) * g b =
      (∑ b : Before F j → Fin (H + 1), (∏ k, mP (e' k) (b k)) * f' b) /
        ((capD h q) * (1 - δ q)) := by
    rw [sum_div]
    refine sum_congr rfl (fun b _ => ?_)
    rw [hg, mul_div_assoc]
    rfl
  rw [e5, ← step4]
  unfold capStageBound
  exact div_le_div_of_nonneg_right step3 hD.le

/-- **Per-stage estimate.** -/
theorem cap_stage_le (hF : OddDistinct F) (hcap : CapRestriction h F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (H : ℕ) (hH : ∀ k, coordExp F k ≤ H) (j : Fin (numCoords F)) :
    ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤ capStageBound h δ H (coordPrime F j) := by
  have hOD : OddDistinct F := hF
  have hq3 : 3 ≤ coordPrime F j := three_le_coordPrime F hOD.2.2 j
  have hh := coord_cap_pos h F hcap j
  have hpmf := m1_finalLawIsPMF F δ hOD hδ
  -- original side
  have h1 : ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤
      originalExpectation (finalLaw F δ) (capHinge h δ (coordPrime F j)) (capLabWeight h F j)
        (labEvent F j) := by
    unfold originalExpectation
    exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
      (cap_charge_le_hinge h F hF hcap δ hδ j ω) (hpmf.1 ω))
  -- M2
  have hcaps := cappedM1_suppliesM2Caps h F δ hF hcap hδ (Fin F.size) (labDepth F j) (labRes F)
    (labDepth_le F j)
  have hw : ∀ i, 0 ≤ capLabWeight h F j i := by
    intro i; unfold capLabWeight
    have hb := one_le_capBase h hq3
    have hd := capD_pos h hq3 hh
    have : (1 : ℝ) < coordPrime F j := by exact_mod_cast (coordPrime_prime F j).one_lt
    split_ifs
    · exact div_nonneg (mul_nonneg (by linarith) hd.le) (by positivity)
    · exact le_rfl
  have h2 := m2Statement_holds (numCoords F) (Coord F) (Fin F.size) (finalLaw F δ)
    (labEvent F j) (capLabCap h F δ j) (capLabWeight h F j) (capHinge h δ (coordPrime F j)) hpmf
    (fun c k => hcaps.2 c k) hcaps.1 hw
    (fun s _ => capHinge_nonneg h δ hδ _ hq3 hh s)
    ((capHinge_mono h δ hδ _ hq3 hh).monotoneOn _)
    (capHinge_convex h δ hδ _ hq3 hh _ (convex_Icc _ _))
  refine h1.trans (h2.trans ?_)
  rw [cap_aligned_eq h F hF hcap δ hδ j H hH]
  exact cap_heightSum_le h F hF hcap δ hδ j H

theorem cap_noncover_of_stageBounds  (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (s : ℝ)
    (hs : s < 1) (hb : ∀ Q H : ℕ, ∑ q ∈ capStagePrimes h Q, capStageBound h δ H q ≤ s)
    (hF : OddDistinct F) (hcap : CapRestriction h F) : ¬ F.Covers := by
  classical
  have hOD : OddDistinct F := hF
  apply m1_noncoverCriterion F δ hOD hδ
  set Q₀ := lcmModuli F
  have hstage : ∀ j, ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤
      capStageBound h δ Q₀ (coordPrime F j) := fun j =>
    cap_stage_le h F hF hcap δ hδ Q₀ (coordExp_le_lcm F) j
  have hsub : univ.image (coordPrime F) ⊆ capStagePrimes h Q₀ := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := mem_image.1 hq
    unfold capStagePrimes
    refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (lcm_ne_zero F j)) (coordPrime_dvd F j))), coordPrime_prime F j,
      three_le_coordPrime F hOD.2.2 j, coord_cap_pos h F hcap j⟩
  calc ∑ j, ∑ ω, finalLaw F δ ω * stageCharge F δ j ω
      ≤ ∑ j, capStageBound h δ Q₀ (coordPrime F j) := sum_le_sum (fun j _ => hstage j)
    _ = ∑ q ∈ univ.image (coordPrime F), capStageBound h δ Q₀ q := by
        rw [sum_image (fun x _ y _ h => coordPrime_injective F h)]
    _ ≤ ∑ q ∈ capStagePrimes h Q₀, capStageBound h δ Q₀ q := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro q hq _
        exact capStageBound_nonneg h δ hδ Q₀ q (mem_filter.1 hq).2.2.1 (mem_filter.1 hq).2.2.2
    _ ≤ s := hb Q₀ Q₀
    _ < 1 := hs


theorem cappedM3_stageLe : CappedM3_StageLe h := by
  intro F δ hF hcap hδ H hH j
  exact cap_stage_le h F hF hcap δ hδ H hH j

theorem cappedM3_criterion : CappedM3Criterion h := by
  intro δ hδ ⟨s, hs, hb⟩ F hF hcap
  exact cap_noncover_of_stageBounds h F δ hδ s hs hb hF hcap

end SchroederCovering.Capped
