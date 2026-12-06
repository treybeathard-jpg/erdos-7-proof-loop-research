module

public import RequestProject.M3Aligned

/-!
# M3: the per-stage bound and the criterion `M3Criterion` for T1, T2 and T3

For a family satisfying the target hypotheses and a valid schedule, every stage `j` satisfies
`E_μ[charge_j] ≤ stageBound fam δ H p_j` as soon as `H ≥ max_k e_k`. The proof applies M2 to
the original labels (one per class mixed at `j`), then groups the aligned load by complete
cofactor, then integrates out the coordinates that the count does not read.
-/

@[expose] public section

namespace SchroederCovering

namespace M3

open Finset M1 MeasureTheory

variable (F : CongruenceFamily)

lemma coordPrime_ne_five_T2 (hF : FamilyHyp .T2 F) (k : Fin (numCoords F)) :
    coordPrime F k ≠ 5 := by
  intro h5
  obtain ⟨i, hi⟩ := coordPrime_dvd_m F k
  rw [h5] at hi
  exact hF.2 i hi

lemma coordPrime_mem_processed (fam : Family) (hF : FamilyHyp fam F) (j k : Fin (numCoords F))
    (hk : k < j) : coordPrime F k ∈ processedPrimes fam (coordPrime F j) := by
  unfold processedPrimes
  refine mem_filter.2 ⟨mem_range.2 (coordPrime_strictMono F hk), coordPrime_prime F k,
    three_le_coordPrime F hF.1.2.2 k, fun hfam => ?_⟩
  subst hfam
  exact coordPrime_ne_five_T2 F hF k

/-- The aligned side, computed through the coordinate heights. -/
lemma aligned_eq (fam : Family) (hF : FamilyHyp fam F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (H : ℕ) (hH : ∀ k, coordExp F k ≤ H) :
    alignedExpectation (hinge δ (coordPrime F j)) (labWeight F j) (labCap F fam δ j) =
      ∑ a : Fin (numCoords F) → Fin (H + 1),
        (∏ k, tmass F fam δ H k (a k)) * hinge δ (coordPrime F j) (heightLoad F j a) := by
  classical
  have hC : ∀ k, 1 ≤ capConst fam δ (coordPrime F k) := fun k =>
    capConst_ge_one fam δ hδ _ (three_le_coordPrime F hF.1.2.2 k)
  have hp1 : ∀ k, 1 ≤ coordPrime F k := fun k => (coordPrime_prime F k).one_lt.le
  have hpt : ∀ u : Fin (numCoords F) → unitInterval,
      alignedLoad (labWeight F j) (labCap F fam δ j) u =
        heightLoad F j (fun k => coordHeight F fam δ H k (u k)) := by
    intro u
    unfold alignedLoad heightLoad
    refine sum_congr rfl (fun i _ => ?_)
    congr 1
    apply if_congr _ rfl rfl
    refine forall_congr' (fun k => ?_)
    unfold labCap coordHeight heightFin
    exact le_heightOf_iff (hC k) (hp1 k) (u k).2.2 ((labDepth_le F j i k).trans (hH k))
  unfold alignedExpectation
  simp_rw [hpt]
  rw [integral_discrete (fun k => coordHeight F fam δ H k)
    (fun k v => heightFin_measurable _ (hC k) _ (hp1 k) H v)
    (fun a => hinge δ (coordPrime F j) (heightLoad F j a))]
  refine sum_congr rfl (fun a _ => ?_)
  congr 1
  refine prod_congr rfl (fun k _ => ?_)
  exact heightFin_volume _ (hC k) _ (hp1 k) H (a k)

/-- The height-sum side is at most the truncated stage bound. -/
lemma heightSum_le (fam : Family) (hF : FamilyHyp fam F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (hq : threshold fam < coordPrime F j) (H : ℕ) :
    ∑ a : Fin (numCoords F) → Fin (H + 1),
        (∏ k, tmass F fam δ H k (a k)) * hinge δ (coordPrime F j) (heightLoad F j a) ≤
      stageBound fam δ H (coordPrime F j) := by
  classical
  set q := coordPrime F j with hqdef
  have hq3 : 3 ≤ q := three_le_coordPrime F hF.1.2.2 j
  have hC : ∀ k, 1 ≤ capConst fam δ (coordPrime F k) := fun k =>
    capConst_ge_one fam δ hδ _ (three_le_coordPrime F hF.1.2.2 k)
  have hp1 : ∀ k, 1 ≤ coordPrime F k := fun k => (coordPrime_prime F k).one_lt.le
  have htm_nn : ∀ k v, 0 ≤ tmass F fam δ H k v := fun k v =>
    truncHeightMass_nonneg (by linarith [hC k]) (hp1 k) _ _
  have htm_sum : ∀ k, ∑ v, tmass F fam δ H k v = 1 := fun k =>
    truncHeightMass_sum_fin (hC k) _ _
  set g : (Before F j → Fin (H + 1)) → ℝ :=
    fun b => hinge δ q ((cofactorCount fam q (Kof F b) : ℝ) - 1)
  -- step 1: grouping
  have step1 : ∑ a : Fin (numCoords F) → Fin (H + 1),
      (∏ k, tmass F fam δ H k (a k)) * hinge δ q (heightLoad F j a) ≤
      ∑ a : Fin (numCoords F) → Fin (H + 1),
        (∏ k, tmass F fam δ H k (a k)) * g (a ∘ Subtype.val) := by
    refine sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg (fun k _ => htm_nn k _)))
    exact hinge_mono δ hδ q hq3 (heightLoad_le F fam hF j hq a)
  -- step 2: marginalise the coordinates at and after `j`
  have step2 := sum_prod_marg (Subtype.val : Before F j → Fin (numCoords F)) Subtype.val_injective
    (tmass F fam δ H) htm_sum g
  -- step 3: the height-expectation side
  set P := processedPrimes fam q
  let e' : Before F j → P := fun k => ⟨coordPrime F k.1, coordPrime_mem_processed F fam hF j k.1 k.2⟩
  have he' : Function.Injective e' := by
    intro k k' h
    have h' : coordPrime F k.1 = coordPrime F k'.1 := by
      simpa [e'] using congrArg Subtype.val h
    exact Subtype.ext (coordPrime_injective F h')
  let mP : P → Fin (H + 1) → ℝ := fun p v => truncHeightMass (capConst fam δ p.1) p.1 H v
  have hP3 : ∀ p : P, 3 ≤ p.1 := fun p => mem_processed_ge_three p.2
  have hmP_sum : ∀ p, ∑ v, mP p v = 1 := fun p =>
    truncHeightMass_sum_fin (capConst_ge_one fam δ hδ _ (hP3 p)) _ _
  have hmP_nn : ∀ p v, 0 ≤ mP p v := fun p v =>
    truncHeightMass_nonneg (by linarith [capConst_ge_one fam δ hδ _ (hP3 p)]) (by linarith [hP3 p]) _ _
  set f : (ℕ → ℕ) → ℝ := fun K => max 0 ((cofactorCount fam q K : ℝ) - 1 - δ q * ((q : ℝ) - 2))
  set f' : (Before F j → Fin (H + 1)) → ℝ := fun b => f (Kof F b)
  have step3 : ∑ K : P → Fin (H + 1), (∏ p, mP p (K p)) * f' (K ∘ e') ≤
      heightExpect fam δ H q f := by
    unfold heightExpect
    refine sum_le_sum (fun K _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg (fun p _ => hmP_nn p _)))
    simp only [f', f]
    apply max_le_max le_rfl
    have hmono : cofactorCount fam q (Kof F (K ∘ e')) ≤ cofactorCount fam q
        (fun p => if hp : p ∈ processedPrimes fam q then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0) := by
      apply cofactorCount_mono
      intro p
      by_cases h : ∃ k : Before F j, coordPrime F k.1 = p
      · obtain ⟨k, rfl⟩ := h
        rw [Kof_apply, dif_pos (coordPrime_mem_processed F fam hF j k.1 k.2)]
        exact le_rfl
      · rw [Kof_none F _ p h]; exact Nat.zero_le _
    have : (cofactorCount fam q (Kof F (K ∘ e')) : ℝ) ≤ (cofactorCount fam q
        (fun p => if hp : p ∈ processedPrimes fam q then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0) : ℝ) := by
      exact_mod_cast hmono
    linarith
  have step4 := sum_prod_marg e' he' mP hmP_sum f'
  -- combine
  have hD : 0 < ((q : ℝ) - 2) * (1 - δ q) := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have := hδ q
    exact mul_pos (by linarith) (by linarith)
  have hg : ∀ b, g b = f' b / (((q : ℝ) - 2) * (1 - δ q)) := by
    intro b
    simp only [g, f', f, hinge]
  refine step1.trans ?_
  rw [step2]
  have e5 : ∑ b : Before F j → Fin (H + 1), (∏ k, tmass F fam δ H k.1 (b k)) * g b =
      (∑ b : Before F j → Fin (H + 1), (∏ k, mP (e' k) (b k)) * f' b) /
        (((q : ℝ) - 2) * (1 - δ q)) := by
    rw [sum_div]
    refine sum_congr rfl (fun b _ => ?_)
    rw [hg, mul_div_assoc]
    rfl
  rw [e5, ← step4]
  unfold stageBound
  exact div_le_div_of_nonneg_right step3 hD.le

/-- **Per-stage estimate.** -/
theorem stage_le (fam : Family) (hF : FamilyHyp fam F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (H : ℕ) (hH : ∀ k, coordExp F k ≤ H) (j : Fin (numCoords F)) :
    ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤ stageBound fam δ H (coordPrime F j) := by
  have hOD : OddDistinct F := hF.1
  have hq3 : 3 ≤ coordPrime F j := three_le_coordPrime F hOD.2.2 j
  by_cases hsmall : coordPrime F j ≤ threshold fam
  · have : ∑ ω, finalLaw F δ ω * stageCharge F δ j ω = 0 := by
      apply sum_eq_zero; intro ω _
      rw [charge_zero_small F fam hF δ hδ j hsmall ω, mul_zero]
    rw [this]
    exact stageBound_nonneg fam δ hδ H _ hq3
  · have hq : threshold fam < coordPrime F j := by omega
    have hne3 : coordPrime F j ≠ 3 := by
      have : 3 ≤ threshold fam := by cases fam <;> simp [threshold]
      omega
    have hpmf := m1_finalLawIsPMF F δ hOD hδ
    -- original side
    have h1 : ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤
        originalExpectation (finalLaw F δ) (hinge δ (coordPrime F j)) (labWeight F j)
          (labEvent F j) := by
      unfold originalExpectation
      exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
        (charge_le_hinge F fam hF δ hδ j hne3 ω) (hpmf.1 ω))
    -- M2
    have hcaps := m1_suppliesM2Caps fam F δ hF hδ (Fin F.size) (labDepth F j) (labRes F)
      (labDepth_le F j)
    have hw : ∀ i, 0 ≤ labWeight F j i := by
      intro i; unfold labWeight
      have : (1 : ℝ) < coordPrime F j := by exact_mod_cast (coordPrime_prime F j).one_lt
      split_ifs
      · exact div_nonneg (by linarith) (by positivity)
      · exact le_rfl
    have h2 := m2Statement_holds (numCoords F) (Coord F) (Fin F.size) (finalLaw F δ)
      (labEvent F j) (labCap F fam δ j) (labWeight F j) (hinge δ (coordPrime F j)) hpmf
      (fun c k => hcaps.2 c k) hcaps.1 hw
      (fun s _ => hinge_nonneg δ hδ _ hq3 s)
      ((hinge_mono δ hδ _ hq3).monotoneOn _)
      (hinge_convex δ hδ _ hq3 _ (convex_Icc _ _))
    refine h1.trans (h2.trans ?_)
    rw [aligned_eq F fam hF δ hδ j H hH]
    exact heightSum_le F fam hF δ hδ j hq H

/-- Exponents are bounded by `Q = lcm`. -/
lemma coordExp_le_lcm (j : Fin (numCoords F)) : coordExp F j ≤ lcmModuli F := by
  have hp := coordPrime_prime F j
  have h1 : coordExp F j < coordPrime F j ^ coordExp F j := Nat.lt_pow_self hp.one_lt
  have h2 : coordPrime F j ^ coordExp F j ∣ lcmModuli F := Nat.ordProj_dvd _ _
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero (lcm_ne_zero F j)) h2
  omega

/-- Noncovering under the M3 hypothesis, for a single family `F`. -/
theorem noncover_of_stageBounds (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (s : ℝ)
    (hs : s < 1) (hb : ∀ Q H : ℕ, ∑ q ∈ stagePrimes fam Q, stageBound fam δ H q ≤ s)
    (hF : FamilyHyp fam F) : ¬ F.Covers := by
  classical
  have hOD : OddDistinct F := hF.1
  apply m1_noncoverCriterion F δ hOD hδ
  set Q₀ := lcmModuli F
  have hstage : ∀ j, ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤
      stageBound fam δ Q₀ (coordPrime F j) := fun j =>
    stage_le F fam hF δ hδ Q₀ (coordExp_le_lcm F) j
  have hsub : univ.image (coordPrime F) ⊆ stagePrimes fam Q₀ := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := mem_image.1 hq
    unfold stagePrimes
    refine mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (lcm_ne_zero F j)) (coordPrime_dvd F j))), coordPrime_prime F j,
      three_le_coordPrime F hOD.2.2 j, fun hfam => ?_⟩
    subst hfam
    exact coordPrime_ne_five_T2 F hF j
  calc ∑ j, ∑ ω, finalLaw F δ ω * stageCharge F δ j ω
      ≤ ∑ j, stageBound fam δ Q₀ (coordPrime F j) := sum_le_sum (fun j _ => hstage j)
    _ = ∑ q ∈ univ.image (coordPrime F), stageBound fam δ Q₀ q := by
        rw [sum_image (fun x _ y _ h => coordPrime_injective F h)]
    _ ≤ ∑ q ∈ stagePrimes fam Q₀, stageBound fam δ Q₀ q := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro q hq _
        exact stageBound_nonneg fam δ hδ Q₀ q (mem_filter.1 hq).2.2.1
    _ ≤ s := hb Q₀ Q₀
    _ < 1 := hs

end M3

/-- **M3 criterion: PROVED** for each of the three families, exactly as accepted. -/
theorem m3Criterion_holds (fam : Family) : M3Criterion fam := by
  intro δ hδ ⟨s, hs, hb⟩
  have key : ∀ F : CongruenceFamily, FamilyHyp fam F → ¬ F.Covers := fun F hF =>
    M3.noncover_of_stageBounds F fam δ hδ s hs hb hF
  cases fam
  · exact fun F h1 h2 h3 h4 => key F ⟨⟨h1, h2, h3⟩, h4⟩
  · exact fun F h1 h2 h3 h4 => key F ⟨⟨h1, h2, h3⟩, h4⟩
  · exact fun F h1 h2 h3 h4 => key F ⟨⟨h1, h2, h3⟩, h4⟩

end SchroederCovering
