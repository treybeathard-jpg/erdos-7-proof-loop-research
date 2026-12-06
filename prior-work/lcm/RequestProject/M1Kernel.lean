module

public import RequestProject.M1Base
public import RequestProject.SeqKernel

/-!
# M1: kernels, final law, caps and the noncovering criterion (M1.1, M1.2, M1.5–M1.13)
-/

@[expose] public section

namespace SchroederCovering

namespace M1

open Finset

variable (F : CongruenceFamily)

/-! ## Prefix dependence -/

/-- A class mixed at `j` has exponent zero at every later coordinate. -/
lemma mixed_fact_later {i : Fin F.size} {j k : Fin (numCoords F)} (h : IsMixedAt F i j)
    (hjk : j < k) : (F.m i).factorization (coordPrime F k) = 0 := by
  by_contra hne
  have hdvd : coordPrime F k ∣ F.m i :=
    Nat.dvd_of_factorization_pos hne
  have := h.2.1 _ (coordPrime_prime F k) hdvd
  have := coordPrime_strictMono F hjk
  omega

/-- Membership in a class mixed at `j` depends only on coordinates `≤ j`. -/
lemma classMem_congr_of_mixed {i : Fin F.size} {j : Fin (numCoords F)} (h : IsMixedAt F i j)
    (ω ω' : CRTSpace F) (hω : ∀ k, k ≤ j → ω k = ω' k) :
    ClassMem F i ω ↔ ClassMem F i ω' := by
  have key : ∀ (ω ω' : CRTSpace F), (∀ k, k ≤ j → ω k = ω' k) →
      ClassMem F i ω → ClassMem F i ω' := by
    intro ω ω' hω hc k
    by_cases hk : k ≤ j
    · rw [← hω k hk]; exact hc k
    · rw [mixed_fact_later F h (lt_of_not_ge hk), pow_zero]
      exact Int.modEq_one
  exact ⟨key ω ω' hω, key ω' ω (fun k hk => (hω k hk).symm)⟩

lemma mixedCovered_update_congr (j : Fin (numCoords F)) (ω ω' : CRTSpace F)
    (h : AgreeBefore j ω ω') (y : Coord F j) :
    MixedCovered F j (Function.update ω j y) ↔ MixedCovered F j (Function.update ω' j y) := by
  unfold MixedCovered
  refine exists_congr (fun i => and_congr_right (fun hm => ?_))
  apply classMem_congr_of_mixed F hm
  intro k hk
  rcases lt_or_eq_of_le hk with hk | rfl
  · rw [Function.update_of_ne hk.ne, Function.update_of_ne hk.ne, h k hk]
  · simp

lemma mixedLoad_congr (j : Fin (numCoords F)) (ω ω' : CRTSpace F) (h : AgreeBefore j ω ω') :
    mixedLoad F j ω = mixedLoad F j ω' := by
  unfold mixedLoad
  refine sum_congr rfl (fun y _ => ?_)
  by_cases hc : MixedCovered F j (Function.update ω j y)
  · have hc' := (mixedCovered_update_congr F j ω ω' h y).1 hc
    simp only [hc, hc', if_true]
  · have hc' : ¬ MixedCovered F j (Function.update ω' j y) :=
      fun h' => hc ((mixedCovered_update_congr F j ω ω' h y).2 h')
    simp only [hc, hc', if_false]

/-- **M1.5, PROVED.** -/
theorem m1_kernelPrefixMeasurable : M1_KernelPrefixMeasurable := by
  intro F δ j ω ω' y h
  unfold kernel
  simp only
  rw [mixedLoad_congr F j ω ω' h]
  by_cases hc : MixedCovered F j (Function.update ω j y)
  · have hc' := (mixedCovered_update_congr F j ω ω' h y).1 hc
    simp only [hc, hc', if_true]
  · have hc' : ¬ MixedCovered F j (Function.update ω' j y) :=
      fun h' => hc ((mixedCovered_update_congr F j ω ω' h y).2 h')
    simp only [hc, hc', if_false]

/-! ## Normalised kernels -/

lemma sum_ite_split (j : Fin (numCoords F)) (P : Coord F j → Prop) [DecidablePred P]
    (b : Coord F j → ℝ) (u v : ℝ) :
    ∑ y, b y * (if P y then u else v) =
      u * ∑ y, b y * (if P y then 1 else 0) + v * (∑ y, b y - ∑ y, b y * (if P y then 1 else 0)) := by
  have : ∀ y, b y * (if P y then u else v) =
      u * (b y * (if P y then 1 else 0)) + v * (b y - b y * (if P y then 1 else 0)) := by
    intro y; split_ifs <;> ring
  rw [sum_congr rfl (fun y _ => this y), sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib]

lemma mixedLoad_nonneg (hF : OddDistinct F) (j : Fin (numCoords F)) (ω : CRTSpace F) :
    0 ≤ mixedLoad F j ω := by
  unfold mixedLoad
  exact sum_nonneg (fun y _ => mul_nonneg (baseLaw_nonneg F hF j y) (by split_ifs <;> norm_num))

lemma mixedLoad_le_one (hF : OddDistinct F) (j : Fin (numCoords F)) (ω : CRTSpace F) :
    mixedLoad F j ω ≤ 1 := by
  unfold mixedLoad
  calc _ ≤ ∑ y, baseLaw F j y := sum_le_sum (fun y _ => by
        have := baseLaw_nonneg F hF j y
        split_ifs <;> nlinarith)
    _ = 1 := baseLaw_sum F hF j

lemma kernel_sum (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (j : Fin (numCoords F))
    (ω : CRTSpace F) : ∑ y, baseLaw F j y * kernel F δ j ω y = 1 := by
  classical
  have h0 := mixedLoad_nonneg F hF j ω
  have h1 := mixedLoad_le_one F hF j ω
  obtain ⟨hd0, hd1⟩ := hδ (coordPrime F j)
  unfold kernel
  simp only
  set α := mixedLoad F j ω with hα
  set d := δ (coordPrime F j)
  have hαdef : ∑ y, baseLaw F j y * (if MixedCovered F j (Function.update ω j y) then 1 else 0)
      = α := by rw [hα]; unfold mixedLoad; rfl
  have hb := baseLaw_sum F hF j
  split_ifs with hlt
  · rw [sum_ite_split F j _ _ 0 (1 / (1 - α)), hαdef, hb]
    have : 1 - α ≠ 0 := by linarith
    field_simp; ring
  · rw [sum_ite_split F j _ _ ((α - d) / (α * (1 - d))) (1 / (1 - d)), hαdef, hb]
    have : 1 - d ≠ 0 := by linarith
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; have : d = 0 := by linarith
      rw [this]; simp
    · field_simp; ring

lemma kernel_bounds (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (ω : CRTSpace F) (y : Coord F j) :
    0 ≤ kernel F δ j ω y ∧ kernel F δ j ω y ≤ 1 / (1 - δ (coordPrime F j)) := by
  have h0 := mixedLoad_nonneg F hF j ω
  have h1 := mixedLoad_le_one F hF j ω
  obtain ⟨hd0, hd1⟩ := hδ (coordPrime F j)
  unfold kernel
  simp only
  set α := mixedLoad F j ω
  set d := δ (coordPrime F j)
  have hpos : 0 < 1 - d := by linarith
  split_ifs with hlt hc hc
  · exact ⟨le_rfl, by positivity⟩
  · refine ⟨by apply div_nonneg <;> linarith, ?_⟩
    apply one_div_le_one_div_of_le hpos; linarith
  · refine ⟨div_nonneg (by linarith) (mul_nonneg h0 hpos.le), ?_⟩
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, zero_mul, div_zero]; positivity
    · rw [div_le_div_iff₀ (mul_pos h hpos) hpos]
      nlinarith
  · exact ⟨by positivity, le_rfl⟩

/-- **M1.6, PROVED.** -/
theorem m1_kernelNormalized : M1_KernelNormalized :=
  fun F δ hF hδ j ω => ⟨kernel_sum F hF δ hδ j ω, fun y => kernel_bounds F hF δ hδ j ω y⟩

/-! ## The final law as a sequential product -/

/-- Stage factor `U_j(x) k_j(ω, x)`. -/
@[expose] noncomputable def stageFactor (δ : ℕ → ℝ) :
    ∀ j : Fin (numCoords F), CRTSpace F → Coord F j → ℝ :=
  fun j ω x => baseLaw F j x * kernel F δ j ω x

lemma stageFactor_prefixDep (δ : ℕ → ℝ) : SeqKernel.PrefixDep (stageFactor F δ) := by
  intro j ω ω' x h
  unfold stageFactor
  rw [m1_kernelPrefixMeasurable F δ j ω ω' x h]

lemma stageFactor_norm (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) :
    ∀ j ω, ∑ x, stageFactor F δ j ω x = 1 :=
  fun j ω => kernel_sum F hF δ hδ j ω

lemma stageFactor_nonneg (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) :
    ∀ j ω x, 0 ≤ stageFactor F δ j ω x :=
  fun j ω x => mul_nonneg (baseLaw_nonneg F hF j x) (kernel_bounds F hF δ hδ j ω x).1

lemma finalLaw_eq_partProd (δ : ℕ → ℝ) (ω : CRTSpace F) :
    finalLaw F δ ω = SeqKernel.partProd (stageFactor F δ) (numCoords F) ω := by
  unfold finalLaw SeqKernel.partProd stageFactor
  rw [filter_true_of_mem (fun i _ => i.2)]

lemma stageWeight_eq_partProd (δ : ℕ → ℝ) (j : Fin (numCoords F)) (ω : CRTSpace F) :
    stageWeight F δ j ω = SeqKernel.partProd (stageFactor F δ) j.val ω := by
  unfold stageWeight SeqKernel.partProd stageFactor
  rfl

lemma finalLaw_nonneg (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (ω : CRTSpace F) : 0 ≤ finalLaw F δ ω := by
  unfold finalLaw
  exact prod_nonneg (fun j _ => stageFactor_nonneg F hF δ hδ j ω (ω j))

lemma stageWeight_nonneg (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (ω : CRTSpace F) : 0 ≤ stageWeight F δ j ω := by
  unfold stageWeight
  exact prod_nonneg (fun i _ => stageFactor_nonneg F hF δ hδ i ω (ω i))

/-- **M1.7, PROVED.** -/
theorem m1_finalLawIsPMF : M1_FinalLawIsPMF := by
  intro F δ hF hδ
  refine ⟨finalLaw_nonneg F hF δ hδ, ?_⟩
  simp_rw [finalLaw_eq_partProd]
  exact SeqKernel.total_sum _ (stageFactor_prefixDep F δ) (stageFactor_norm F hF δ hδ)
    (fun j => ⟨0, coordPow_pos F j⟩)

lemma prefixMass_eq (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (y : CRTSpace F) :
    prefixMass (finalLaw F δ) j y = stageWeight F δ j y := by
  classical
  unfold prefixMass
  rw [stageWeight_eq_partProd, ← SeqKernel.prefix_atom _ (stageFactor_prefixDep F δ)
    (stageFactor_norm F hF δ hδ) j y]
  refine sum_congr rfl (fun ω _ => ?_)
  rw [finalLaw_eq_partProd]
  rfl

lemma prefixEventMass_eq (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (y : CRTSpace F) (B : Finset (Coord F j)) :
    prefixEventMass (finalLaw F δ) j y B =
      stageWeight F δ j y * ∑ z ∈ B, baseLaw F j z * kernel F δ j y z := by
  classical
  unfold prefixEventMass
  rw [stageWeight_eq_partProd]
  have := SeqKernel.prefix_event _ (stageFactor_prefixDep F δ) (stageFactor_norm F hF δ hδ) j y B
  unfold stageFactor at this ⊢
  rw [← this]
  refine sum_congr rfl (fun ω _ => ?_)
  rw [finalLaw_eq_partProd]
  rfl

/-- **M1.8, PROVED.** -/
theorem m1_marginalPreservation : M1_MarginalPreservation :=
  fun F δ hF hδ j y => ⟨prefixMass_eq F hF δ hδ j y, fun B => prefixEventMass_eq F hF δ hδ j y B⟩

/-! ## Final complete-prefix caps -/

lemma capConst_pos (fam : Family) (hF : FamilyHyp fam F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) : 0 < capConst fam δ (coordPrime F j) := by
  have := (pureSum_le_baseCap F fam hF j).1
  have := hδ (coordPrime F j)
  unfold capConst
  apply div_pos <;> linarith

/-- **M1.9, PROVED** (for each family). -/
theorem m1_finalPrefixCaps (fam : Family) : M1_FinalPrefixCaps fam := by
  intro F δ hF hδ j y a t ha
  have hOD : OddDistinct F := hF.1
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
      _ ≤ (baseCap fam (coordPrime F j) / (coordPrime F j : ℝ) ^ a) *
            (1 / (1 - δ (coordPrime F j))) :=
          mul_le_mul_of_nonneg_right (m1_baseLawDepthCap fam F hF j a t ha) (by positivity)
      _ = capConst fam δ (coordPrime F j) / (coordPrime F j : ℝ) ^ a := by
          unfold capConst; field_simp

/-- **M1.10, PROVED** (for each family). -/
theorem m1_suppliesM2Caps (fam : Family) : M1_SuppliesM2Caps fam := by
  intro F δ hF hδ L _ depth res hdepth
  refine ⟨fun c j y => m1_finalPrefixCaps fam F δ hF hδ j y (depth c j) (res c j) (hdepth c j),
    fun c j => ⟨le_min zero_le_one ?_, min_le_left _ _⟩⟩
  have := capConst_pos F fam hF δ hδ j
  have : (0 : ℝ) < (coordPrime F j : ℝ) ^ depth c j := by
    exact_mod_cast pow_pos (coordPrime_prime F j).pos _
  positivity

/-! ## Pure classes, mixed stages, noncovering -/

/-- **M1.11, PROVED.** -/
theorem m1_pureMassZero : M1_PureMassZero := by
  intro F δ hF hδ i j hpure
  classical
  apply sum_eq_zero
  intro ω _
  split_ifs with hc
  · rw [mul_one]
    unfold finalLaw
    apply prod_eq_zero (mem_univ j)
    have hrem : ω j ∈ removedSet F j := by
      unfold removedSet
      refine mem_filter.2 ⟨mem_univ _, i, hpure, ?_⟩
      have := hc j
      rwa [← (pure_fact F hpure).1] at this
    rw [baseLaw_eq, if_pos hrem, zero_mul]
  · rw [mul_zero]

lemma mixedCovered_congr (j : Fin (numCoords F)) (ω ω' : CRTSpace F)
    (h : ∀ k, k ≤ j → ω k = ω' k) : MixedCovered F j ω ↔ MixedCovered F j ω' := by
  unfold MixedCovered
  exact exists_congr (fun i => and_congr_right (fun hm => classMem_congr_of_mixed F hm ω ω' h))

lemma charge_identity (hF : OddDistinct F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (ω : CRTSpace F) :
    ∑ x, stageFactor F δ j ω x *
        (open Classical in if MixedCovered F j (Function.update ω j x) then 1 else 0) =
      stageCharge F δ j ω := by
  classical
  have h0 := mixedLoad_nonneg F hF j ω
  obtain ⟨hd0, hd1⟩ := hδ (coordPrime F j)
  have hαdef : ∑ y, baseLaw F j y * (if MixedCovered F j (Function.update ω j y) then 1 else 0)
      = mixedLoad F j ω := by unfold mixedLoad; rfl
  unfold stageFactor kernel stageCharge
  simp only
  set α := mixedLoad F j ω
  set d := δ (coordPrime F j)
  have hpos : 0 < 1 - d := by linarith
  have e : ∀ u v : ℝ, ∑ x, baseLaw F j x *
      (if MixedCovered F j (Function.update ω j x) then u else v) *
      (if MixedCovered F j (Function.update ω j x) then 1 else 0) = u * α := by
    intro u v
    rw [← hαdef, mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    split_ifs <;> ring
  split_ifs with hlt
  · rw [e, zero_mul, max_eq_left (by linarith), zero_div]
  · rw [e, max_eq_right (by linarith)]
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; have : d = 0 := by linarith
      rw [this]; simp
    · field_simp

/-- **M1.12, PROVED.** -/
theorem m1_mixedStageMass : M1_MixedStageMass := by
  intro F δ hF hδ j
  classical
  have hpd := stageFactor_prefixDep F δ
  have hn := stageFactor_norm F hF δ hδ
  set Φ₁ : CRTSpace F → ℝ := fun ω => if MixedCovered F j ω then 1 else 0
  have hΦ₁ : ∀ ω ω', SeqKernel.AgreeLt (j.val + 1) ω ω' → Φ₁ ω = Φ₁ ω' := by
    intro ω ω' h
    simp only [Φ₁]
    rw [if_congr (mixedCovered_congr F j ω ω' (fun k hk => (h k (by
      have := Fin.le_def.1 hk; omega)).symm)) rfl rfl]
  have hΦ₂ : ∀ ω ω', SeqKernel.AgreeLt j.val ω ω' → stageCharge F δ j ω = stageCharge F δ j ω' := by
    intro ω ω' h
    unfold stageCharge
    rw [mixedLoad_congr F j ω ω' (fun k hk => h k (Fin.lt_def.1 hk))]
  have T1 := SeqKernel.tower _ hpd hn (numCoords F - (j.val + 1)) (j.val + 1) (by omega) Φ₁ hΦ₁
  have T0 := SeqKernel.tower _ hpd hn (numCoords F - j.val) j.val (by omega) _ hΦ₂
  have hΨ : ∀ ω x, SeqKernel.partProd (stageFactor F δ) j.val (Function.update ω j x) =
      SeqKernel.partProd (stageFactor F δ) j.val ω := fun ω x =>
    (SeqKernel.partProd_congr _ hpd j.val ω _ (SeqKernel.agreeLt_update j ω x)).symm
  have OS := SeqKernel.one_step _ hpd j (fun ω => SeqKernel.partProd (stageFactor F δ) j.val ω)
    Φ₁ hΨ
  simp_rw [SeqKernel.partProd_succ _ j] at T1
  have hcs := SeqKernel.cardFrom_succ (X := Coord F) j
  have hpos := SeqKernel.cardFrom_pos (X := Coord F) (j.val + 1)
  have hcard : (0 : ℝ) < (Fintype.card (Coord F j) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp_rw [← finalLaw_eq_partProd] at T1 T0
  have hid : ∀ ω, SeqKernel.partProd (stageFactor F δ) j.val ω *
      ∑ x, stageFactor F δ j ω x * Φ₁ (Function.update ω j x) =
      SeqKernel.partProd (stageFactor F δ) j.val ω * stageCharge F δ j ω := by
    intro ω; rw [← charge_identity F hF δ hδ j ω]
  simp_rw [hid] at OS
  rw [← T0, ← T1, hcs] at OS
  have key : (∑ ω, finalLaw F δ ω * Φ₁ ω) * (SeqKernel.cardFrom (Coord F) (j.val + 1) *
      (Fintype.card (Coord F j) : ℝ)) = (∑ ω, finalLaw F δ ω * stageCharge F δ j ω) *
      (SeqKernel.cardFrom (Coord F) (j.val + 1) * (Fintype.card (Coord F j) : ℝ)) := by
    rw [← mul_assoc, OS]; ring
  exact mul_right_cancel₀ (by positivity) key

/-! ## CRT lift and class decomposition -/

lemma natModEq_to_int {a b n : ℕ} (h : a ≡ b [MOD n]) : (a : ℤ) ≡ b [ZMOD (n : ℤ)] :=
  Int.natCast_modEq_iff.mpr h

/-- **M1.1, PROVED.** -/
theorem m1_crtLift : M1_CRTLift := by
  intro F hcov ω
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun j => ((ω j : Coord F j) : ℕ))
    (fun j => coordPrime F j ^ coordExp F j) univ
    (fun j _ => (coordPow_pos F j).ne')
    (fun j _ k _ hjk => Nat.coprime_pow_primes _ _ (coordPrime_prime F j) (coordPrime_prime F k)
      (fun h => hjk (coordPrime_injective F h)))
  obtain ⟨i, hi⟩ := hcov (x : ℤ)
  refine ⟨i, fun j => ?_⟩
  have h1 : ((ω j : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD ((coordPrime F j ^ coordExp F j : ℕ) : ℤ)] :=
    (natModEq_to_int (hx j (mem_univ j))).symm
  have hdvd1 : ((coordPrime F j ^ (F.m i).factorization (coordPrime F j) : ℕ) : ℤ) ∣
      ((coordPrime F j ^ coordExp F j : ℕ) : ℤ) := by
    exact_mod_cast pow_dvd_pow _ (fact_le_coordExp F j i)
  have hdvd2 : ((coordPrime F j ^ (F.m i).factorization (coordPrime F j) : ℕ) : ℤ) ∣
      (F.m i : ℤ) := by exact_mod_cast Nat.ordProj_dvd _ _
  exact (h1.of_dvd hdvd1).trans (hi.of_dvd hdvd2)

/-- **M1.2, PROVED.** -/
theorem m1_classDecomposition : M1_ClassDecomposition := by
  intro F hgt i
  classical
  have hne : (F.m i).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 (hgt i)
  set p := (F.m i).primeFactors.max' hne
  have hpmem : p ∈ (F.m i).primeFactors := max'_mem _ _
  have hpQ : p ∈ (lcmModuli F).primeFactors :=
    Nat.primeFactors_mono (m_dvd_lcm F i) (lcm_ne_zero_of_gtOne F hgt) hpmem
  obtain ⟨j, hj⟩ := exists_coord_of_mem F hpQ
  refine ⟨j, ?_⟩
  by_cases hpure : IsPureAt F i j
  · exact Or.inl hpure
  · refine Or.inr ⟨?_, fun q hq hqd => ?_, hpure⟩
    · rw [hj]; exact Nat.dvd_of_mem_primeFactors hpmem
    · rw [hj]
      exact le_max' _ _ (Nat.mem_primeFactors.2 ⟨hq, hqd, (by have := hgt i; omega)⟩)

/-- **M1.13, PROVED.** -/
theorem m1_noncoverCriterion : M1_NoncoverCriterion := by
  intro F δ hF hδ hsum hcov
  classical
  have hgt : F.ModuliGtOne := hF.1
  have hpt : ∀ ω : CRTSpace F, (1 : ℝ) ≤
      ∑ i, ∑ j, (if IsPureAt F i j ∧ ClassMem F i ω then 1 else 0) +
        ∑ j, (if MixedCovered F j ω then 1 else 0) := by
    intro ω
    obtain ⟨i, hi⟩ := m1_crtLift F hcov ω
    obtain ⟨j, hj | hj⟩ := m1_classDecomposition F hgt i
    · have h1 : (1 : ℝ) ≤ ∑ i, ∑ j, (if IsPureAt F i j ∧ ClassMem F i ω then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if IsPureAt F i j ∧ ClassMem F i ω then 1 else 0 := by rw [if_pos ⟨hj, hi⟩]
          _ ≤ ∑ j, (if IsPureAt F i j ∧ ClassMem F i ω then (1 : ℝ) else 0) :=
              single_le_sum (f := fun j => if IsPureAt F i j ∧ ClassMem F i ω then (1 : ℝ) else 0)
                (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ j)
          _ ≤ _ := single_le_sum (f := fun i => ∑ j,
                (if IsPureAt F i j ∧ ClassMem F i ω then (1 : ℝ) else 0))
                (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (mem_univ i)
      have h2 : (0 : ℝ) ≤ ∑ j, (if MixedCovered F j ω then (1 : ℝ) else 0) :=
        sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      linarith
    · have h1 : (1 : ℝ) ≤ ∑ j, (if MixedCovered F j ω then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if MixedCovered F j ω then 1 else 0 := by rw [if_pos ⟨i, hj, hi⟩]
          _ ≤ _ := single_le_sum (f := fun j => if MixedCovered F j ω then (1 : ℝ) else 0)
                (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ j)
      have h2 : (0 : ℝ) ≤ ∑ i, ∑ j, (if IsPureAt F i j ∧ ClassMem F i ω then (1 : ℝ) else 0) :=
        sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
      linarith
  have hpmf := m1_finalLawIsPMF F δ hF hδ
  have h1 : (1 : ℝ) ≤ ∑ ω, finalLaw F δ ω *
      (∑ i, ∑ j, (if IsPureAt F i j ∧ ClassMem F i ω then 1 else 0) +
        ∑ j, (if MixedCovered F j ω then 1 else 0)) := by
    calc (1 : ℝ) = ∑ ω, finalLaw F δ ω := hpmf.2.symm
      _ ≤ _ := sum_le_sum (fun ω _ => by
        have := hpt ω; have := hpmf.1 ω; nlinarith)
  have hpure0 : ∑ ω, finalLaw F δ ω *
      (∑ i, ∑ j, (if IsPureAt F i j ∧ ClassMem F i ω then (1 : ℝ) else 0)) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero; intro i _
    rw [sum_comm]
    apply sum_eq_zero; intro j _
    by_cases hp : IsPureAt F i j
    · have := m1_pureMassZero F δ hF hδ i j hp
      refine (sum_congr rfl (fun ω _ => ?_)).trans this
      simp only [hp, true_and]
    · apply sum_eq_zero; intro ω _; simp [hp]
  have hmix : ∑ ω, finalLaw F δ ω * ∑ j, (if MixedCovered F j ω then (1 : ℝ) else 0) =
      ∑ j, ∑ ω, finalLaw F δ ω * stageCharge F δ j ω := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    exact m1_mixedStageMass F δ hF hδ j
  simp_rw [mul_add, sum_add_distrib] at h1
  rw [hpure0, hmix] at h1
  linarith

end M1

end SchroederCovering
