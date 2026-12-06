module

public import RequestProject.M3Labels

/-!
# M3: from the aligned comparison to the truncated stage bound

Per-stage estimate `E_μ[charge_j] ≤ stageBound fam δ H p_j` for every `H ≥ max e_k`.
-/

@[expose] public section

namespace SchroederCovering

namespace M3

open Finset M1 MeasureTheory

/-! ## Scalar facts -/

lemma capConst_ge_one (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (p : ℕ) (hp : 3 ≤ p) :
    1 ≤ capConst fam δ p := by
  have hb : 1 ≤ baseCap fam p := by
    by_cases hspec : p = 3 ∧ (fam = .T1 ∨ fam = .T3)
    · obtain ⟨rfl, hfam | hfam⟩ := hspec <;> subst hfam <;> simp [baseCap] <;> norm_num
    · rw [baseCap_generic fam p hspec]
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      rw [le_div_iff₀ (by linarith)]; linarith
  obtain ⟨h0, h1⟩ := hδ p
  unfold capConst
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma hinge_mono (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (q : ℕ) (hq : 3 ≤ q) :
    Monotone (hinge δ q) := by
  intro x y hxy
  unfold hinge
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have := hδ q
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by linarith) (by linarith))
  exact max_le_max le_rfl (by linarith)

lemma hinge_nonneg (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (q : ℕ) (hq : 3 ≤ q) (s : ℝ) :
    0 ≤ hinge δ q s := by
  unfold hinge
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have := hδ q
  exact div_nonneg (le_max_left _ _) (mul_nonneg (by linarith) (by linarith))

lemma hinge_convex (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (q : ℕ) (hq : 3 ≤ q) (S : Set ℝ)
    (hS : Convex ℝ S) : ConvexOn ℝ S (hinge δ q) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have := hδ q
  have hD : 0 < ((q : ℝ) - 2) * (1 - δ q) := mul_pos (by linarith) (by linarith)
  have h1 : ConvexOn ℝ S (fun s : ℝ => max 0 (s - δ q * ((q : ℝ) - 2))) := by
    refine (convexOn_const 0 hS).sup ?_
    exact (convexOn_id hS).sub (concaveOn_const _ hS)
  have h2 := h1.smul (c := 1 / (((q : ℝ) - 2) * (1 - δ q))) (by positivity)
  refine h2.congr (fun s _ => ?_)
  simp only [smul_eq_mul, hinge]
  ring

/-! ## Monotonicity of the count -/

lemma cofactorCount_mono (fam : Family) (q : ℕ) {K K' : ℕ → ℕ} (h : ∀ p, K p ≤ K' p) :
    cofactorCount fam q K ≤ cofactorCount fam q K' := by
  have hp : ∀ s : Finset ℕ, ∏ p ∈ s, (1 + K p) ≤ ∏ p ∈ s, (1 + K' p) := fun s =>
    Finset.prod_le_prod' (fun p _ => by have := h p; omega)
  have h3 := h 3
  have h5 := h 5
  cases fam
  · simp only [cofactorCount]
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul (by omega) (hp _)
  · simp only [cofactorCount]
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul (by omega) (hp _)
  · simp only [cofactorCount]
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul (by omega) (hp _)

/-! ## Nonnegativity of stage bounds -/

lemma mem_processed_ge_three {fam : Family} {q p : ℕ} (hp : p ∈ processedPrimes fam q) :
    3 ≤ p := (mem_filter.1 hp).2.2.1

lemma heightExpect_nonneg (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H q : ℕ)
    (f : (ℕ → ℕ) → ℝ) (hf : ∀ K, 0 ≤ f K) : 0 ≤ heightExpect fam δ H q f := by
  unfold heightExpect
  refine sum_nonneg (fun K _ => mul_nonneg (prod_nonneg (fun p _ => ?_)) (hf _))
  have h3 := mem_processed_ge_three p.2
  exact truncHeightMass_nonneg (by linarith [capConst_ge_one fam δ hδ p.1 h3]) (by omega) _ _

lemma stageBound_nonneg (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H q : ℕ)
    (hq : 3 ≤ q) : 0 ≤ stageBound fam δ H q := by
  unfold stageBound
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have := hδ q
  exact div_nonneg (heightExpect_nonneg fam δ hδ H q _ (fun K => le_max_left _ _))
    (mul_nonneg (by linarith) (by linarith))

/-! ## The stage setting -/

variable (F : CongruenceFamily)

/-- Coordinates before `j`. -/
abbrev Before (j : Fin (numCoords F)) : Type := {k : Fin (numCoords F) // k < j}

open Classical in
/-- Exponent bounds read off heights at the earlier coordinates (zero elsewhere). -/
noncomputable def Kof {j : Fin (numCoords F)} {H : ℕ} (b : Before F j → Fin (H + 1)) : ℕ → ℕ :=
  fun p => if h : ∃ k : Before F j, coordPrime F k.1 = p then (b h.choose : ℕ) else 0

lemma Kof_apply {j : Fin (numCoords F)} {H : ℕ} (b : Before F j → Fin (H + 1)) (k : Before F j) :
    Kof F b (coordPrime F k.1) = b k := by
  unfold Kof
  have h : ∃ k' : Before F j, coordPrime F k'.1 = coordPrime F k.1 := ⟨k, rfl⟩
  rw [dif_pos h]
  have : h.choose = k := Subtype.ext (coordPrime_injective F h.choose_spec)
  rw [this]

lemma Kof_none {j : Fin (numCoords F)} {H : ℕ} (b : Before F j → Fin (H + 1)) (p : ℕ)
    (h : ¬ ∃ k : Before F j, coordPrime F k.1 = p) : Kof F b p = 0 := by
  unfold Kof; rw [dif_neg h]

/-- Height masses at coordinate `k`. -/
noncomputable def tmass (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (k : Fin (numCoords F))
    (v : Fin (H + 1)) : ℝ :=
  truncHeightMass (capConst fam δ (coordPrime F k)) (coordPrime F k) H v

open Classical in
/-- The aligned load as a function of the heights. -/
noncomputable def heightLoad (j : Fin (numCoords F)) {H : ℕ} (a : Fin (numCoords F) → Fin (H + 1)) :
    ℝ :=
  ∑ i, labWeight F j i * if ∀ k, labDepth F j i k ≤ (a k : ℕ) then 1 else 0

/-- The coordinate heights. -/
noncomputable def coordHeight (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (k : Fin (numCoords F)) :
    unitInterval → Fin (H + 1) :=
  heightFin (capConst fam δ (coordPrime F k)) (coordPrime F k) H

/-! ## Grouping the aligned load by complete cofactor -/

/-- The cofactor of `m_i` away from `q`. -/
def cof (q : ℕ) (i : Fin F.size) : ℕ := F.m i / q ^ (F.m i).factorization q

lemma fiber_weight_le_one (hdist : F.DistinctModuli) (j : Fin (numCoords F)) (S : Finset (Fin F.size))
    (hS : ∀ i ∈ S, IsMixedAt F i j) (d : ℕ) (hd : ∀ i ∈ S, cof F (coordPrime F j) i = d) :
    ∑ i ∈ S, ((coordPrime F j : ℝ) - 1) / (coordPrime F j : ℝ) ^
      (F.m i).factorization (coordPrime F j) ≤ 1 := by
  classical
  set q := coordPrime F j
  have hq : (1 : ℝ) < q := by exact_mod_cast (coordPrime_prime F j).one_lt
  have hinj : Set.InjOn (fun i => (F.m i).factorization q) (S : Set (Fin F.size)) := by
    intro i hi i' hi' h
    apply hdist
    simp only at h
    have e1 := hd i hi
    have e2 := hd i' hi'
    unfold cof at e1 e2
    have e : F.m i / q ^ (F.m i).factorization q = F.m i' / q ^ (F.m i').factorization q :=
      e1.trans e2.symm
    rw [← Nat.ordProj_mul_ordCompl_eq_self (F.m i) q,
      ← Nat.ordProj_mul_ordCompl_eq_self (F.m i') q, e, h]
  calc ∑ i ∈ S, ((q : ℝ) - 1) / (q : ℝ) ^ (F.m i).factorization q
      = ((q : ℝ) - 1) * ∑ b ∈ S.image (fun i => (F.m i).factorization q), 1 / (q : ℝ) ^ b := by
        rw [sum_image hinj, mul_sum]
        refine sum_congr rfl (fun i _ => ?_)
        rw [mul_one_div]
    _ ≤ ((q : ℝ) - 1) * (1 / ((q : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply sum_inv_pow_le _ hq
        intro b hb
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
        exact (coordPrime_prime F j).factorization_pos_of_dvd (m_ne_zero F j i) (hS i hi).1
    _ = 1 := by rw [mul_one_div, div_self (by linarith)]

lemma cof_elig (fam : Family) (hF : FamilyHyp fam F) (j : Fin (numCoords F)) {H : ℕ}
    (a : Fin (numCoords F) → Fin (H + 1)) (i : Fin F.size) (hm : IsMixedAt F i j)
    (hc : ∀ k, labDepth F j i k ≤ (a k : ℕ)) :
    Elig fam (coordPrime F j) (Kof F (fun k : Before F j => a k.1)) (cof F (coordPrime F j) i) := by
  set q := coordPrime F j
  have hne : F.m i ≠ 0 := m_ne_zero F j i
  have hdvd : cof F q i ∣ F.m i := Nat.ordCompl_dvd _ _
  have hfact : ∀ p, p ≠ q → (cof F q i).factorization p = (F.m i).factorization p := by
    intro p hp
    unfold cof
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ordCompl_pos q hne).ne'
  · exact Odd.of_dvd_nat (hF.1.2.2 i) hdvd
  · intro p hp hpd
    have hle := hm.2.1 p hp (dvd_trans hpd hdvd)
    have hne' : p ≠ q := by
      rintro rfl
      exact Nat.not_dvd_ordCompl (coordPrime_prime F j) hne hpd
    omega
  · intro p hp hpq
    rw [hfact p (by omega)]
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
  · have hr := restr_of_hyp F hF i
    cases fam
    · exact fun h => hr (dvd_trans h hdvd)
    · exact fun h => hr (dvd_trans h hdvd)
    · exact ⟨fun h => hr.1 (dvd_trans h hdvd), fun h => hr.2 (dvd_trans h hdvd)⟩

lemma cof_ne_one (j : Fin (numCoords F)) (i : Fin F.size) (hm : IsMixedAt F i j) :
    cof F (coordPrime F j) i ≠ 1 := by
  intro h1
  apply hm.2.2
  refine ⟨(F.m i).factorization (coordPrime F j), ?_, ?_⟩
  · exact (coordPrime_prime F j).factorization_pos_of_dvd (m_ne_zero F j i) hm.1
  · have := Nat.ordProj_mul_ordCompl_eq_self (F.m i) (coordPrime F j)
    unfold cof at h1
    rw [h1, mul_one] at this
    exact this.symm

/-- **Grouping.** The aligned load at heights `a` is at most `N_q - 1`. -/
lemma heightLoad_le (fam : Family) (hF : FamilyHyp fam F) (j : Fin (numCoords F))
    (hq : threshold fam < coordPrime F j) {H : ℕ} (a : Fin (numCoords F) → Fin (H + 1)) :
    heightLoad F j a ≤
      (cofactorCount fam (coordPrime F j) (Kof F (fun k : Before F j => a k.1)) : ℝ) - 1 := by
  classical
  set q := coordPrime F j
  set G := univ.filter (fun i => IsMixedAt F i j ∧ ∀ k, labDepth F j i k ≤ (a k : ℕ))
  have hload : heightLoad F j a = ∑ i ∈ G, ((q : ℝ) - 1) / (q : ℝ) ^ (F.m i).factorization q := by
    unfold heightLoad
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    unfold labWeight
    by_cases hm : IsMixedAt F i j
    · by_cases hc : ∀ k, labDepth F j i k ≤ (a k : ℕ)
      · rw [if_pos hm, if_pos hc, if_pos ⟨hm, hc⟩, mul_one]
      · simp [hm, hc]
    · simp [hm]
  have hmaps : ∀ i ∈ G, cof F q i ∈ G.image (cof F q) := fun i hi => mem_image_of_mem _ hi
  have hgroup : ∑ i ∈ G, ((q : ℝ) - 1) / (q : ℝ) ^ (F.m i).factorization q ≤
      ((G.image (cof F q)).card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc _ ≤ ∑ _d ∈ G.image (cof F q), (1 : ℝ) := by
          refine sum_le_sum (fun d _ => ?_)
          exact fiber_weight_le_one F hF.1.2.1 j _
            (fun i hi => (mem_filter.1 (mem_filter.1 hi).1).2.1) d
            (fun i hi => (mem_filter.1 hi).2)
      _ = _ := by simp
  have hcard := card_add_one_le fam q hq (Kof F (fun k : Before F j => a k.1)) (G.image (cof F q))
    (by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
      exact cof_elig F fam hF j a i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2)
    (by
      intro h1
      obtain ⟨i, hi, he⟩ := mem_image.1 h1
      exact cof_ne_one F j i (mem_filter.1 hi).2.1 he)
  rw [hload]
  refine hgroup.trans ?_
  have : ((G.image (cof F q)).card : ℝ) + 1 ≤
      (cofactorCount fam q (Kof F (fun k : Before F j => a k.1)) : ℝ) := by exact_mod_cast hcard
  linarith

end M3

end SchroederCovering
