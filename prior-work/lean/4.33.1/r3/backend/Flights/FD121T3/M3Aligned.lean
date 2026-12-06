module

public import Flights.FD121T3.M3Labels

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

/- FORK: fiber_weight_le_one and cof_elig (T-family) are removed. -/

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

/- FORK: heightLoad_le (T-family) is removed. -/

end M3

end SchroederCovering
