module
public import Flights.FD121T3.CappedTailBasic
@[expose] public section
namespace SchroederCovering.Capped
open Finset M4

noncomputable def capCubicFactor (h : ℕ → ℕ) (δ : ℕ → ℝ) (H p : ℕ) : ℝ :=
  ∑ a : Fin (H + 1), truncHeightMass (capConstC h δ p) p H a *
    (1 + ((min (a : ℕ) (h p) : ℕ) : ℝ)) ^ 3

lemma capCubicFactor_le (h : ℕ → ℕ) (hh : CapOneFromFive h) (δ : ℕ → ℝ)
    (H p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hδ : δ p = 1 / 2) :
    capCubicFactor h δ H p ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 14 := by
  unfold capCubicFactor
  rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass (capConstC h δ p) p H a *
    (1 + ((min a (h p) : ℕ) : ℝ)) ^ 3) (H + 1)]
  exact cappedCubicMomentBoundTail h hh δ p H hp h5 hδ

lemma capCubicFactor_nonneg (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (H p : ℕ) (hp : 3 ≤ p) : 0 ≤ capCubicFactor h δ H p := by
  unfold capCubicFactor
  refine sum_nonneg fun a _ => mul_nonneg ?_ (by positivity)
  exact M3.truncHeightMass_nonneg (by linarith [capConst_ge_one h δ hδ p hp]) (by omega) _ _

lemma capCubic_product (h : ℕ → ℕ) (δ : ℕ → ℝ) (H q : ℕ) :
    capHeightExpect h δ H q (fun K => (capCount h q K : ℝ) ^ 3) =
      ∏ p ∈ capProcessed h q, capCubicFactor h δ H p := by
  have he : (fun K : ℕ → ℕ => (capCount h q K : ℝ) ^ 3) =
      fun K => ∏ p ∈ capProcessed h q, (1 + ((min (K p) (h p) : ℕ) : ℝ)) ^ 3 := by
    funext K
    simp only [capCount, Nat.cast_prod, Nat.cast_add, Nat.cast_one, prod_pow]
  have hep : capHeightExpect h δ H q (fun K => (capCount h q K : ℝ) ^ 3) =
      Ex.pexp H (fun p a => truncHeightMass (capConstC h δ p) p H a)
        (capProcessed h q) (fun K => (capCount h q K : ℝ) ^ 3) := rfl
  rw [hep, he]
  exact Ex.pexp_prod H (fun p a => truncHeightMass (capConstC h δ p) p H a)
    (capProcessed h q) (fun p a => (1 + ((min a (h p) : ℕ) : ℝ)) ^ 3)

def capTailSet (h : ℕ → ℕ) (B q : ℕ) : Finset ℕ := (capProcessed h q).filter (fun p => B < p)

lemma capProcessed_split (h : ℕ → ℕ) (B q : ℕ) (hBq : B < q) :
    capProcessed h q = capProcessed h (B + 1) ∪ capTailSet h B q := by
  ext p
  simp only [capProcessed, capTailSet, mem_union, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hp : p ≤ B
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨⟨h1, h2⟩, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨h1, h2⟩

lemma capProcessed_disjoint (h : ℕ → ℕ) (B q : ℕ) :
    Disjoint (capProcessed h (B + 1)) (capTailSet h B q) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [capProcessed, capTailSet, mem_filter, mem_range] at h1 h2
  omega


lemma capCubic_split (h : ℕ → ℕ) (δ : ℕ → ℝ) (H B q : ℕ) (hBq : B < q) :
    capHeightExpect h δ H q (fun K => (capCount h q K : ℝ) ^ 3) =
      capIncomingCubic h δ H B * ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p := by
  rw [capCubic_product, capProcessed_split h B q hBq,
    prod_union (capProcessed_disjoint h B q)]
  rw [capIncomingCubic, capCubic_product]

lemma cap_stage_tail_bound (h : ℕ → ℕ) (hh : CapOneFromFive h) (hT8l : RosserSchoenfeldThm8Lower)
    (hT8u : RosserSchoenfeldThm8Upper) (δ : ℕ → ℝ) (B : ℕ) (ℓ M : ℝ) (hδv : ValidSchedule δ)
    (hB : 286 ≤ B) (hδB : ∀ p, B < p → δ p = 1 / 2) (hℓ : 5 ≤ ℓ) (hℓB : ℓ < Real.log B)
    (hM : ∀ H, capIncomingCubic h δ H B ≤ M) (H q : ℕ) (hq : q.Prime) (hBq : B < q) :
    capStageBound h δ H q ≤ 32 / 27 * M * ratioCorr ℓ ^ 14 * ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 *
      ((Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3) := by
  have hBr : (286 : ℝ) ≤ B := by exact_mod_cast hB
  have hqr : (B : ℝ) < q := by exact_mod_cast hBq
  have hq3 : 5 ≤ q := by omega
  have h1 := cappedTailStageBound h δ H q hq hq3 (by rw [hh q (by omega)]) hδv (hδB q hBq)
  rw [capCubic_split h δ H B q hBq] at h1
  have hI0 : 0 ≤ capIncomingCubic h δ H B :=
    capHeightExpect_nonneg h δ hδv H (B + 1) _ (fun K => by positivity)
  have hM0 : 0 ≤ M := le_trans hI0 (hM H)
  -- product of cubic factors
  have hP0 : 0 ≤ ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p :=
    prod_nonneg fun p hp => capCubicFactor_nonneg h δ hδv H p (by
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp; omega)
  have hP1 : ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p ≤
      (∏ p ∈ capTailSet h B q, ((p : ℝ) / ((p : ℝ) - 1))) ^ 14 := by
    rw [← prod_pow]
    refine Finset.prod_le_prod (fun p hp => capCubicFactor_nonneg h δ hδv H p (by
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp; omega)) fun p hp => ?_
    simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp
    exact capCubicFactor_le h hh δ H p hp.1.2.1 (by omega) (hδB p hp.2)
  have hMert := mertensRatioFromThm8_holds hT8l hT8u (B : ℝ) (q : ℝ) hBr hqr.le
  have hsub : ∏ p ∈ capTailSet h B q, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ (range (⌊(q : ℝ)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (B : ℝ) < (p : ℝ)),
        ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_le_prod_of_subset_one_le
    · intro p hp
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp
      simp only [mem_filter, mem_range, Nat.floor_natCast]
      exact ⟨by omega, hp.1.2.1, by exact_mod_cast hp.2⟩
    · intro p hp
      simp only [mem_filter, mem_range] at hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
      rw [le_div_iff₀ (by linarith)]; linarith
  have hL0 : 0 < Real.log B := by linarith
  have hLq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hrat : ratioCorr (Real.log B) ≤ ratioCorr ℓ := ratioCorr_anti hℓ hℓB.le
  have hrat0 : 0 ≤ ratioCorr (Real.log B) := by
    unfold ratioCorr
    have : (5 : ℝ) ≤ Real.log B := by linarith
    apply div_nonneg <;> nlinarith
  have hPt0 : 0 ≤ ∏ p ∈ capTailSet h B q, ((p : ℝ) / ((p : ℝ) - 1)) :=
    prod_nonneg fun p hp => by
      simp only [capTailSet, capProcessed, mem_filter, mem_range] at hp
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.2.2.1
      apply div_nonneg <;> linarith
  have hprod : ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p ≤
      (Real.log q / Real.log B * ratioCorr ℓ) ^ 14 := by
    refine le_trans hP1 (pow_le_pow_left₀ hPt0 ?_ 14)
    refine le_trans hsub (le_trans hMert ?_)
    unfold ratioCorr at hrat ⊢
    exact mul_le_mul_of_nonneg_left hrat (div_nonneg hLq hL0.le)
  have hEN : capIncomingCubic h δ H B * ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p ≤
      M * (Real.log q / Real.log B * ratioCorr ℓ) ^ 14 :=
    mul_le_mul (hM H) hprod hP0 hM0
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hB2 : (0 : ℝ) < (B : ℝ) - 2 := by linarith
  have hqq : 1 / ((q : ℝ) - 2) ^ 3 ≤ ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 / (q : ℝ) ^ 3 := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hineq : (B : ℝ) - 2 ≤ ((q : ℝ) - 2) * (B / q) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith
    have : ((B : ℝ) - 2) * q ≤ ((q : ℝ) - 2) * B := by nlinarith
    calc ((B : ℝ) - 2) ^ 3 * (q : ℝ) ^ 3 = (((B : ℝ) - 2) * q) ^ 3 := by ring
      _ ≤ (((q : ℝ) - 2) * B) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
      _ = (B : ℝ) ^ 3 * ((q : ℝ) - 2) ^ 3 := by ring
  calc capStageBound h δ H q
      ≤ 32 / 27 * (capIncomingCubic h δ H B * ∏ p ∈ capTailSet h B q, capCubicFactor h δ H p) /
          ((q : ℝ) - 2) ^ 3 := h1
    _ ≤ 32 / 27 * (M * (Real.log q / Real.log B * ratioCorr ℓ) ^ 14) / ((q : ℝ) - 2) ^ 3 := by
        gcongr
    _ = 32 / 27 * M * ratioCorr ℓ ^ 14 * (Real.log q / Real.log B) ^ 14 *
          (1 / ((q : ℝ) - 2) ^ 3) := by ring
    _ ≤ 32 / 27 * M * ratioCorr ℓ ^ 14 * (Real.log q / Real.log B) ^ 14 *
          (((B : ℝ) / ((B : ℝ) - 2)) ^ 3 / (q : ℝ) ^ 3) := by
        gcongr
    _ = _ := by ring

lemma cap_stage_filter_eq (h : ℕ → ℕ) (hh : CapOneFromFive h) (B Q : ℕ) (hB : 286 ≤ B) :
    (capStagePrimes h Q).filter (fun q => B < q) =
      (range (Q + 1)).filter (fun q => q.Prime ∧ B < q) := by
  ext q
  simp only [capStagePrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨h1, hp, _, _⟩, h2⟩; exact ⟨h1, hp, h2⟩
  · rintro ⟨h1, hp, h2⟩; exact ⟨⟨h1, hp, by omega, by rw [hh q (by omega)]⟩, h2⟩

/-- Capped M4 for profiles with cap one from five, conditional exactly on
its own hypotheses (Rosser–Schoenfeld Theorem 1 and both Theorem 8 inequalities). -/
theorem cap_m4TailBound_holds (h : ℕ → ℕ) (hh : CapOneFromFive h) : CappedM4TailBound h := by
  intro hT1 hT8l hT8u δ B πB ℓ M hδv hB hδB hℓ hℓB hπB hM Q H
  have hBr : (286 : ℝ) ≤ B := by exact_mod_cast hB
  have hL5 : 5 ≤ Real.log B := by linarith
  rw [cap_stage_filter_eq h hh B Q hB]
  have hI0 : 0 ≤ capIncomingCubic h δ 0 B :=
    capHeightExpect_nonneg h δ hδv 0 (B + 1) _ (fun K => by positivity)
  have hM0 : 0 ≤ M := le_trans hI0 (hM 0)
  have hrat0 : 0 ≤ ratioCorr ℓ := by
    unfold ratioCorr
    apply div_nonneg <;> nlinarith
  set K0 : ℝ := 32 / 27 * M * ratioCorr ℓ ^ 14 * ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 with hK0
  have hK00 : 0 ≤ K0 := by
    have : (0 : ℝ) ≤ (B : ℝ) / ((B : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    positivity
  calc ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q), capStageBound h δ H q
      ≤ ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q),
          K0 * ((Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3) := by
        refine sum_le_sum fun q hq => ?_
        simp only [mem_filter, mem_range] at hq
        exact cap_stage_tail_bound h hh hT8l hT8u δ B ℓ M hδv hB hδB hℓ hℓB hM H q hq.2.1 hq.2.2
    _ = K0 * ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q),
          (Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3 := by rw [mul_sum]
    _ ≤ K0 * (tailP3 (Real.log B) / (B : ℝ) ^ 2 - (Nat.primeCounting B : ℝ) / (B : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (prime_tail_sum hT1 B hL5 Q) hK00
    _ ≤ K0 * (tailP3 ℓ / (B : ℝ) ^ 2 - (πB : ℝ) / (B : ℝ) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ hK00
        have h1 : tailP3 (Real.log B) ≤ tailP3 ℓ := tailP3_anti (by linarith) hℓB.le
        have h2 : (πB : ℝ) ≤ Nat.primeCounting B := by exact_mod_cast hπB
        have hB0 : (0 : ℝ) < B := by linarith
        have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ 2)
        have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ 3)
        linarith
    _ = M * tailMultiplier B ℓ πB := by
        rw [hK0]; unfold tailMultiplier; ring


theorem cappedM4_tailHolds : CappedM4TailHolds := cap_m4TailBound_holds

end SchroederCovering.Capped
