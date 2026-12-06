module

public import RequestProject.Expect
public import RequestProject.M4Analytic

/-!
# Proof of the accepted `M4TailBound` (all three families)

`m4TailBound_holds fam : M4TailBound fam`. The analytic inputs (Rosser–Schoenfeld Theorem 1
and both Theorem 8 inequalities) remain hypotheses of the accepted statement; nothing else is
assumed. Route:
1. `tailStageBoundV2_holds`: `b_q ≤ (32/27) E N_q^3 / (q-2)^3` at `δ_q = 1/2`;
2. independence (`Ex.pexp_union_mul`): `E N_q^3 = E N_{B+1}^3 · ∏_{B<p<q} E(1+K_p)^3`;
3. `cubicMomentBoundTail_holds` and `mertensRatioFromThm8_holds` for the product;
4. the summation-by-parts bound `M4.prime_tail_sum` (uses Theorem 1).
-/

@[expose] public section

namespace SchroederCovering

namespace M4

open Finset

/-- Processed primes above `B` at stage `q`. -/
def tailSet (fam : Family) (B q : ℕ) : Finset ℕ := (processedPrimes fam q).filter (fun p => B < p)

lemma processed_split (fam : Family) (B q : ℕ) (hBq : B < q) :
    processedPrimes fam q = processedPrimes fam (B + 1) ∪ tailSet fam B q := by
  ext p
  simp only [processedPrimes, tailSet, mem_union, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hp : p ≤ B
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨⟨h1, h2⟩, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨h1, h2⟩

lemma processed_disjoint (fam : Family) (B q : ℕ) :
    Disjoint (processedPrimes fam (B + 1)) (tailSet fam B q) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [processedPrimes, tailSet, mem_filter, mem_range] at h1 h2
  omega

lemma threshold_le (fam : Family) : M3.threshold fam ≤ 5 := by
  cases fam <;> simp [M3.threshold]

lemma bigPrimes_split (fam : Family) (B q : ℕ) (hB : 286 ≤ B) (hBq : B < q) :
    M3.bigPrimes fam q = M3.bigPrimes fam (B + 1) ∪ tailSet fam B q := by
  ext p
  simp only [M3.bigPrimes, processedPrimes, tailSet, mem_union, mem_filter, mem_range]
  have hfb : M3.firstBig fam ≤ 7 := by cases fam <;> simp [M3.firstBig]
  constructor
  · rintro ⟨h1, hp, h2⟩
    by_cases hpB : p ≤ B
    · exact Or.inl ⟨by omega, hp, h2⟩
    · exact Or.inr ⟨⟨h1, hp, by omega, fun _ => by omega⟩, by omega⟩
  · rintro (⟨h1, hp, h2⟩ | ⟨⟨h1, hp, _, _⟩, h3⟩)
    · exact ⟨by omega, hp, h2⟩
    · exact ⟨h1, hp, by omega⟩

lemma bigPrimes_disjoint (fam : Family) (B q : ℕ) :
    Disjoint (M3.bigPrimes fam (B + 1)) (tailSet fam B q) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [M3.bigPrimes, tailSet, processedPrimes, mem_filter, mem_range] at h1 h2
  omega

lemma cofactor_split (fam : Family) (B q : ℕ) (hB : 286 ≤ B) (hBq : B < q) (K : ℕ → ℕ) :
    cofactorCount fam q K = cofactorCount fam (B + 1) K * ∏ p ∈ tailSet fam B q, (1 + K p) := by
  have ht := threshold_le fam
  rw [M3.cofactorCount_eq fam q (by omega) K, M3.cofactorCount_eq fam (B + 1) (by omega) K,
    bigPrimes_split fam B q hB hBq, prod_union (bigPrimes_disjoint fam B q), mul_assoc]

lemma cofactor_congr (fam : Family) (q : ℕ) (hq : M3.threshold fam < q) (K K' : ℕ → ℕ)
    (h : ∀ p ∈ processedPrimes fam q, K p = K' p) : cofactorCount fam q K = cofactorCount fam q K' := by
  rw [M3.cofactorCount_eq fam q hq K, M3.cofactorCount_eq fam q hq K']
  have hbig : ∏ p ∈ M3.bigPrimes fam q, (1 + K p) = ∏ p ∈ M3.bigPrimes fam q, (1 + K' p) := by
    refine prod_congr rfl fun p hp => ?_
    simp only [M3.bigPrimes, mem_filter, mem_range] at hp
    have hfb : 5 ≤ M3.firstBig fam := by cases fam <;> simp [M3.firstBig]
    rw [h p (by
      simp only [processedPrimes, mem_filter, mem_range]
      exact ⟨hp.1, hp.2.1, by omega, fun hf => by
        subst hf; have := hp.2.2; simp only [M3.firstBig] at this; omega⟩)]
  rw [hbig]
  have h3q : 3 < q := by cases fam <;> simp only [M3.threshold] at hq <;> omega
  have h3 : K 3 = K' 3 := h 3 (by
    simp only [processedPrimes, mem_filter, mem_range]
    exact ⟨h3q, Nat.prime_three, le_rfl, fun _ => by omega⟩)
  cases fam
  · simp [M3.smallBound, h3]
  · simp [M3.smallBound, h3]
  · have h5 : K 5 = K' 5 := h 5 (by
      simp only [M3.threshold] at hq
      simp only [processedPrimes, mem_filter, mem_range]
      exact ⟨by omega, by norm_num, by norm_num, fun h => by cases h⟩)
    simp [M3.smallBound, h3, h5]

/-- The per-prime cubic factor `E(1+K_p)^3` at truncation `H`. -/
noncomputable def cubicFactor (fam : Family) (δ : ℕ → ℝ) (H p : ℕ) : ℝ :=
  ∑ a : Fin (H + 1), truncHeightMass (capConst fam δ p) p H a * (1 + ((a : ℕ) : ℝ)) ^ 3

/-- **Independence split** of the stage-`q` cubic moment at `B`. -/
lemma cubic_split (fam : Family) (δ : ℕ → ℝ) (H B q : ℕ) (hB : 286 ≤ B) (hBq : B < q) :
    heightExpect fam δ H q (fun K => (cofactorCount fam q K : ℝ) ^ 3) =
      incomingCubic fam δ H B * ∏ p ∈ tailSet fam B q, cubicFactor fam δ H p := by
  have ht := threshold_le fam
  rw [Ex.heightExpect_eq_pexp, processed_split fam B q hBq]
  have e : (fun K : ℕ → ℕ => (cofactorCount fam q K : ℝ) ^ 3) =
      fun K => (cofactorCount fam (B + 1) K : ℝ) ^ 3 *
        ∏ p ∈ tailSet fam B q, (1 + ((K p : ℕ) : ℝ)) ^ 3 := by
    funext K
    rw [cofactor_split fam B q hB hBq K]
    push_cast
    rw [mul_pow, prod_pow]
  rw [e, Ex.pexp_union_mul _ _ _ _ (processed_disjoint fam B q)]
  · congr 1
    exact Ex.pexp_prod H _ (tailSet fam B q) (fun _ a => (1 + (a : ℝ)) ^ 3)
  · intro K K' hK
    rw [cofactor_congr fam (B + 1) (by omega) K K' hK]
  · intro K K' hK
    exact prod_congr rfl fun p hp => by rw [hK p hp]

lemma capConst_tail (fam : Family) (δ : ℕ → ℝ) (p : ℕ) (hp : 5 ≤ p) (hδ : δ p = 1 / 2) :
    capConst fam δ p = 2 * ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  unfold capConst
  rw [M1.baseCap_generic fam p (by omega), hδ]
  have : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  field_simp
  ring

lemma cubicFactor_le (fam : Family) (δ : ℕ → ℝ) (H p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hδ : δ p = 1 / 2) : cubicFactor fam δ H p ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 14 := by
  have h := cubicMomentBoundTail_holds p H hp h5
  unfold CubicMomentBound at h
  unfold cubicFactor
  rw [capConst_tail fam δ p h5 hδ]
  rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass (2 * ((p : ℝ) - 1) / ((p : ℝ) - 2)) p H a *
    (1 + (a : ℝ)) ^ 3) (H + 1)]
  exact h

lemma cubicFactor_nonneg (fam : Family) (δ : ℕ → ℝ) (hδv : ValidSchedule δ) (H p : ℕ)
    (hp : 3 ≤ p) : 0 ≤ cubicFactor fam δ H p := by
  unfold cubicFactor
  refine sum_nonneg fun a _ => mul_nonneg ?_ (by positivity)
  exact M3.truncHeightMass_nonneg (by linarith [M3.capConst_ge_one fam δ hδv p hp]) (by omega) _ _

lemma prod_le_prod_of_subset_one_le {s t : Finset ℕ} (f : ℕ → ℝ) (h : s ⊆ t)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have hs : s = t.filter (· ∈ s) := by
    ext i; simp only [mem_filter]; exact ⟨fun hi => ⟨h hi, hi⟩, fun hi => hi.2⟩
  rw [hs, prod_filter]
  refine prod_le_prod₀ (fun i hi => ?_) (fun i hi => ?_)
  · split_ifs
    · linarith [h1 i hi]
    · exact zero_le_one
  · split_ifs
    · exact le_rfl
    · exact h1 i hi

lemma ratioCorr_anti {ℓ L : ℝ} (hℓ : 5 ≤ ℓ) (hℓL : ℓ ≤ L) : ratioCorr L ≤ ratioCorr ℓ := by
  unfold ratioCorr
  have h1 : 0 < 2 * ℓ ^ 2 - 1 := by nlinarith
  have h2 : 0 < 2 * L ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- Per-stage bound above `B`. -/
lemma stage_tail_bound (fam : Family) (hT8l : RosserSchoenfeldThm8Lower)
    (hT8u : RosserSchoenfeldThm8Upper) (δ : ℕ → ℝ) (B : ℕ) (ℓ M : ℝ) (hδv : ValidSchedule δ)
    (hB : 286 ≤ B) (hδB : ∀ p, B < p → δ p = 1 / 2) (hℓ : 5 ≤ ℓ) (hℓB : ℓ < Real.log B)
    (hM : ∀ H, incomingCubic fam δ H B ≤ M) (H q : ℕ) (hq : q.Prime) (hBq : B < q) :
    stageBound fam δ H q ≤ 32 / 27 * M * ratioCorr ℓ ^ 14 * ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 *
      ((Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3) := by
  have hBr : (286 : ℝ) ≤ B := by exact_mod_cast hB
  have hqr : (B : ℝ) < q := by exact_mod_cast hBq
  have hq3 : 3 ≤ q := by omega
  have h1 := tailStageBoundV2_holds fam δ H q hq hq3 hδv (hδB q hBq)
  rw [cubic_split fam δ H B q hB hBq] at h1
  have hI0 : 0 ≤ incomingCubic fam δ H B :=
    M3.heightExpect_nonneg fam δ hδv H (B + 1) _ (fun K => by positivity)
  have hM0 : 0 ≤ M := le_trans hI0 (hM H)
  -- product of cubic factors
  have hP0 : 0 ≤ ∏ p ∈ tailSet fam B q, cubicFactor fam δ H p :=
    prod_nonneg fun p hp => cubicFactor_nonneg fam δ hδv H p (by
      simp only [tailSet, processedPrimes, mem_filter, mem_range] at hp; omega)
  have hP1 : ∏ p ∈ tailSet fam B q, cubicFactor fam δ H p ≤
      (∏ p ∈ tailSet fam B q, ((p : ℝ) / ((p : ℝ) - 1))) ^ 14 := by
    rw [← prod_pow]
    refine prod_le_prod₀ (fun p hp => cubicFactor_nonneg fam δ hδv H p (by
      simp only [tailSet, processedPrimes, mem_filter, mem_range] at hp; omega)) fun p hp => ?_
    simp only [tailSet, processedPrimes, mem_filter, mem_range] at hp
    exact cubicFactor_le fam δ H p hp.1.2.1 (by omega) (hδB p hp.2)
  have hMert := mertensRatioFromThm8_holds hT8l hT8u (B : ℝ) (q : ℝ) hBr hqr.le
  have hsub : ∏ p ∈ tailSet fam B q, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ (range (⌊(q : ℝ)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ (B : ℝ) < (p : ℝ)),
        ((p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_le_prod_of_subset_one_le
    · intro p hp
      simp only [tailSet, processedPrimes, mem_filter, mem_range] at hp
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
  have hPt0 : 0 ≤ ∏ p ∈ tailSet fam B q, ((p : ℝ) / ((p : ℝ) - 1)) :=
    prod_nonneg fun p hp => by
      simp only [tailSet, processedPrimes, mem_filter, mem_range] at hp
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.2.2.1
      apply div_nonneg <;> linarith
  have hprod : ∏ p ∈ tailSet fam B q, cubicFactor fam δ H p ≤
      (Real.log q / Real.log B * ratioCorr ℓ) ^ 14 := by
    refine le_trans hP1 (pow_le_pow_left₀ hPt0 ?_ 14)
    refine le_trans hsub (le_trans hMert ?_)
    unfold ratioCorr at hrat ⊢
    exact mul_le_mul_of_nonneg_left hrat (div_nonneg hLq hL0.le)
  have hEN : incomingCubic fam δ H B * ∏ p ∈ tailSet fam B q, cubicFactor fam δ H p ≤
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
  calc stageBound fam δ H q
      ≤ 32 / 27 * (incomingCubic fam δ H B * ∏ p ∈ tailSet fam B q, cubicFactor fam δ H p) /
          ((q : ℝ) - 2) ^ 3 := h1
    _ ≤ 32 / 27 * (M * (Real.log q / Real.log B * ratioCorr ℓ) ^ 14) / ((q : ℝ) - 2) ^ 3 := by
        gcongr
    _ = 32 / 27 * M * ratioCorr ℓ ^ 14 * (Real.log q / Real.log B) ^ 14 *
          (1 / ((q : ℝ) - 2) ^ 3) := by ring
    _ ≤ 32 / 27 * M * ratioCorr ℓ ^ 14 * (Real.log q / Real.log B) ^ 14 *
          (((B : ℝ) / ((B : ℝ) - 2)) ^ 3 / (q : ℝ) ^ 3) := by
        gcongr
    _ = _ := by ring

lemma stage_filter_eq (fam : Family) (B Q : ℕ) (hB : 286 ≤ B) :
    (stagePrimes fam Q).filter (fun q => B < q) =
      (range (Q + 1)).filter (fun q => q.Prime ∧ B < q) := by
  ext q
  simp only [stagePrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨h1, hp, _, _⟩, h2⟩; exact ⟨h1, hp, h2⟩
  · rintro ⟨h1, hp, h2⟩; exact ⟨⟨h1, hp, by omega, fun _ => by omega⟩, h2⟩

/-- **M4 (PROVED, all three families).** The accepted `M4TailBound fam`, conditional exactly on
its own hypotheses (Rosser–Schoenfeld Theorem 1 and both Theorem 8 inequalities). -/
theorem m4TailBound_holds (fam : Family) : M4TailBound fam := by
  intro hT1 hT8l hT8u δ B πB ℓ M hδv hB hδB hℓ hℓB hπB hM Q H
  have hBr : (286 : ℝ) ≤ B := by exact_mod_cast hB
  have hL5 : 5 ≤ Real.log B := by linarith
  rw [stage_filter_eq fam B Q hB]
  have hI0 : 0 ≤ incomingCubic fam δ 0 B :=
    M3.heightExpect_nonneg fam δ hδv 0 (B + 1) _ (fun K => by positivity)
  have hM0 : 0 ≤ M := le_trans hI0 (hM 0)
  have hrat0 : 0 ≤ ratioCorr ℓ := by
    unfold ratioCorr
    apply div_nonneg <;> nlinarith
  set K0 : ℝ := 32 / 27 * M * ratioCorr ℓ ^ 14 * ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 with hK0
  have hK00 : 0 ≤ K0 := by
    have : (0 : ℝ) ≤ (B : ℝ) / ((B : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
    positivity
  calc ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q), stageBound fam δ H q
      ≤ ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q),
          K0 * ((Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3) := by
        refine sum_le_sum fun q hq => ?_
        simp only [mem_filter, mem_range] at hq
        exact stage_tail_bound fam hT8l hT8u δ B ℓ M hδv hB hδB hℓ hℓB hM H q hq.2.1 hq.2.2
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

end M4

end SchroederCovering

namespace SchroederCovering

open Finset

/-- **Assembly (PROVED).** The accepted `TargetFromM4M5 fam`: an M4 tail and an M5 certificate
give the family target, via the proved `m3Criterion_holds`. The M4/M5 inputs are premises of
this lemma only, not of any final target. -/
theorem targetFromM4M5_holds (fam : Family) : TargetFromM4M5 fam := by
  intro hM4 hM5 hT1 hT8l hT8u
  obtain ⟨δ, B, πB, ℓ, M, head, hδv, hB, hδB, hℓ, hℓB, hπB, hhead, hmom, hlt⟩ := hM5
  refine m3Criterion_holds fam δ hδv ⟨head + M * tailMultiplier B ℓ πB, hlt, fun Q H => ?_⟩
  rw [← sum_filter_add_sum_filter_not (stagePrimes fam Q) (fun q => q ≤ B)]
  have h1 := hhead Q H
  have h2 := hM4 hT1 hT8l hT8u δ B πB ℓ M hδv hB hδB hℓ hℓB hπB hmom Q H
  have e : (stagePrimes fam Q).filter (fun q => ¬ q ≤ B) =
      (stagePrimes fam Q).filter (fun q => B < q) := by
    ext q; simp only [mem_filter, not_le]
  rw [e]
  linarith

/-- `M4TailBound` is now discharged: the conditional target follows from `M5Close` alone. -/
theorem targetConditional_of_m5Close (fam : Family) (h : M5Close fam) : TargetConditional fam :=
  targetFromM4M5_holds fam (M4.m4TailBound_holds fam) h

end SchroederCovering
