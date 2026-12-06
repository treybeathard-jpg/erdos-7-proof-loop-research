module

public import RequestProject.M5Seed
public import RequestProject.M4Proof

/-!
# M5: from a successful checker run to `M5Close` (internal helper lemmas)

The schedule is read off the block list: `δ_p = T/(p-2)` at a prime `p ≤ 10^6` lying in a block
with threshold `T` (when `T + 3 ≤ p`), `δ_p = 1/2` for `p > 10^6`, and `0` otherwise.
Instance parameters (as authorised for Stage 4): `B = 10^6`, `ℓ = 12`, `πB = 0`.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-! ## Concatenating runs -/

lemma runBlocks_append (l1 l2 : List Blk) (n : ℕ) (st : St) (n' : ℕ) (st' : St)
    (h : runBlocks F1010 l1 n st = some (n', st')) :
    runBlocks F1010 (l1 ++ l2) n st = runBlocks F1010 l2 n' st' := by
  induction l1 generalizing n st with
  | nil =>
    have e : runBlocks F1010 [] n st = some (n, st) := rfl
    rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons b bs ih =>
    have e : ∀ l, runBlocks F1010 (b :: l) n st =
        cond (Nat.beq b.start n)
          (Option.rec (motive := fun _ => Option (ℕ × St)) none
            (fun st'' => runBlocks F1010 l b.stop st'') (runBlock F1010 b st)) none := fun l => rfl
    rw [List.cons_append, e]
    rw [e] at h
    cases hbs : Nat.beq b.start n
    · rw [hbs] at h; simp at h
    · rw [hbs] at h
      simp only [cond_true] at h ⊢
      cases hr : runBlock F1010 b st with
      | none => rw [hr] at h; simp at h
      | some st'' =>
        rw [hr] at h
        exact ih b.stop st'' h

/-! ## The schedule -/

/-- Schedule read off a block list (cut-off `10^6`). -/
noncomputable def schedOf (bl : List Blk) (p : ℕ) : ℝ :=
  if 1000000 < p then 1 / 2
  else if Tof bl p + 3 ≤ p then (Tof bl p : ℝ) / ((p : ℝ) - 2) else 0

lemma schedOf_valid (bl : List Blk) : ValidSchedule (schedOf bl) := by
  intro p
  unfold schedOf
  split_ifs with h1 h2
  · norm_num
  · have hT : ((Tof bl p : ℕ) : ℝ) + 3 ≤ p := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith [(Nat.cast_nonneg (Tof bl p) : (0 : ℝ) ≤ _)]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    rw [div_lt_one hpos]; linarith
  · norm_num

lemma schedOf_three (bl : List Blk) : schedOf bl 3 = 0 := by
  unfold schedOf
  split_ifs with h1 h2
  · norm_num at h1
  · have : Tof bl 3 = 0 := by omega
    rw [this]; simp
  · rfl

lemma schedOf_five (bl : List Blk) (h : Tof bl 5 = 0) : schedOf bl 5 = 0 := by
  unfold schedOf; rw [h]; norm_num

lemma schedOf_at (bl : List Blk) {p : ℕ} (hp : p < 1000001) (hok : okPrime p (Tof bl p) = true) :
    SchedAt (schedOf bl) p (Tof bl p) := by
  unfold SchedAt schedOf
  rw [if_neg (by omega), if_pos (okPrime_spec hok).1]

lemma schedOf_tail (bl : List Blk) (p : ℕ) (hp : 1000000 < p) : schedOf bl p = 1 / 2 := by
  unfold schedOf; rw [if_pos hp]

/-! ## Numerical constants of the instance `B = 10^6`, `ℓ = 12`, `πB = 0` -/

lemma twelve_lt_log : (12 : ℝ) < Real.log ((1000000 : ℕ) : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h3 := Real.exp_one_lt_three
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 12 < 3 ^ 12 := by gcongr
    _ ≤ _ := by norm_num

lemma tailMultiplier_le : tailMultiplier 1000000 12 0 ≤ 23449 / 10 ^ 17 := by
  simp only [tailMultiplier, ratioCorr, tailP3, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.descFactorial]
  norm_num

/-! ## From a run to `M5Close` -/

theorem m5Close_of_run (fam : Family) (bl : List Blk) (st0 stF : St)
    (hseed : ∀ δ H, ValidSchedule δ → δ 3 = 0 → δ 5 = 0 → Hnum ≤ H →
      Inv fam δ H (M3.firstBig fam) st0)
    (hT5 : Tof bl 5 = 0)
    (hrun : runBlocks F1010 bl (M3.firstBig fam) st0 = some (1000001, stF))
    (hfin : (stF.acc : ℝ) / S + (stF.M3 : ℝ) / S * (23449 / 10 ^ 17) < 1) : M5Close fam := by
  set δ := schedOf bl with hδdef
  have hδ : ValidSchedule δ := schedOf_valid bl
  have hfb5 := firstBig_ge fam
  have hodd : Odd (M3.firstBig fam) := by cases fam <;> decide
  have hinv : ∀ H, Hnum ≤ H → Inv fam δ H 1000001 stF := by
    intro H hH
    refine runBlocks_sound fam δ H hδ hH bl _ _ _ _ hodd le_rfl (by norm_num [Bnd])
      (fun p _ hp2 _ hok => schedOf_at bl hp2 hok)
      (hseed δ H hδ (schedOf_three bl) (schedOf_five bl hT5) hH) hrun
  have hS := S_pos
  have hM0 : (0 : ℝ) ≤ (stF.M3 : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hS.le
  refine ⟨δ, 1000000, 0, 12, (stF.M3 : ℝ) / S, (stF.acc : ℝ) / S, hδ, by norm_num,
    fun p hp => schedOf_tail bl p hp, by norm_num, twelve_lt_log, Nat.zero_le _, ?_, ?_, ?_⟩
  · intro Q H
    have hI := (hinv (max H Hnum) (le_max_right _ _)).2.2.2
    refine le_trans ?_ hI
    calc ∑ q ∈ (stagePrimes fam Q).filter (fun q => q ≤ 1000000), stageBound fam δ H q
        ≤ ∑ q ∈ (stagePrimes fam Q).filter (fun q => q ≤ 1000000),
            stageBound fam δ (max H Hnum) q := by
          refine sum_le_sum fun q hq => ?_
          have : 3 ≤ q := by
            simp only [stagePrimes, mem_filter] at hq; exact hq.1.2.2.1
          exact stageBound_mono_H fam δ hδ (le_max_left _ _) q this
      _ ≤ ∑ q ∈ stagePrimes fam (1000001 - 1), stageBound fam δ (max H Hnum) q := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ => ?_
          · intro q hq
            simp only [stagePrimes, mem_filter, mem_range] at hq ⊢
            exact ⟨by omega, hq.1.2⟩
          · have : 3 ≤ q := by
              simp only [stagePrimes, mem_filter] at hq; exact hq.2.2.1
            exact M3.stageBound_nonneg fam δ hδ _ q this
  · intro H
    have hI := (hinv (max H Hnum) (le_max_right _ _)).2.2.1
    refine le_trans (incomingCubic_mono_H fam δ hδ (le_max_left H Hnum) 1000000) ?_
    exact hI
  · refine lt_of_le_of_lt ?_ hfin
    have := mul_le_mul_of_nonneg_left tailMultiplier_le hM0
    push_cast at this ⊢
    linarith

end M5

end SchroederCovering
