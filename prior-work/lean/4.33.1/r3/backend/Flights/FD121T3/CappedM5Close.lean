module
public import Flights.FD121T3.CappedM5Run
public import Flights.FD121T3.CappedM5Trunc
public import Flights.FD121T3.CappedM5Seed
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5
lemma runBlocksC_append (l1 l2 : List Blk) (n : ℕ) (st : St) (n' : ℕ) (st' : St)
    (h : runBlocksC F1010 l1 n st = some (n', st')) :
    runBlocksC F1010 (l1 ++ l2) n st = runBlocksC F1010 l2 n' st' := by
  induction l1 generalizing n st with
  | nil =>
    have e : runBlocksC F1010 [] n st = some (n, st) := rfl
    rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons b bs ih =>
    have e : ∀ l, runBlocksC F1010 (b :: l) n st =
        cond (Nat.beq b.start n)
          (Option.rec (motive := fun _ => Option (ℕ × St)) none
            (fun st'' => runBlocksC F1010 l b.stop st'') (runBlockC F1010 b st)) none := fun l => rfl
    rw [List.cons_append, e]
    rw [e] at h
    cases hbs : Nat.beq b.start n
    · rw [hbs] at h; simp at h
    · rw [hbs] at h
      simp only [cond_true] at h ⊢
      cases hr : runBlockC F1010 b st with
      | none => rw [hr] at h; simp at h
      | some st'' =>
        rw [hr] at h
        exact ih b.stop st'' h

/-- Schedule read off a block list, with cut-off `B`. -/
noncomputable def schedOfC (B : ℕ) (bl : List Blk) (p : ℕ) : ℝ :=
  if p < 5 then 0 else if B < p then 1 / 2
  else if Tof bl p + 2 ≤ p then (Tof bl p : ℝ) / ((p : ℝ) - 1) else 0

lemma schedOfC_valid (B : ℕ) (bl : List Blk) : ValidSchedule (schedOfC B bl) := by
  intro p
  unfold schedOfC
  split_ifs with h0 h1 h2
  · norm_num
  · norm_num
  · have hT : ((Tof bl p : ℕ) : ℝ) + 2 ≤ p := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith [(Nat.cast_nonneg (Tof bl p) : (0 : ℝ) ≤ _)]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    rw [div_lt_one hpos]; linarith
  · norm_num

lemma schedOfC_three (B : ℕ) (bl : List Blk) : schedOfC B bl 3 = 0 := by
  simp [schedOfC]

lemma schedOfC_at (B : ℕ) (bl : List Blk) {p : ℕ} (hp5 : 5 ≤ p) (hp : p < B + 1)
    (hok : okPrimeC p (Tof bl p) = true) : SchedAt (schedOfC B bl) p (Tof bl p) := by
  unfold SchedAt schedOfC
  rw [if_neg (by omega), if_neg (by omega), if_pos (okPrimeC_spec hok).1]

lemma schedOfC_tail (B : ℕ) (bl : List Blk) (hB : 5 ≤ B) (p : ℕ) (hp : B < p) :
    schedOfC B bl p = 1 / 2 := by
  unfold schedOfC; rw [if_neg (by omega), if_pos hp]

/-- **PROVED: the accepted generalized interface.** -/
theorem cappedM5CloseOfRun : CappedM5CloseOfRun := by
  intro prof bl st0 stF B ℓ hh hseed hrun hB hBnd hℓ5 hℓB hfin
  set δ := schedOfC B bl with hδdef
  have hδ : ValidSchedule δ := schedOfC_valid B bl
  have hodd : Odd (5 : ℕ) := by decide
  have hinv : ∀ H, Hnum ≤ H → InvC prof δ H (B + 1) stF := by
    intro H hH
    refine runBlocksC_sound prof hh δ H hδ hH bl _ _ _ _ hodd le_rfl hBnd
      (fun p hp1 hp2 _ hok => schedOfC_at B bl hp1 hp2 hok)
      (hseed δ H hδ (schedOfC_three B bl) hH)
      hrun
  have hS := S_pos
  refine ⟨δ, B, 0, ℓ, (stF.M3 : ℝ) / S, (stF.acc : ℝ) / S, hδ, hB,
    fun p hp => schedOfC_tail B bl (by omega) p hp, hℓ5, hℓB, Nat.zero_le _, ?_, ?_, hfin⟩
  · intro Q H
    have hI := (hinv (max H Hnum) (le_max_right _ _)).2.2.2
    refine le_trans ?_ hI
    calc ∑ q ∈ (capStagePrimes prof Q).filter (fun q => q ≤ B), capStageBound prof δ H q
        ≤ ∑ q ∈ (capStagePrimes prof Q).filter (fun q => q ≤ B),
            capStageBound prof δ (max H Hnum) q := by
          refine sum_le_sum fun q hq => ?_
          have : 3 ≤ q := by
            simp only [capStagePrimes, mem_filter] at hq; exact hq.1.2.2.1
          exact capStageBound_mono_H prof δ hδ (le_max_left _ _) q this
            (by simp only [capStagePrimes, mem_filter] at hq; exact hq.1.2.2.2)
      _ ≤ ∑ q ∈ capStagePrimes prof (B + 1 - 1), capStageBound prof δ (max H Hnum) q := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ => ?_
          · intro q hq
            simp only [capStagePrimes, mem_filter, mem_range] at hq ⊢
            exact ⟨by omega, hq.1.2⟩
          · have : 3 ≤ q := by
              simp only [capStagePrimes, mem_filter] at hq; exact hq.2.2.1
            exact capStageBound_nonneg prof δ hδ _ q this
              (by simp only [capStagePrimes, mem_filter] at hq; exact hq.2.2.2)
  · intro H
    have hI := (hinv (max H Hnum) (le_max_right _ _)).2.2.1
    refine le_trans (capIncomingCubic_mono_H prof δ hδ (le_max_left H Hnum) B) ?_
    exact hI

end SchroederCovering.Capped.M5C
