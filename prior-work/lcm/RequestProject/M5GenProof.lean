module

public import RequestProject.M5GenProposal
public import RequestProject.M5Final

/-!
# Proof of the accepted generalized interface `M5CloseOfRunGen` (Stage 6)

The statement `SchroederCovering.M5.M5CloseOfRunGen` is imported unchanged from
`RequestProject/M5GenProposal.lean` (accepted bytes, SHA256 `85ab46f4…e5ee5`); this module only
proves it. The proof mirrors the accepted `m5Close_of_run` with the cut-off `10^6` replaced by
`B`: the schedule is read off the block list up to `B` and equals `1/2` beyond `B`.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-- Schedule read off a block list, with cut-off `B`. -/
noncomputable def schedOfGen (B : ℕ) (bl : List Blk) (p : ℕ) : ℝ :=
  if B < p then 1 / 2
  else if Tof bl p + 3 ≤ p then (Tof bl p : ℝ) / ((p : ℝ) - 2) else 0

lemma schedOfGen_valid (B : ℕ) (bl : List Blk) : ValidSchedule (schedOfGen B bl) := by
  intro p
  unfold schedOfGen
  split_ifs with h1 h2
  · norm_num
  · have hT : ((Tof bl p : ℕ) : ℝ) + 3 ≤ p := by exact_mod_cast h2
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith [(Nat.cast_nonneg (Tof bl p) : (0 : ℝ) ≤ _)]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    rw [div_lt_one hpos]; linarith
  · norm_num

lemma schedOfGen_three (B : ℕ) (hB : 3 ≤ B) (bl : List Blk) : schedOfGen B bl 3 = 0 := by
  unfold schedOfGen
  rw [if_neg (by omega)]
  split_ifs with h2
  · have : Tof bl 3 = 0 := by omega
    rw [this]; simp
  · rfl

lemma schedOfGen_five (B : ℕ) (hB : 5 ≤ B) (bl : List Blk) (h : Tof bl 5 = 0) :
    schedOfGen B bl 5 = 0 := by
  unfold schedOfGen; rw [if_neg (by omega), h]; norm_num

lemma schedOfGen_at (B : ℕ) (bl : List Blk) {p : ℕ} (hp : p < B + 1)
    (hok : okPrime p (Tof bl p) = true) : SchedAt (schedOfGen B bl) p (Tof bl p) := by
  unfold SchedAt schedOfGen
  rw [if_neg (by omega), if_pos (okPrime_spec hok).1]

lemma schedOfGen_tail (B : ℕ) (bl : List Blk) (p : ℕ) (hp : B < p) :
    schedOfGen B bl p = 1 / 2 := by
  unfold schedOfGen; rw [if_pos hp]

/-- **PROVED: the accepted generalized interface.** -/
theorem m5CloseOfRunGen_holds : M5CloseOfRunGen := by
  intro fam bl st0 stF B ℓ hseed hT5 hrun hB hBnd hℓ5 hℓB hfin
  set δ := schedOfGen B bl with hδdef
  have hδ : ValidSchedule δ := schedOfGen_valid B bl
  have hodd : Odd (M3.firstBig fam) := by cases fam <;> decide
  have hinv : ∀ H, Hnum ≤ H → Inv fam δ H (B + 1) stF := by
    intro H hH
    refine runBlocks_sound fam δ H hδ hH bl _ _ _ _ hodd le_rfl hBnd
      (fun p _ hp2 _ hok => schedOfGen_at B bl hp2 hok)
      (hseed δ H hδ (schedOfGen_three B (by omega) bl) (schedOfGen_five B (by omega) bl hT5) hH)
      hrun
  have hS := S_pos
  refine ⟨δ, B, 0, ℓ, (stF.M3 : ℝ) / S, (stF.acc : ℝ) / S, hδ, hB,
    fun p hp => schedOfGen_tail B bl p hp, hℓ5, hℓB, Nat.zero_le _, ?_, ?_, hfin⟩
  · intro Q H
    have hI := (hinv (max H Hnum) (le_max_right _ _)).2.2.2
    refine le_trans ?_ hI
    calc ∑ q ∈ (stagePrimes fam Q).filter (fun q => q ≤ B), stageBound fam δ H q
        ≤ ∑ q ∈ (stagePrimes fam Q).filter (fun q => q ≤ B),
            stageBound fam δ (max H Hnum) q := by
          refine sum_le_sum fun q hq => ?_
          have : 3 ≤ q := by
            simp only [stagePrimes, mem_filter] at hq; exact hq.1.2.2.1
          exact stageBound_mono_H fam δ hδ (le_max_left _ _) q this
      _ ≤ ∑ q ∈ stagePrimes fam (B + 1 - 1), stageBound fam δ (max H Hnum) q := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ => ?_
          · intro q hq
            simp only [stagePrimes, mem_filter, mem_range] at hq ⊢
            exact ⟨by omega, hq.1.2⟩
          · have : 3 ≤ q := by
              simp only [stagePrimes, mem_filter] at hq; exact hq.2.2.1
            exact M3.stageBound_nonneg fam δ hδ _ q this
  · intro H
    have hI := (hinv (max H Hnum) (le_max_right _ _)).2.2.1
    refine le_trans (incomingCubic_mono_H fam δ hδ (le_max_left H Hnum) B) ?_
    exact hI

end M5

end SchroederCovering
