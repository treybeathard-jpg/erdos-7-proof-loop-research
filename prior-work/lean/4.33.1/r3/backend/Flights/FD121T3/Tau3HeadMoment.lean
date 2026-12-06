module
public import Flights.FD121T3.CappedM5Close
@[expose] public section
namespace SchroederCovering.Tau3
open Finset Capped Capped.M5C M5

/-- Extract the head and incoming moment from the existing kernel-checked run,
without committing to any analytic tail multiplier. -/
theorem head_moment_of_run (prof : ℕ → ℕ) (bl : List Blk) (st0 stF : St) (B : ℕ)
    (hh : CapOneFromFive prof)
    (hseed : ∀ δ H, ValidSchedule δ → δ 3 = 0 → Hnum ≤ H → InvC prof δ H 5 st0)
    (hrun : runBlocksC F1010 bl 5 st0 = some (B + 1, stF))
    (hBnd : B + 1 ≤ Bnd) :
    CappedM5HeadBound prof (schedOfC B bl) B ((stF.acc : ℝ) / S) ∧
    CappedM5IncomingMoment prof (schedOfC B bl) B ((stF.M3 : ℝ) / S) := by
  set δ := schedOfC B bl with hδdef
  have hδ : ValidSchedule δ := schedOfC_valid B bl
  have hodd : Odd (5 : ℕ) := by decide
  have hinv : ∀ H, Hnum ≤ H → InvC prof δ H (B + 1) stF := by
    intro H hH
    refine runBlocksC_sound prof hh δ H hδ hH bl _ _ _ _ hodd le_rfl hBnd
      (fun p hp1 hp2 _ hok => schedOfC_at B bl hp1 hp2 hok)
      (hseed δ H hδ (schedOfC_three B bl) hH)
      hrun
  constructor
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


#print axioms head_moment_of_run
end SchroederCovering.Tau3
