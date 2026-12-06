module
public import Flights.FD121T3.P5Data
public import Flights.FD121T3.Tau3Tail
@[expose] public section
namespace SchroederCovering
open Finset Capped Capped.M5C Capped.P5Data M5 Tau3 TQ024U

theorem unconditional_closes : (stF.acc : ℝ) / S + (stF.M3 : ℝ) / S *
    unconditionalMultiplier < 1 := by
  rw [stF_acc, stF_M3]
  norm_num [unconditionalMultiplier, S]

/-- tau_3 = 3 (provisional statement), with no Rosser-Schoenfeld hypothesis. -/
theorem tau3_holds : tau3Statement := by
  apply tau3_of_capTarget
  let δ := schedOfC 600000 blocks
  have hδv : ValidSchedule δ := schedOfC_valid 600000 blocks
  obtain ⟨hhead, hmom⟩ := head_moment_of_run p5Cap blocks seedP5 stF 600000
    p5Cap_capOneFromFive
    (fun δ H hδ h3 hH => seedP5_inv δ hδ h3 hH) run (by norm_num [Bnd])
  refine cappedM3_criterion p5Cap δ hδv
    ⟨(stF.acc : ℝ) / S + (stF.M3 : ℝ) / S * unconditionalMultiplier,
      unconditional_closes, fun Q H => ?_⟩
  rw [← sum_filter_add_sum_filter_not (capStagePrimes p5Cap Q) (fun q => q ≤ 600000)]
  have h1 := hhead Q H
  have h2 := cap_tail_unconditional p5Cap p5Cap_capOneFromFive δ
    ((stF.M3 : ℝ) / S) hδv
    (fun p hp => schedOfC_tail 600000 blocks (by norm_num) p hp) hmom Q H
  have e : (capStagePrimes p5Cap Q).filter (fun q => ¬ q ≤ 600000) =
      (capStagePrimes p5Cap Q).filter (fun q => 600000 < q) := by
    ext q; simp only [mem_filter, not_le]
  rw [e]
  linarith

#print axioms unconditional_closes
#print axioms tau3_holds
end SchroederCovering
