module
public import RequestProject.Q024Data.Run
public import RequestProject.M5S7.ConstsT1
@[expose] public section
namespace SchroederCovering.Capped.Q024Data
open M5 M5C

theorem stF_acc : stF.acc = 9285495572303963824234153924633355272535 := rfl
/-- The immutable checker and the frozen certificate have different pruning parameters. -/
theorem head_ne_frozen_certificate : (stF.acc : ℝ) / S ≠
    (9285495571471155002177295118431462165525 : ℝ) / S := by
  rw [stF_acc]
  norm_num [S]

theorem stF_M3 : stF.M3 = 29360147720149639897488213451628118361399667319608 := rfl
theorem tailMultiplier_exact : tailMultiplier 600000 12 0 =
    (39095467254145383841063757339217079577624346875 : ℝ) / 60022609031522352424454806103207928417621020336005413076992 := by
  simp only [tailMultiplier, ratioCorr, tailP3, Finset.sum_range_succ,
    Finset.sum_range_zero, Nat.descFactorial]
  norm_num
theorem strict_final : (stF.acc : ℝ) / S + (stF.M3 : ℝ) / S *
    tailMultiplier 600000 12 0 < 1 := by
  rw [stF_acc, stF_M3, tailMultiplier_exact]
  norm_num [S]

theorem cappedM5Close_q024 : CappedM5Close q024Cap := by
  exact cappedM5CloseOfRun q024Cap blocks seedQ024 stF 600000 12
    q024Cap_capOneFromFive
    (fun δ H hδ h3 hH => seedQ024_inv δ hδ h3 hH)
    run (by norm_num) (by norm_num [Bnd]) (by norm_num) twelve_lt_log_600000 strict_final

#print axioms stF_acc
#print axioms head_ne_frozen_certificate
#print axioms stF_M3
#print axioms tailMultiplier_exact
#print axioms strict_final
#print axioms cappedM5Close_q024
end SchroederCovering.Capped.Q024Data
