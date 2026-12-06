module
public import RequestProject.LcmData.Index
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000

theorem checkedCount : allCerts.length = 30598 := by
  rw [allCerts, List.length_flatMap]
  decide

#print axioms checkedCount
end SchroederCovering.Capped.Lcm.Checker
