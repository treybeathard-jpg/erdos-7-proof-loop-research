module
public import RequestProject.LcmChecker
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
def sample : Certificate := ⟨[6, 3, 2, 1, 1, 1, 1, 1, 1], [0, 0, 1, 3, 5, 7, 7, 11, 15], 6439098137, 6491074590⟩
theorem sample_checked : check sample = true := by decide
#print axioms sample
#print axioms sample_checked
end SchroederCovering.Capped.Lcm.Checker
