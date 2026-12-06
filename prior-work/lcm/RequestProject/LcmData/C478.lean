module
public import RequestProject.LcmChecker
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
def certsC478 : List Certificate := [
  ⟨[26, 2], [0, 2], 24208245984, 254186582833⟩,
  ⟨[27], [0], 0, 1⟩,
  ⟨[27, 1], [0, 3], 10086769160, 272342767321⟩,
  ⟨[28], [0], 0, 1⟩,
  ⟨[28, 1], [0, 3], 423644304721, 11438396227481⟩,
  ⟨[29], [0], 0, 1⟩
]
theorem checkedC478 : certsC478.all check = true := by decide
#print axioms certsC478
#print axioms checkedC478
end SchroederCovering.Capped.Lcm.Checker
