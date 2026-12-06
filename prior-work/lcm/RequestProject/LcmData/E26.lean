module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C477
public import RequestProject.LcmData.C478
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE26 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC477, checkedC477⟩ 61 3,
  sliceChecked ⟨certsC478, checkedC478⟩ 0 1
]
theorem coverageE26 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 26)).map (26 :: ·) =
      bucketE26.val.map Certificate.exponents := by decide

#print axioms bucketE26
#print axioms coverageE26
end SchroederCovering.Capped.Lcm.Checker
