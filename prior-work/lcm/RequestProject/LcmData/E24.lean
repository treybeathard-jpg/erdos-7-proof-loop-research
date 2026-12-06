module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C477
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE24 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC477, checkedC477⟩ 47 8
]
theorem coverageE24 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 24)).map (24 :: ·) =
      bucketE24.val.map Certificate.exponents := by decide

#print axioms bucketE24
#print axioms coverageE24
end SchroederCovering.Capped.Lcm.Checker
