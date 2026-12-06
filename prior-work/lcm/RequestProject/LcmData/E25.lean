module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C477
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE25 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC477, checkedC477⟩ 55 6
]
theorem coverageE25 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 25)).map (25 :: ·) =
      bucketE25.val.map Certificate.exponents := by decide

#print axioms bucketE25
#print axioms coverageE25
end SchroederCovering.Capped.Lcm.Checker
