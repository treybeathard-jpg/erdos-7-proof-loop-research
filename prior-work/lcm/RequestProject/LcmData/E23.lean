module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C477
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE23 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC477, checkedC477⟩ 35 12
]
theorem coverageE23 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 23)).map (23 :: ·) =
      bucketE23.val.map Certificate.exponents := by decide

#print axioms bucketE23
#print axioms coverageE23
end SchroederCovering.Capped.Lcm.Checker
