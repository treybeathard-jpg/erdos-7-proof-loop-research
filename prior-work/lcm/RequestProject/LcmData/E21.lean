module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C476
public import RequestProject.LcmData.C477
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE21 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC476, checkedC476⟩ 57 7,
  sliceChecked ⟨certsC477, checkedC477⟩ 0 17
]
theorem coverageE21 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 21)).map (21 :: ·) =
      bucketE21.val.map Certificate.exponents := by decide

#print axioms bucketE21
#print axioms coverageE21
end SchroederCovering.Capped.Lcm.Checker
