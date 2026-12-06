module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C476
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE20 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC476, checkedC476⟩ 23 34
]
theorem coverageE20 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 20)).map (20 :: ·) =
      bucketE20.val.map Certificate.exponents := by decide

#print axioms bucketE20
#print axioms coverageE20
end SchroederCovering.Capped.Lcm.Checker
