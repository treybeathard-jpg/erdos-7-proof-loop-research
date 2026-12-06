module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C478
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE28 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC478, checkedC478⟩ 3 2
]
theorem coverageE28 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 28)).map (28 :: ·) =
      bucketE28.val.map Certificate.exponents := by decide

#print axioms bucketE28
#print axioms coverageE28
end SchroederCovering.Capped.Lcm.Checker
