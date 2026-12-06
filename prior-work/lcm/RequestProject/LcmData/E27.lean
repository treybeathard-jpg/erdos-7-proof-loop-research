module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C478
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE27 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC478, checkedC478⟩ 1 2
]
theorem coverageE27 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 27)).map (27 :: ·) =
      bucketE27.val.map Certificate.exponents := by decide

#print axioms bucketE27
#print axioms coverageE27
end SchroederCovering.Capped.Lcm.Checker
