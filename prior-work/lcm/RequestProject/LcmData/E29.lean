module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C478
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE29 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC478, checkedC478⟩ 5 1
]
theorem coverageE29 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 29)).map (29 :: ·) =
      bucketE29.val.map Certificate.exponents := by decide

#print axioms bucketE29
#print axioms coverageE29
end SchroederCovering.Capped.Lcm.Checker
