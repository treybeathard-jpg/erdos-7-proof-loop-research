module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C475
public import RequestProject.LcmData.C476
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE19 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC475, checkedC475⟩ 41 23,
  sliceChecked ⟨certsC476, checkedC476⟩ 0 23
]
theorem coverageE19 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 19)).map (19 :: ·) =
      bucketE19.val.map Certificate.exponents := by decide

#print axioms bucketE19
#print axioms coverageE19
end SchroederCovering.Capped.Lcm.Checker
