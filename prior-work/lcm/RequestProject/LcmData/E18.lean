module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C474
public import RequestProject.LcmData.C475
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE18 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC474, checkedC474⟩ 42 22,
  sliceChecked ⟨certsC475, checkedC475⟩ 0 41
]
theorem coverageE18 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 18)).map (18 :: ·) =
      bucketE18.val.map Certificate.exponents := by decide

#print axioms bucketE18
#print axioms coverageE18
end SchroederCovering.Capped.Lcm.Checker
