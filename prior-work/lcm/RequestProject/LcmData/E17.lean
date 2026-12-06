module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C473
public import RequestProject.LcmData.C474
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE17 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC473, checkedC473⟩ 20 44,
  sliceChecked ⟨certsC474, checkedC474⟩ 0 42
]
theorem coverageE17 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 17)).map (17 :: ·) =
      bucketE17.val.map Certificate.exponents := by decide

#print axioms bucketE17
#print axioms coverageE17
end SchroederCovering.Capped.Lcm.Checker
