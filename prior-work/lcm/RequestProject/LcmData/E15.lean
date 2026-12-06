module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C469
public import RequestProject.LcmData.C470
public import RequestProject.LcmData.C471
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE15 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC469, checkedC469⟩ 2 62,
  sliceChecked ⟨certsC470, checkedC470⟩ 0 64,
  sliceChecked ⟨certsC471, checkedC471⟩ 0 32
]
theorem coverageE15 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 15)).map (15 :: ·) =
      bucketE15.val.map Certificate.exponents := by decide

#print axioms bucketE15
#print axioms coverageE15
end SchroederCovering.Capped.Lcm.Checker
