module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C461
public import RequestProject.LcmData.C462
public import RequestProject.LcmData.C463
public import RequestProject.LcmData.C464
public import RequestProject.LcmData.C465
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE13 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC461, checkedC461⟩ 23 41,
  sliceChecked ⟨certsC462, checkedC462⟩ 0 64,
  sliceChecked ⟨certsC463, checkedC463⟩ 0 64,
  sliceChecked ⟨certsC464, checkedC464⟩ 0 64,
  sliceChecked ⟨certsC465, checkedC465⟩ 0 47
]
theorem coverageE13 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 13)).map (13 :: ·) =
      bucketE13.val.map Certificate.exponents := by decide

#print axioms bucketE13
#print axioms coverageE13
end SchroederCovering.Capped.Lcm.Checker
