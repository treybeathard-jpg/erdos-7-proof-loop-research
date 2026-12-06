module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C465
public import RequestProject.LcmData.C466
public import RequestProject.LcmData.C467
public import RequestProject.LcmData.C468
public import RequestProject.LcmData.C469
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE14 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC465, checkedC465⟩ 47 17,
  sliceChecked ⟨certsC466, checkedC466⟩ 0 64,
  sliceChecked ⟨certsC467, checkedC467⟩ 0 64,
  sliceChecked ⟨certsC468, checkedC468⟩ 0 64,
  sliceChecked ⟨certsC469, checkedC469⟩ 0 2
]
theorem coverageE14 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 14)).map (14 :: ·) =
      bucketE14.val.map Certificate.exponents := by decide

#print axioms bucketE14
#print axioms coverageE14
end SchroederCovering.Capped.Lcm.Checker
