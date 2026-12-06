module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C437
public import RequestProject.LcmData.C438
public import RequestProject.LcmData.C439
public import RequestProject.LcmData.C440
public import RequestProject.LcmData.C441
public import RequestProject.LcmData.C442
public import RequestProject.LcmData.C443
public import RequestProject.LcmData.C444
public import RequestProject.LcmData.C445
public import RequestProject.LcmData.C446
public import RequestProject.LcmData.C447
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE10 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC437, checkedC437⟩ 35 29,
  sliceChecked ⟨certsC438, checkedC438⟩ 0 64,
  sliceChecked ⟨certsC439, checkedC439⟩ 0 64,
  sliceChecked ⟨certsC440, checkedC440⟩ 0 64,
  sliceChecked ⟨certsC441, checkedC441⟩ 0 64,
  sliceChecked ⟨certsC442, checkedC442⟩ 0 64,
  sliceChecked ⟨certsC443, checkedC443⟩ 0 64,
  sliceChecked ⟨certsC444, checkedC444⟩ 0 64,
  sliceChecked ⟨certsC445, checkedC445⟩ 0 64,
  sliceChecked ⟨certsC446, checkedC446⟩ 0 64,
  sliceChecked ⟨certsC447, checkedC447⟩ 0 50
]
theorem coverageE10 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 10)).map (10 :: ·) =
      bucketE10.val.map Certificate.exponents := by decide

#print axioms bucketE10
#print axioms coverageE10
end SchroederCovering.Capped.Lcm.Checker
