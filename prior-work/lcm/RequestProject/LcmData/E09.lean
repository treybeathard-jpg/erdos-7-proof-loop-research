module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C424
public import RequestProject.LcmData.C425
public import RequestProject.LcmData.C426
public import RequestProject.LcmData.C427
public import RequestProject.LcmData.C428
public import RequestProject.LcmData.C429
public import RequestProject.LcmData.C430
public import RequestProject.LcmData.C431
public import RequestProject.LcmData.C432
public import RequestProject.LcmData.C433
public import RequestProject.LcmData.C434
public import RequestProject.LcmData.C435
public import RequestProject.LcmData.C436
public import RequestProject.LcmData.C437
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE09 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC424, checkedC424⟩ 6 58,
  sliceChecked ⟨certsC425, checkedC425⟩ 0 64,
  sliceChecked ⟨certsC426, checkedC426⟩ 0 64,
  sliceChecked ⟨certsC427, checkedC427⟩ 0 64,
  sliceChecked ⟨certsC428, checkedC428⟩ 0 64,
  sliceChecked ⟨certsC429, checkedC429⟩ 0 64,
  sliceChecked ⟨certsC430, checkedC430⟩ 0 64,
  sliceChecked ⟨certsC431, checkedC431⟩ 0 64,
  sliceChecked ⟨certsC432, checkedC432⟩ 0 64,
  sliceChecked ⟨certsC433, checkedC433⟩ 0 64,
  sliceChecked ⟨certsC434, checkedC434⟩ 0 64,
  sliceChecked ⟨certsC435, checkedC435⟩ 0 64,
  sliceChecked ⟨certsC436, checkedC436⟩ 0 64,
  sliceChecked ⟨certsC437, checkedC437⟩ 0 35
]
theorem coverageE09 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 9)).map (9 :: ·) =
      bucketE09.val.map Certificate.exponents := by decide

#print axioms bucketE09
#print axioms coverageE09
end SchroederCovering.Capped.Lcm.Checker
