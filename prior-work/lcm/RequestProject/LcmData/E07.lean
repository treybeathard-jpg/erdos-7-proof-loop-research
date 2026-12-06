module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C383
public import RequestProject.LcmData.C384
public import RequestProject.LcmData.C385
public import RequestProject.LcmData.C386
public import RequestProject.LcmData.C387
public import RequestProject.LcmData.C388
public import RequestProject.LcmData.C389
public import RequestProject.LcmData.C390
public import RequestProject.LcmData.C391
public import RequestProject.LcmData.C392
public import RequestProject.LcmData.C393
public import RequestProject.LcmData.C394
public import RequestProject.LcmData.C395
public import RequestProject.LcmData.C396
public import RequestProject.LcmData.C397
public import RequestProject.LcmData.C398
public import RequestProject.LcmData.C399
public import RequestProject.LcmData.C400
public import RequestProject.LcmData.C401
public import RequestProject.LcmData.C402
public import RequestProject.LcmData.C403
public import RequestProject.LcmData.C404
public import RequestProject.LcmData.C405
public import RequestProject.LcmData.C406
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE07 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC383, checkedC383⟩ 10 54,
  sliceChecked ⟨certsC384, checkedC384⟩ 0 64,
  sliceChecked ⟨certsC385, checkedC385⟩ 0 64,
  sliceChecked ⟨certsC386, checkedC386⟩ 0 64,
  sliceChecked ⟨certsC387, checkedC387⟩ 0 64,
  sliceChecked ⟨certsC388, checkedC388⟩ 0 64,
  sliceChecked ⟨certsC389, checkedC389⟩ 0 64,
  sliceChecked ⟨certsC390, checkedC390⟩ 0 64,
  sliceChecked ⟨certsC391, checkedC391⟩ 0 64,
  sliceChecked ⟨certsC392, checkedC392⟩ 0 64,
  sliceChecked ⟨certsC393, checkedC393⟩ 0 64,
  sliceChecked ⟨certsC394, checkedC394⟩ 0 64,
  sliceChecked ⟨certsC395, checkedC395⟩ 0 64,
  sliceChecked ⟨certsC396, checkedC396⟩ 0 64,
  sliceChecked ⟨certsC397, checkedC397⟩ 0 64,
  sliceChecked ⟨certsC398, checkedC398⟩ 0 64,
  sliceChecked ⟨certsC399, checkedC399⟩ 0 64,
  sliceChecked ⟨certsC400, checkedC400⟩ 0 64,
  sliceChecked ⟨certsC401, checkedC401⟩ 0 64,
  sliceChecked ⟨certsC402, checkedC402⟩ 0 64,
  sliceChecked ⟨certsC403, checkedC403⟩ 0 64,
  sliceChecked ⟨certsC404, checkedC404⟩ 0 64,
  sliceChecked ⟨certsC405, checkedC405⟩ 0 64,
  sliceChecked ⟨certsC406, checkedC406⟩ 0 21
]
theorem coverageE07 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 7)).map (7 :: ·) =
      bucketE07.val.map Certificate.exponents := by decide

#print axioms bucketE07
#print axioms coverageE07
end SchroederCovering.Capped.Lcm.Checker
