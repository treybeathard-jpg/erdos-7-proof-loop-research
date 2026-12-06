module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C406
public import RequestProject.LcmData.C407
public import RequestProject.LcmData.C408
public import RequestProject.LcmData.C409
public import RequestProject.LcmData.C410
public import RequestProject.LcmData.C411
public import RequestProject.LcmData.C412
public import RequestProject.LcmData.C413
public import RequestProject.LcmData.C414
public import RequestProject.LcmData.C415
public import RequestProject.LcmData.C416
public import RequestProject.LcmData.C417
public import RequestProject.LcmData.C418
public import RequestProject.LcmData.C419
public import RequestProject.LcmData.C420
public import RequestProject.LcmData.C421
public import RequestProject.LcmData.C422
public import RequestProject.LcmData.C423
public import RequestProject.LcmData.C424
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE08 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC406, checkedC406⟩ 21 43,
  sliceChecked ⟨certsC407, checkedC407⟩ 0 64,
  sliceChecked ⟨certsC408, checkedC408⟩ 0 64,
  sliceChecked ⟨certsC409, checkedC409⟩ 0 64,
  sliceChecked ⟨certsC410, checkedC410⟩ 0 64,
  sliceChecked ⟨certsC411, checkedC411⟩ 0 64,
  sliceChecked ⟨certsC412, checkedC412⟩ 0 64,
  sliceChecked ⟨certsC413, checkedC413⟩ 0 64,
  sliceChecked ⟨certsC414, checkedC414⟩ 0 64,
  sliceChecked ⟨certsC415, checkedC415⟩ 0 64,
  sliceChecked ⟨certsC416, checkedC416⟩ 0 64,
  sliceChecked ⟨certsC417, checkedC417⟩ 0 64,
  sliceChecked ⟨certsC418, checkedC418⟩ 0 64,
  sliceChecked ⟨certsC419, checkedC419⟩ 0 64,
  sliceChecked ⟨certsC420, checkedC420⟩ 0 64,
  sliceChecked ⟨certsC421, checkedC421⟩ 0 64,
  sliceChecked ⟨certsC422, checkedC422⟩ 0 64,
  sliceChecked ⟨certsC423, checkedC423⟩ 0 64,
  sliceChecked ⟨certsC424, checkedC424⟩ 0 6
]
theorem coverageE08 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 8)).map (8 :: ·) =
      bucketE08.val.map Certificate.exponents := by decide

#print axioms bucketE08
#print axioms coverageE08
end SchroederCovering.Capped.Lcm.Checker
