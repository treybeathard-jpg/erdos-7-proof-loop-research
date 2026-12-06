module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C262
public import RequestProject.LcmData.C263
public import RequestProject.LcmData.C264
public import RequestProject.LcmData.C265
public import RequestProject.LcmData.C266
public import RequestProject.LcmData.C267
public import RequestProject.LcmData.C268
public import RequestProject.LcmData.C269
public import RequestProject.LcmData.C270
public import RequestProject.LcmData.C271
public import RequestProject.LcmData.C272
public import RequestProject.LcmData.C273
public import RequestProject.LcmData.C274
public import RequestProject.LcmData.C275
public import RequestProject.LcmData.C276
public import RequestProject.LcmData.C277
public import RequestProject.LcmData.C278
public import RequestProject.LcmData.C279
public import RequestProject.LcmData.C280
public import RequestProject.LcmData.C281
public import RequestProject.LcmData.C282
public import RequestProject.LcmData.C283
public import RequestProject.LcmData.C284
public import RequestProject.LcmData.C285
public import RequestProject.LcmData.C286
public import RequestProject.LcmData.C287
public import RequestProject.LcmData.C288
public import RequestProject.LcmData.C289
public import RequestProject.LcmData.C290
public import RequestProject.LcmData.C291
public import RequestProject.LcmData.C292
public import RequestProject.LcmData.C293
public import RequestProject.LcmData.C294
public import RequestProject.LcmData.C295
public import RequestProject.LcmData.C296
public import RequestProject.LcmData.C297
public import RequestProject.LcmData.C298
public import RequestProject.LcmData.C299
public import RequestProject.LcmData.C300
public import RequestProject.LcmData.C301
public import RequestProject.LcmData.C302
public import RequestProject.LcmData.C303
public import RequestProject.LcmData.C304
public import RequestProject.LcmData.C305
public import RequestProject.LcmData.C306
public import RequestProject.LcmData.C307
public import RequestProject.LcmData.C308
public import RequestProject.LcmData.C309
public import RequestProject.LcmData.C310
public import RequestProject.LcmData.C311
public import RequestProject.LcmData.C312
public import RequestProject.LcmData.C313
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE04 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC262, checkedC262⟩ 22 42,
  sliceChecked ⟨certsC263, checkedC263⟩ 0 64,
  sliceChecked ⟨certsC264, checkedC264⟩ 0 64,
  sliceChecked ⟨certsC265, checkedC265⟩ 0 64,
  sliceChecked ⟨certsC266, checkedC266⟩ 0 64,
  sliceChecked ⟨certsC267, checkedC267⟩ 0 64,
  sliceChecked ⟨certsC268, checkedC268⟩ 0 64,
  sliceChecked ⟨certsC269, checkedC269⟩ 0 64,
  sliceChecked ⟨certsC270, checkedC270⟩ 0 64,
  sliceChecked ⟨certsC271, checkedC271⟩ 0 64,
  sliceChecked ⟨certsC272, checkedC272⟩ 0 64,
  sliceChecked ⟨certsC273, checkedC273⟩ 0 64,
  sliceChecked ⟨certsC274, checkedC274⟩ 0 64,
  sliceChecked ⟨certsC275, checkedC275⟩ 0 64,
  sliceChecked ⟨certsC276, checkedC276⟩ 0 64,
  sliceChecked ⟨certsC277, checkedC277⟩ 0 64,
  sliceChecked ⟨certsC278, checkedC278⟩ 0 64,
  sliceChecked ⟨certsC279, checkedC279⟩ 0 64,
  sliceChecked ⟨certsC280, checkedC280⟩ 0 64,
  sliceChecked ⟨certsC281, checkedC281⟩ 0 64,
  sliceChecked ⟨certsC282, checkedC282⟩ 0 64,
  sliceChecked ⟨certsC283, checkedC283⟩ 0 64,
  sliceChecked ⟨certsC284, checkedC284⟩ 0 64,
  sliceChecked ⟨certsC285, checkedC285⟩ 0 64,
  sliceChecked ⟨certsC286, checkedC286⟩ 0 64,
  sliceChecked ⟨certsC287, checkedC287⟩ 0 64,
  sliceChecked ⟨certsC288, checkedC288⟩ 0 64,
  sliceChecked ⟨certsC289, checkedC289⟩ 0 64,
  sliceChecked ⟨certsC290, checkedC290⟩ 0 64,
  sliceChecked ⟨certsC291, checkedC291⟩ 0 64,
  sliceChecked ⟨certsC292, checkedC292⟩ 0 64,
  sliceChecked ⟨certsC293, checkedC293⟩ 0 64,
  sliceChecked ⟨certsC294, checkedC294⟩ 0 64,
  sliceChecked ⟨certsC295, checkedC295⟩ 0 64,
  sliceChecked ⟨certsC296, checkedC296⟩ 0 64,
  sliceChecked ⟨certsC297, checkedC297⟩ 0 64,
  sliceChecked ⟨certsC298, checkedC298⟩ 0 64,
  sliceChecked ⟨certsC299, checkedC299⟩ 0 64,
  sliceChecked ⟨certsC300, checkedC300⟩ 0 64,
  sliceChecked ⟨certsC301, checkedC301⟩ 0 64,
  sliceChecked ⟨certsC302, checkedC302⟩ 0 64,
  sliceChecked ⟨certsC303, checkedC303⟩ 0 64,
  sliceChecked ⟨certsC304, checkedC304⟩ 0 64,
  sliceChecked ⟨certsC305, checkedC305⟩ 0 64,
  sliceChecked ⟨certsC306, checkedC306⟩ 0 64,
  sliceChecked ⟨certsC307, checkedC307⟩ 0 64,
  sliceChecked ⟨certsC308, checkedC308⟩ 0 64,
  sliceChecked ⟨certsC309, checkedC309⟩ 0 64,
  sliceChecked ⟨certsC310, checkedC310⟩ 0 64,
  sliceChecked ⟨certsC311, checkedC311⟩ 0 64,
  sliceChecked ⟨certsC312, checkedC312⟩ 0 64,
  sliceChecked ⟨certsC313, checkedC313⟩ 0 29
]
theorem coverageE04 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 4)).map (4 :: ·) =
      bucketE04.val.map Certificate.exponents := by decide

#print axioms bucketE04
#print axioms coverageE04
end SchroederCovering.Capped.Lcm.Checker
