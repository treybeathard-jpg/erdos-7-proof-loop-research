module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C352
public import RequestProject.LcmData.C353
public import RequestProject.LcmData.C354
public import RequestProject.LcmData.C355
public import RequestProject.LcmData.C356
public import RequestProject.LcmData.C357
public import RequestProject.LcmData.C358
public import RequestProject.LcmData.C359
public import RequestProject.LcmData.C360
public import RequestProject.LcmData.C361
public import RequestProject.LcmData.C362
public import RequestProject.LcmData.C363
public import RequestProject.LcmData.C364
public import RequestProject.LcmData.C365
public import RequestProject.LcmData.C366
public import RequestProject.LcmData.C367
public import RequestProject.LcmData.C368
public import RequestProject.LcmData.C369
public import RequestProject.LcmData.C370
public import RequestProject.LcmData.C371
public import RequestProject.LcmData.C372
public import RequestProject.LcmData.C373
public import RequestProject.LcmData.C374
public import RequestProject.LcmData.C375
public import RequestProject.LcmData.C376
public import RequestProject.LcmData.C377
public import RequestProject.LcmData.C378
public import RequestProject.LcmData.C379
public import RequestProject.LcmData.C380
public import RequestProject.LcmData.C381
public import RequestProject.LcmData.C382
public import RequestProject.LcmData.C383
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE06 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC352, checkedC352⟩ 56 8,
  sliceChecked ⟨certsC353, checkedC353⟩ 0 64,
  sliceChecked ⟨certsC354, checkedC354⟩ 0 64,
  sliceChecked ⟨certsC355, checkedC355⟩ 0 64,
  sliceChecked ⟨certsC356, checkedC356⟩ 0 64,
  sliceChecked ⟨certsC357, checkedC357⟩ 0 64,
  sliceChecked ⟨certsC358, checkedC358⟩ 0 64,
  sliceChecked ⟨certsC359, checkedC359⟩ 0 64,
  sliceChecked ⟨certsC360, checkedC360⟩ 0 64,
  sliceChecked ⟨certsC361, checkedC361⟩ 0 64,
  sliceChecked ⟨certsC362, checkedC362⟩ 0 64,
  sliceChecked ⟨certsC363, checkedC363⟩ 0 64,
  sliceChecked ⟨certsC364, checkedC364⟩ 0 64,
  sliceChecked ⟨certsC365, checkedC365⟩ 0 64,
  sliceChecked ⟨certsC366, checkedC366⟩ 0 64,
  sliceChecked ⟨certsC367, checkedC367⟩ 0 64,
  sliceChecked ⟨certsC368, checkedC368⟩ 0 64,
  sliceChecked ⟨certsC369, checkedC369⟩ 0 64,
  sliceChecked ⟨certsC370, checkedC370⟩ 0 64,
  sliceChecked ⟨certsC371, checkedC371⟩ 0 64,
  sliceChecked ⟨certsC372, checkedC372⟩ 0 64,
  sliceChecked ⟨certsC373, checkedC373⟩ 0 64,
  sliceChecked ⟨certsC374, checkedC374⟩ 0 64,
  sliceChecked ⟨certsC375, checkedC375⟩ 0 64,
  sliceChecked ⟨certsC376, checkedC376⟩ 0 64,
  sliceChecked ⟨certsC377, checkedC377⟩ 0 64,
  sliceChecked ⟨certsC378, checkedC378⟩ 0 64,
  sliceChecked ⟨certsC379, checkedC379⟩ 0 64,
  sliceChecked ⟨certsC380, checkedC380⟩ 0 64,
  sliceChecked ⟨certsC381, checkedC381⟩ 0 64,
  sliceChecked ⟨certsC382, checkedC382⟩ 0 64,
  sliceChecked ⟨certsC383, checkedC383⟩ 0 10
]
theorem coverageE06 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 6)).map (6 :: ·) =
      bucketE06.val.map Certificate.exponents := by decide

#print axioms bucketE06
#print axioms coverageE06
end SchroederCovering.Capped.Lcm.Checker
