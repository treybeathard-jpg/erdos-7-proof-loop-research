module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C313
public import RequestProject.LcmData.C314
public import RequestProject.LcmData.C315
public import RequestProject.LcmData.C316
public import RequestProject.LcmData.C317
public import RequestProject.LcmData.C318
public import RequestProject.LcmData.C319
public import RequestProject.LcmData.C320
public import RequestProject.LcmData.C321
public import RequestProject.LcmData.C322
public import RequestProject.LcmData.C323
public import RequestProject.LcmData.C324
public import RequestProject.LcmData.C325
public import RequestProject.LcmData.C326
public import RequestProject.LcmData.C327
public import RequestProject.LcmData.C328
public import RequestProject.LcmData.C329
public import RequestProject.LcmData.C330
public import RequestProject.LcmData.C331
public import RequestProject.LcmData.C332
public import RequestProject.LcmData.C333
public import RequestProject.LcmData.C334
public import RequestProject.LcmData.C335
public import RequestProject.LcmData.C336
public import RequestProject.LcmData.C337
public import RequestProject.LcmData.C338
public import RequestProject.LcmData.C339
public import RequestProject.LcmData.C340
public import RequestProject.LcmData.C341
public import RequestProject.LcmData.C342
public import RequestProject.LcmData.C343
public import RequestProject.LcmData.C344
public import RequestProject.LcmData.C345
public import RequestProject.LcmData.C346
public import RequestProject.LcmData.C347
public import RequestProject.LcmData.C348
public import RequestProject.LcmData.C349
public import RequestProject.LcmData.C350
public import RequestProject.LcmData.C351
public import RequestProject.LcmData.C352
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE05 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC313, checkedC313⟩ 29 35,
  sliceChecked ⟨certsC314, checkedC314⟩ 0 64,
  sliceChecked ⟨certsC315, checkedC315⟩ 0 64,
  sliceChecked ⟨certsC316, checkedC316⟩ 0 64,
  sliceChecked ⟨certsC317, checkedC317⟩ 0 64,
  sliceChecked ⟨certsC318, checkedC318⟩ 0 64,
  sliceChecked ⟨certsC319, checkedC319⟩ 0 64,
  sliceChecked ⟨certsC320, checkedC320⟩ 0 64,
  sliceChecked ⟨certsC321, checkedC321⟩ 0 64,
  sliceChecked ⟨certsC322, checkedC322⟩ 0 64,
  sliceChecked ⟨certsC323, checkedC323⟩ 0 64,
  sliceChecked ⟨certsC324, checkedC324⟩ 0 64,
  sliceChecked ⟨certsC325, checkedC325⟩ 0 64,
  sliceChecked ⟨certsC326, checkedC326⟩ 0 64,
  sliceChecked ⟨certsC327, checkedC327⟩ 0 64,
  sliceChecked ⟨certsC328, checkedC328⟩ 0 64,
  sliceChecked ⟨certsC329, checkedC329⟩ 0 64,
  sliceChecked ⟨certsC330, checkedC330⟩ 0 64,
  sliceChecked ⟨certsC331, checkedC331⟩ 0 64,
  sliceChecked ⟨certsC332, checkedC332⟩ 0 64,
  sliceChecked ⟨certsC333, checkedC333⟩ 0 64,
  sliceChecked ⟨certsC334, checkedC334⟩ 0 64,
  sliceChecked ⟨certsC335, checkedC335⟩ 0 64,
  sliceChecked ⟨certsC336, checkedC336⟩ 0 64,
  sliceChecked ⟨certsC337, checkedC337⟩ 0 64,
  sliceChecked ⟨certsC338, checkedC338⟩ 0 64,
  sliceChecked ⟨certsC339, checkedC339⟩ 0 64,
  sliceChecked ⟨certsC340, checkedC340⟩ 0 64,
  sliceChecked ⟨certsC341, checkedC341⟩ 0 64,
  sliceChecked ⟨certsC342, checkedC342⟩ 0 64,
  sliceChecked ⟨certsC343, checkedC343⟩ 0 64,
  sliceChecked ⟨certsC344, checkedC344⟩ 0 64,
  sliceChecked ⟨certsC345, checkedC345⟩ 0 64,
  sliceChecked ⟨certsC346, checkedC346⟩ 0 64,
  sliceChecked ⟨certsC347, checkedC347⟩ 0 64,
  sliceChecked ⟨certsC348, checkedC348⟩ 0 64,
  sliceChecked ⟨certsC349, checkedC349⟩ 0 64,
  sliceChecked ⟨certsC350, checkedC350⟩ 0 64,
  sliceChecked ⟨certsC351, checkedC351⟩ 0 64,
  sliceChecked ⟨certsC352, checkedC352⟩ 0 56
]
theorem coverageE05 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 5)).map (5 :: ·) =
      bucketE05.val.map Certificate.exponents := by decide

#print axioms bucketE05
#print axioms coverageE05
end SchroederCovering.Capped.Lcm.Checker
