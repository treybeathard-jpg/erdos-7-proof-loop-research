module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C196
public import RequestProject.LcmData.C197
public import RequestProject.LcmData.C198
public import RequestProject.LcmData.C199
public import RequestProject.LcmData.C200
public import RequestProject.LcmData.C201
public import RequestProject.LcmData.C202
public import RequestProject.LcmData.C203
public import RequestProject.LcmData.C204
public import RequestProject.LcmData.C205
public import RequestProject.LcmData.C206
public import RequestProject.LcmData.C207
public import RequestProject.LcmData.C208
public import RequestProject.LcmData.C209
public import RequestProject.LcmData.C210
public import RequestProject.LcmData.C211
public import RequestProject.LcmData.C212
public import RequestProject.LcmData.C213
public import RequestProject.LcmData.C214
public import RequestProject.LcmData.C215
public import RequestProject.LcmData.C216
public import RequestProject.LcmData.C217
public import RequestProject.LcmData.C218
public import RequestProject.LcmData.C219
public import RequestProject.LcmData.C220
public import RequestProject.LcmData.C221
public import RequestProject.LcmData.C222
public import RequestProject.LcmData.C223
public import RequestProject.LcmData.C224
public import RequestProject.LcmData.C225
public import RequestProject.LcmData.C226
public import RequestProject.LcmData.C227
public import RequestProject.LcmData.C228
public import RequestProject.LcmData.C229
public import RequestProject.LcmData.C230
public import RequestProject.LcmData.C231
public import RequestProject.LcmData.C232
public import RequestProject.LcmData.C233
public import RequestProject.LcmData.C234
public import RequestProject.LcmData.C235
public import RequestProject.LcmData.C236
public import RequestProject.LcmData.C237
public import RequestProject.LcmData.C238
public import RequestProject.LcmData.C239
public import RequestProject.LcmData.C240
public import RequestProject.LcmData.C241
public import RequestProject.LcmData.C242
public import RequestProject.LcmData.C243
public import RequestProject.LcmData.C244
public import RequestProject.LcmData.C245
public import RequestProject.LcmData.C246
public import RequestProject.LcmData.C247
public import RequestProject.LcmData.C248
public import RequestProject.LcmData.C249
public import RequestProject.LcmData.C250
public import RequestProject.LcmData.C251
public import RequestProject.LcmData.C252
public import RequestProject.LcmData.C253
public import RequestProject.LcmData.C254
public import RequestProject.LcmData.C255
public import RequestProject.LcmData.C256
public import RequestProject.LcmData.C257
public import RequestProject.LcmData.C258
public import RequestProject.LcmData.C259
public import RequestProject.LcmData.C260
public import RequestProject.LcmData.C261
public import RequestProject.LcmData.C262
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE03 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC196, checkedC196⟩ 3 61,
  sliceChecked ⟨certsC197, checkedC197⟩ 0 64,
  sliceChecked ⟨certsC198, checkedC198⟩ 0 64,
  sliceChecked ⟨certsC199, checkedC199⟩ 0 64,
  sliceChecked ⟨certsC200, checkedC200⟩ 0 64,
  sliceChecked ⟨certsC201, checkedC201⟩ 0 64,
  sliceChecked ⟨certsC202, checkedC202⟩ 0 64,
  sliceChecked ⟨certsC203, checkedC203⟩ 0 64,
  sliceChecked ⟨certsC204, checkedC204⟩ 0 64,
  sliceChecked ⟨certsC205, checkedC205⟩ 0 64,
  sliceChecked ⟨certsC206, checkedC206⟩ 0 64,
  sliceChecked ⟨certsC207, checkedC207⟩ 0 64,
  sliceChecked ⟨certsC208, checkedC208⟩ 0 64,
  sliceChecked ⟨certsC209, checkedC209⟩ 0 64,
  sliceChecked ⟨certsC210, checkedC210⟩ 0 64,
  sliceChecked ⟨certsC211, checkedC211⟩ 0 64,
  sliceChecked ⟨certsC212, checkedC212⟩ 0 64,
  sliceChecked ⟨certsC213, checkedC213⟩ 0 64,
  sliceChecked ⟨certsC214, checkedC214⟩ 0 64,
  sliceChecked ⟨certsC215, checkedC215⟩ 0 64,
  sliceChecked ⟨certsC216, checkedC216⟩ 0 64,
  sliceChecked ⟨certsC217, checkedC217⟩ 0 64,
  sliceChecked ⟨certsC218, checkedC218⟩ 0 64,
  sliceChecked ⟨certsC219, checkedC219⟩ 0 64,
  sliceChecked ⟨certsC220, checkedC220⟩ 0 64,
  sliceChecked ⟨certsC221, checkedC221⟩ 0 64,
  sliceChecked ⟨certsC222, checkedC222⟩ 0 64,
  sliceChecked ⟨certsC223, checkedC223⟩ 0 64,
  sliceChecked ⟨certsC224, checkedC224⟩ 0 64,
  sliceChecked ⟨certsC225, checkedC225⟩ 0 64,
  sliceChecked ⟨certsC226, checkedC226⟩ 0 64,
  sliceChecked ⟨certsC227, checkedC227⟩ 0 64,
  sliceChecked ⟨certsC228, checkedC228⟩ 0 64,
  sliceChecked ⟨certsC229, checkedC229⟩ 0 64,
  sliceChecked ⟨certsC230, checkedC230⟩ 0 64,
  sliceChecked ⟨certsC231, checkedC231⟩ 0 64,
  sliceChecked ⟨certsC232, checkedC232⟩ 0 64,
  sliceChecked ⟨certsC233, checkedC233⟩ 0 64,
  sliceChecked ⟨certsC234, checkedC234⟩ 0 64,
  sliceChecked ⟨certsC235, checkedC235⟩ 0 64,
  sliceChecked ⟨certsC236, checkedC236⟩ 0 64,
  sliceChecked ⟨certsC237, checkedC237⟩ 0 64,
  sliceChecked ⟨certsC238, checkedC238⟩ 0 64,
  sliceChecked ⟨certsC239, checkedC239⟩ 0 64,
  sliceChecked ⟨certsC240, checkedC240⟩ 0 64,
  sliceChecked ⟨certsC241, checkedC241⟩ 0 64,
  sliceChecked ⟨certsC242, checkedC242⟩ 0 64,
  sliceChecked ⟨certsC243, checkedC243⟩ 0 64,
  sliceChecked ⟨certsC244, checkedC244⟩ 0 64,
  sliceChecked ⟨certsC245, checkedC245⟩ 0 64,
  sliceChecked ⟨certsC246, checkedC246⟩ 0 64,
  sliceChecked ⟨certsC247, checkedC247⟩ 0 64,
  sliceChecked ⟨certsC248, checkedC248⟩ 0 64,
  sliceChecked ⟨certsC249, checkedC249⟩ 0 64,
  sliceChecked ⟨certsC250, checkedC250⟩ 0 64,
  sliceChecked ⟨certsC251, checkedC251⟩ 0 64,
  sliceChecked ⟨certsC252, checkedC252⟩ 0 64,
  sliceChecked ⟨certsC253, checkedC253⟩ 0 64,
  sliceChecked ⟨certsC254, checkedC254⟩ 0 64,
  sliceChecked ⟨certsC255, checkedC255⟩ 0 64,
  sliceChecked ⟨certsC256, checkedC256⟩ 0 64,
  sliceChecked ⟨certsC257, checkedC257⟩ 0 64,
  sliceChecked ⟨certsC258, checkedC258⟩ 0 64,
  sliceChecked ⟨certsC259, checkedC259⟩ 0 64,
  sliceChecked ⟨certsC260, checkedC260⟩ 0 64,
  sliceChecked ⟨certsC261, checkedC261⟩ 0 64,
  sliceChecked ⟨certsC262, checkedC262⟩ 0 22
]
theorem coverageE03 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 3)).map (3 :: ·) =
      bucketE03.val.map Certificate.exponents := by decide

#print axioms bucketE03
#print axioms coverageE03
end SchroederCovering.Capped.Lcm.Checker
