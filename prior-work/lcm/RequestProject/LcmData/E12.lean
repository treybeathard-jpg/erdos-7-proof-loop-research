module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C455
public import RequestProject.LcmData.C456
public import RequestProject.LcmData.C457
public import RequestProject.LcmData.C458
public import RequestProject.LcmData.C459
public import RequestProject.LcmData.C460
public import RequestProject.LcmData.C461
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE12 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC455, checkedC455⟩ 34 30,
  sliceChecked ⟨certsC456, checkedC456⟩ 0 64,
  sliceChecked ⟨certsC457, checkedC457⟩ 0 64,
  sliceChecked ⟨certsC458, checkedC458⟩ 0 64,
  sliceChecked ⟨certsC459, checkedC459⟩ 0 64,
  sliceChecked ⟨certsC460, checkedC460⟩ 0 64,
  sliceChecked ⟨certsC461, checkedC461⟩ 0 23
]
theorem coverageE12 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 12)).map (12 :: ·) =
      bucketE12.val.map Certificate.exponents := by decide

#print axioms bucketE12
#print axioms coverageE12
end SchroederCovering.Capped.Lcm.Checker
