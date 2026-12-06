module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C447
public import RequestProject.LcmData.C448
public import RequestProject.LcmData.C449
public import RequestProject.LcmData.C450
public import RequestProject.LcmData.C451
public import RequestProject.LcmData.C452
public import RequestProject.LcmData.C453
public import RequestProject.LcmData.C454
public import RequestProject.LcmData.C455
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE11 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC447, checkedC447⟩ 50 14,
  sliceChecked ⟨certsC448, checkedC448⟩ 0 64,
  sliceChecked ⟨certsC449, checkedC449⟩ 0 64,
  sliceChecked ⟨certsC450, checkedC450⟩ 0 64,
  sliceChecked ⟨certsC451, checkedC451⟩ 0 64,
  sliceChecked ⟨certsC452, checkedC452⟩ 0 64,
  sliceChecked ⟨certsC453, checkedC453⟩ 0 64,
  sliceChecked ⟨certsC454, checkedC454⟩ 0 64,
  sliceChecked ⟨certsC455, checkedC455⟩ 0 34
]
theorem coverageE11 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 11)).map (11 :: ·) =
      bucketE11.val.map Certificate.exponents := by decide

#print axioms bucketE11
#print axioms coverageE11
end SchroederCovering.Capped.Lcm.Checker
