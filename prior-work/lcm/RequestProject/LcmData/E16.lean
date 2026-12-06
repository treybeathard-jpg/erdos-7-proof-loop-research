module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C471
public import RequestProject.LcmData.C472
public import RequestProject.LcmData.C473
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE16 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC471, checkedC471⟩ 32 32,
  sliceChecked ⟨certsC472, checkedC472⟩ 0 64,
  sliceChecked ⟨certsC473, checkedC473⟩ 0 20
]
theorem coverageE16 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 16)).map (16 :: ·) =
      bucketE16.val.map Certificate.exponents := by decide

#print axioms bucketE16
#print axioms coverageE16
end SchroederCovering.Capped.Lcm.Checker
