module

public import RequestProject.M5S7.T1.Run
public import RequestProject.M5S7.ConstsT1
public import RequestProject.M5Seed

/-!
# `M5Close .T1` from the kernel-checked Stage 7 T1 run (`B = 600000`, `ℓ = 12`, `πB = 0`)

Applies the proved accepted interface `m5CloseOfRunGen_holds`; every premise is discharged here
(the no-9 seed invariant `seedT1_inv`, threshold `0` at 5, the kernel-checked run, ranges,
`12 < log 600000`, and the exact closing inequality against `tailMultiplier 600000 12 0`).
-/

@[expose] public section

namespace SchroederCovering.M5.S7T1

open SchroederCovering.M5

lemma sF_acc : sF.acc = 9954113797305371758003535256260545040592 := rfl
lemma sF_M3 : sF.M3 = 63939963031843404118029005068324200667893755464661 := rfl

theorem m5Close_T1 : M5Close .T1 := by
  refine m5CloseOfRunGen_holds .T1 blocks seedT1 sF 600000 12
    (fun δ H hδ h3 _ hH => seedT1_inv δ hδ h3 (le_trans (by norm_num [Hnum]) hH)) T5 run
    (by norm_num) (by norm_num [Bnd]) (by norm_num) twelve_lt_log_600000 ?_
  refine close_of_le _ _ tailMultiplier_T1_le ?_
  rw [sF_acc, sF_M3]
  norm_num [S]

end SchroederCovering.M5.S7T1
