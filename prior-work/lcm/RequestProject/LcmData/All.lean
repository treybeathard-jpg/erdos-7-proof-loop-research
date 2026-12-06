module
public import RequestProject.LcmData.E01
public import RequestProject.LcmData.E02
public import RequestProject.LcmData.E03
public import RequestProject.LcmData.E04
public import RequestProject.LcmData.E05
public import RequestProject.LcmData.E06
public import RequestProject.LcmData.E07
public import RequestProject.LcmData.E08
public import RequestProject.LcmData.E09
public import RequestProject.LcmData.E10
public import RequestProject.LcmData.E11
public import RequestProject.LcmData.E12
public import RequestProject.LcmData.E13
public import RequestProject.LcmData.E14
public import RequestProject.LcmData.E15
public import RequestProject.LcmData.E16
public import RequestProject.LcmData.E17
public import RequestProject.LcmData.E18
public import RequestProject.LcmData.E19
public import RequestProject.LcmData.E20
public import RequestProject.LcmData.E21
public import RequestProject.LcmData.E22
public import RequestProject.LcmData.E23
public import RequestProject.LcmData.E24
public import RequestProject.LcmData.E25
public import RequestProject.LcmData.E26
public import RequestProject.LcmData.E27
public import RequestProject.LcmData.E28
public import RequestProject.LcmData.E29
public import RequestProject.LcmData.Count
public import RequestProject.LcmData.ListAssembly
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def coverageBucket : ℕ → {cs : List Certificate // cs.all check = true}
  | 1 => bucketE01
  | 2 => bucketE02
  | 3 => bucketE03
  | 4 => bucketE04
  | 5 => bucketE05
  | 6 => bucketE06
  | 7 => bucketE07
  | 8 => bucketE08
  | 9 => bucketE09
  | 10 => bucketE10
  | 11 => bucketE11
  | 12 => bucketE12
  | 13 => bucketE13
  | 14 => bucketE14
  | 15 => bucketE15
  | 16 => bucketE16
  | 17 => bucketE17
  | 18 => bucketE18
  | 19 => bucketE19
  | 20 => bucketE20
  | 21 => bucketE21
  | 22 => bucketE22
  | 23 => bucketE23
  | 24 => bucketE24
  | 25 => bucketE25
  | 26 => bucketE26
  | 27 => bucketE27
  | 28 => bucketE28
  | 29 => bucketE29
  | _ => ⟨[], rfl⟩

def coveredCerts : List Certificate :=
  (joinChecked ((List.range 29).map (fun a => coverageBucket (a + 1)))).val

theorem coveredCerts_checked : coveredCerts.all check = true :=
  (joinChecked ((List.range 29).map (fun a => coverageBucket (a + 1)))).property

theorem coveredCerts_coverage :
    enumerate 29 primes (bound - 1) = [] :: coveredCerts.map Certificate.exponents := by
  let v := fun e => (enumerate 29 primes.tail ((bound - 1) / 3 ^ e)).map (e :: ·)
  have hbranches : (List.range 29).flatMap (fun a => v (a + 1)) =
      (List.range 29).flatMap (fun a => (coverageBucket (a + 1)).val.map Certificate.exponents) := by
    apply List.flatMap_congr
    intro a ha
    have ha' : a < 29 := List.mem_range.1 ha
    interval_cases a
    · exact coverageE01
    · exact coverageE02
    · exact coverageE03
    · exact coverageE04
    · exact coverageE05
    · exact coverageE06
    · exact coverageE07
    · exact coverageE08
    · exact coverageE09
    · exact coverageE10
    · exact coverageE11
    · exact coverageE12
    · exact coverageE13
    · exact coverageE14
    · exact coverageE15
    · exact coverageE16
    · exact coverageE17
    · exact coverageE18
    · exact coverageE19
    · exact coverageE20
    · exact coverageE21
    · exact coverageE22
    · exact coverageE23
    · exact coverageE24
    · exact coverageE25
    · exact coverageE26
    · exact coverageE27
    · exact coverageE28
    · exact coverageE29
  exact congrArg (List.cons []) ((flatMap_bound_cases v).trans
    (hbranches.trans (joinChecked_map (List.range 29)
      (fun a => coverageBucket (a + 1)) Certificate.exponents).symm))

#print axioms coverageBucket
#print axioms coveredCerts
#print axioms coveredCerts_checked
#print axioms coveredCerts_coverage
end SchroederCovering.Capped.Lcm.Checker
