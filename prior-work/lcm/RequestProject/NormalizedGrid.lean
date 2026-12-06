module

public import RequestProject.FinalLcm

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset M1

/-- An odd, distinct-modulus family whose consecutive-prime product is below the
certified bound cannot cover. The actual lcm may exceed that bound. -/
theorem not_covers_of_consecutive_product_lt (F : CongruenceFamily)
    (hgt : F.ModuliGtOne) (hdistinct : F.DistinctModuli) (hodd : F.OddModuli)
    (hsmall : (∏ i : Fin (numCoords F), oddPrime i ^ coordExp F i) < Checker.bound) :
    ¬ F.Covers := by
  let k := numCoords F
  let p := coordPrime F
  let e := coordExp F
  have hp : StrictMono p := coordPrime_strictMono F
  have hprime : ∀ i, (p i).Prime := coordPrime_prime F
  have hp3 : ∀ i, 3 ≤ p i := three_le_coordPrime F hodd
  have he : ∀ i, 1 ≤ e i := coordExp_pos F
  have hcert : ConsecutiveCertificates :=
    consecutiveCertificates_of_enumeration Checker.coveredCerts
      Checker.coveredCerts_checked Checker.coveredCerts_coverage
  obtain ⟨d, hd, B, hB, htotal⟩ := hcert k e he hsmall
  have htotal' : (∑ i : Fin k, capStageBound (indexed p e) (indexed p d) B (p i)) < 1 := by
    apply lt_of_le_of_lt _ htotal
    exact sum_le_sum fun i _ => consecutive_stage_le p hp hprime hp3 e he d hd B i
  let S := univ.image p
  have hS : IsSupport (indexed p e) S := indexed_support p hp.injective hprime hp3 e he
  have htotalS : (∑ q ∈ S, capStageBound (indexed p e) (indexed p d) B q) < 1 := by
    rw [show S = univ.image p from rfl, sum_image (fun i _ j _ hij => hp.injective hij)]
    exact htotal'
  have hcapB : ∀ q ∈ S, indexed p e q ≤ B := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.1 hq
    rw [indexed_apply p hp.injective]
    exact hB i
  have htarget := target_of_finite_total (indexed p e) S hS (indexed p d)
    (indexed_valid p hp.injective d hd) B hcapB htotalS
  exact htarget F ⟨hgt, hdistinct, hodd⟩ (lcm_cap_restriction F hgt)

#check not_covers_of_consecutive_product_lt
#print axioms not_covers_of_consecutive_product_lt

end SchroederCovering.Capped.Lcm
