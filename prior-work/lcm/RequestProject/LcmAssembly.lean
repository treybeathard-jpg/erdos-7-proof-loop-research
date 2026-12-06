module

public import RequestProject.LcmStatement
public import RequestProject.LcmBounds

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset M1

def ConsecutiveCertificates : Prop :=
  ∀ (k : ℕ) (e : Fin k → ℕ), (∀ i, 1 ≤ e i) →
    (∏ i : Fin k, oddPrime i ^ e i) < Checker.bound →
    ∃ (d : Fin k → ℝ), (∀ i, 0 ≤ d i ∧ d i < 1) ∧
      ∃ B : ℕ, (∀ i, e i ≤ B) ∧
        (∑ i : Fin k, capStageBound (indexed (fun j : Fin k => oddPrime j) e)
          (indexed (fun j : Fin k => oddPrime j) d) B (oddPrime i)) < 1

theorem indexed_coord_factorization (F : CongruenceFamily) :
    indexed (coordPrime F) (coordExp F) = (lcmModuli F).factorization := by
  funext p
  by_cases hp : ∃ i, coordPrime F i = p
  · obtain ⟨i, rfl⟩ := hp
    rw [indexed_apply _ (coordPrime_injective F)]
    rfl
  · rw [indexed_zero _ _ p hp]
    symm
    apply Finsupp.notMem_support_iff.1
    intro hs
    exact hp (exists_coord_of_mem F hs)

theorem coord_product (F : CongruenceFamily) (hgt : F.ModuliGtOne) :
    (∏ i : Fin (numCoords F), coordPrime F i ^ coordExp F i) = lcmModuli F := by
  have hp : (univ.image (coordPrime F)) = (lcmModuli F).primeFactors :=
    Finset.image_orderEmbOfFin_univ _ rfl
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (lcm_ne_zero_of_gtOne F hgt)]
  rw [← hp,
    prod_image (fun i _ j _ hij => coordPrime_injective F hij)]
  rfl

theorem lcm_cap_restriction (F : CongruenceFamily) (hgt : F.ModuliGtOne) :
    CapRestriction (indexed (coordPrime F) (coordExp F)) F := by
  rw [indexed_coord_factorization]
  intro i p _
  have hi : F.m i ≠ 0 := by have := hgt i; omega
  exact (Nat.factorization_le_iff_dvd hi (lcm_ne_zero_of_gtOne F hgt)).2 (m_dvd_lcm F i) p

theorem oddCoverLcm_of_certificates (hcert : ConsecutiveCertificates) : oddCoverLcmStatement := by
  intro F hgt hdistinct hodd hcover
  by_contra hbound
  have hsmall : lcmModuli F < Checker.bound := by
    change (univ : Finset (Fin F.size)).lcm F.m < 168131152814625
    omega
  let k := numCoords F
  let p := coordPrime F
  let e := coordExp F
  have hp : StrictMono p := coordPrime_strictMono F
  have hprime : ∀ i, (p i).Prime := coordPrime_prime F
  have hp3 : ∀ i, 3 ≤ p i := three_le_coordPrime F hodd
  have he : ∀ i, 1 ≤ e i := coordExp_pos F
  have hcons : (∏ i : Fin k, oddPrime i ^ e i) < Checker.bound := by
    apply lt_of_le_of_lt (consecutive_product_le p hp hprime hp3 e)
    simpa [p, e, k, coord_product F hgt] using hsmall
  obtain ⟨d, hd, B, hB, htotal⟩ := hcert k e he hcons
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
  exact htarget F ⟨hgt, hdistinct, hodd⟩ (lcm_cap_restriction F hgt) hcover

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.ConsecutiveCertificates
#print axioms SchroederCovering.Capped.Lcm.indexed_coord_factorization
#print axioms SchroederCovering.Capped.Lcm.coord_product
#print axioms SchroederCovering.Capped.Lcm.lcm_cap_restriction
#print axioms SchroederCovering.Capped.Lcm.oddCoverLcm_of_certificates
