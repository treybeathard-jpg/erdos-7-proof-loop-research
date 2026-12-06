module

public import RequestProject.LcmBridge
public import RequestProject.LcmRelabel
public import RequestProject.CappedM3Proof

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

/-- A finite set is the exact odd-prime support of a profile. -/
def IsSupport (h : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ p, p ∈ S ↔ p.Prime ∧ 3 ≤ p ∧ 1 ≤ h p

theorem processed_eq_filter (h : ℕ → ℕ) (S : Finset ℕ) (hS : IsSupport h S) (q : ℕ) :
    capProcessed h q = S.filter (· < q) := by
  ext p
  simp only [capProcessed, mem_filter, mem_range, hS p]
  tauto

theorem processed_image (h h' : ℕ → ℕ) (S T : Finset ℕ)
    (hS : IsSupport h S) (hT : IsSupport h' T) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T) {q : ℕ} (hq : q ∈ S) :
    (capProcessed h q).image r = capProcessed h' (r q) := by
  rw [processed_eq_filter h S hS, processed_eq_filter h' T hT, ← himage]
  ext x
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hpq⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hr hp hq hpq⟩
  · rintro ⟨⟨p, hp, rfl⟩, hpq⟩
    exact ⟨p, ⟨hp, (hr.lt_iff_lt hp hq).1 hpq⟩, rfl⟩

/-- An explicit matching of processed coordinates under a monotone support map. -/
noncomputable def processedEquiv (h h' : ℕ → ℕ) (S T : Finset ℕ)
    (hS : IsSupport h S) (hT : IsSupport h' T) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T) {q : ℕ} (hq : q ∈ S) :
    capProcessed h q ≃ capProcessed h' (r q) := by
  classical
  have him := processed_image h h' S T hS hT r hr himage hq
  let f : capProcessed h q → capProcessed h' (r q) := fun p =>
    ⟨r p, him ▸ mem_image_of_mem r p.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro p p' he
    apply Subtype.ext
    apply hr.injOn
    · exact (hS p).2 (mem_filter.1 p.property).2
    · exact (hS p').2 (mem_filter.1 p'.property).2
    · exact congrArg Subtype.val he
  · intro x
    have hx : (x : ℕ) ∈ (capProcessed h q).image r := by rw [him]; exact x.property
    obtain ⟨p, hp, he⟩ := mem_image.1 hx
    exact ⟨⟨p, hp⟩, Subtype.ext he⟩

theorem processedEquiv_apply (h h' : ℕ → ℕ) (S T : Finset ℕ)
    (hS : IsSupport h S) (hT : IsSupport h' T) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T) {q : ℕ} (hq : q ∈ S)
    (p : capProcessed h q) :
    (processedEquiv h h' S T hS hT r hr himage hq p).val = r p.val := rfl

/-- Lemma A, in finite-support form, for every stage and every truncation. -/
theorem stage_support_le (h h' : ℕ → ℕ) (S T : Finset ℕ)
    (hS : IsSupport h S) (hT : IsSupport h' T) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T)
    (hincrease : ∀ p ∈ S, p ≤ r p) (hcaps : ∀ p ∈ S, h p = h' (r p))
    (δ δ' : ℕ → ℝ) (hδ : ValidSchedule δ) (hδ' : ValidSchedule δ')
    (hsched : ∀ p ∈ S, δ p = δ' (r p)) (H : ℕ) {q : ℕ} (hq : q ∈ S) :
    capStageBound h' δ' H (r q) ≤ capStageBound h δ H q := by
  have hsub : ∀ p ∈ capProcessed h q, p ∈ S := fun p hp => (hS p).2 (mem_filter.1 hp).2
  apply stage_prime_relabel_le h h' δ δ' hδ hδ' H q (r q) r
    (processedEquiv h h' S T hS hT r hr himage hq)
    (processedEquiv_apply h h' S T hS hT r hr himage hq)
    (fun p hp => hincrease p (hsub p hp))
    (fun p hp => hcaps p (hsub p hp))
    (fun p hp => hsched p (hsub p hp))
    ((hS q).1 hq).2.1 (hincrease q hq) (hcaps q hq)
    ((hS q).1 hq).2.2 (hsched q hq)

theorem support_product_le (h h' : ℕ → ℕ) (S T : Finset ℕ) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T)
    (hincrease : ∀ p ∈ S, p ≤ r p) (hcaps : ∀ p ∈ S, h p = h' (r p)) :
    (∏ p ∈ S, p ^ h p) ≤ ∏ p ∈ T, p ^ h' p := by
  rw [← himage, prod_image (fun x hx y hy hxy => hr.injOn hx hy hxy)]
  apply prod_le_prod
  intro p hp
  rw [← hcaps p hp]
  exact Nat.pow_le_pow_left (hincrease p hp) _

/-- A finite total at one sufficiently large height controls every truncated partial sum. -/
theorem partial_sum_le_total (h : ℕ → ℕ) (S : Finset ℕ) (hS : IsSupport h S)
    (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (B : ℕ) (hB : ∀ p ∈ S, h p ≤ B)
    (Q H : ℕ) :
    ∑ q ∈ capStagePrimes h Q, capStageBound h δ H q ≤ ∑ q ∈ S, capStageBound h δ B q := by
  have hsub : capStagePrimes h Q ⊆ S := fun p hp => (hS p).2 (mem_filter.1 hp).2
  calc
    _ ≤ ∑ q ∈ capStagePrimes h Q, capStageBound h δ B q := by
      apply sum_le_sum
      intro q hq
      have hqs := (hS q).1 (hsub hq)
      apply stage_le_stable h δ hδ H B q hqs.2.1 hqs.2.2
      intro p hp
      exact hB p ((hS p).2 (mem_filter.1 hp).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      capStageBound_nonneg h δ hδ B p ((hS p).1 hp).2.1 ((hS p).1 hp).2.2)

theorem target_of_finite_total (h : ℕ → ℕ) (S : Finset ℕ) (hS : IsSupport h S)
    (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (B : ℕ) (hB : ∀ p ∈ S, h p ≤ B)
    (htotal : (∑ q ∈ S, capStageBound h δ B q) < 1) : capTarget h := by
  apply cappedM3_criterion h δ hδ
  exact ⟨_, htotal, partial_sum_le_total h S hS δ hδ B hB⟩

/-- The total comparison in Lemma A. -/
theorem total_support_le (h h' : ℕ → ℕ) (S T : Finset ℕ)
    (hS : IsSupport h S) (hT : IsSupport h' T) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T)
    (hincrease : ∀ p ∈ S, p ≤ r p) (hcaps : ∀ p ∈ S, h p = h' (r p))
    (δ δ' : ℕ → ℝ) (hδ : ValidSchedule δ) (hδ' : ValidSchedule δ')
    (hsched : ∀ p ∈ S, δ p = δ' (r p)) (H : ℕ) :
    (∑ q ∈ T, capStageBound h' δ' H q) ≤ ∑ q ∈ S, capStageBound h δ H q := by
  rw [← himage, sum_image (fun x hx y hy hxy => hr.injOn hx hy hxy)]
  exact sum_le_sum fun q hq =>
    stage_support_le h h' S T hS hT r hr himage hincrease hcaps δ δ' hδ hδ' hsched H hq

/-- Transfer a finite certificate from smaller support primes to larger ones. -/
theorem target_of_relabel_total (h h' : ℕ → ℕ) (S T : Finset ℕ)
    (hS : IsSupport h S) (hT : IsSupport h' T) (r : ℕ → ℕ)
    (hr : StrictMonoOn r S) (himage : S.image r = T)
    (hincrease : ∀ p ∈ S, p ≤ r p) (hcaps : ∀ p ∈ S, h p = h' (r p))
    (δ δ' : ℕ → ℝ) (hδ : ValidSchedule δ) (hδ' : ValidSchedule δ')
    (hsched : ∀ p ∈ S, δ p = δ' (r p))
    (B : ℕ) (hB : ∀ p ∈ S, h p ≤ B)
    (htotal : (∑ q ∈ S, capStageBound h δ B q) < 1) : capTarget h' := by
  apply target_of_finite_total h' T hT δ' hδ' B
  · intro p hp
    rw [← himage] at hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    rw [← hcaps a ha]
    exact hB a ha
  · exact lt_of_le_of_lt
      (total_support_le h h' S T hS hT r hr himage hincrease hcaps δ δ' hδ hδ' hsched B) htotal

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.IsSupport
#print axioms SchroederCovering.Capped.Lcm.processed_eq_filter
#print axioms SchroederCovering.Capped.Lcm.processed_image
#print axioms SchroederCovering.Capped.Lcm.processedEquiv
#print axioms SchroederCovering.Capped.Lcm.processedEquiv_apply
#print axioms SchroederCovering.Capped.Lcm.stage_support_le
#print axioms SchroederCovering.Capped.Lcm.support_product_le
#print axioms SchroederCovering.Capped.Lcm.partial_sum_le_total
#print axioms SchroederCovering.Capped.Lcm.target_of_finite_total
#print axioms SchroederCovering.Capped.Lcm.total_support_le
#print axioms SchroederCovering.Capped.Lcm.target_of_relabel_total
