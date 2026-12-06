module

public import RequestProject.LcmCertificateSound
public import RequestProject.LcmAssembly

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset Checker

theorem checked_consecutive {k : ℕ} (hk : k ≤ 12) (e : Fin k → ℕ)
    (c : Certificate) (hc : check c = true) (hce : c.exponents = List.ofFn e) :
    ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i ∧ d i < 1) ∧
      ∃ B : ℕ, (∀ i, e i ≤ B) ∧
        (∑ i : Fin k, capStageBound (indexed (fun j : Fin k => oddPrime j) e)
          (indexed (fun j : Fin k => oddPrime j) d) B (oddPrime i)) < 1 := by
  obtain ⟨hlen, htlen, he, ht, hden, hlt⟩ := check_spec c hc
  have htlength : k = c.thresholds.length := by simpa [hce] using htlen
  let p : Fin k → ℕ := fun i => oddPrime i
  let t : Fin k → ℕ := fun i => c.thresholds[i.val]!
  have hiT : ∀ i : Fin k, i.val < c.thresholds.length := fun i => by omega
  have hdata : certData c = List.ofFn (fun i : Fin k => ((p i, e i), t i)) := by
    unfold certData
    rw [hce, zip_primes_ofFn hk]
    apply List.ext_getElem
    · simp [htlength]
    · intro i hi hi'
      have hik : i < k := by simpa using hi'
      have hit : i < c.thresholds.length := by omega
      simp [List.getElem_ofFn, p, t, getElem!_pos, hit]
  have he' : ∀ i, 1 ≤ e i := by
    intro i
    apply he
    rw [hce]
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have ht' : ∀ i, t i * dDen (p i) (e i) < dNum (p i) (e i) := by
    intro i
    apply ht ((p i, e i), t i)
    rw [hdata]
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have hH : ∀ i, e i ≤ certHeight c := by
    intro i
    apply mem_le_max_fold c.exponents
    rw [hce]
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have hT : ∀ i, 1 + t i ≤ certCutoff c := by
    intro i
    have htmem : t i ∈ c.thresholds := by
      simpa [t, getElem!_pos, hiT] using List.getElem_mem (hiT i)
    have hx := mem_le_max_fold c.thresholds htmem 0
    unfold certCutoff
    omega
  rw [hdata] at hden hlt
  obtain ⟨d, hd, htotal⟩ := indexed_certificate_sound p
    (fun _ _ hij => oddPrime_strictMono hij) (fun i => oddPrime_prime i)
    (fun i => oddPrime_ge_three i) e t he' ht' (certHeight c) (certCutoff c) hH hT hden hlt
  exact ⟨d, hd, certHeight c, hH, htotal⟩

/-- Kernel-checked enumeration equality and Boolean checks supply all finite certificates. -/
theorem consecutiveCertificates_of_enumeration (cs : List Certificate)
    (hchecked : cs.all check = true)
    (hcoverage : enumerate 29 primes (bound - 1) = [] :: cs.map Certificate.exponents) :
    ConsecutiveCertificates := by
  intro k e he hv
  by_cases hk0 : k = 0
  · subst k
    refine ⟨(fun _ => 0), ?_, 0, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · simp
  · have hmem := consecutive_in_enumeration e he hv
    rw [hcoverage] at hmem
    rcases List.mem_cons.1 hmem with hempty | hmem
    · have hx := congrArg List.length hempty
      simp only [List.length_ofFn, List.length_nil] at hx
      exact False.elim (hk0 hx)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.1 hmem
      exact checked_consecutive (consecutive_length_le e he hv) e c
        (List.all_eq_true.1 hchecked c hc) hce

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.checked_consecutive
#print axioms SchroederCovering.Capped.Lcm.consecutiveCertificates_of_enumeration
