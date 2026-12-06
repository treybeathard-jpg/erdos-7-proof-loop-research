module

public import RequestProject.LcmConsecutive
public import RequestProject.LcmEnumeration

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

theorem oddPrime_of_count (i p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = i + 1) :
    oddPrime i = p := by
  rw [oddPrime, ← hc, Nat.nth_count hp]

theorem oddPrime_table13 (i : Fin 13) :
    oddPrime i = (![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : Fin 13 → ℕ) i := by
  fin_cases i <;> apply oddPrime_of_count <;> decide

theorem primes_initial (i : Fin 12) : Checker.primes[i.val]! = oddPrime i := by
  have hx := oddPrime_table13 (Fin.castLE (by decide : 12 ≤ 13) i)
  fin_cases i <;> simpa [Checker.primes] using hx.symm

theorem oddPrime_product13 : (∏ i : Fin 13, oddPrime i) = 6541380665835015 := by
  simp_rw [oddPrime_table13]
  norm_num [Fin.prod_univ_succ]

theorem consecutive_length_le {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (hv : (∏ i : Fin k, oddPrime i ^ e i) < Checker.bound) : k ≤ 12 := by
  by_contra hk
  have hk13 : 13 ≤ k := by omega
  let emb : Fin 13 ↪ Fin k := ⟨Fin.castLE hk13, Fin.castLE_injective hk13⟩
  have hsmall : (∏ i : Fin 13, oddPrime i) ≤ ∏ i : Fin 13, oddPrime (emb i) ^ e (emb i) := by
    apply prod_le_prod
    intro i _
    change oddPrime i ≤ oddPrime i ^ e (emb i)
    have hbase : 1 ≤ oddPrime i := by have := oddPrime_ge_three i; omega
    simpa using Nat.pow_le_pow_right hbase (he (emb i))
  have hlarge : (∏ i : Fin 13, oddPrime (emb i) ^ e (emb i)) ≤ ∏ i : Fin k, oddPrime i ^ e i := by
    rw [← Finset.prod_map univ emb (fun i : Fin k => oddPrime i ^ e i)]
    apply prod_le_prod_of_subset_of_one_le (subset_univ _)
    intro i _ _
    exact one_le_pow₀ (by have := oddPrime_ge_three i; omega)
  rw [oddPrime_product13] at hsmall
  have hB : Checker.bound < 6541380665835015 := by decide
  omega

theorem zip_primes_ofFn {k : ℕ} (hk : k ≤ 12) (e : Fin k → ℕ) :
    Checker.primes.zip (List.ofFn e) =
      List.ofFn (fun i : Fin k => (oddPrime i, e i)) := by
  have hlen : Checker.primes.length = 12 := rfl
  apply List.ext_getElem
  · simp [hlen, Nat.min_eq_right hk]
  · intro i hi hi'
    have hik : i < k := by simpa using hi'
    have hi12 : i < 12 := lt_of_lt_of_le hik hk
    have hx := primes_initial ⟨i, hi12⟩
    simpa [getElem!_pos, hlen, hi12] using congrArg (fun p => (p, e ⟨i, hik⟩)) hx

theorem gridValue_ofFn {k : ℕ} (hk : k ≤ 12) (e : Fin k → ℕ) :
    Checker.gridValue Checker.primes (List.ofFn e) = ∏ i : Fin k, oddPrime i ^ e i := by
  rw [Checker.gridValue, zip_primes_ofFn hk]
  simp [List.map_ofFn, List.prod_ofFn]

theorem consecutive_exponent_le {k : ℕ} (e : Fin k → ℕ)
    (hv : (∏ i : Fin k, oddPrime i ^ e i) < Checker.bound) (i : Fin k) : e i ≤ 29 := by
  have hp : oddPrime i ^ e i ≤ ∏ j : Fin k, oddPrime j ^ e j :=
    single_le_prod (f := fun j : Fin k => oddPrime j ^ e j)
      (fun j _ => one_le_pow₀ (by have := oddPrime_ge_three j; omega)) (mem_univ i)
  have hx := Checker.exponent_lt_thirty (oddPrime_ge_three i) (lt_of_le_of_lt hp hv)
  omega

/-- Every consecutive grid below the bound occurs in the finite enumerator. -/
theorem consecutive_in_enumeration {k : ℕ} (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (hv : (∏ i : Fin k, oddPrime i ^ e i) < Checker.bound) :
    List.ofFn e ∈ Checker.enumerate 29 Checker.primes (Checker.bound - 1) := by
  have hk := consecutive_length_le e he hv
  apply Checker.enumerate_complete
  · intro p hp
    have hx : ∀ p ∈ Checker.primes, 1 ≤ p := by decide
    exact hx p hp
  · simpa [Checker.primes] using hk
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact ⟨he i, consecutive_exponent_le e hv i⟩
  · rw [gridValue_ofFn hk]
    omega

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.oddPrime_of_count
#print axioms SchroederCovering.Capped.Lcm.oddPrime_table13
#print axioms SchroederCovering.Capped.Lcm.primes_initial
#print axioms SchroederCovering.Capped.Lcm.oddPrime_product13
#print axioms SchroederCovering.Capped.Lcm.consecutive_length_le
#print axioms SchroederCovering.Capped.Lcm.zip_primes_ofFn
#print axioms SchroederCovering.Capped.Lcm.gridValue_ofFn
#print axioms SchroederCovering.Capped.Lcm.consecutive_exponent_le
#print axioms SchroederCovering.Capped.Lcm.consecutive_in_enumeration
