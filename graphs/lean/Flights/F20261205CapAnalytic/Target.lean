import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Tactic

namespace E7

/-- Analytic tail survivor density `S_p = 1 - (log2 p - 1)/p - 1/(p(p-1))` for `p > 60000`. -/
def tailSurvivor (p : ℕ) : ℚ :=
  1 - ((Nat.log 2 p - 1 : ℕ) : ℚ) / (p : ℚ) - 1 / ((p : ℚ) * ((p : ℚ) - 1))

/-- Analytic tail first-depth cap `c_{p,1} = (1/p) / (S_p * (1 - 89/200))` for `p > 60000`. -/
def tailC1 (p : ℕ) : ℚ :=
  (1 / (p : ℚ)) / (tailSurvivor p * (1 - 89 / 200))

def survivorTailLB : ℚ := 1 - 1 / 100 - 1 / (60000 * 59999)
def gammaTailUB : ℚ := 1 / (survivorTailLB * (1 - 89 / 200))
def tailC1UB : ℚ := gammaTailUB / 60000

/-- Product cap `∏_{(p,e) ∈ factors} c1(p) / p^(e - 1)` for a prime-power factorization list. -/
def factorProductCap (c1 : ℕ → ℚ) : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (p, e) :: rest => (c1 p / (p : ℚ) ^ (e - 1)) * factorProductCap c1 rest

/-- Admissible mixed-cofactor factorization: `≥ 2` pairwise distinct primes `p ≥ 5`, exponents `e ≥ 1`. -/
def ValidMixedFactorization (factors : List (ℕ × ℕ)) : Prop :=
  2 ≤ factors.length ∧
  (∀ pe ∈ factors, Nat.Prime pe.1 ∧ 5 ≤ pe.1 ∧ 1 ≤ pe.2) ∧
  factors.Pairwise (fun a b => a.1 ≠ b.1)

/-! ## Compiled local fixtures -/

theorem fixture_valid_mixed_35 : ValidMixedFactorization [(5, 1), (7, 1)] := by
  refine ⟨by decide, ?_, by decide⟩
  intro pe hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl
  · exact ⟨by norm_num, by decide, by decide⟩
  · exact ⟨by norm_num, by decide, by decide⟩

theorem fixture_invalid_prime_power : ¬ ValidMixedFactorization [(5, 2)] := by
  intro h
  have hlen := h.1
  simp at hlen

theorem fixture_invalid_dup_prime : ¬ ValidMixedFactorization [(5, 1), (5, 2)] := by
  intro h
  have hp := h.2.2
  simp at hp

theorem fixture_tail_base :
    100 * 15 ≤ 2 ^ 15 ∧ gammaTailUB < 3 ∧ tailC1UB < 45 / 352 := by
  norm_num [gammaTailUB, survivorTailLB, tailC1UB]

end E7
