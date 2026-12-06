module

public import RequestProject.LcmChecker

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker

def gridValue (ps es : List ℕ) : ℕ := ((ps.zip es).map (fun (p, e) => p ^ e)).prod

/-- Enumerate every positive exponent prefix, with each exponent at most `E`. -/
def enumerate (E : ℕ) : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | p :: ps, budget => [] :: ((List.range E).flatMap fun a =>
      if p ^ (a + 1) ≤ budget then
        (enumerate E ps (budget / p ^ (a + 1))).map ((a + 1) :: ·)
      else [])

theorem gridValue_pos (ps es : List ℕ) (hp : ∀ p ∈ ps, 1 ≤ p) : 0 < gridValue ps es := by
  induction ps generalizing es with
  | nil => simp [gridValue]
  | cons p ps ih =>
    cases es with
    | nil => simp [gridValue]
    | cons e es =>
      have hp0 : 0 < p := hp p (by simp)
      have htail := ih es (fun q hq => hp q (by simp [hq]))
      simpa [gridValue] using Nat.mul_pos (Nat.pow_pos hp0) htail

/-- Completeness is mathematical, independent of the generated certificate file. -/
theorem enumerate_complete (E : ℕ) (ps es : List ℕ) (budget : ℕ)
    (hp : ∀ p ∈ ps, 1 ≤ p) (hlen : es.length ≤ ps.length)
    (he : ∀ e ∈ es, 1 ≤ e ∧ e ≤ E) (hv : gridValue ps es ≤ budget) :
    es ∈ enumerate E ps budget := by
  induction ps generalizing es budget with
  | nil =>
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hes
    simp [enumerate]
  | cons p ps ih =>
    cases es with
    | nil => simp [enumerate]
    | cons e es =>
      obtain ⟨he0, heE⟩ := he e (by simp)
      have hps : ∀ q ∈ ps, 1 ≤ q := fun q hq => hp q (by simp [hq])
      have hp0 : 0 < p := hp p (by simp)
      have hprod : p ^ e * gridValue ps es ≤ budget := by simpa [gridValue] using hv
      have hpow : p ^ e ≤ budget :=
        le_trans (Nat.le_mul_of_pos_right _ (gridValue_pos ps es hps)) hprod
      have hbudget : gridValue ps es ≤ budget / p ^ e :=
        (Nat.le_div_iff_mul_le (Nat.pow_pos hp0)).2 (by simpa [Nat.mul_comm] using hprod)
      have hmem := ih es (budget / p ^ e) hps (by simpa using hlen)
        (fun a ha => he a (by simp [ha])) hbudget
      simp only [enumerate, List.mem_cons, List.mem_flatMap]
      right
      refine ⟨e - 1, List.mem_range.2 (by omega), ?_⟩
      rw [show e - 1 + 1 = e by omega, if_pos hpow]
      exact List.mem_map.2 ⟨es, hmem, rfl⟩

theorem exponent_lt_thirty {p e : ℕ} (hp : 3 ≤ p) (hpow : p ^ e < bound) : e < 30 := by
  by_contra h
  have h1 : 3 ^ 30 ≤ p ^ 30 := Nat.pow_le_pow_left hp _
  have h2 : p ^ 30 ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : bound ≤ 3 ^ 30 := by decide
  omega

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.gridValue
#print axioms SchroederCovering.Capped.Lcm.Checker.enumerate
#print axioms SchroederCovering.Capped.Lcm.Checker.gridValue_pos
#print axioms SchroederCovering.Capped.Lcm.Checker.enumerate_complete
#print axioms SchroederCovering.Capped.Lcm.Checker.exponent_lt_thirty
