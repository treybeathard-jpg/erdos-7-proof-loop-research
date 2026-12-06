module

public import RequestProject.LcmCheckerIndexed

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

def certData (c : Certificate) : List ((ℕ × ℕ) × ℕ) := (primes.zip c.exponents).zip c.thresholds
def certHeight (c : Certificate) : ℕ := c.exponents.foldl max 0
def certCutoff (c : Certificate) : ℕ := c.thresholds.foldl max 0 + 1

theorem le_max_fold (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem mem_le_max_fold (l : List ℕ) {n : ℕ} (hn : n ∈ l) (a : ℕ) : n ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hn
  | cons x xs ih =>
    rcases List.mem_cons.1 hn with rfl | hn
    · exact (le_max_right a n).trans (le_max_fold xs (max a n))
    · exact ih hn (max a x)

theorem primes_ordered : primes.Pairwise (· < ·) := by decide
theorem primes_good : ∀ p ∈ primes, p.Prime ∧ 3 ≤ p := by decide

theorem check_spec (c : Certificate) (hc : check c = true) :
    c.exponents.length ≤ primes.length ∧ c.exponents.length = c.thresholds.length ∧
    (∀ e ∈ c.exponents, 1 ≤ e) ∧
    (∀ row ∈ certData c, row.2 * dDen row.1.1 row.1.2 < dNum row.1.1 row.1.2) ∧
    0 < (run (certCutoff c) (certData c) (initial (certCutoff c))).den ∧
    (run (certCutoff c) (certData c) (initial (certCutoff c))).acc <
      (run (certCutoff c) (certData c) (initial (certCutoff c))).den := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hlen, htlen⟩, he⟩, ht⟩, _⟩, hstate⟩, _⟩
  exact ⟨hlen, htlen, he, ht, hstate⟩

theorem certData_ofFn (c : Certificate) (hlen : c.exponents.length ≤ primes.length)
    (htlen : c.exponents.length = c.thresholds.length) :
    certData c = List.ofFn (fun i : Fin c.exponents.length =>
      ((primes[i.val]!, c.exponents[i.val]), c.thresholds[i.val]!)) := by
  apply List.ext_getElem
  · simp [certData, htlen, Nat.min_eq_right (show c.thresholds.length ≤ primes.length by omega)]
  · intro i hi hi'
    have hiE : i < c.exponents.length := by simpa using hi'
    have hiP : i < primes.length := lt_of_lt_of_le hiE hlen
    have hiT : i < c.thresholds.length := by omega
    simp [certData, List.getElem_ofFn, getElem!_pos, hiP, hiT]

/-- Every successful Boolean certificate has a valid schedule and a true accepted
finite total below one. The supplied rational total is not a premise of this theorem. -/
theorem checked_certificate_sound (c : Certificate) (hc : check c = true) :
    ∃ d : Fin c.exponents.length → ℝ, (∀ i, 0 ≤ d i ∧ d i < 1) ∧
      (∑ i : Fin c.exponents.length,
        capStageBound (indexed (fun j : Fin c.exponents.length => primes[j.val]!)
            (fun j => c.exponents[j.val]))
          (indexed (fun j : Fin c.exponents.length => primes[j.val]!) d)
          (certHeight c) primes[i.val]!) < 1 := by
  classical
  obtain ⟨hlen, htlen, he, ht, hden, hlt⟩ := check_spec c hc
  let p : Fin c.exponents.length → ℕ := fun i => primes[i.val]!
  let e : Fin c.exponents.length → ℕ := fun i => c.exponents[i.val]
  let t : Fin c.exponents.length → ℕ := fun i => c.thresholds[i.val]!
  have hiP : ∀ i : Fin c.exponents.length, i.val < primes.length := fun i => lt_of_lt_of_le i.isLt hlen
  have hiT : ∀ i : Fin c.exponents.length, i.val < c.thresholds.length := fun i => by omega
  have hp : StrictMono p := by
    intro i j hij
    have hx := List.pairwise_iff_getElem.1 primes_ordered i.val j.val (hiP i) (hiP j) hij
    simpa [p, getElem!_pos, hiP] using hx
  have hgood : ∀ i, (p i).Prime ∧ 3 ≤ p i := by
    intro i
    apply primes_good
    simpa [p, getElem!_pos, hiP] using List.getElem_mem (hiP i)
  have hdata : certData c = List.ofFn (fun i => ((p i, e i), t i)) := certData_ofFn c hlen htlen
  have ht' : ∀ i, t i * dDen (p i) (e i) < dNum (p i) (e i) := by
    intro i
    apply ht ((p i, e i), t i)
    rw [hdata]
    exact List.mem_ofFn.2 ⟨i, rfl⟩
  have he' : ∀ i, 1 ≤ e i := fun i => he _ (List.getElem_mem i.isLt)
  have hH : ∀ i, e i ≤ certHeight c := fun i => mem_le_max_fold c.exponents (List.getElem_mem i.isLt) 0
  have hT : ∀ i, 1 + t i ≤ certCutoff c := by
    intro i
    have htmem : t i ∈ c.thresholds := by
      simpa [t, getElem!_pos, hiT] using List.getElem_mem (hiT i)
    have hx := mem_le_max_fold c.thresholds htmem 0
    unfold certCutoff
    omega
  rw [hdata] at hden hlt
  exact indexed_certificate_sound p hp (fun i => (hgood i).1) (fun i => (hgood i).2)
    e t he' ht' (certHeight c) (certCutoff c) hH hT hden hlt

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.certData
#print axioms SchroederCovering.Capped.Lcm.Checker.certHeight
#print axioms SchroederCovering.Capped.Lcm.Checker.certCutoff
#print axioms SchroederCovering.Capped.Lcm.Checker.le_max_fold
#print axioms SchroederCovering.Capped.Lcm.Checker.mem_le_max_fold
#print axioms SchroederCovering.Capped.Lcm.Checker.primes_ordered
#print axioms SchroederCovering.Capped.Lcm.Checker.primes_good
#print axioms SchroederCovering.Capped.Lcm.Checker.check_spec
#print axioms SchroederCovering.Capped.Lcm.Checker.certData_ofFn
#print axioms SchroederCovering.Capped.Lcm.Checker.checked_certificate_sound
