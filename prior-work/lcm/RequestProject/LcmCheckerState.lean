module

public import RequestProject.LcmCountLaw

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

theorem zipIdx_as_range {α : Type} [Inhabited α] (l : List α) :
    l.zipIdx = (List.range l.length).map (fun i => (l[i]!, i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hil : i < l.length := by simpa using hi
    simp [getElem!_pos, hil]

theorem sum_zipIdx {α : Type} [Inhabited α] {β : Type} [AddCommMonoid β]
    (l : List α) (f : α × ℕ → β) :
    (l.zipIdx.map f).sum = ∑ i ∈ range l.length, f (l[i]!, i) := by
  rw [zipIdx_as_range, List.map_map]
  simpa only [List.toFinset_range, Function.comp_def] using (List.sum_toFinset (fun i => f (l[i]!, i)) (l := List.range l.length)
    List.nodup_range).symm

theorem masses_length (p e t : ℕ) : (masses p e t).length = e + 1 := by
  simp [masses]

theorem mass_get_real (h : ℕ → ℕ) (δ : ℕ → ℝ) {p e t a : ℕ}
    (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) (ha : a ≤ e) :
    ((masses p e t)[a]! : ℝ) / lawDen p e t = truncHeightMass (capConstC h δ p) p e a := by
  have hm := congrArg (fun l : List ℝ => l[a]!) (masses_real h δ hp he hpe ht hδp)
  simpa [getElem!_pos, masses_length, show a < e + 1 by omega] using hm

theorem countExpect_integer_cons (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) {p e t : ℕ}
    (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) (g : ℕ → ℝ) :
    (lawDen p e t : ℝ) * countExpect h δ (p :: ps) g =
      ∑ a ∈ range (e + 1), ((masses p e t)[a]! : ℝ) *
        countExpect h δ ps (fun D => g (D * (1 + a))) := by
  have hA : (0 : ℝ) < lawDen p e t := by exact_mod_cast lawDen_pos ht
  rw [countExpect, hpe, mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [← mass_get_real h δ hp he hpe ht hδp (by have := mem_range.1 ha; omega)]
  field_simp

theorem hinge_identity (D t : ℕ) :
    max 0 ((D : ℝ) - 1 - t) + (1 + t) = (D : ℝ) + ((1 + t - D : ℕ) : ℝ) := by
  by_cases h : D ≤ 1 + t
  · have h' : (D : ℝ) ≤ 1 + t := by exact_mod_cast h
    rw [Nat.cast_sub h]
    push_cast
    rw [max_eq_left (by linarith)]
    ring
  · have h' : 1 + (t : ℝ) ≤ D := by exact_mod_cast (show 1 + t ≤ D by omega)
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_right (by linarith)]
    ring

theorem correction_identity (D t T : ℕ) (hT : 1 + t ≤ T) :
    ((1 + t - D : ℕ) : ℝ) =
      ∑ n ∈ range (T + 1), ((1 + t - n : ℕ) : ℝ) * (if D = n then 1 else 0) := by
  by_cases hD : D ≤ T
  · rw [sum_eq_single D]
    · simp
    · intro n _ hn
      simp [Ne.symm hn]
    · intro hn
      exact False.elim (hn (mem_range.2 (by omega)))
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    symm
    apply sum_eq_zero
    intro n hn
    have : D ≠ n := by have := mem_range.1 hn; omega
    simp [this]

theorem countExpect_correction (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (t T : ℕ)
    (hT : 1 + t ≤ T) :
    countExpect h δ ps (fun D => ((1 + t - D : ℕ) : ℝ)) =
      ∑ n ∈ range (T + 1), ((1 + t - n : ℕ) : ℝ) *
        countExpect h δ ps (fun D => if D = n then 1 else 0) := by
  have heq : (fun D => ((1 + t - D : ℕ) : ℝ)) =
      (fun D => ∑ n ∈ range (T + 1), ((1 + t - n : ℕ) : ℝ) *
        (if D = n then 1 else 0)) := funext fun D => correction_identity D t T hT
  rw [heq, countExpect_sum]
  apply sum_congr rfl
  intro n _
  exact countExpect_smul h δ ps _ _

theorem countExpect_hinge (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 3 ≤ p) (t T : ℕ) (hT : 1 + t ≤ T) :
    countExpect h δ ps (fun D => max 0 ((D : ℝ) - 1 - t)) + (1 + t) =
      countExpect h δ ps (fun D => (D : ℝ)) +
        ∑ n ∈ range (T + 1), ((1 + t - n : ℕ) : ℝ) *
          countExpect h δ ps (fun D => if D = n then 1 else 0) := by
  have hc : countExpect h δ ps (fun _ => (1 + t : ℝ)) = 1 + t := by
    have hx := countExpect_smul h δ ps (1 + t) (fun _ => 1)
    simpa [countExpect_one h δ hδ ps hp] using hx
  rw [← hc, ← countExpect_add]
  simp_rw [hinge_identity]
  rw [countExpect_add, countExpect_correction h δ ps t T hT]

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.zipIdx_as_range
#print axioms SchroederCovering.Capped.Lcm.Checker.sum_zipIdx
#print axioms SchroederCovering.Capped.Lcm.Checker.masses_length
#print axioms SchroederCovering.Capped.Lcm.Checker.mass_get_real
#print axioms SchroederCovering.Capped.Lcm.Checker.countExpect_integer_cons
#print axioms SchroederCovering.Capped.Lcm.Checker.hinge_identity
#print axioms SchroederCovering.Capped.Lcm.Checker.correction_identity
#print axioms SchroederCovering.Capped.Lcm.Checker.countExpect_correction
#print axioms SchroederCovering.Capped.Lcm.Checker.countExpect_hinge
