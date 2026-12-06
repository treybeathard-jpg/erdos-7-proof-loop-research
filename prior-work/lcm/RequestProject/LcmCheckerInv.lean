module

public import RequestProject.LcmCheckerState

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

structure Models (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (T : ℕ) (s : State) : Prop where
  den_pos : 0 < s.den
  length_low : s.low.length = T + 1
  mean_eq : (s.den : ℝ) * countExpect h δ ps (fun D => (D : ℝ)) = s.mean
  low_eq : ∀ n ≤ T, (s.den : ℝ) * countExpect h δ ps (fun D => if D = n then 1 else 0) = s.low[n]!

theorem initial_models (h : ℕ → ℕ) (δ : ℕ → ℝ) (T : ℕ) : Models h δ [] T (initial T) := by
  constructor
  · norm_num [initial]
  · simp [initial]
  · simp [initial, countExpect]
  · intro n hn
    simp [initial, countExpect, getElem!_pos, show n < T + 1 by omega, eq_comm]

theorem countExpect_zero (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) :
    countExpect h δ ps (fun _ => 0) = 0 := by
  simpa using countExpect_smul h δ ps 0 (fun _ => 1)

theorem mul_indicator (D n a : ℕ) :
    (if D * (1 + a) = n then (1 : ℝ) else 0) =
      if n % (1 + a) = 0 then (if D = n / (1 + a) then 1 else 0) else 0 := by
  by_cases hm : n % (1 + a) = 0
  · rw [if_pos hm]
    have hiff : D * (1 + a) = n ↔ D = n / (1 + a) := by
      constructor
      · intro he
        have hx := congrArg (fun x => x / (1 + a)) he
        simpa using hx
      · rintro rfl
        exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
    simp only [hiff]
  · have hn : D * (1 + a) ≠ n := by
      intro he
      apply hm
      rw [← he, Nat.mul_mod_left]
    simp [hm, hn]

theorem countExpect_mul_indicator (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (n a : ℕ) :
    countExpect h δ ps (fun D => if D * (1 + a) = n then 1 else 0) =
      if n % (1 + a) = 0 then countExpect h δ ps (fun D => if D = n / (1 + a) then 1 else 0) else 0 := by
  simp_rw [mul_indicator]
  split_ifs <;> simp [countExpect_zero]

theorem step_low (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) {p e t T : ℕ} (s : State)
    (hs : Models h δ ps T s) (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) (n : ℕ) (hn : n ≤ T) :
    ((step T p e t s).den : ℝ) * countExpect h δ (p :: ps) (fun D => if D = n then 1 else 0) =
      (step T p e t s).low[n]! := by
  have hnlt : n < T + 1 := by omega
  have hleft := countExpect_integer_cons h δ ps hp he hpe ht hδp
    (fun D => if D = n then 1 else 0)
  change ((s.den * lawDen p e t : ℕ) : ℝ) * _ = _
  rw [Nat.cast_mul, mul_assoc, hleft, mul_sum]
  simp only [step, getElem!_pos, List.length_map, List.length_range, hnlt,
    List.getElem_map, List.getElem_range]
  rw [sum_zipIdx, masses_length, Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  rw [countExpect_mul_indicator]
  by_cases hmod : n % (1 + a) = 0
  · simp only [if_pos hmod, Nat.cast_mul]
    have hsmall : n / (1 + a) ≤ T := (Nat.div_le_self _ _).trans hn
    rw [← hs.low_eq _ hsmall]
    ring
  · simp [hmod]

theorem step_mean (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) {p e t T : ℕ} (s : State)
    (hs : Models h δ ps T s) (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) :
    ((step T p e t s).den : ℝ) * countExpect h δ (p :: ps) (fun D => (D : ℝ)) =
      (step T p e t s).mean := by
  have hleft := countExpect_integer_cons h δ ps hp he hpe ht hδp (fun D => (D : ℝ))
  change ((s.den * lawDen p e t : ℕ) : ℝ) * _ =
    ((s.mean * ((masses p e t).zipIdx.map (fun (w, a) => w * (1 + a))).sum : ℕ) : ℝ)
  rw [Nat.cast_mul, mul_assoc, hleft, mul_sum, Nat.cast_mul,
    sum_zipIdx, masses_length, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro a ha
  have heq : countExpect h δ ps (fun D => ((D * (1 + a) : ℕ) : ℝ)) =
      ((1 + a : ℕ) : ℝ) * countExpect h δ ps (fun D => (D : ℝ)) := by
    simpa [Nat.cast_mul, mul_comm] using
      countExpect_smul h δ ps ((1 + a : ℕ) : ℝ) (fun D => (D : ℝ))
  rw [heq, Nat.cast_mul, ← hs.mean_eq]
  ring

theorem step_models (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) {p e t T : ℕ} (s : State)
    (hs : Models h δ ps T s) (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) :
    Models h δ (p :: ps) T (step T p e t s) := by
  constructor
  · exact Nat.mul_pos hs.den_pos (lawDen_pos ht)
  · simp [step]
  · exact step_mean h δ ps s hs hp he hpe ht hδp
  · exact step_low h δ ps s hs hp he hpe ht hδp

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.Models
#print axioms SchroederCovering.Capped.Lcm.Checker.initial_models
#print axioms SchroederCovering.Capped.Lcm.Checker.countExpect_zero
#print axioms SchroederCovering.Capped.Lcm.Checker.mul_indicator
#print axioms SchroederCovering.Capped.Lcm.Checker.countExpect_mul_indicator
#print axioms SchroederCovering.Capped.Lcm.Checker.step_low
#print axioms SchroederCovering.Capped.Lcm.Checker.step_mean
#print axioms SchroederCovering.Capped.Lcm.Checker.step_models
