module

public import RequestProject.LcmCheckerInv

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

theorem lowCorrection_real (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) {T : ℕ}
    (s : State) (hs : Models h δ ps T s) (t : ℕ) :
    (lowCorrection t s : ℝ) = (s.den : ℝ) * ∑ n ∈ range (T + 1),
      ((1 + t - n : ℕ) : ℝ) * countExpect h δ ps (fun D => if D = n then 1 else 0) := by
  rw [lowCorrection, sum_zipIdx, hs.length_low, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [Nat.cast_mul, ← hs.low_eq n (by have := mem_range.1 hn; omega)]
  ring

theorem hinge_num_real (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 3 ≤ p) {t T : ℕ} (hT : 1 + t ≤ T)
    (s : State) (hs : Models h δ ps T s) :
    ((s.mean + lowCorrection t s - (1 + t) * s.den : ℕ) : ℝ) =
      (s.den : ℝ) * countExpect h δ ps (fun D => max 0 ((D : ℝ) - 1 - t)) := by
  have hhinge := countExpect_hinge h δ hδ ps hp t T hT
  have hnonneg := countExpect_nonneg h δ hδ ps hp
    (fun D => max 0 ((D : ℝ) - 1 - t)) (fun D => le_max_left _ _)
  have hlow := lowCorrection_real h δ ps s hs t
  have hmean := hs.mean_eq
  have hden : (0 : ℝ) < s.den := by exact_mod_cast hs.den_pos
  have heq : (s.mean : ℝ) + lowCorrection t s - (1 + t) * s.den =
      (s.den : ℝ) * countExpect h δ ps (fun D => max 0 ((D : ℝ) - 1 - t)) := by
    nlinarith [hhinge]
  have hsub : (1 + t) * s.den ≤ s.mean + lowCorrection t s := by
    have : (1 + (t : ℝ)) * s.den ≤ (s.mean : ℝ) + lowCorrection t s := by nlinarith
    exact_mod_cast this
  rw [Nat.cast_sub hsub]
  push_cast
  exact heq

theorem stage_den_integer (h : ℕ → ℕ) (δ : ℕ → ℝ) {p e t : ℕ}
    (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) :
    capD h p * (1 - δ p) = (lawDen p e t : ℝ) / dDen p e := by
  have hd := capD_pos h hp (by omega)
  rw [hδp, mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hd)]
  rw [capD_integer h hp he hpe, lawDen_cast ht, sub_div]
  have hdd : (dDen p e : ℝ) ≠ 0 := by exact_mod_cast (dDen_pos hp he).ne'
  field_simp

theorem step_charge (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (ps : List ℕ) (hps : ∀ p ∈ ps, 3 ≤ p) {p e t T : ℕ} (hT : 1 + t ≤ T)
    (s : State) (hs : Models h δ ps T s) (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (ht : t * dDen p e < dNum p e) (hδp : δ p = (t : ℝ) / capD h p) :
    ((step T p e t s).acc : ℝ) / (step T p e t s).den = (s.acc : ℝ) / s.den +
      countExpect h δ ps (fun D => max 0 ((D : ℝ) - 1 - t)) / (capD h p * (1 - δ p)) := by
  have hA : (lawDen p e t : ℝ) ≠ 0 := by exact_mod_cast (lawDen_pos ht).ne'
  have hden : (s.den : ℝ) ≠ 0 := by exact_mod_cast hs.den_pos.ne'
  have hdd : (dDen p e : ℝ) ≠ 0 := by exact_mod_cast (dDen_pos hp he).ne'
  rw [stage_den_integer h δ hp he hpe ht hδp]
  change (((s.acc * lawDen p e t +
    (s.mean + lowCorrection t s - (1 + t) * s.den) * dDen p e : ℕ) : ℝ) /
    ((s.den * lawDen p e t : ℕ) : ℝ)) = _
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    hinge_num_real h δ hδ ps hps hT s hs]
  field_simp
  <;> ring

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.lowCorrection_real
#print axioms SchroederCovering.Capped.Lcm.Checker.hinge_num_real
#print axioms SchroederCovering.Capped.Lcm.Checker.stage_den_integer
#print axioms SchroederCovering.Capped.Lcm.Checker.step_charge
