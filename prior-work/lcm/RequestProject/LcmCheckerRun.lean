module

public import RequestProject.LcmCheckerCharge

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

def Compatible (h : ℕ → ℕ) (δ : ℕ → ℝ) (H T : ℕ) :
    List ℕ → List ((ℕ × ℕ) × ℕ) → Prop
  | _, [] => True
  | ps, ((p, e), t) :: xs =>
      3 ≤ p ∧ 1 ≤ e ∧ h p = e ∧ t * dDen p e < dNum p e ∧
      δ p = (t : ℝ) / capD h p ∧ 1 + t ≤ T ∧
      ps.toFinset = capProcessed h p ∧ (∀ q ∈ ps, h q ≤ H) ∧
      Compatible h δ H T (p :: ps) xs

theorem stage_eq_countExpect (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (hn : ps.Nodup)
    (H p e t : ℕ) (hp : 3 ≤ p) (he : 1 ≤ e) (hpe : h p = e)
    (hδp : δ p = (t : ℝ) / capD h p) (hps : ps.toFinset = capProcessed h p)
    (hH : ∀ q ∈ ps, h q ≤ H) :
    capStageBound h δ H p =
      countExpect h δ ps (fun D => max 0 ((D : ℝ) - 1 - t)) / (capD h p * (1 - δ p)) := by
  have hd := capD_pos h hp (by omega)
  have hdt : δ p * capD h p = t := by rw [hδp, div_mul_cancel₀ _ hd.ne']
  unfold capStageBound
  rw [hdt, capHeightExpect_eq_countExpect h δ ps hn p H hps hH
    (fun D => max 0 ((D : ℝ) - 1 - t))]

/-- Soundness of the complete integer run, relative to accepted stage definitions. -/
theorem run_sound (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H T : ℕ)
    (xs : List ((ℕ × ℕ) × ℕ)) (ps : List ℕ) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, 3 ≤ p) (hc : Compatible h δ H T ps xs)
    (s : State) (hs : Models h δ ps T s) :
    ((run T xs s).acc : ℝ) / (run T xs s).den = (s.acc : ℝ) / s.den +
      (xs.map (fun row => capStageBound h δ H row.1.1)).sum := by
  induction xs generalizing ps s with
  | nil => simp [run]
  | cons row xs ih =>
    rcases row with ⟨⟨p, e⟩, t⟩
    rcases hc with ⟨hp3, he, hpe, ht, hδp, hT, hproc, hH, hc⟩
    have hpnot : p ∉ ps := by
      intro hmem
      have hx : p ∈ capProcessed h p := hproc ▸ List.mem_toFinset.2 hmem
      have hx' := mem_range.1 (mem_filter.1 hx).1
      omega
    have hn' : (p :: ps).Nodup := List.nodup_cons.2 ⟨hpnot, hn⟩
    have hp' : ∀ q ∈ p :: ps, 3 ≤ q := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hp3
      · exact hp q hq
    have hs' := step_models h δ ps s hs hp3 he hpe ht hδp
    have hcharge := step_charge h δ hδ ps hp hT s hs hp3 he hpe ht hδp
    rw [← stage_eq_countExpect h δ ps hn H p e t hp3 he hpe hδp hproc hH] at hcharge
    rw [run, ih (p :: ps) hn' hp' hc _ hs', hcharge]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem initial_run_total_lt (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H T : ℕ)
    (xs : List ((ℕ × ℕ) × ℕ)) (hc : Compatible h δ H T [] xs)
    (hden : 0 < (run T xs (initial T)).den)
    (hlt : (run T xs (initial T)).acc < (run T xs (initial T)).den) :
    (xs.map (fun row => capStageBound h δ H row.1.1)).sum < 1 := by
  have heq := run_sound h δ hδ H T xs [] (by simp) (by simp) hc (initial T) (initial_models h δ T)
  simp only [initial, Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at heq
  rw [← heq, div_lt_one (by exact_mod_cast hden)]
  exact_mod_cast hlt

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.Compatible
#print axioms SchroederCovering.Capped.Lcm.Checker.stage_eq_countExpect
#print axioms SchroederCovering.Capped.Lcm.Checker.run_sound
#print axioms SchroederCovering.Capped.Lcm.Checker.initial_run_total_lt
