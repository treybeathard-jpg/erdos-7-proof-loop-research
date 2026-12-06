module
public import Flights.FD121T3.CappedM5Inv
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5

/-- The law of `D₅ = 1 + min(K₃, 1)` for the tau_3 profile at `δ₃ = 0`: `D₅ = 2` with probability `1`. -/
lemma p5_seed_law (δ : ℕ → ℝ) (h3 : δ 3 = 0) {H : ℕ} (hH : 1 ≤ H) (G : ℕ → ℝ) :
    capHeightExpect p5Cap δ H 5 (fun K => G (capCount p5Cap 5 K)) = G 2 := by
  have hp : capProcessed p5Cap 5 = {3} := by decide
  have hc : capConstC p5Cap δ 3 = 3 := by
    rw [capConstC, capBase_p5_three, h3]; norm_num
  have hcount : ∀ K, capCount p5Cap 5 K = 1 + min (K 3) 1 := by
    intro K; simp [capCount, hp, p5Cap]
  rw [heightExpect_eq, hp, Ex.pexp_singleton]
  simp only [hcount, if_true, hc]
  rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass 3 3 H a *
    G (1 + min a 1)) (H + 1)]
  rw [trunc_push 3 3 (fun a => G (1 + a)) hH]
  norm_num [sum_range_succ, truncHeightMass, heightSurvival]

theorem seedP5_inv (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (h3 : δ 3 = 0)
    {H : ℕ} (hH : Hnum ≤ H) : InvC p5Cap δ H 5 seedP5 := by
  have hH1 : 1 ≤ H := le_trans (by decide : 1 ≤ Hnum) hH
  have hs : seedP5 = ⟨[(1, 0), (2, S)], 2 * S, 8 * S, 0⟩ := by decide +kernel
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [p5_seed_law δ h3 hH1, hs]
    norm_num [ev_cons, ev_nil, S]
  · rw [p5_seed_law δ h3 hH1 (fun k => (k : ℝ) ^ 1), hs]
    norm_num [S]
  · rw [p5_seed_law δ h3 hH1 (fun k => (k : ℝ) ^ 3), hs]
    norm_num [S]
  · have hstage : capStagePrimes p5Cap (5 - 1) = {3} := by decide
    have hp : capProcessed p5Cap 3 = ∅ := by decide
    have hc : ∀ K, capCount p5Cap 3 K = 1 := by intro K; simp [capCount, hp]
    rw [hstage, sum_singleton, capStageBound]
    simp only [h3, hc, Nat.cast_one, sub_self, zero_mul, sub_zero, max_self]
    rw [heightExpect_eq, hp, Ex.pexp_empty]
    simp [hs]

end SchroederCovering.Capped.M5C
