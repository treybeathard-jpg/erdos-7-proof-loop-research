module
public import RequestProject.CappedM5Inv
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5

lemma q024_seed_law (δ : ℕ → ℝ) (h3 : δ 3 = 0) {H : ℕ} (hH : 2 ≤ H)
    (G : ℕ → ℝ) :
    capHeightExpect q024Cap δ H 5 (fun K => G (capCount q024Cap 5 K)) =
      2 / 5 * G 1 + 2 / 5 * G 2 + 1 / 5 * G 3 := by
  have hp : capProcessed q024Cap 5 = {3} := by decide
  have hc : capConstC q024Cap δ 3 = 9 / 5 := by
    rw [capConstC, capBase_q024_three, h3]; norm_num
  have hcount : ∀ K, capCount q024Cap 5 K = 1 + min (K 3) 2 := by
    intro K; simp [capCount, hp, q024Cap]
  rw [heightExpect_eq, hp, Ex.pexp_singleton]
  simp only [hcount, if_true, hc]
  rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass (9 / 5) 3 H a *
    G (1 + min a 2)) (H + 1)]
  rw [trunc_push (9 / 5) 3 (fun a => G (1 + a)) hH]
  norm_num [sum_range_succ, truncHeightMass, heightSurvival]

theorem seedQ024_inv (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (h3 : δ 3 = 0)
    {H : ℕ} (hH : Hnum ≤ H) : InvC q024Cap δ H 5 seedQ024 := by
  have hH2 : 2 ≤ H := le_trans (by decide : 2 ≤ Hnum) hH
  have hs : seedQ024 = ⟨[(1, 2 * S / 5), (2, 2 * S / 5), (3, S / 5)],
      9 * S / 5, 9 * S, 0⟩ := by decide +kernel
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [q024_seed_law δ h3 hH2, hs]
    norm_num [ev_cons, ev_nil, S]
    ring_nf
    exact le_rfl
  · rw [q024_seed_law δ h3 hH2 (fun k => (k : ℝ) ^ 1), hs]
    norm_num [S]
  · rw [q024_seed_law δ h3 hH2 (fun k => (k : ℝ) ^ 3), hs]
    norm_num [S]
  · have hstage : capStagePrimes q024Cap (5 - 1) = {3} := by decide
    have hp : capProcessed q024Cap 3 = ∅ := by decide
    have hc : ∀ K, capCount q024Cap 3 K = 1 := by intro K; simp [capCount, hp]
    rw [hstage, sum_singleton, capStageBound]
    simp only [h3, hc, Nat.cast_one, sub_self, zero_mul, sub_zero, max_self]
    rw [heightExpect_eq, hp, Ex.pexp_empty]
    simp [hs]

end SchroederCovering.Capped.M5C
