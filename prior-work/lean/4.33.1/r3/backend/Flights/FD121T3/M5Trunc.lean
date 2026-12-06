module

public import Flights.FD121T3.M5Height
public import Flights.FD121T3.M4M5Proposals

/-!
# M5: monotonicity in the truncation height (internal helper lemmas)

Truncating every coordinate at `c ≤ H` (i.e. replacing `K_p` by `min(K_p, c)`) turns the
level-`H` product law into the level-`c` product law (`pexp_trunc`). Since the stage hinge and
the cube are increasing in the cofactor count, the stage bounds and the incoming third moment
are nondecreasing in `H`.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-- **Truncation of a product law.** -/
theorem pexp_trunc (C : ℕ → ℝ) {c H : ℕ} (hcH : c ≤ H) (P : Finset ℕ) :
    ∀ g : (ℕ → ℕ) → ℝ,
      Ex.pexp H (fun p a => truncHeightMass (C p) p H a) P (fun K => g (fun x => min (K x) c)) =
        Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P g := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro g
    rw [Ex.pexp_empty, Ex.pexp_empty]
    exact congrArg g (funext fun x => by simp)
  | insert p P hp ih =>
    intro g
    have hdisj : Disjoint ({p} : Finset ℕ) P := Finset.disjoint_singleton_left.2 hp
    rw [Finset.insert_eq, Ex.pexp_union _ _ _ _ hdisj, Ex.pexp_union _ _ _ _ hdisj,
      Ex.pexp_singleton, Ex.pexp_singleton]
    set e : ℕ → ℕ → ℕ := fun b x => if x = p then b else 0 with he
    have inner : ∀ a : ℕ,
        Ex.pexp H (fun p a => truncHeightMass (C p) p H a) P
          (fun K2 => g (fun x => min ((e a + K2) x) c)) =
        Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P
          (fun K2 => g (e (min a c) + K2)) := by
      intro a
      rw [← ih]
      refine Ex.pexp_congr _ _ _ fun K2 hK2 _ => ?_
      congr 1
      funext x
      simp only [Pi.add_apply, he]
      by_cases hx : x = p
      · subst hx; simp [hK2 x hp]
      · simp [hx]
    have step : (∑ a : Fin (H + 1), truncHeightMass (C p) p H a *
        Ex.pexp H (fun p a => truncHeightMass (C p) p H a) P
          (fun K2 => g (fun x => min ((e a + K2) x) c))) =
        ∑ a : Fin (H + 1), truncHeightMass (C p) p H a *
        Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P
          (fun K2 => g (e (min (a : ℕ) c) + K2)) :=
      Finset.sum_congr rfl fun a _ => by rw [inner]
    refine step.trans ?_
    change ∑ a : Fin (H + 1), truncHeightMass (C p) p H a *
        Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P (fun K2 => g (e (min (a : ℕ) c) + K2)) =
      ∑ b : Fin (c + 1), truncHeightMass (C p) p c b *
        Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P (fun K2 => g (e b + K2))
    rw [Fin.sum_univ_eq_sum_range
        (fun a => truncHeightMass (C p) p H a *
          Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P
            (fun K2 => g (e (min a c) + K2))) (H + 1),
      Fin.sum_univ_eq_sum_range
        (fun b => truncHeightMass (C p) p c b *
          Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P
            (fun K2 => g (e b + K2))) (c + 1)]
    exact trunc_push (C p) p
      (fun b => Ex.pexp c (fun p a => truncHeightMass (C p) p c a) P (fun K2 => g (e b + K2))) hcH

lemma truncMass_nonneg (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H : ℕ) (q : ℕ) :
    ∀ p ∈ processedPrimes fam q, ∀ a,
      0 ≤ (fun p a => truncHeightMass (capConst fam δ p) p H a) p a := by
  intro p hp a
  have h3 := M3.mem_processed_ge_three hp
  exact M3.truncHeightMass_nonneg (by linarith [M3.capConst_ge_one fam δ hδ p h3]) (by omega) _ _

/-- Increasing functionals of the heights are nondecreasing in the truncation. -/
lemma heightExpect_mono_H (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) {H H' : ℕ}
    (hHH : H ≤ H') (q : ℕ) (g : (ℕ → ℕ) → ℝ)
    (hg : ∀ K K' : ℕ → ℕ, (∀ p, K p ≤ K' p) → g K ≤ g K') :
    heightExpect fam δ H q g ≤ heightExpect fam δ H' q g := by
  rw [Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp,
    ← pexp_trunc (fun p => capConst fam δ p) hHH]
  exact Ex.pexp_mono _ _ _ (truncMass_nonneg fam δ hδ H' q) fun K => hg _ _ fun p => min_le_left _ _

lemma stageBound_mono_H (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) {H H' : ℕ}
    (hHH : H ≤ H') (q : ℕ) (hq : 3 ≤ q) :
    stageBound fam δ H q ≤ stageBound fam δ H' q := by
  unfold stageBound
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have := hδ q
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by linarith) (by linarith))
  refine heightExpect_mono_H fam δ hδ hHH q _ fun K K' hKK => ?_
  have := M3.cofactorCount_mono fam q hKK
  have : (cofactorCount fam q K : ℝ) ≤ cofactorCount fam q K' := by exact_mod_cast this
  exact max_le_max le_rfl (by linarith)

lemma incomingCubic_mono_H (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) {H H' : ℕ}
    (hHH : H ≤ H') (B : ℕ) :
    incomingCubic fam δ H B ≤ incomingCubic fam δ H' B := by
  unfold incomingCubic
  refine heightExpect_mono_H fam δ hδ hHH _ _ fun K K' hKK => ?_
  have := M3.cofactorCount_mono fam (B + 1) hKK
  have : (cofactorCount fam (B + 1) K : ℝ) ≤ cofactorCount fam (B + 1) K' := by exact_mod_cast this
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 3

end M5

end SchroederCovering
