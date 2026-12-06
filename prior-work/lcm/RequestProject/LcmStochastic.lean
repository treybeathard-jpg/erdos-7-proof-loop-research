module

public import RequestProject.CappedM5Trunc

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

/-- Summation by parts for the accepted truncated law, including its top atom. -/
theorem trunc_expect_survival (C : ℝ) (p H : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * f a =
      heightSurvival C p 0 * f 0 +
        ∑ a ∈ range H, heightSurvival C p (a + 1) * (f (a + 1) - f a) := by
  induction H with
  | zero => simp [truncHeightMass]
  | succ H ih =>
    have hm : ∀ a ∈ range H, truncHeightMass C p (H + 1) a = truncHeightMass C p H a := by
      intro a ha
      have ha' := mem_range.1 ha
      simp [truncHeightMass, ha', show a < H + 1 by omega]
    rw [sum_range_succ] at ih
    rw [sum_range_succ, sum_range_succ, sum_congr rfl (fun a ha => by rw [hm a ha])]
    rw [sum_range_succ]
    simp only [truncHeightMass, lt_self_iff_false, if_false, if_true] at ih ⊢
    rw [if_pos (show H < H + 1 by omega)]
    linarith

/-- Survival domination implies comparison against every increasing test function. -/
theorem trunc_expect_le {C C' : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C') (p p' H : ℕ)
    (hs : ∀ a, heightSurvival C p a ≤ heightSurvival C' p' a)
    (f : ℕ → ℝ) (hf : Monotone f) :
    ∑ a : Fin (H + 1), truncHeightMass C p H a * f a ≤
      ∑ a : Fin (H + 1), truncHeightMass C' p' H a * f a := by
  rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass C p H a * f a),
    Fin.sum_univ_eq_sum_range (fun a => truncHeightMass C' p' H a * f a),
    trunc_expect_survival, trunc_expect_survival,
    M3.heightSurvival_zero hC, M3.heightSurvival_zero hC']
  apply add_le_add le_rfl
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right (hs (a + 1)) (sub_nonneg.2 (hf (by omega)))

/-- Coordinatewise stochastic domination passes to the independent product law. -/
theorem pexp_stochastic_le (H : ℕ) (m m' : ℕ → ℕ → ℝ) (S : Finset ℕ)
    (hm : ∀ p ∈ S, ∀ a, 0 ≤ m p a) (hm' : ∀ p ∈ S, ∀ a, 0 ≤ m' p a)
    (hs : ∀ p ∈ S, ∀ f : ℕ → ℝ, Monotone f →
      (∑ a : Fin (H + 1), m p a * f a) ≤ ∑ a : Fin (H + 1), m' p a * f a)
    (g : (ℕ → ℕ) → ℝ) (hg : Monotone g) :
    Ex.pexp H m S g ≤ Ex.pexp H m' S g := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => rw [Ex.pexp_empty, Ex.pexp_empty]
  | @insert p S hp ih =>
    rw [M5C.pexp_insert H m hp, M5C.pexp_insert H m' hp]
    have hmS : ∀ x ∈ S, ∀ a, 0 ≤ m x a := fun x hx => hm x (mem_insert_of_mem hx)
    have hmS' : ∀ x ∈ S, ∀ a, 0 ≤ m' x a := fun x hx => hm' x (mem_insert_of_mem hx)
    calc
      _ ≤ ∑ a : Fin (H + 1), m p a * Ex.pexp H m' S
          (fun K => g ((fun x => if x = p then (a : ℕ) else 0) + K)) := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hm p (mem_insert_self _ _) a)
        apply ih hmS hmS' (fun x hx => hs x (mem_insert_of_mem hx))
        intro K K' hKK
        apply hg
        intro x
        exact Nat.add_le_add_left (hKK x) _
      _ ≤ _ := by
        apply hs p (mem_insert_self _ _)
          (fun a => Ex.pexp H m' S (fun K => g ((fun x => if x = p then a else 0) + K)))
        intro a b hab
        apply Ex.pexp_mono H m' S hmS'
        intro K
        apply hg
        intro x
        simp only [Pi.add_apply]
        split_ifs <;> omega

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.trunc_expect_survival
#print axioms SchroederCovering.Capped.Lcm.trunc_expect_le
#print axioms SchroederCovering.Capped.Lcm.pexp_stochastic_le
