module

public import RequestProject.LcmPrime
public import RequestProject.LcmStochastic

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

/-- Relabeling the finite product law and the capped count along a bijection. -/
theorem pexp_relabel_count (H : ℕ) (P Q : Finset ℕ) (r : ℕ → ℕ)
    (e : P ≃ Q) (he : ∀ p : P, (e p).val = r p.val)
    (h h' : ℕ → ℕ) (hh : ∀ p ∈ P, h p = h' (r p))
    (m : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    Ex.pexp H m Q (fun K => g (∏ p ∈ Q, (1 + min (K p) (h' p)))) =
      Ex.pexp H (fun p a => m (r p) a) P
        (fun K => g (∏ p ∈ P, (1 + min (K p) (h p)))) := by
  classical
  let E : (P → Fin (H + 1)) ≃ (Q → Fin (H + 1)) := e.arrowCongr (Equiv.refl _)
  unfold Ex.pexp
  rw [← E.sum_comp]
  apply sum_congr rfl
  intro K _
  have hE : ∀ p : P, E K (e p) = K p := by intro p; simp [E]
  congr 1
  · rw [← e.prod_comp]
    apply prod_congr rfl
    intro p _
    rw [he, hE]
  · apply congrArg g
    rw [← prod_coe_sort Q, ← prod_coe_sort P, ← e.prod_comp]
    apply prod_congr rfl
    intro p _
    simp only [Ex.ext, dif_pos (e p).property, dif_pos p.property, hE]
    rw [he, hh p p.property]

/-- Raising the processed primes, with the caps and schedule carried along the
bijection, lowers the expectation of every increasing function of `capCount`. -/
theorem expect_prime_relabel_le (h h' : ℕ → ℕ) (δ δ' : ℕ → ℝ)
    (hδ : ValidSchedule δ) (hδ' : ValidSchedule δ') (H q q' : ℕ) (r : ℕ → ℕ)
    (e : capProcessed h q ≃ capProcessed h' q')
    (he : ∀ p : capProcessed h q, (e p).val = r p.val)
    (hr : ∀ p ∈ capProcessed h q, p ≤ r p)
    (hh : ∀ p ∈ capProcessed h q, h p = h' (r p))
    (hd : ∀ p ∈ capProcessed h q, δ p = δ' (r p))
    (g : ℕ → ℝ) (hg : Monotone g) :
    capHeightExpect h' δ' H q' (fun K => g (capCount h' q' K)) ≤
      capHeightExpect h δ H q (fun K => g (capCount h q K)) := by
  rw [M5C.heightExpect_eq, M5C.heightExpect_eq]
  change Ex.pexp H _ _ (fun K => g (∏ p ∈ capProcessed h' q', (1 + min (K p) (h' p)))) ≤ _
  rw [pexp_relabel_count H _ _ r e he h h' hh]
  apply pexp_stochastic_le
  · intro p hp a
    have hp3 := (mem_filter.1 hp).2.2.1
    have hr3 : 3 ≤ r p := hp3.trans (hr p hp)
    exact M3.truncHeightMass_nonneg (by linarith [capConst_ge_one h' δ' hδ' (r p) hr3])
      (by omega) H a
  · exact M5C.truncMass_nonneg h δ hδ H q
  · intro p hp f hf
    have hp3 := (mem_filter.1 hp).2.2.1
    have hr3 : 3 ≤ r p := hp3.trans (hr p hp)
    exact trunc_expect_le (capConst_ge_one h' δ' hδ' (r p) hr3)
      (capConst_ge_one h δ hδ p hp3) (r p) p H
      (survival_prime_le h h' δ δ' hδ hδ' hp3 (hr p hp) (hh p hp) (hd p hp)) f hf
  · intro K K' hKK
    apply hg
    apply prod_le_prod
    intro p _
    exact Nat.add_le_add_left (min_le_min_right _ (hKK p)) 1

/-- Lemma A at an individual stage: an order-preserving increase of the support
primes lowers the accepted stage bound at every truncation, with the schedule
shared by support index. The bijection describes the matching earlier stages. -/
theorem stage_prime_relabel_le (h h' : ℕ → ℕ) (δ δ' : ℕ → ℝ)
    (hδ : ValidSchedule δ) (hδ' : ValidSchedule δ') (H q q' : ℕ) (r : ℕ → ℕ)
    (e : capProcessed h q ≃ capProcessed h' q')
    (he : ∀ p : capProcessed h q, (e p).val = r p.val)
    (hr : ∀ p ∈ capProcessed h q, p ≤ r p)
    (hh : ∀ p ∈ capProcessed h q, h p = h' (r p))
    (hd : ∀ p ∈ capProcessed h q, δ p = δ' (r p))
    (hq : 3 ≤ q) (hqq : q ≤ q') (hqe : h q = h' q') (hqpos : 1 ≤ h q)
    (hqd : δ q = δ' q') :
    capStageBound h' δ' H q' ≤ capStageBound h δ H q := by
  have hdpos := capD_pos h hq hqpos
  have hdpos' := capD_pos h' (show 3 ≤ q' by omega) (show 1 ≤ h' q' by omega)
  have hδq := hδ q
  have hδq' := hδ' q'
  have hden := capD_prime_le h h' hq hqq hqe hqpos
  unfold capStageBound
  rw [← hqd]
  calc
    _ ≤ capHeightExpect h δ H q
        (fun K => max 0 ((capCount h q K : ℝ) - 1 - δ q * capD h' q')) /
          (capD h' q' * (1 - δ q)) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hdpos'.le (by linarith))
      apply expect_prime_relabel_le h h' δ δ' hδ hδ' H q q' r e he hr hh hd
        (fun n => max 0 ((n : ℝ) - 1 - δ q * capD h' q'))
      intro a b hab
      exact max_le_max le_rfl (by exact_mod_cast sub_le_sub_right (sub_le_sub_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) 1) _)
    _ ≤ capHeightExpect h δ H q
        (fun K => max 0 ((capCount h q K : ℝ) - 1 - δ q * capD h q)) /
          (capD h' q' * (1 - δ q)) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hdpos'.le (by linarith))
      apply M5C.capHeightExpect_mono' h δ H hδ q
      intro K
      exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left hden hδq.1) _)
    _ ≤ _ := div_le_div_of_nonneg_left
      (capHeightExpect_nonneg h δ hδ H q _ (fun _ => le_max_left _ _))
      (mul_pos hdpos (by linarith)) (mul_le_mul_of_nonneg_right hden (by linarith))

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.pexp_relabel_count
#print axioms SchroederCovering.Capped.Lcm.expect_prime_relabel_le
#print axioms SchroederCovering.Capped.Lcm.stage_prime_relabel_le
