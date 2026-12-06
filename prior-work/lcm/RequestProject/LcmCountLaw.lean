module

public import RequestProject.LcmBridge
public import RequestProject.LcmCheckerLaw

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

noncomputable def countExpect (h : ℕ → ℕ) (δ : ℕ → ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], g => g 1
  | p :: ps, g => ∑ a ∈ range (h p + 1), truncHeightMass (capConstC h δ p) p (h p) a *
      countExpect h δ ps (fun D => g (D * (1 + a)))

theorem pexp_count_insert (H : ℕ) (m : ℕ → ℕ → ℝ) (h : ℕ → ℕ)
    {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (g : ℕ → ℝ) :
    Ex.pexp H m (insert p P) (fun K => g (∏ x ∈ insert p P, (1 + min (K x) (h x)))) =
      ∑ a : Fin (H + 1), m p a * Ex.pexp H m P
        (fun K => g ((∏ x ∈ P, (1 + min (K x) (h x))) * (1 + min (a : ℕ) (h p)))) := by
  rw [M5C.pexp_insert H m hp]
  apply sum_congr rfl
  intro a _
  congr 1
  apply Ex.pexp_congr
  intro K hK _
  apply congrArg g
  rw [prod_insert hp, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro x hx
    have hxp : x ≠ p := by rintro rfl; exact hp hx
    simp [hxp]
  · simp [hK p hp]

/-- Exact finite-cap evaluation of a product of count factors. -/
theorem pexp_eq_countExpect (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (hn : ps.Nodup)
    (H : ℕ) (hH : ∀ p ∈ ps, h p ≤ H) (g : ℕ → ℝ) :
    Ex.pexp H (fun p a => truncHeightMass (capConstC h δ p) p H a) ps.toFinset
      (fun K => g (∏ p ∈ ps.toFinset, (1 + min (K p) (h p)))) = countExpect h δ ps g := by
  classical
  induction ps generalizing g with
  | nil => simp [countExpect, Ex.pexp_empty]
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.1 hn).1
    have hnps := (List.nodup_cons.1 hn).2
    have hHps : ∀ q ∈ ps, h q ≤ H := fun q hq => hH q (by simp [hq])
    simp only [List.toFinset_cons]
    rw [pexp_count_insert H _ h hp]
    have hi : ∀ a : Fin (H + 1), Ex.pexp H
        (fun p a => truncHeightMass (capConstC h δ p) p H a) ps.toFinset
        (fun K => g ((∏ x ∈ ps.toFinset, (1 + min (K x) (h x))) * (1 + min (a : ℕ) (h p)))) =
        countExpect h δ ps (fun D => g (D * (1 + min (a : ℕ) (h p)))) :=
      fun a => ih hnps hHps (fun D => g (D * (1 + min (a : ℕ) (h p))))
    simp_rw [hi]
    rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass (capConstC h δ p) p H a *
      countExpect h δ ps (fun D => g (D * (1 + min a (h p)))))]
    exact M5.trunc_push (capConstC h δ p) p
      (fun a => countExpect h δ ps (fun D => g (D * (1 + a)))) (hH p (by simp))

theorem capHeightExpect_eq_countExpect (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ)
    (hn : ps.Nodup) (q H : ℕ) (hps : ps.toFinset = capProcessed h q)
    (hH : ∀ p ∈ ps, h p ≤ H) (g : ℕ → ℝ) :
    capHeightExpect h δ H q (fun K => g (capCount h q K)) = countExpect h δ ps g := by
  rw [M5C.heightExpect_eq]
  unfold capCount
  rw [← hps]
  exact pexp_eq_countExpect h δ ps hn H hH g

theorem countExpect_add (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (f g : ℕ → ℝ) :
    countExpect h δ ps (fun n => f n + g n) = countExpect h δ ps f + countExpect h δ ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [countExpect, ih, mul_add, sum_add_distrib]

theorem countExpect_smul (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ) (c : ℝ) (f : ℕ → ℝ) :
    countExpect h δ ps (fun n => c * f n) = c * countExpect h δ ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [countExpect, ih, mul_left_comm _ c, mul_sum]

theorem countExpect_sum (h : ℕ → ℕ) (δ : ℕ → ℝ) (ps : List ℕ)
    (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    countExpect h δ ps (fun n => ∑ a ∈ s, f a n) = ∑ a ∈ s, countExpect h δ ps (f a) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [countExpect, ih, mul_sum]
    rw [sum_comm]

theorem countExpect_one (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 3 ≤ p) : countExpect h δ ps (fun _ => 1) = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have htail : ∀ q ∈ ps, 3 ≤ q := fun q hq => hp q (by simp [hq])
    simp only [countExpect, ih htail, mul_one]
    exact M3.truncHeightMass_sum_range (capConst_ge_one h δ hδ p (hp p (by simp))) p (h p)

theorem countExpect_nonneg (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 3 ≤ p) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    0 ≤ countExpect h δ ps g := by
  induction ps generalizing g with
  | nil => exact hg 1
  | cons p ps ih =>
    unfold countExpect
    apply sum_nonneg
    intro a _
    have hp3 := hp p (by simp)
    apply mul_nonneg
    · exact M3.truncHeightMass_nonneg (by linarith [capConst_ge_one h δ hδ p hp3]) (by omega) _ _
    · exact ih (fun q hq => hp q (by simp [hq])) _ (fun D => hg _)

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.countExpect
#print axioms SchroederCovering.Capped.Lcm.pexp_count_insert
#print axioms SchroederCovering.Capped.Lcm.pexp_eq_countExpect
#print axioms SchroederCovering.Capped.Lcm.capHeightExpect_eq_countExpect
#print axioms SchroederCovering.Capped.Lcm.countExpect_add
#print axioms SchroederCovering.Capped.Lcm.countExpect_smul
#print axioms SchroederCovering.Capped.Lcm.countExpect_sum
#print axioms SchroederCovering.Capped.Lcm.countExpect_one
#print axioms SchroederCovering.Capped.Lcm.countExpect_nonneg
