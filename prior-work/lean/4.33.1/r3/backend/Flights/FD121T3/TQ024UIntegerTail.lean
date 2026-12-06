module
public import Flights.FD121T3.M4Analytic
@[expose] public section
namespace SchroederCovering.TQ024U
open Finset Real M4

/-- A positive potential for the integer tail of `(log x)^14 / x^3`. -/
noncomputable def intPotential (x : ℝ) : ℝ := (6 / 5) * Real.log x ^ 14 / x ^ 2

lemma hasDerivAt_intPotential {x : ℝ} (hx : 0 < x) :
    HasDerivAt intPotential
      ((6 / 5) * (14 * Real.log x ^ 13 - 2 * Real.log x ^ 14) / x ^ 3) x := by
  have h := (((Real.hasDerivAt_log hx.ne').pow 14).const_mul (6 / 5)).div
    ((hasDerivAt_id x).pow 2) (by simpa using pow_ne_zero 2 hx.ne')
  convert h using 1 <;> try rfl
  field_simp
  simp
  ring

lemma Ff_antitoneOn {x : ℝ} (hx : 0 < x) (hL : 5 ≤ Real.log x) :
    AntitoneOn Ff (Set.Ici x) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici x)
  · intro y hy
    exact (hasDerivAt_Ff (by linarith [Set.mem_Ici.1 hy])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_Ff (by linarith [Set.mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.1 hy]
    rw [(hasDerivAt_Ff hy0).deriv]
    have hLy : 5 ≤ Real.log y := le_trans hL (Real.log_le_log hx (le_of_lt hy))
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hp : 0 ≤ Real.log y ^ 13 := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 3 * Real.log y - 14 by linarith) hp]

lemma intPotential_step {x : ℝ} (hx : 0 < x) (hL : 12 ≤ Real.log x) :
    Ff (x + 1) ≤ intPotential x - intPotential (x + 1) := by
  let g : ℝ → ℝ := fun y => intPotential y + y * Ff (x + 1)
  have hg : ∀ y, 0 < y → HasDerivAt g
      ((6 / 5) * (14 * Real.log y ^ 13 - 2 * Real.log y ^ 14) / y ^ 3 + Ff (x + 1)) y := by
    intro y hy
    convert (hasDerivAt_intPotential hy).add ((hasDerivAt_id y).mul_const (Ff (x + 1))) using 1 <;>
      first | rfl | simp
  have hanti : AntitoneOn g (Set.Icc x (x + 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x (x + 1))
    · intro y hy
      exact (hg y (by linarith [hy.1])).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hg y (by linarith [hy.1])).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [(hg y hy0).deriv]
      have hLy : 12 ≤ Real.log y := le_trans hL (Real.log_le_log hx hy.1.le)
      have hF : Ff (x + 1) ≤ Ff y :=
        Ff_antitoneOn hx (by linarith) hy.1.le (by simp) hy.2.le
      have hd : (6 / 5) * (14 * Real.log y ^ 13 - 2 * Real.log y ^ 14) / y ^ 3 ≤ -Ff y := by
        unfold Ff
        rw [← neg_div, div_le_div_iff_of_pos_right (by positivity : 0 < y ^ 3)]
        have hp : 0 ≤ Real.log y ^ 13 := by positivity
        have hm := mul_nonneg (show 0 ≤ Real.log y - 12 by linarith) hp
        nlinarith [hm]
      linarith
  have ht := hanti (show x ∈ Set.Icc x (x + 1) by constructor <;> linarith)
    (show x + 1 ∈ Set.Icc x (x + 1) by constructor <;> linarith) (by linarith)
  dsimp [g] at ht
  linarith

lemma primeSum_le_intPotential_aux (B : ℕ) (hB0 : (0 : ℝ) < B)
    (hB : 12 ≤ Real.log B) : ∀ Q, B ≤ Q →
    primeSum B Q ≤ intPotential B - intPotential Q := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base =>
    have he : primeSum B B = 0 := by
      unfold primeSum
      apply sum_eq_zero
      intro q hq
      simp only [mem_filter, mem_range] at hq
      omega
    rw [he]
    linarith
  | succ Q hBQ ih =>
    have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le hB0 (by exact_mod_cast hBQ)
    have hLQ : 12 ≤ Real.log Q := le_trans hB (Real.log_le_log hB0 (by exact_mod_cast hBQ))
    have hs := intPotential_step hQ0 hLQ
    have hF : 0 ≤ Ff ((Q : ℝ) + 1) := by unfold Ff; positivity
    rw [primeSum_succ B Q hBQ]
    push_cast
    split_ifs <;> linarith

/-- The weighted prime tail is bounded by the tail over all integers. No prime-counting input. -/
theorem integer_tail_sum (B : ℕ) (hB0 : (0 : ℝ) < B) (hB : 12 ≤ Real.log B) (Q : ℕ) :
    ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q),
        (Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3 ≤ (6 / 5) / (B : ℝ) ^ 2 := by
  have hmono : primeSum B Q ≤ primeSum B (max Q B) := by
    unfold primeSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, mem_range] at hq ⊢
      exact ⟨by omega, hq.2⟩
    · intro q _ _
      unfold Ff
      positivity
  have hmain := primeSum_le_intPotential_aux B hB0 hB (max Q B) (le_max_right _ _)
  have hpos : 0 ≤ intPotential (max Q B : ℕ) := by unfold intPotential; positivity
  have hsum : primeSum B Q ≤ intPotential B := by linarith
  have hL0 : 0 < Real.log B := by linarith
  have he : ∀ q : ℕ, (Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3 =
      Ff q / Real.log B ^ 14 := by
    intro q
    unfold Ff
    rw [div_pow]
    ring
  simp_rw [he]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  change primeSum B Q ≤ _
  convert hsum using 1 <;> unfold intPotential <;> ring

#print axioms hasDerivAt_intPotential
#print axioms Ff_antitoneOn
#print axioms intPotential_step
#print axioms primeSum_le_intPotential_aux
#print axioms integer_tail_sum
end SchroederCovering.TQ024U
