module
public import Flights.FD121T3.TQ024UIntegerTail
@[expose] public section
namespace SchroederCovering.TQ024U
open Finset Real M4

noncomputable def intWeight20 (x : ℝ) : ℝ := Real.log x ^ 20 / x ^ 3

lemma hasDerivAt_intWeight20 {x : ℝ} (hx : 0 < x) :
    HasDerivAt intWeight20 ((20 * Real.log x ^ 19 - 3 * Real.log x ^ 20) / x ^ 4) x := by
  have hd := ((Real.hasDerivAt_log hx.ne').pow 20).div ((hasDerivAt_id x).pow 3)
    (by simpa using pow_ne_zero 3 hx.ne')
  convert hd using 1 <;> try rfl
  field_simp
  simp
  ring

noncomputable def primeSum20 (B Q : ℕ) : ℝ :=
  ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q), intWeight20 q

lemma primeSum20_succ (B Q : ℕ) (hBQ : B ≤ Q) :
    primeSum20 B (Q + 1) = primeSum20 B Q + if (Q + 1).Prime then intWeight20 (Q + 1 : ℕ) else 0 := by
  unfold primeSum20
  rw [sum_filter, sum_filter, sum_range_succ]
  congr 1
  by_cases hp : (Q + 1).Prime
  · rw [if_pos ⟨hp, by omega⟩, if_pos hp]
  · rw [if_neg (fun h => hp h.1), if_neg hp]

/-- A positive potential for the integer tail of `(log x)^20 / x^3`. -/
noncomputable def intPotential20 (x : ℝ) : ℝ := (13 / 6) * Real.log x ^ 20 / x ^ 2

lemma hasDerivAt_intPotential20 {x : ℝ} (hx : 0 < x) :
    HasDerivAt intPotential20
      ((13 / 6) * (20 * Real.log x ^ 19 - 2 * Real.log x ^ 20) / x ^ 3) x := by
  have h := (((Real.hasDerivAt_log hx.ne').pow 20).const_mul (13 / 6)).div
    ((hasDerivAt_id x).pow 2) (by simpa using pow_ne_zero 2 hx.ne')
  convert h using 1 <;> try rfl
  field_simp
  simp
  ring

lemma intWeight20_antitoneOn {x : ℝ} (hx : 0 < x) (hL : 7 ≤ Real.log x) :
    AntitoneOn intWeight20 (Set.Ici x) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici x)
  · intro y hy
    exact (hasDerivAt_intWeight20 (by linarith [Set.mem_Ici.1 hy])).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_intWeight20 (by linarith [Set.mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.1 hy]
    rw [(hasDerivAt_intWeight20 hy0).deriv]
    have hLy : 7 ≤ Real.log y := le_trans hL (Real.log_le_log hx (le_of_lt hy))
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hp : 0 ≤ Real.log y ^ 19 := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 3 * Real.log y - 20 by linarith) hp]

lemma intPotential20_step {x : ℝ} (hx : 0 < x) (hL : 13 ≤ Real.log x) :
    intWeight20 (x + 1) ≤ intPotential20 x - intPotential20 (x + 1) := by
  let g : ℝ → ℝ := fun y => intPotential20 y + y * intWeight20 (x + 1)
  have hg : ∀ y, 0 < y → HasDerivAt g
      ((13 / 6) * (20 * Real.log y ^ 19 - 2 * Real.log y ^ 20) / y ^ 3 + intWeight20 (x + 1)) y := by
    intro y hy
    convert (hasDerivAt_intPotential20 hy).add ((hasDerivAt_id y).mul_const (intWeight20 (x + 1))) using 1 <;>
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
      have hLy : 13 ≤ Real.log y := le_trans hL (Real.log_le_log hx hy.1.le)
      have hF : intWeight20 (x + 1) ≤ intWeight20 y :=
        intWeight20_antitoneOn hx (by linarith) hy.1.le (by simp) hy.2.le
      have hd : (13 / 6) * (20 * Real.log y ^ 19 - 2 * Real.log y ^ 20) / y ^ 3 ≤ -intWeight20 y := by
        unfold intWeight20
        rw [← neg_div, div_le_div_iff_of_pos_right (by positivity : 0 < y ^ 3)]
        have hp : 0 ≤ Real.log y ^ 19 := by positivity
        have hm := mul_nonneg (show 0 ≤ Real.log y - 13 by linarith) hp
        nlinarith [hm]
      linarith
  have ht := hanti (show x ∈ Set.Icc x (x + 1) by constructor <;> linarith)
    (show x + 1 ∈ Set.Icc x (x + 1) by constructor <;> linarith) (by linarith)
  dsimp [g] at ht
  linarith

lemma primeSum20_le_intPotential20_aux (B : ℕ) (hB0 : (0 : ℝ) < B)
    (hB : 13 ≤ Real.log B) : ∀ Q, B ≤ Q →
    primeSum20 B Q ≤ intPotential20 B - intPotential20 Q := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base =>
    have he : primeSum20 B B = 0 := by
      unfold primeSum20
      apply sum_eq_zero
      intro q hq
      simp only [mem_filter, mem_range] at hq
      omega
    rw [he]
    linarith
  | succ Q hBQ ih =>
    have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le hB0 (by exact_mod_cast hBQ)
    have hLQ : 13 ≤ Real.log Q := le_trans hB (Real.log_le_log hB0 (by exact_mod_cast hBQ))
    have hs := intPotential20_step hQ0 hLQ
    have hF : 0 ≤ intWeight20 ((Q : ℝ) + 1) := by unfold intWeight20; positivity
    rw [primeSum20_succ B Q hBQ]
    push_cast
    split_ifs <;> linarith

/-- The weighted prime tail is bounded by the tail over all integers. No prime-counting input. -/
theorem integer_tail_sum20 (B : ℕ) (hB0 : (0 : ℝ) < B) (hB : 13 ≤ Real.log B) (Q : ℕ) :
    ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q),
        (Real.log q / Real.log B) ^ 20 / (q : ℝ) ^ 3 ≤ (13 / 6) / (B : ℝ) ^ 2 := by
  have hmono : primeSum20 B Q ≤ primeSum20 B (max Q B) := by
    unfold primeSum20
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, mem_range] at hq ⊢
      exact ⟨by omega, hq.2⟩
    · intro q _ _
      unfold intWeight20
      positivity
  have hmain := primeSum20_le_intPotential20_aux B hB0 hB (max Q B) (le_max_right _ _)
  have hpos : 0 ≤ intPotential20 (max Q B : ℕ) := by unfold intPotential20; positivity
  have hsum : primeSum20 B Q ≤ intPotential20 B := by linarith
  have hL0 : 0 < Real.log B := by linarith
  have he : ∀ q : ℕ, (Real.log q / Real.log B) ^ 20 / (q : ℝ) ^ 3 =
      intWeight20 q / Real.log B ^ 20 := by
    intro q
    unfold intWeight20
    rw [div_pow]
    ring
  simp_rw [he]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  change primeSum20 B Q ≤ _
  convert hsum using 1 <;> unfold intPotential20 <;> ring

#print axioms hasDerivAt_intWeight20
#print axioms primeSum20_succ
#print axioms hasDerivAt_intPotential20
#print axioms intWeight20_antitoneOn
#print axioms intPotential20_step
#print axioms primeSum20_le_intPotential20_aux
#print axioms integer_tail_sum20
end SchroederCovering.TQ024U
