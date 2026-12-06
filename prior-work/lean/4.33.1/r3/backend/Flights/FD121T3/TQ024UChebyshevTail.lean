module
public import Flights.FD121T3.TQ024UIntegerTail
public import Mathlib.NumberTheory.Chebyshev
@[expose] public section
namespace SchroederCovering.TQ024U
open Finset Real

lemma theta_le_seven_fifths (x : ℝ) (hx : 0 ≤ x) : Chebyshev.theta x ≤ (7 / 5) * x := by
  refine le_trans (Chebyshev.theta_le_log4_mul_x hx) (mul_le_mul_of_nonneg_right ?_ hx)
  have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [he]
  linarith [Real.log_two_lt_d9]

lemma thirteen_lt_log_B : (13 : ℝ) < Real.log (600000 : ℕ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have hsmall : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp 1 ^ 13 < (11 / 4 : ℝ) ^ 13 := by gcongr
    _ < _ := by norm_num

lemma log_B_add_one_lt_fifteen : Real.log (600001 : ℝ) < 15 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 15 = Real.exp 1 ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he]
  have hlarge : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (600001 : ℝ) < (5 / 2 : ℝ) ^ 15 := by norm_num
    _ < Real.exp 1 ^ 15 := by gcongr

lemma theta_B_lower : (600000 : ℝ) / 2 ≤ Chebyshev.theta (600000 : ℕ) := by
  have ht := Chebyshev.theta_ge 600000
  norm_num only [Nat.cast_ofNat] at ht ⊢
  have hlog : Real.log (600000 : ℝ) ≤ 15 :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num : (600000 : ℝ) ≤ 600001))
      log_B_add_one_lt_fifteen.le
  have hsqrt : Real.sqrt (600000 : ℝ) ≤ 800 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnonneg : 0 ≤ Real.log (600000 : ℝ) := Real.log_nonneg (by norm_num)
  have hprod : Real.sqrt (600000 : ℝ) * Real.log 600000 ≤ 800 * 15 :=
    mul_le_mul hsqrt hlog hnonneg (by norm_num)
  have hl2 : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [log_B_add_one_lt_fifteen]

noncomputable def recipWeight (x : ℝ) : ℝ := 1 / (x * Real.log x)
noncomputable def recipIntegral (x : ℝ) : ℝ :=
  (7 / 5) * (Real.log (Real.log x) - 1 / Real.log x)
noncomputable def weightedPrimeSum (B Q : ℕ) : ℝ :=
  ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q), Real.log q * recipWeight q

lemma hasDerivAt_recipWeight {x : ℝ} (hx : 1 < x) :
    HasDerivAt recipWeight (-(Real.log x + 1) / (x ^ 2 * Real.log x ^ 2)) x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hd := (hasDerivAt_const x (1 : ℝ)).div
    ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne'))
    (by simp [hx0.ne', hlog.ne'])
  convert hd using 1 <;> try rfl
  field_simp
  simp
  ring

lemma hasDerivAt_recipIntegral {x : ℝ} (hx : 1 < x) :
    HasDerivAt recipIntegral
      ((7 / 5) * (Real.log x + 1) / (x * Real.log x ^ 2)) x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hl := Real.hasDerivAt_log hx0.ne'
  have hd := ((hl.log hlog.ne').sub ((hasDerivAt_const x (1 : ℝ)).div hl hlog.ne')).const_mul (7 / 5)
  convert hd using 1 <;> try rfl
  field_simp
  ring

lemma recipWeight_antitoneOn {x : ℝ} (hx : 1 < x) :
    AntitoneOn recipWeight (Set.Ici x) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici x)
  · intro y hy
    exact (hasDerivAt_recipWeight (lt_of_lt_of_le hx hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_recipWeight (lt_trans hx hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy1 : 1 < y := lt_trans hx hy
    rw [(hasDerivAt_recipWeight hy1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_pos hy1]) (by positivity)

lemma recipIntegral_step {x : ℝ} (hx : 1 < x) :
    (7 / 5) * x * (recipWeight x - recipWeight (x + 1)) ≤
      recipIntegral (x + 1) - recipIntegral x := by
  let g : ℝ → ℝ := fun y => recipIntegral y + (7 / 5) * x * recipWeight y
  have hg : ∀ y, 1 < y → HasDerivAt g
      (((7 / 5) * (y - x)) * ((Real.log y + 1) / (y ^ 2 * Real.log y ^ 2))) y := by
    intro y hy
    have hd := (hasDerivAt_recipIntegral hy).add
      ((hasDerivAt_recipWeight hy).const_mul ((7 / 5) * x))
    have hy0 : 0 < y := by linarith
    have hlog : 0 < Real.log y := Real.log_pos hy
    convert hd using 1 <;> first | rfl | (field_simp <;> ring)
  have hmono : MonotoneOn g (Set.Icc x (x + 1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x (x + 1))
    · intro y hy
      exact (hg y (by linarith [hy.1])).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hg y (by linarith [hy.1])).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy1 : 1 < y := by linarith [hy.1]
      rw [(hg y hy1).deriv]
      have hl := (Real.log_pos hy1).le
      apply mul_nonneg
      · positivity [sub_nonneg.mpr hy.1.le]
      · positivity
  have ht := hmono (show x ∈ Set.Icc x (x + 1) by constructor <;> linarith)
    (show x + 1 ∈ Set.Icc x (x + 1) by constructor <;> linarith) (by linarith)
  dsimp [g] at ht
  linarith

lemma theta_nat_succ (n : ℕ) :
    Chebyshev.theta (n + 1 : ℕ) = Chebyshev.theta n +
      if (n + 1).Prime then Real.log (n + 1 : ℕ) else 0 := by
  simp only [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
    sum_filter, sum_range_succ]

lemma weightedPrimeSum_succ (B Q : ℕ) (hBQ : B ≤ Q) :
    weightedPrimeSum B (Q + 1) = weightedPrimeSum B Q +
      if (Q + 1).Prime then Real.log (Q + 1 : ℕ) * recipWeight (Q + 1 : ℕ) else 0 := by
  unfold weightedPrimeSum
  rw [sum_filter, sum_filter, sum_range_succ]
  congr 1
  by_cases hp : (Q + 1).Prime
  · rw [if_pos ⟨hp, by omega⟩, if_pos hp]
  · rw [if_neg (fun h => hp h.1), if_neg hp]

lemma weightedPrimeSum_le_aux (B : ℕ) (hB : (1 : ℝ) < B) :
    ∀ Q, B ≤ Q → weightedPrimeSum B Q ≤ recipIntegral Q - recipIntegral B -
      Chebyshev.theta B * recipWeight B + Chebyshev.theta Q * recipWeight Q := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base =>
    have he : weightedPrimeSum B B = 0 := by
      unfold weightedPrimeSum
      apply sum_eq_zero
      intro q hq
      simp only [mem_filter, mem_range] at hq
      omega
    rw [he]
    linarith
  | succ Q hBQ ih =>
    have hQ1 : (1 : ℝ) < Q := lt_of_lt_of_le hB (by exact_mod_cast hBQ)
    have hθ := theta_le_seven_fifths Q (by positivity)
    have hmono := recipWeight_antitoneOn hQ1 Set.self_mem_Ici
      (show (Q : ℝ) + 1 ∈ Set.Ici (Q : ℝ) by simp) (by linarith)
    have hs := recipIntegral_step hQ1
    have hm := mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr hmono)
    rw [weightedPrimeSum_succ B Q hBQ, theta_nat_succ]
    push_cast
    split_ifs <;> nlinarith

/-- An elementary reciprocal-prime tail from Chebyshev's theta bounds. -/
theorem weightedPrimeSum_le (B Q : ℕ) (hB : (1 : ℝ) < B) (hBQ : B ≤ Q)
    (hθB : (B : ℝ) / 2 ≤ Chebyshev.theta B) :
    weightedPrimeSum B Q ≤ (7 / 5) * Real.log (Real.log Q / Real.log B) +
      (9 / 10) / Real.log B := by
  have hQ1 : (1 : ℝ) < Q := lt_of_lt_of_le hB (by exact_mod_cast hBQ)
  have hB0 : (0 : ℝ) < B := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hLB : 0 < Real.log B := Real.log_pos hB
  have hLQ : 0 < Real.log Q := Real.log_pos hQ1
  have ht := weightedPrimeSum_le_aux B hB Q hBQ
  have hθQ := mul_le_mul_of_nonneg_right (theta_le_seven_fifths Q hQ0.le)
    (show 0 ≤ recipWeight Q by unfold recipWeight; positivity)
  have hθB' := mul_le_mul_of_nonneg_right hθB
    (show 0 ≤ recipWeight B by unfold recipWeight; positivity)
  have he : recipIntegral Q - recipIntegral B - (B : ℝ) / 2 * recipWeight B +
      (7 / 5) * Q * recipWeight Q =
      (7 / 5) * Real.log (Real.log Q / Real.log B) + (9 / 10) / Real.log B := by
    rw [Real.log_div hLQ.ne' hLB.ne']
    unfold recipIntegral recipWeight
    field_simp
    ring
  rw [← he]
  linarith

#print axioms theta_le_seven_fifths
#print axioms thirteen_lt_log_B
#print axioms log_B_add_one_lt_fifteen
#print axioms theta_B_lower
#print axioms hasDerivAt_recipWeight
#print axioms hasDerivAt_recipIntegral
#print axioms recipWeight_antitoneOn
#print axioms recipIntegral_step
#print axioms theta_nat_succ
#print axioms weightedPrimeSum_succ
#print axioms weightedPrimeSum_le_aux
#print axioms weightedPrimeSum_le
end SchroederCovering.TQ024U
