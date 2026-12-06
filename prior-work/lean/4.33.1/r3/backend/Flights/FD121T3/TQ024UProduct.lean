module
public import Flights.FD121T3.TQ024UChebyshevTail
@[expose] public section
namespace SchroederCovering.TQ024U
open Finset Real

noncomputable def tailPrimeProduct (B Q : ℕ) : ℝ :=
  ∏ p ∈ (range (Q + 1)).filter (fun p => p.Prime ∧ B < p),
    ((p : ℝ) / ((p : ℝ) - 1))

lemma log_prime_factor_le (p : ℕ) (hp : 101 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (101 / 100) * (Real.log p * recipWeight p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpr : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog := Real.log_pos hp1
  have ht := Real.log_le_sub_one_of_pos (div_pos hp0 (by linarith : 0 < (p : ℝ) - 1))
  have hpm : (p : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have he : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by field_simp [hpm]; ring
  have he2 : Real.log p * recipWeight p = 1 / (p : ℝ) := by
    unfold recipWeight
    field_simp
  rw [he] at ht
  rw [he2]
  refine le_trans ht ?_
  rw [mul_one_div, div_le_div_iff₀ (by linarith) hp0]
  nlinarith

lemma tailPrimeProduct_pos (B Q : ℕ) : 0 < tailPrimeProduct B Q := by
  unfold tailPrimeProduct
  apply prod_pos
  intro p hp
  simp only [mem_filter, mem_range] at hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
  exact div_pos (by linarith) (by linarith)

lemma log_tailPrimeProduct_le (Q : ℕ) (hQ : 600000 ≤ Q) :
    Real.log (tailPrimeProduct 600000 Q) ≤ (101 / 100) *
      ((7 / 5) * Real.log (Real.log Q / Real.log (600000 : ℕ)) +
        (9 / 10) / Real.log (600000 : ℕ)) := by
  have hw := weightedPrimeSum_le 600000 Q (by norm_num) hQ theta_B_lower
  calc Real.log (tailPrimeProduct 600000 Q)
      = ∑ p ∈ (range (Q + 1)).filter (fun p => p.Prime ∧ 600000 < p),
          Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
        unfold tailPrimeProduct
        apply Real.log_prod
        intro p hp
        simp only [mem_filter, mem_range] at hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
        exact ne_of_gt (div_pos (by linarith) (by linarith))
    _ ≤ ∑ p ∈ (range (Q + 1)).filter (fun p => p.Prime ∧ 600000 < p),
          (101 / 100) * (Real.log p * recipWeight p) := by
        apply sum_le_sum
        intro p hp
        simp only [mem_filter, mem_range] at hp
        exact log_prime_factor_le p (by omega)
    _ = (101 / 100) * weightedPrimeSum 600000 Q := by
        unfold weightedPrimeSum
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by norm_num)

/-- An unconditional, deliberately coarse replacement for the powered Mertens ratio. -/
theorem tailPrimeProduct_pow_le (Q : ℕ) (hQ : 600000 ≤ Q) :
    tailPrimeProduct 600000 Q ^ 14 ≤
      3 * (Real.log Q / Real.log (600000 : ℕ)) ^ 20 := by
  have hLB : 0 < Real.log (600000 : ℕ) := lt_trans (by norm_num) thirteen_lt_log_B
  have hLQ : Real.log (600000 : ℕ) ≤ Real.log Q :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hQ)
  have hratio : 1 ≤ Real.log Q / Real.log (600000 : ℕ) :=
    (le_div_iff₀ hLB).2 (by simpa using hLQ)
  have hlogratio : 0 ≤ Real.log (Real.log Q / Real.log (600000 : ℕ)) :=
    Real.log_nonneg hratio
  have hprod := tailPrimeProduct_pos 600000 Q
  have hmain := log_tailPrimeProduct_le Q hQ
  have hc : (14 : ℝ) * (101 / 100) * ((9 / 10) / Real.log (600000 : ℕ)) ≤ 1 := by
    have hl := thirteen_lt_log_B
    norm_num only [Nat.cast_ofNat] at hl
    rw [mul_div_assoc', div_le_iff₀ hLB]
    norm_num
    linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  apply (Real.log_le_log_iff (pow_pos hprod 14) (by positivity)).1
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith

#print axioms log_prime_factor_le
#print axioms tailPrimeProduct_pos
#print axioms log_tailPrimeProduct_le
#print axioms tailPrimeProduct_pow_le
end SchroederCovering.TQ024U
