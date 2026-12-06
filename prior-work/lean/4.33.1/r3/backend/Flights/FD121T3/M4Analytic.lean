module

public import Flights.FD121T3.M4M5Proposals

/-!
# M4 analytic core: the weighted prime sum above `B`

Conditional on Rosser–Schoenfeld Theorem 1 (an explicit hypothesis), for every natural `B`
with `log B ≥ 5` and every `Q`:
`∑_{B < q ≤ Q, q prime} (log q / log B)^14 / q^3 ≤ P3(log B)/B^2 - π(B)/B^3`.

The proof is a finite summation by parts with an explicit antiderivative
`G(y) = -R(log y)/y^2` of `U(y)·(-F'(y))`, where `F(y) = (log y)^14/y^3` and
`U(y) = (y/log y)(1 + 3/(2 log y))` is the Theorem 1 majorant of `π`. The positive terminal
term `π(Q)F(Q)` is absorbed by the inequality `G(Q) + U(Q)F(Q) ≤ 0`; no boundary term is
discarded. Internal helper lemmas only.
-/

@[expose] public section

namespace SchroederCovering

namespace M4

open Finset Real Polynomial

/-- The antiderivative polynomial `R(L) = (3/2)L^13 + 5L^12 + 39·J11-polynomial`. -/
noncomputable def Rpoly : Polynomial ℝ :=
  C (3/2) * X^13 + C 5 * X^12 + C (39/2) * X^11 + C (429/4) * X^10 + C (2145/4) * X^9 +
  C (19305/8) * X^8 + C (19305/2) * X^7 + C (135135/4) * X^6 + C (405405/4) * X^5 +
  C (2027025/8) * X^4 + C (2027025/4) * X^3 + C (6081075/8) * X^2 + C (6081075/8) * X +
  C (6081075/16)

lemma Rpoly_ode (L : ℝ) :
    2 * Rpoly.eval L - (derivative Rpoly).eval L = 3 * L^13 - 19/2 * L^12 - 21 * L^11 := by
  simp [Rpoly]
  ring

lemma tailP3_eq (L : ℝ) (hL : 0 < L) : tailP3 L = Rpoly.eval L / L^14 := by
  unfold tailP3
  simp [Rpoly, Finset.sum_range_succ, Nat.descFactorial]
  field_simp
  ring

lemma Rpoly_ge (L : ℝ) (hL : 0 ≤ L) : L^13 + 3/2 * L^12 ≤ Rpoly.eval L := by
  simp [Rpoly]
  nlinarith [pow_nonneg hL 13, pow_nonneg hL 12, pow_nonneg hL 11, pow_nonneg hL 10,
    pow_nonneg hL 9, pow_nonneg hL 8, pow_nonneg hL 7, pow_nonneg hL 6, pow_nonneg hL 5,
    pow_nonneg hL 4, pow_nonneg hL 3, pow_nonneg hL 2, pow_le_pow_left₀ hL le_rfl 12]

/-- `P3` is antitone on `(0, ∞)`. -/
lemma tailP3_anti {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L) : tailP3 L ≤ tailP3 ℓ := by
  have hL : 0 < L := lt_of_lt_of_le hℓ hℓL
  unfold tailP3
  have h1 : 3 / (2 * L) ≤ 3 / (2 * ℓ) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by linarith)
  have h2 : 5 / L ^ 2 ≤ 5 / ℓ ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ hℓ.le hℓL 2)
  have h3 : ∑ j ∈ range 12, (Nat.descFactorial 11 j : ℝ) / (2 ^ j * L ^ (j + 3)) ≤
      ∑ j ∈ range 12, (Nat.descFactorial 11 j : ℝ) / (2 ^ j * ℓ ^ (j + 3)) := by
    refine sum_le_sum fun j _ => div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hℓ.le hℓL _) (by positivity)
  linarith

/-! ## The three real functions -/

/-- `F(y) = (log y)^14 / y^3`. -/
noncomputable def Ff (y : ℝ) : ℝ := Real.log y ^ 14 / y ^ 3

/-- `G(y) = -R(log y)/y^2`. -/
noncomputable def Gf (y : ℝ) : ℝ := -(Rpoly.eval (Real.log y)) / y ^ 2

/-- Theorem 1 majorant `U(y) = (y / log y)(1 + 3/(2 log y))`. -/
noncomputable def Uf (y : ℝ) : ℝ := y / Real.log y * (1 + 3 / (2 * Real.log y))

lemma hasDerivAt_Ff {y : ℝ} (hy : 0 < y) :
    HasDerivAt Ff ((14 * Real.log y ^ 13 - 3 * Real.log y ^ 14) / y ^ 4) y := by
  have h := ((Real.hasDerivAt_log hy.ne').pow 14).div ((hasDerivAt_id y).pow 3)
    (by simp [hy.ne'])
  convert h using 1 <;> try rfl
  field_simp
  simp
  ring

lemma hasDerivAt_Gf {y : ℝ} (hy : 0 < y) :
    HasDerivAt Gf ((3 * Real.log y ^ 13 - 19/2 * Real.log y ^ 12 - 21 * Real.log y ^ 11) / y ^ 3)
      y := by
  have hR := (Rpoly.hasDerivAt (Real.log y)).comp y (Real.hasDerivAt_log hy.ne')
  have h := (hR.neg).div ((hasDerivAt_id y).pow 2) (by simp [hy.ne'])
  have e := Rpoly_ode (Real.log y)
  convert h using 1 <;> try rfl
  field_simp
  simp
  linear_combination (-2 * y ^ 4) * e

lemma hasDerivAt_Uf {y : ℝ} (hy : 1 < y) :
    HasDerivAt Uf ((Real.log y - 1) / Real.log y ^ 2 + 3 * (Real.log y - 2) /
      (2 * Real.log y ^ 3)) y := by
  have hy0 : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos hy
  have hlog := Real.hasDerivAt_log hy0.ne'
  have h1 := (hasDerivAt_id y).div hlog hL.ne'
  have h2 := ((hasDerivAt_id y).const_mul 3).div ((hlog.pow 2).const_mul 2) (by simp [hL.ne'])
  have h := h1.add h2
  have e : Uf = fun z => id z / Real.log z + 3 * id z / (2 * Real.log z ^ 2) := by
    funext z
    simp only [Uf, id]
    by_cases hz : Real.log z = 0
    · simp [hz]
    · field_simp
  rw [e]
  convert h using 1 <;> try rfl
  field_simp
  simp
  ring

/-! ## Monotonicity facts on `[e^5, ∞)` -/

lemma one_lt_of_log {x : ℝ} (hx0 : 0 < x) (hx : 0 < Real.log x) : 1 < x := by
  by_contra h
  push_neg at h
  have := Real.log_le_log hx0 h
  rw [Real.log_one] at this
  linarith

lemma Uf_mono {x y : ℝ} (hx0 : 0 < x) (hx : 2 ≤ Real.log x) (hxy : x ≤ y) : Uf x ≤ Uf y := by
  have hx1 : 1 < x := one_lt_of_log hx0 (by linarith)
  have hS : MonotoneOn Uf (Set.Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x)
    · intro z hz
      have hz1 : 1 < z := lt_of_lt_of_le hx1 hz
      exact (hasDerivAt_Uf hz1).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz1 : 1 < z := lt_of_lt_of_le hx1 (le_of_lt hz)
      exact (hasDerivAt_Uf hz1).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz1 : 1 < z := lt_of_lt_of_le hx1 (le_of_lt hz)
      rw [(hasDerivAt_Uf hz1).deriv]
      have hLz : 2 ≤ Real.log z := le_trans hx (Real.log_le_log (by linarith) (le_of_lt hz))
      have hL0 : 0 < Real.log z := by linarith
      have : 0 ≤ (Real.log z - 1) / Real.log z ^ 2 := div_nonneg (by linarith) (by positivity)
      have : 0 ≤ 3 * (Real.log z - 2) / (2 * Real.log z ^ 3) :=
        div_nonneg (by linarith) (by positivity)
      linarith
  exact hS (Set.self_mem_Ici) hxy hxy

lemma Ff_anti {x : ℝ} (hx0 : 0 < x) (hx : 5 ≤ Real.log x) : Ff (x + 1) ≤ Ff x := by
  have hx1 : 1 < x := one_lt_of_log hx0 (by linarith)
  have hS : AntitoneOn Ff (Set.Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x)
    · intro z hz
      exact (hasDerivAt_Ff (by linarith [Set.mem_Ici.1 hz])).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      exact (hasDerivAt_Ff (by linarith [Set.mem_Ioi.1 hz])).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := by linarith [Set.mem_Ioi.1 hz]
      rw [(hasDerivAt_Ff hz0).deriv]
      have hLz : 5 ≤ Real.log z := le_trans hx (Real.log_le_log hx0 (le_of_lt hz))
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : 0 ≤ Real.log z ^ 13 := by positivity
      nlinarith
  exact hS Set.self_mem_Ici (by simp) (by linarith)

lemma Gf_deriv_eq {y : ℝ} (hy : 1 < y) :
    (3 * Real.log y ^ 13 - 19/2 * Real.log y ^ 12 - 21 * Real.log y ^ 11) / y ^ 3 =
      Uf y * ((3 * Real.log y ^ 14 - 14 * Real.log y ^ 13) / y ^ 4) := by
  have hL : 0 < Real.log y := Real.log_pos hy
  have hy0 : 0 < y := by linarith
  unfold Uf
  field_simp
  ring

/-- **Step inequality**: `U(x)(F(x) - F(x+1)) ≤ G(x+1) - G(x)` for `log x ≥ 5`. -/
lemma step_ineq {x : ℝ} (hx0 : 0 < x) (hx : 5 ≤ Real.log x) :
    Uf x * (Ff x - Ff (x + 1)) ≤ Gf (x + 1) - Gf x := by
  have hx1 : 1 < x := one_lt_of_log hx0 (by linarith)
  let φ : ℝ → ℝ := fun y => Gf y + Uf x * Ff y
  have hφd : ∀ y, 1 < y → HasDerivAt φ
      ((Uf y - Uf x) * ((3 * Real.log y ^ 14 - 14 * Real.log y ^ 13) / y ^ 4)) y := by
    intro y hy
    have h := (hasDerivAt_Gf (by linarith : (0:ℝ) < y)).add
      ((hasDerivAt_Ff (by linarith : (0:ℝ) < y)).const_mul (Uf x))
    convert h using 1 <;> try rfl
    rw [Gf_deriv_eq hy]
    ring
  have hS : MonotoneOn φ (Set.Icc x (x + 1)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x (x + 1))
    · intro z hz
      exact (hφd z (by linarith [hz.1])).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hφd z (by linarith [hz.1])).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hφd z (by linarith [hz.1])).deriv]
      have hz0 : 0 < z := by linarith [hz.1]
      have hLz : 5 ≤ Real.log z := le_trans hx (Real.log_le_log hx0 (le_of_lt hz.1))
      have hU : 0 ≤ Uf z - Uf x := by
        linarith [Uf_mono hx0 (by linarith) (le_of_lt hz.1)]
      apply mul_nonneg hU
      apply div_nonneg _ (by positivity)
      have : 0 ≤ Real.log z ^ 13 := by positivity
      nlinarith
  have := hS ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  simp only [φ] at this
  linarith

/-- **Terminal inequality**: `G(y) + U(y)F(y) ≤ 0` for `y > 1`. -/
lemma terminal_ineq {y : ℝ} (hy : 1 < y) : Gf y + Uf y * Ff y ≤ 0 := by
  have hL : 0 < Real.log y := Real.log_pos hy
  have hy0 : 0 < y := by linarith
  have hR := Rpoly_ge (Real.log y) hL.le
  have e : Uf y * Ff y = (Real.log y ^ 13 + 3/2 * Real.log y ^ 12) / y ^ 2 := by
    unfold Uf Ff
    field_simp
  rw [e]
  unfold Gf
  rw [neg_div, ← sub_eq_neg_add, sub_nonpos]
  exact div_le_div_of_nonneg_right hR (by positivity)

/-! ## Summation by parts over the primes -/

/-- The weighted prime sum over `(B, Q]`, with weight `F`. -/
noncomputable def primeSum (B Q : ℕ) : ℝ :=
  ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q), Ff q

lemma primeSum_succ (B Q : ℕ) (hBQ : B ≤ Q) :
    primeSum B (Q + 1) = primeSum B Q + if (Q + 1).Prime then Ff (Q + 1 : ℕ) else 0 := by
  unfold primeSum
  rw [sum_filter, sum_filter, sum_range_succ]
  congr 1
  by_cases hp : (Q + 1).Prime
  · rw [if_pos ⟨hp, by omega⟩, if_pos hp]
  · rw [if_neg (fun h => hp h.1), if_neg hp]

lemma primeCounting_succ' (Q : ℕ) :
    (Nat.primeCounting (Q + 1) : ℝ) = Nat.primeCounting Q + if (Q + 1).Prime then 1 else 0 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  split_ifs <;> simp

/-- Summation by parts with the Theorem 1 majorant. -/
lemma primeSum_le_aux (hT1 : RosserSchoenfeldThm1) (B : ℕ) (hB : 5 ≤ Real.log B) :
    ∀ Q, B ≤ Q → primeSum B Q ≤ Gf Q - Gf B - Nat.primeCounting B * Ff B +
      Nat.primeCounting Q * Ff Q := by
  have hB0 : (0 : ℝ) < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hB; linarith
    · exact_mod_cast h
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base =>
    have : primeSum B B = 0 := by
      unfold primeSum
      apply sum_eq_zero
      intro q hq
      simp only [mem_filter, mem_range] at hq
      omega
    rw [this]; linarith
  | succ Q hBQ ih =>
    have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le hB0 (by exact_mod_cast hBQ)
    have hLQ : 5 ≤ Real.log Q := le_trans hB (Real.log_le_log hB0 (by exact_mod_cast hBQ))
    have hQ1 : (1 : ℝ) < Q := one_lt_of_log hQ0 (by linarith)
    have hπ : (Nat.primeCounting Q : ℝ) ≤ Uf Q := by
      have := hT1 Q hQ1
      rw [Nat.floor_natCast] at this
      exact le_of_lt this
    have hF := Ff_anti hQ0 hLQ
    have hst := step_ineq hQ0 hLQ
    have hmul : (Nat.primeCounting Q : ℝ) * (Ff Q - Ff (Q + 1)) ≤ Uf Q * (Ff Q - Ff (Q + 1)) :=
      mul_le_mul_of_nonneg_right hπ (by linarith)
    rw [primeSum_succ B Q hBQ, primeCounting_succ']
    push_cast
    split_ifs <;> nlinarith

/-- **Analytic core of M4.** -/
theorem primeSum_le (hT1 : RosserSchoenfeldThm1) (B : ℕ) (hB : 5 ≤ Real.log B) (Q : ℕ) :
    primeSum B Q ≤ -Gf B - Nat.primeCounting B * Ff B := by
  have hB0 : (0 : ℝ) < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hB; linarith
    · exact_mod_cast h
  have hmono : primeSum B Q ≤ primeSum B (max Q B) := by
    unfold primeSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, mem_range] at hq ⊢
      exact ⟨by omega, hq.2⟩
    · intro q _ _
      unfold Ff
      positivity
  have h := primeSum_le_aux hT1 B hB (max Q B) (le_max_right _ _)
  have hM0 : (0 : ℝ) < (max Q B : ℕ) := lt_of_lt_of_le hB0 (by exact_mod_cast le_max_right Q B)
  have hLM : 5 ≤ Real.log (max Q B : ℕ) :=
    le_trans hB (Real.log_le_log hB0 (by exact_mod_cast le_max_right Q B))
  have hM1 : (1 : ℝ) < (max Q B : ℕ) := one_lt_of_log hM0 (by linarith)
  have hπ : (Nat.primeCounting (max Q B) : ℝ) ≤ Uf (max Q B : ℕ) := by
    have := hT1 _ hM1
    rw [Nat.floor_natCast] at this
    exact le_of_lt this
  have hT := terminal_ineq hM1
  have hFn : 0 ≤ Ff (max Q B : ℕ) := by unfold Ff; positivity
  have := mul_le_mul_of_nonneg_right hπ hFn
  linarith

/-- **M4 prime-sum bound** in the normalised form used by `tailMultiplier`. -/
theorem prime_tail_sum (hT1 : RosserSchoenfeldThm1) (B : ℕ) (hB : 5 ≤ Real.log B) (Q : ℕ) :
    ∑ q ∈ (range (Q + 1)).filter (fun q => q.Prime ∧ B < q),
        (Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3 ≤
      tailP3 (Real.log B) / (B : ℝ) ^ 2 - (Nat.primeCounting B : ℝ) / (B : ℝ) ^ 3 := by
  have hB0 : (0 : ℝ) < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hB; linarith
    · exact_mod_cast h
  have hL0 : 0 < Real.log B := by linarith
  have e : ∀ q : ℕ, (Real.log q / Real.log B) ^ 14 / (q : ℝ) ^ 3 =
      Ff q / Real.log B ^ 14 := by
    intro q; unfold Ff; rw [div_pow]; field_simp
  simp_rw [e]
  rw [← sum_div]
  have h := primeSum_le hT1 B hB Q
  unfold primeSum at h
  rw [div_le_iff₀ (by positivity), tailP3_eq _ hL0]
  have : (tailP3 (Real.log B) / (B : ℝ) ^ 2 - (Nat.primeCounting B : ℝ) / (B : ℝ) ^ 3) *
      Real.log B ^ 14 = -Gf B - Nat.primeCounting B * Ff B := by
    rw [tailP3_eq _ hL0]
    unfold Gf Ff
    field_simp
  rw [← tailP3_eq _ hL0, this]
  exact h

end M4

end SchroederCovering
