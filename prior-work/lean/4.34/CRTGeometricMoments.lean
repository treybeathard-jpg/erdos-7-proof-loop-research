import CRTStochasticTail
import CRTLeafDPLink

open scoped BigOperators

namespace CRTGeometricMoments

open PhysicalConvex CRTStochasticTail

private theorem telescoping_upper (f Q : ℕ → ℚ) (N : ℕ) {x : ℚ} (hx : 0 ≤ x)
    (hQ : 0 ≤ Q N) (hstep : ∀ j, Q j - x * Q (j+1) = f j) :
    (∑ j ∈ Finset.range N, f j * x ^ j) ≤ Q 0 := by
  have hs (j : ℕ) : f j * x ^ j = -(x ^ (j+1) * Q (j+1) - x ^ j * Q j) := by
    rw [← hstep, pow_succ]
    ring
  simp_rw [hs]
  rw [Finset.sum_neg_distrib, Finset.sum_range_sub (fun j => x^j * Q j),
    pow_zero, one_mul, neg_sub]
  exact sub_le_self _ (mul_nonneg (pow_nonneg hx _) hQ)

theorem geometric_first_bound (N : ℕ) {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑ j ∈ Finset.range N, x^j) ≤ 1 / (1-x) := by
  have hpos : 0 < 1-x := sub_pos.mpr hx1
  have hstep (j : ℕ) :
      (fun _ : ℕ => (1 : ℚ)/(1-x)) j - x * (fun _ : ℕ => (1 : ℚ)/(1-x)) (j+1) = 1 := by
    change 1/(1-x) - x * (1/(1-x)) = 1
    rw [mul_one_div, ← sub_div, div_self hpos.ne']
  simpa only [one_mul] using telescoping_upper (fun _ => 1) (fun _ => 1/(1-x)) N hx
    (div_nonneg zero_le_one hpos.le) hstep

private def cubePotential (x j : ℚ) :=
  (3*j^2 + 9*j + 7)/(1-x) + (6*j+12)*x/(1-x)^2 + 6*x^2/(1-x)^3

theorem geometric_third_bound (N : ℕ) {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑ j ∈ Finset.range N, (((j : ℚ)+2)^3 - ((j : ℚ)+1)^3) * x^j) ≤
      (7-2*x+x^2)/(1-x)^3 := by
  have hz : 0 < 1-x := sub_pos.mpr hx1
  have hpos : 0 ≤ cubePotential x (N : ℚ) := by
    unfold cubePotential
    positivity
  have hstep (j : ℕ) :
      cubePotential x (j : ℚ) - x * cubePotential x ((j+1 : ℕ) : ℚ) =
        ((j : ℚ)+2)^3 - ((j : ℚ)+1)^3 := by
    push_cast
    unfold cubePotential
    field_simp [hz.ne']
    ring
  refine (telescoping_upper _ (fun j => cubePotential x (j : ℚ)) N hx hpos hstep).trans_eq ?_
  norm_num [cubePotential]
  field_simp [hz.ne']
  ring

theorem count_moment_bounds {α : Type*} [Fintype α]
    (u : α → ℚ) (hu : ∑ a, u a = 1)
    (A : α → ℕ) (N : ℕ) (hA : ∀ a, A a ≤ N)
    {c x : ℚ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hx1 : x < 1)
    (htail : ∀ j ∈ Finset.range N,
      prob u (fun a => decide (j < A a)) ≤ c * x^j) :
    expect u (fun a => (A a : ℚ) + 1) ≤ 1 + c/(1-x) ∧
      expect u (fun a => ((A a : ℚ) + 1)^3) ≤ 1 + c * ((7-2*x+x^2)/(1-x)^3) := by
  constructor
  · rw [expect_eq_tail_sum u hu A N hA (fun j => (j : ℚ)+1)]
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul]
    apply add_le_add_right
    calc
      _ ≤ ∑ j ∈ Finset.range N, c*x^j := Finset.sum_le_sum htail
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← mul_one_div]
        exact mul_le_mul_of_nonneg_left (geometric_first_bound N hx hx1) hc
  · rw [expect_eq_tail_sum u hu A N hA (fun j => ((j : ℚ)+1)^3)]
    simp only [Nat.cast_zero, zero_add, one_pow, Nat.cast_add, Nat.cast_one]
    apply add_le_add_right
    have ht (j : ℕ) : (j : ℚ) + 1 + 1 = (j : ℚ) + 2 := by ring
    simp_rw [ht]
    calc
      _ ≤ ∑ j ∈ Finset.range N, c * ((((j : ℚ)+2)^3 - ((j : ℚ)+1)^3) * x^j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_left_comm c]
        apply mul_le_mul_of_nonneg_left (htail j hj)
        apply sub_nonneg.mpr
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_third_bound N hx hx1) hc

open CoverCRTProjection CRTLeafRational CRTLeafOccupancy CRTLeafDPLink CRTReverseInduction CRTLeafScalarScore

/-- Full moments of the actual one-prime factor, with no truncation used in
the small-state transition. The resulting constants are those of the
geometric upper envelope with reciprocal prime as its common ratio. -/
theorem axisFactor_moment_upper (P : Finset Phase) {M : ℕ}
    (r : M.primeFactors) (hfive : 5 ≤ r.val) :
    let u := auxAxisWeight M (leafDenom P) r.val
    let A := fun y => (axisFactor P r.val y : ℚ)
    let c := firstAt P r.val
    let x := 1/(r.val : ℚ)
    expect u A ≤ 1 + c/(1-x) ∧
      expect u (fun y => (A y)^3) ≤ 1 + c * ((7-2*x+x^2)/(1-x)^3) := by
  dsimp only
  let A := fun y => axisFactor (M := M) P r.val y - 1
  let u := auxAxisWeight M (leafDenom P) r.val
  let N := M.factorization r.val
  let c := firstAt P r.val
  let x := (1 : ℚ)/(r.val : ℚ)
  have hpr := Nat.prime_of_mem_primeFactors r.property
  have hprq : (1 : ℚ) < (r.val : ℚ) := by exact_mod_cast hpr.one_lt
  have hprpos : (0 : ℚ) < (r.val : ℚ) := by linarith
  have hN (y : AuxAxis M (leafDenom P) r.val) : A y ≤ N := by
    unfold A axisFactor
    rw [dite_eq_left r.property, Finset.card_insert_of_notMem]
    · rw [Nat.add_sub_cancel]
      have hc := Finset.card_filter_le (Finset.Icc 1 N)
        (fun e => (auxAxisEquivPos r.property y).val < leafDepthLimit P r e)
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc
    · simp
  have ht (j : ℕ) (hj : j ∈ Finset.range N) :
      prob u (fun y => decide (j < A y)) ≤ c*x^j := by
    have hjN : j+1 ≤ N := Finset.mem_range.mp hj
    have ht' := axisFactor_prime_tail P r hfive (e := j+1) (Nat.succ_pos _)
    rw [ite_eq_left hjN, depthCapAt_eq_firstAt_div_pow P r.val _ (Nat.succ_pos _)] at ht'
    simp only [Nat.succ_sub_one] at ht'
    have hev : (fun y => decide (j < A y)) =
        (fun y => decide (j+1+1 ≤ axisFactor P r.val y)) := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, A]
      omega
    rw [hev, ht']
    change firstAt P r.val / (r.val : ℚ)^j ≤ firstAt P r.val * (1/(r.val : ℚ))^j
    exact le_of_eq (by rw [div_pow, one_pow, mul_one_div])
  have hm := count_moment_bounds u (auxAxisWeight_sum_one M (leafDenom P)
    (leafDenom_pos P) r.val) A N hN (firstAt_nonneg_le_one P hfive hpr).1
    (div_nonneg zero_le_one hprpos.le) ((div_lt_one hprpos).mpr hprq) ht
  have hAeq (y : AuxAxis M (leafDenom P) r.val) :
      (A y : ℚ) + 1 = (axisFactor P r.val y : ℚ) := by
    have hpos := axisFactor_pos P r.val y
    change ((axisFactor P r.val y - 1 : ℕ) : ℚ) + 1 = _
    rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]
  simpa only [hAeq] using hm

#print axioms count_moment_bounds
#print axioms axisFactor_moment_upper

end CRTGeometricMoments
