import Flights.F20261205Head357.Target

namespace E7

open Finset BigOperators

private theorem bilinear_mod3_core
    (pR pB uR uB vR vB : ℚ)
    (hpR0 : 0 ≤ pR) (hpB0 : 0 ≤ pB) (hpSum : pR + pB = 1)
    (hpR : pR ≤ 2 / 3) (hpB : pB ≤ 2 / 3)
    (huR0 : 0 ≤ uR) (huB0 : 0 ≤ uB) (huSum : uR + uB ≤ 1 / 3)
    (hvR0 : 0 ≤ vR) (hvB0 : 0 ≤ vB) (hvSum : vR + vB ≤ 1 / 5) :
    pR * (uR + vR - uR * vR) + pB * (uB + vB - uB * vB) ≤ 14 / 45 := by
  -- Step 1: raising uB to 1/3 - uR and vB to 1/5 - vR only increases uB + vB - uB*vB
  have huB_le : uB ≤ 1 / 3 - uR := by linarith
  have hvB_le : vB ≤ 1 / 5 - vR := by linarith
  have h1 : uB + vB - uB * vB ≤ (1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR) := by
    have hdiff : ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR))
        - (uB + vB - uB * vB)
        = (1 - (1 / 5 - vR)) * ((1 / 3 - uR) - uB) + (1 - uB) * ((1 / 5 - vR) - vB) := by
      ring
    nlinarith
  have hstep1 :
      pR * (uR + vR - uR * vR) + pB * (uB + vB - uB * vB)
      ≤ pR * (uR + vR - uR * vR)
        + pB * ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR)) := by
    nlinarith
  -- Step 2: The RHS is bilinear in (uR, vR) on [0, 1/3] x [0, 1/5], hence convex combination of the 4 corners!
  have h_id :
      pR * (uR + vR - uR * vR)
        + pB * ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR))
      = (3 * uR) * (5 * vR) * (pR * (7 / 15))
        + (3 * uR) * (1 - 5 * vR) * (pR * (1 / 3) + pB * (1 / 5))
        + (1 - 3 * uR) * (5 * vR) * (pR * (1 / 5) + pB * (1 / 3))
        + (1 - 3 * uR) * (1 - 5 * vR) * (pB * (7 / 15)) := by
    ring
  have hc1 : pR * (7 / 15) ≤ 14 / 45 := by linarith
  have hc2 : pR * (1 / 3) + pB * (1 / 5) ≤ 14 / 45 := by linarith
  have hc3 : pR * (1 / 5) + pB * (1 / 3) ≤ 14 / 45 := by linarith
  have hc4 : pB * (7 / 15) ≤ 14 / 45 := by linarith
  have hw1 : 0 ≤ (3 * uR) * (5 * vR) := by nlinarith
  have hw2 : 0 ≤ (3 * uR) * (1 - 5 * vR) := by nlinarith
  have hw3 : 0 ≤ (1 - 3 * uR) * (5 * vR) := by nlinarith
  have hw4 : 0 ≤ (1 - 3 * uR) * (1 - 5 * vR) := by nlinarith
  have hwsum :
      (3 * uR) * (5 * vR) + (3 * uR) * (1 - 5 * vR)
        + (1 - 3 * uR) * (5 * vR) + (1 - 3 * uR) * (1 - 5 * vR) = 1 := by
    ring
  have hstep2 :
      pR * (uR + vR - uR * vR)
        + pB * ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR))
      ≤ 14 / 45 := by
    rw [h_id]
    nlinarith
  exact le_trans hstep1 hstep2

private theorem head357_bound_proof : Head357BoundProp := by
  refine ⟨?_, ?_⟩
  · intro pR pB uR uB vR vB hpR0 hpB0 hpSum hpR hpB huR0 huB0 huSum hvR0 hvB0 hvSum
    have hcore := bilinear_mod3_core pR pB uR uB vR vB hpR0 hpB0 hpSum hpR hpB huR0 huB0 huSum hvR0 hvB0 hvSum
    linarith
  · norm_num

private theorem exact_excess_identity_proof : ExactExcessIdentityProp := by
  intro α _ _ μ X k
  unfold FinProb.exp FinProb.prob hinge
  -- Rewrite sum over m < k of (k - m) * (sum_{x : X x = m} μ.pmf x)
  have hsum_swap :
      ∑ m ∈ Finset.range k, ((k - m : ℕ) : ℚ) * ∑ x ∈ Finset.univ.filter (fun x => X x = m), μ.pmf x
      = ∑ x : α, μ.pmf x * (if X x < k then ((k - X x : ℕ) : ℚ) else 0) := by
    have h1 : ∀ m ∈ Finset.range k,
        ((k - m : ℕ) : ℚ) * ∑ x ∈ Finset.univ.filter (fun x => X x = m), μ.pmf x
        = ∑ x : α, if X x = m then μ.pmf x * ((k - m : ℕ) : ℚ) else 0 := by
      intro m _
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro x _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases hlt : X x < k
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single (X x)]
      · simp
      · intro m _ hm
        have hne : X x ≠ m := Ne.symm hm
        simp [hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr hlt)
    · simp only [hlt, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero ?_
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      have hne : X x ≠ m := by omega
      simp [hne]
  rw [hsum_swap]
  have hRHS :
      (∑ x : α, μ.pmf x * (X x : ℚ)) - (k : ℚ)
        + ∑ x : α, μ.pmf x * (if X x < k then ((k - X x : ℕ) : ℚ) else 0)
      = ∑ x : α, (μ.pmf x * (X x : ℚ) - μ.pmf x * (k : ℚ)
        + μ.pmf x * (if X x < k then ((k - X x : ℕ) : ℚ) else 0)) := by
    have hk_sum : (k : ℚ) = ∑ x : α, μ.pmf x * (k : ℚ) := by
      rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
    conv_lhs => rw [hk_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hRHS]
  refine Finset.sum_congr rfl ?_
  intro x _
  dsimp only
  by_cases hlt : X x < k
  · simp only [hlt, ↓reduceIte]
    have hle : (X x : ℚ) ≤ (k : ℚ) := by exact_mod_cast le_of_lt hlt
    have hmax : max (0 : ℚ) ((X x : ℚ) - (k : ℚ)) = 0 := max_eq_left (by linarith)
    have hsub : ((k - X x : ℕ) : ℚ) = (k : ℚ) - (X x : ℚ) := by
      exact_mod_cast Nat.cast_sub (le_of_lt hlt)
    rw [hmax, hsub]
    ring
  · simp only [hlt, ↓reduceIte]
    have hge : (k : ℚ) ≤ (X x : ℚ) := by exact_mod_cast not_lt.mp hlt
    have hmax : max (0 : ℚ) ((X x : ℚ) - (k : ℚ)) = (X x : ℚ) - (k : ℚ) := max_eq_right (by linarith)
    rw [hmax]
    ring

private theorem cubic_hinge_bounds_proof : CubicHingeBoundsProp := by
  refine ⟨?_, ?_⟩
  · intro x d hx hd
    unfold hinge
    by_cases hle : x ≤ d / 2
    · have hm : max (0 : ℚ) (x - d / 2) = 0 := max_eq_left (by linarith)
      rw [hm]
      simp only [mul_zero, zero_div]
      positivity
    · have hm : max (0 : ℚ) (x - d / 2) = x - d / 2 := max_eq_right (by linarith)
      rw [hm]
      set y := x / d with hy
      have hy0 : 0 ≤ y := div_nonneg hx (le_of_lt hd)
      have hident : (32 / 27 : ℚ) * y ^ 3 - (2 * y - 1) = (1 / 27 : ℚ) * (4 * y - 3) ^ 2 * (2 * y + 3) := by
        ring
      have hnonneg : 0 ≤ (32 / 27 : ℚ) * y ^ 3 - (2 * y - 1) := by
        rw [hident]
        positivity
      have hdiv : 2 * (x - d / 2) / d = 2 * y - 1 := by
        rw [hy]
        field_simp [ne_of_gt hd]
      rw [hdiv]
      linarith
  · intro x k hx hk
    unfold hinge
    by_cases hle : x ≤ k
    · have hm : max (0 : ℚ) (x - k) = 0 := max_eq_left (by linarith)
      rw [hm]
      positivity
    · have hm : max (0 : ℚ) (x - k) = x - k := max_eq_right (by linarith)
      rw [hm]
      have hk2 : 0 < k ^ 2 := by positivity
      rw [le_div_iff₀ hk2]
      have hident : (4 / 27 : ℚ) * x ^ 3 - (x - k) * k ^ 2 = (1 / 27 : ℚ) * (2 * x - 3 * k) ^ 2 * (x + 3 * k) := by
        ring
      have hnonneg : 0 ≤ (4 / 27 : ℚ) * x ^ 3 - (x - k) * k ^ 2 := by
        rw [hident]
        positivity
      linarith

private theorem dyadic_terminal_bounds_proof : DyadicTerminalBoundsProp := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private theorem fibre_collision_bridge_proof : FibreCollisionBridgeProp := by
  intro Ω ι _ _ μ G _ L_H J E_pure E_mixed R rowCap M_cap hLH0 hLH1 hJ1 hG hEp0 hEm0 hcov hOBJ
  have h1mLH : 0 < 1 - L_H := by linarith
  have h1mJ : 0 < 1 - J := by linarith
  have hGpos : 0 < μ.prob G := lt_of_lt_of_le h1mLH hG
  -- Core integral inequality over G: μ(G) * (1 - J) ≤ E[E_pure] + E[E_mixed]
  have h_on_G :
      μ.prob G * (1 - J) ≤ μ.exp E_pure + μ.exp E_mixed := by
    unfold FinProb.prob FinProb.exp
    have hsum1 :
        (∑ t ∈ Finset.univ.filter G, μ.pmf t) * (1 - J)
        = ∑ t ∈ Finset.univ.filter G, μ.pmf t * (1 - J) := by
      rw [Finset.sum_mul]
    rw [hsum1]
    have hstep1 :
        ∑ t ∈ Finset.univ.filter G, μ.pmf t * (1 - J)
        ≤ ∑ t ∈ Finset.univ.filter G, (μ.pmf t * E_pure t + μ.pmf t * E_mixed t) := by
      refine Finset.sum_le_sum ?_
      intro t ht
      have hGt : G t := (Finset.mem_filter.mp ht).2
      have hc := hcov t hGt
      have hp := μ.nonneg t
      nlinarith
    have hstep2 :
        ∑ t ∈ Finset.univ.filter G, (μ.pmf t * E_pure t + μ.pmf t * E_mixed t)
        ≤ ∑ t : Ω, (μ.pmf t * E_pure t + μ.pmf t * E_mixed t) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset G Finset.univ) ?_
      intro t _ _
      exact add_nonneg (mul_nonneg (μ.nonneg t) (hEp0 t)) (mul_nonneg (μ.nonneg t) (hEm0 t))
    rw [← Finset.sum_add_distrib]
    exact le_trans hstep1 hstep2
  -- Strengthened integral on G0 = {t | G t ∧ ¬ (0 < E_mixed t)}:
  -- On G0, E_mixed t = 0 so 1 - J ≤ E_pure t!
  have h_on_G0 :
      μ.prob (fun t => G t ∧ ¬ (0 < E_mixed t)) * (1 - J) ≤ μ.exp E_pure := by
    unfold FinProb.prob FinProb.exp
    rw [Finset.sum_mul]
    have hstep1 :
        ∑ t ∈ Finset.univ.filter (fun t => G t ∧ ¬ (0 < E_mixed t)), μ.pmf t * (1 - J)
        ≤ ∑ t ∈ Finset.univ.filter (fun t => G t ∧ ¬ (0 < E_mixed t)), μ.pmf t * E_pure t := by
      refine Finset.sum_le_sum ?_
      intro t ht
      have hmem := (Finset.mem_filter.mp ht).2
      have hc := hcov t hmem.1
      have hEm_le : E_mixed t ≤ 0 := not_lt.mp hmem.2
      have hEm_eq : E_mixed t = 0 := le_antisymm hEm_le (hEm0 t)
      have hp := μ.nonneg t
      nlinarith
    have hstep2 :
        ∑ t ∈ Finset.univ.filter (fun t => G t ∧ ¬ (0 < E_mixed t)), μ.pmf t * E_pure t
        ≤ ∑ t : Ω, μ.pmf t * E_pure t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Finset.univ) ?_
      intro t _ _
      exact mul_nonneg (μ.nonneg t) (hEp0 t)
    exact le_trans hstep1 hstep2
  -- Partition μ(G) = μ(G ∧ E_mixed > 0) + μ(G ∧ ¬(E_mixed > 0))
  have h_part :
      μ.prob G = μ.prob (fun t => G t ∧ 0 < E_mixed t) + μ.prob (fun t => G t ∧ ¬ (0 < E_mixed t)) := by
    unfold FinProb.prob
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter G) (fun t => 0 < E_mixed t) μ.pmf).symm
    simp only [Finset.filter_filter] at h1
    exact h1
  have h_slack_pos : 0 < 1 - (L_H + (1 - L_H) * J + μ.exp E_pure) := by linarith
  have h_coll_lb :
      (1 - (L_H + (1 - L_H) * J + μ.exp E_pure)) ≤ μ.prob (fun t => G t ∧ 0 < E_mixed t) * (1 - J) := by
    -- μ(G)*(1-J) >= (1-L_H)*(1-J) = 1 - L_H - (1-L_H)*J
    have h1 : (1 - L_H) * (1 - J) ≤ μ.prob G * (1 - J) := by nlinarith
    rw [h_part] at h1
    nlinarith
  have h_coll_pos : 0 < μ.prob (fun t => G t ∧ 0 < E_mixed t) := by
    nlinarith
  -- Part (a): existence of t with G t ∧ 0 < E_mixed t
  have h_part_a : ∃ t, G t ∧ 0 < E_mixed t := by
    by_contra hnone
    have hall : ∀ t, G t → E_mixed t ≤ 0 := by
      intro t hGt
      by_contra hpos
      exact hnone ⟨t, hGt, not_le.mp hpos⟩
    have hzero : μ.prob (fun t => G t ∧ 0 < E_mixed t) = 0 := by
      unfold FinProb.prob
      refine Finset.sum_eq_zero ?_
      intro t ht
      have hm := (Finset.mem_filter.mp ht).2
      exfalso
      exact not_lt.mpr (hall t hm.1) hm.2
    linarith
  -- Part (b): live-fibre collision density lower bound
  have h_part_b :
      (1 - (L_H + (1 - L_H) * J + μ.exp E_pure)) / ((1 - L_H) * (1 - J))
      ≤ μ.prob (fun t => G t ∧ 0 < E_mixed t) / μ.prob G := by
    have hdenom1 : 0 < (1 - L_H) * (1 - J) := mul_pos h1mLH h1mJ
    rw [div_le_div_iff₀ hdenom1 hGpos]
    -- Need: (1 - OBJ) * μ(G) ≤ μ(G_coll) * (1 - L_H) * (1 - J)
    -- Wait: check! Since μ(G_0) * (1 - J) ≤ E_pure,
    --   μ(G_coll) / μ(G) = 1 - μ(G_0) / μ(G) ≥ 1 - E_pure / (μ(G) * (1 - J))
    --                    ≥ 1 - E_pure / ((1 - L_H) * (1 - J))
    --                    = ((1 - L_H) * (1 - J) - E_pure) / ((1 - L_H) * (1 - J))
    --                    = (1 - OBJ) / ((1 - L_H) * (1 - J)) !
    -- Let's prove directly:
    --   (1 - OBJ) * μ(G) = ((1 - L_H) * (1 - J) - E_pure) * μ(G)
    --   and μ(G_coll) * (1 - L_H) * (1 - J) = (μ(G) - μ(G_0)) * (1 - L_H) * (1 - J)
    --   Difference = (1 - L_H) * (E_pure * ... ) wait:
    --   μ(G_0) * (1 - L_H) * (1 - J) ≤ E_pure * (1 - L_H) ≤ E_pure * μ(G)!
    have hEp_nn : 0 ≤ μ.exp E_pure := by
      unfold FinProb.exp
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (μ.nonneg t) (hEp0 t))
    have hkey : μ.prob (fun t => G t ∧ ¬ (0 < E_mixed t)) * (1 - L_H) * (1 - J)
        ≤ μ.exp E_pure * μ.prob G := by
      have h1 : μ.prob (fun t => G t ∧ ¬ (0 < E_mixed t)) * (1 - J) * (1 - L_H)
          ≤ μ.exp E_pure * (1 - L_H) := mul_le_mul_of_nonneg_right h_on_G0 (le_of_lt h1mLH)
      have h2 : μ.exp E_pure * (1 - L_H) ≤ μ.exp E_pure * μ.prob G :=
        mul_le_mul_of_nonneg_left hG hEp_nn
      linarith
    have h_alg :
        1 - (L_H + (1 - L_H) * J + μ.exp E_pure) = (1 - L_H) * (1 - J) - μ.exp E_pure := by
      ring
    rw [h_alg, h_part]
    nlinarith
  -- Part (c): forced >= 2 distinct repeating cofactors
  have h_part_c :
      (∀ t, E_mixed t ≤ ∑ d ∈ R, rowCap d t) →
      (∀ d ∈ R, μ.exp (rowCap d) ≤ M_cap) →
      0 ≤ M_cap →
      M_cap < 1 - (L_H + (1 - L_H) * J + μ.exp E_pure) →
      2 ≤ R.card := by
    intro hEm_bound hcap hM0 hM_lt
    -- Bound E[E_mixed] ≤ R.card * M_cap
    have hEm_exp : μ.exp E_mixed ≤ (R.card : ℚ) * M_cap := by
      unfold FinProb.exp
      have h1 : ∑ t : Ω, μ.pmf t * E_mixed t ≤ ∑ t : Ω, μ.pmf t * ∑ d ∈ R, rowCap d t := by
        refine Finset.sum_le_sum ?_
        intro t _
        exact mul_le_mul_of_nonneg_left (hEm_bound t) (μ.nonneg t)
      have h2 : ∑ t : Ω, μ.pmf t * ∑ d ∈ R, rowCap d t = ∑ d ∈ R, ∑ t : Ω, μ.pmf t * rowCap d t := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      have h3 : ∑ d ∈ R, ∑ t : Ω, μ.pmf t * rowCap d t ≤ ∑ _d ∈ R, M_cap := by
        refine Finset.sum_le_sum ?_
        intro d hd
        exact hcap d hd
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      exact le_trans h1 (by rw [h2]; exact h3)
    -- Also 1 - OBJ ≤ E[E_mixed]
    have hslack_le_Em : 1 - (L_H + (1 - L_H) * J + μ.exp E_pure) ≤ μ.exp E_mixed := by
      have h1 : (1 - L_H) * (1 - J) ≤ μ.prob G * (1 - J) := by nlinarith
      nlinarith
    -- So M_cap < 1 - OBJ ≤ R.card * M_cap
    by_contra hlt2
    have hle1 : R.card ≤ 1 := by omega
    have hle1q : (R.card : ℚ) ≤ 1 := by exact_mod_cast hle1
    have hprod : (R.card : ℚ) * M_cap ≤ M_cap := by nlinarith
    linarith
  exact ⟨h_part_a, h_part_b, h_part_c⟩

theorem bilinear_357_and_forced_repeats :
    Head357BoundProp
    ∧ ExactExcessIdentityProp
    ∧ CubicHingeBoundsProp
    ∧ DyadicTerminalBoundsProp
    ∧ FibreCollisionBridgeProp :=
  ⟨head357_bound_proof, exact_excess_identity_proof, cubic_hinge_bounds_proof,
   dyadic_terminal_bounds_proof, fibre_collision_bridge_proof⟩

end E7
