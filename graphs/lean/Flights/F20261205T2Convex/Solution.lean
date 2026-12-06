import Flights.F20261205T2Convex.Target

namespace E7

open Finset BigOperators

-- ============================================================================
-- Part 1: Distortion Kernel Properties
-- ============================================================================

private lemma finprob_prob_nonneg {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : 0 ≤ μ.prob P := by
  unfold FinProb.prob
  exact Finset.sum_nonneg (fun x _ => μ.nonneg x)

private lemma finprob_prob_le_one {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : μ.prob P ≤ 1 := by
  unfold FinProb.prob
  calc ∑ x ∈ Finset.univ.filter P, μ.pmf x
      ≤ ∑ x : α, μ.pmf x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => μ.nonneg x)
    _ = 1 := μ.sum_eq_one

private lemma finprob_prob_compl {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ Finset.univ.filter (fun x => ¬ P x), μ.pmf x = 1 - μ.prob P := by
  unfold FinProb.prob
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ P μ.pmf
  rw [μ.sum_eq_one] at h
  linarith

private theorem distortion_kernel_proof : DistortionKernelProp := by
  intro α _ μ B _ δ hδ0 hδ1
  set a := μ.prob B with ha_def
  have ha0 : 0 ≤ a := finprob_prob_nonneg μ B
  have ha1 : a ≤ 1 := finprob_prob_le_one μ B
  have h1mδ : 0 < 1 - δ := by linarith
  have hnonneg : ∀ x, 0 ≤ distortionWeight μ B δ x := by
    intro x
    unfold distortionWeight
    change 0 ≤ if a ≤ δ then if B x then 0 else 1 / (1 - a)
      else if B x then (a - δ) / (a * (1 - δ)) else 1 / (1 - δ)
    split_ifs with h1 h2 h3
    · exact le_refl 0
    · have h1ma : 0 < 1 - a := by linarith
      positivity
    · have ha_pos : 0 < a := by linarith
      have had : 0 ≤ a - δ := by linarith
      positivity
    · positivity
  have hle_cap : ∀ x, distortionWeight μ B δ x ≤ 1 / (1 - δ) := by
    intro x
    unfold distortionWeight
    change (if a ≤ δ then if B x then 0 else 1 / (1 - a)
      else if B x then (a - δ) / (a * (1 - δ)) else 1 / (1 - δ)) ≤ 1 / (1 - δ)
    split_ifs with h1 h2 h3
    · positivity
    · have h1ma : 0 < 1 - a := by linarith
      rw [div_le_div_iff₀ h1ma h1mδ]
      linarith
    · have ha_pos : 0 < a := by linarith
      have hden : 0 < a * (1 - δ) := mul_pos ha_pos h1mδ
      rw [div_le_div_iff₀ hden h1mδ]
      nlinarith
    · exact le_refl _
  have hsum_B :
      ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x
      = hinge (a - δ) / (1 - δ) := by
    unfold distortionWeight hinge
    by_cases hle : a ≤ δ
    · have hmax : max (0 : ℚ) (a - δ) = 0 := max_eq_left (by linarith)
      rw [hmax, zero_div]
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hBx : B x := (Finset.mem_filter.mp hx).2
      simp [← ha_def, hle, hBx]
    · have hmax : max (0 : ℚ) (a - δ) = a - δ := max_eq_right (by linarith)
      rw [hmax]
      have ha_pos : 0 < a := by linarith
      have hcongr :
          ∑ x ∈ Finset.univ.filter B,
            (if μ.prob B ≤ δ then if B x then 0 else 1 / (1 - μ.prob B)
             else if B x then (μ.prob B - δ) / (μ.prob B * (1 - δ)) else 1 / (1 - δ)) * μ.pmf x
          = ∑ x ∈ Finset.univ.filter B, ((a - δ) / (a * (1 - δ))) * μ.pmf x := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hBx : B x := (Finset.mem_filter.mp hx).2
        simp [← ha_def, hle, hBx]
      rw [hcongr, ← Finset.mul_sum]
      change ((a - δ) / (a * (1 - δ))) * a = (a - δ) / (1 - δ)
      field_simp [ne_of_gt ha_pos, ne_of_gt h1mδ]
  have hsum_notB :
      ∑ x ∈ Finset.univ.filter (fun x => ¬ B x), distortionWeight μ B δ x * μ.pmf x
      = 1 - hinge (a - δ) / (1 - δ) := by
    unfold distortionWeight hinge
    have hc := finprob_prob_compl μ B
    rw [← ha_def] at hc
    by_cases hle : a ≤ δ
    · have hmax : max (0 : ℚ) (a - δ) = 0 := max_eq_left (by linarith)
      rw [hmax, zero_div, sub_zero]
      have h1ma : 0 < 1 - a := by linarith
      have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x => ¬ B x),
            (if μ.prob B ≤ δ then if B x then 0 else 1 / (1 - μ.prob B)
             else if B x then (μ.prob B - δ) / (μ.prob B * (1 - δ)) else 1 / (1 - δ)) * μ.pmf x
          = ∑ x ∈ Finset.univ.filter (fun x => ¬ B x), (1 / (1 - a)) * μ.pmf x := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hnBx : ¬ B x := (Finset.mem_filter.mp hx).2
        simp [← ha_def, hle, hnBx]
      rw [hcongr, ← Finset.mul_sum, hc]
      field_simp [ne_of_gt h1ma]
    · have hmax : max (0 : ℚ) (a - δ) = a - δ := max_eq_right (by linarith)
      rw [hmax]
      have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x => ¬ B x),
            (if μ.prob B ≤ δ then if B x then 0 else 1 / (1 - μ.prob B)
             else if B x then (μ.prob B - δ) / (μ.prob B * (1 - δ)) else 1 / (1 - δ)) * μ.pmf x
          = ∑ x ∈ Finset.univ.filter (fun x => ¬ B x), (1 / (1 - δ)) * μ.pmf x := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hnBx : ¬ B x := (Finset.mem_filter.mp hx).2
        simp [← ha_def, hle, hnBx]
      rw [hcongr, ← Finset.mul_sum, hc]
      field_simp [ne_of_gt h1mδ]
      ring
  have hsum_one : ∑ x : α, distortionWeight μ B δ x * μ.pmf x = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ B (fun x => distortionWeight μ B δ x * μ.pmf x)]
    rw [hsum_B, hsum_notB]
    ring
  have hcyl : ∀ (C : α → Prop) [DecidablePred C],
      ∑ x ∈ Finset.univ.filter C, distortionWeight μ B δ x * μ.pmf x ≤ min 1 (μ.prob C / (1 - δ)) := by
    intro C _
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · calc ∑ x ∈ Finset.univ.filter C, distortionWeight μ B δ x * μ.pmf x
          ≤ ∑ x : α, distortionWeight μ B δ x * μ.pmf x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (hnonneg x) (μ.nonneg x))
        _ = 1 := hsum_one
    · unfold FinProb.prob
      calc ∑ x ∈ Finset.univ.filter C, distortionWeight μ B δ x * μ.pmf x
          ≤ ∑ x ∈ Finset.univ.filter C, (1 / (1 - δ)) * μ.pmf x :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hle_cap x) (μ.nonneg x))
        _ = (1 / (1 - δ)) * ∑ x ∈ Finset.univ.filter C, μ.pmf x := by rw [← Finset.mul_sum]
        _ = (∑ x ∈ Finset.univ.filter C, μ.pmf x) / (1 - δ) := by ring
  exact ⟨hnonneg, hle_cap, hsum_one, hsum_B, hcyl⟩

-- ============================================================================
-- Part 2: Existence of a UnitGrid covering any finite family of caps in [0, 1]
-- ============================================================================

private theorem unit_grid_exists_proof : UnitGridExistsProp := by
  intro ι _ r hr
  let S : Finset ℚ := insert 0 (insert 1 (Finset.univ.image r))
  let L : List ℚ := S.sort (· ≤ ·)
  have h0S : (0 : ℚ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℚ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have h0L : (0 : ℚ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h0S
  have h1L : (1 : ℚ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr h1S
  have hbounds : ∀ x ∈ L, (0 : ℚ) ≤ x ∧ x ≤ 1 := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp hx
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxS
    rcases hxS with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨le_refl 0, by norm_num⟩
    · exact ⟨by norm_num, le_refl 1⟩
    · exact hr j
  have hne_nil : L ≠ [] := by
    intro hnil
    rw [hnil] at h0L
    exact List.not_mem_nil h0L
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne_nil
  let m : ℕ := L.length - 1
  have hm_eq : m + 1 = L.length := Nat.sub_add_cancel hlen_pos
  let b : Fin (m + 1) → ℚ := fun k => L.get (k.cast hm_eq)
  have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hmono : Monotone b := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact List.pairwise_iff_get.mp hpw (i.cast hm_eq) (j.cast hm_eq) hlt
  have hb0 : b 0 = 0 := by
    have hle0 : b 0 ≤ 0 := by
      rcases List.mem_iff_get.mp h0L with ⟨idx, hidx⟩
      calc b 0 ≤ b (idx.cast hm_eq.symm) := hmono (Fin.zero_le _)
        _ = L.get idx := rfl
        _ = 0 := hidx
    have hge0 : 0 ≤ b 0 := (hbounds (b 0) (List.get_mem L _)).1
    exact le_antisymm hle0 hge0
  have hblast : b (Fin.last m) = 1 := by
    have hge1 : 1 ≤ b (Fin.last m) := by
      rcases List.mem_iff_get.mp h1L with ⟨idx, hidx⟩
      calc (1 : ℚ) = L.get idx := hidx.symm
        _ = b (idx.cast hm_eq.symm) := rfl
        _ ≤ b (Fin.last m) := hmono (Fin.le_last _)
    have hle1 : b (Fin.last m) ≤ 1 := (hbounds (b (Fin.last m)) (List.get_mem L _)).2
    exact le_antisymm hle1 hge1
  refine ⟨⟨m, b, hmono, hb0, hblast⟩, ?_⟩
  intro j
  have hrS : r j ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ j)))
  have hrL : r j ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hrS
  rcases List.mem_iff_get.mp hrL with ⟨idx, hidx⟩
  refine ⟨idx.cast hm_eq.symm, ?_⟩
  simpa [b] using hidx

-- ============================================================================
-- Part 3: One-Coordinate Convex Hinge Alignment (CRITERION_v2 Eq. 1)
-- ============================================================================

private lemma unit_grid_min_sum (G : UnitGrid) {r v : ℚ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hv0 : 0 ≤ v) (_hv1 : v ≤ 1)
    (hcov : G.covers r) :
    ∑ k : Fin G.m,
      (min v (G.b k.succ) - min v (G.b k.castSucc)) * indQ (G.b k.succ ≤ r) = min v r := by
  rcases hcov with ⟨q, hq⟩
  have hterm : ∀ k : Fin G.m,
      (min v (G.b k.succ) - min v (G.b k.castSucc)) * indQ (G.b k.succ ≤ r)
      = min v (min (G.b k.succ) r) - min v (min (G.b k.castSucc) r) := by
    intro k
    unfold indQ
    by_cases hle : G.b k.succ ≤ r
    · simp only [hle, ↓reduceIte, mul_one]
      have hle0 : G.b k.castSucc ≤ r := le_trans (G.mono (Fin.castSucc_le_succ k)) hle
      rw [min_eq_left hle, min_eq_left hle0]
    · simp only [hle, ↓reduceIte, mul_zero]
      have hlt : r < G.b k.succ := not_le.mp hle
      have hq_lt : q < k.succ := by
        by_contra hge
        have h1 : k.succ ≤ q := not_lt.mp hge
        have h2 := G.mono h1
        rw [hq] at h2
        exact not_le.mpr hlt h2
      have hq_le : q ≤ k.castSucc := by
        have hnat : q.val < k.val + 1 := hq_lt
        exact Fin.le_def.mpr (Nat.le_of_lt_succ hnat)
      have hr_le0 : r ≤ G.b k.castSucc := by
        rw [← hq]
        exact G.mono hq_le
      have hr_le1 : r ≤ G.b k.succ := le_of_lt hlt
      rw [min_eq_right hr_le1, min_eq_right hr_le0, sub_self]
  simp_rw [hterm]
  rw [telescope_fin (fun i => min v (min (G.b i) r)), G.b_last, G.b_zero]
  rw [min_eq_right hr1, min_eq_left hr0, min_eq_right hv0, sub_zero]

private lemma unit_grid_interval_le_len (G : UnitGrid) (v : ℚ) (k : Fin G.m) :
    0 ≤ min v (G.b k.succ) - min v (G.b k.castSucc)
    ∧ min v (G.b k.succ) - min v (G.b k.castSucc) ≤ G.len k := by
  have hle : G.b k.castSucc ≤ G.b k.succ := G.mono (Fin.castSucc_le_succ k)
  unfold UnitGrid.len
  constructor
  · exact sub_nonneg.mpr (min_le_min_left v hle)
  · rcases le_total v (G.b k.castSucc) with h1 | h1
    · have h2 : v ≤ G.b k.succ := le_trans h1 hle
      rw [min_eq_left h1, min_eq_left h2, sub_self]
      linarith
    · rw [min_eq_right h1]
      have h3 : min v (G.b k.succ) ≤ G.b k.succ := min_le_right _ _
      linarith

private theorem one_coord_hinge_alignment_proof : OneCoordHingeAlignmentProp := by
  intro α ι _ _ μ w t A _ r G hw hr hprob hcov
  -- Define positive set E = {x | ∑ j, w j * indQ (A j x) > t}
  let f : α → ℚ := fun x => (∑ j : ι, w j * indQ (A j x)) - t
  let E : α → Prop := fun x => 0 < f x
  let v : ℚ := μ.prob E
  have hv0 : 0 ≤ v := finprob_prob_nonneg μ E
  have hv1 : v ≤ 1 := finprob_prob_le_one μ E
  -- Step 1: LHS = ∑_{x ∈ E} μ(x) * f(x) ≤ ∑_j w_j * min(v, r_j) - t * v
  have hLHS_eq : μ.exp (fun x => hinge (f x)) = ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x := by
    unfold FinProb.exp hinge
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ E (fun x => μ.pmf x * max 0 (f x))]
    have hpos_part :
        ∑ x ∈ Finset.univ.filter E, μ.pmf x * max 0 (f x)
        = ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hEx : 0 < f x := (Finset.mem_filter.mp hx).2
      rw [max_eq_right (le_of_lt hEx)]
    have hneg_part :
        ∑ x ∈ Finset.univ.filter (fun x => ¬ E x), μ.pmf x * max 0 (f x) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hnEx : f x ≤ 0 := not_lt.mp (Finset.mem_filter.mp hx).2
      rw [max_eq_left hnEx, mul_zero]
    rw [hpos_part, hneg_part, add_zero]
  have hstep1 :
      ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x
      ≤ (∑ j : ι, w j * min v (r j)) - t * v := by
    have hexpand :
        ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x
        = (∑ j : ι, w j * ∑ x ∈ Finset.univ.filter (fun x => E x ∧ A j x), μ.pmf x) - t * v := by
      have hsplit :
          ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x
          = (∑ x ∈ Finset.univ.filter E, ∑ j : ι, μ.pmf x * (w j * indQ (A j x)))
            - ∑ x ∈ Finset.univ.filter E, μ.pmf x * t := by
        simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hswap :
          ∑ x ∈ Finset.univ.filter E, ∑ j : ι, μ.pmf x * (w j * indQ (A j x))
          = ∑ j : ι, w j * ∑ x ∈ Finset.univ.filter (fun x => E x ∧ A j x), μ.pmf x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro j _
        conv_rhs => rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro x _
        unfold indQ
        split_ifs <;> ring
      have htv : ∑ x ∈ Finset.univ.filter E, μ.pmf x * t = t * v := by
        unfold v FinProb.prob
        rw [← Finset.sum_mul, mul_comm]
      rw [hsplit, hswap, htv]
    rw [hexpand]
    refine sub_le_sub_right ?_ (t * v)
    refine Finset.sum_le_sum ?_
    intro j _
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · unfold v FinProb.prob
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => μ.nonneg x)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    · calc ∑ x ∈ Finset.univ.filter (fun x => E x ∧ A j x), μ.pmf x
          ≤ ∑ x ∈ Finset.univ.filter (A j), μ.pmf x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => μ.nonneg x)
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.2
        _ ≤ r j := hprob j
  -- Step 2: Express ∑_j w_j min(v, r_j) - t * v via unit_grid_min_sum and bound termwise by hinge!
  have hv_tel : ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) = v := by
    rw [telescope_fin (fun i => min v (G.b i)), G.b_last, G.b_zero, min_eq_left hv1, min_eq_right hv0, sub_zero]
  have hstep2 :
      (∑ j : ι, w j * min v (r j)) - t * v
      ≤ (G.prob).exp (fun k => hinge ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t)) := by
    have hrewrite :
        (∑ j : ι, w j * min v (r j)) - t * v
        = ∑ k : Fin G.m,
            (min v (G.b k.succ) - min v (G.b k.castSucc)) *
              ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) := by
      have h1 : ∀ j : ι,
          w j * min v (r j)
          = ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) * (w j * indQ (G.b k.succ ≤ r j)) := by
        intro j
        rw [← unit_grid_min_sum G (hr j).1 (hr j).2 hv0 hv1 (hcov j), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : t * v = ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) * t := by
        rw [← Finset.sum_mul, hv_tel, mul_comm]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← Finset.mul_sum, ← mul_sub]
    rw [hrewrite]
    unfold FinProb.exp UnitGrid.prob hinge
    dsimp only
    refine Finset.sum_le_sum ?_
    intro k _
    have hlen := unit_grid_interval_le_len G v k
    set d_k := min v (G.b k.succ) - min v (G.b k.castSucc)
    set val_k := (∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t
    calc d_k * val_k
        ≤ d_k * max 0 val_k := mul_le_mul_of_nonneg_left (le_max_right 0 val_k) hlen.1
      _ ≤ G.len k * max 0 val_k := mul_le_mul_of_nonneg_right hlen.2 (le_max_left 0 val_k)
  rw [hLHS_eq]
  exact le_trans hstep1 hstep2

-- ============================================================================
-- Part 4: General n-Coordinate Backward-Induction Convex Comparison (Eq. 2)
-- ============================================================================

/-- Unnormalized version of `one_coord_hinge_alignment`: works for ANY nonnegative weight
    function `q : α → ℚ` with total mass `M = ∑ x, q x` (handles `M = 0` with zero division!). -/
private lemma one_coord_hinge_unnorm {α ι : Type} [Fintype α] [Fintype ι]
    (q : α → ℚ) (hq0 : ∀ x, 0 ≤ q x)
    (w : ι → ℚ) (t : ℚ)
    (A : ι → α → Prop) [∀ j, DecidablePred (A j)]
    (r : ι → ℚ) (G : UnitGrid)
    (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1)
    (hprob : ∀ j, (∑ x ∈ Finset.univ.filter (A j), q x) ≤ r j * (∑ x : α, q x))
    (hcov : ∀ j, G.covers (r j)) :
    ∑ x : α, q x * hinge ((∑ j : ι, w j * indQ (A j x)) - t)
      ≤ (∑ x : α, q x) *
          ∑ k : Fin G.m, G.len k * hinge ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) := by
  set M := ∑ x : α, q x with hM_def
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun x _ => hq0 x)
  rcases eq_or_lt_of_le hM0 with hMzero | hMpos
  · have hq_zero : ∀ x, q x = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hq0 y)).mp hMzero.symm x (Finset.mem_univ x)
    simp [hq_zero, ← hMzero]
  · let μ : FinProb α := {
      pmf := fun x => q x / M
      nonneg := fun x => div_nonneg (hq0 x) (le_of_lt hMpos)
      sum_eq_one := by
        rw [← Finset.sum_div, ← hM_def, div_self (ne_of_gt hMpos)]
    }
    have hμ_prob : ∀ j, μ.prob (A j) ≤ r j := by
      intro j
      unfold FinProb.prob
      dsimp only [μ]
      rw [← Finset.sum_div, div_le_iff₀ hMpos]
      exact hprob j
    have halign := one_coord_hinge_alignment_proof μ w t A r G hw hr hμ_prob hcov
    unfold FinProb.exp UnitGrid.prob at halign
    dsimp only [μ] at halign
    have hmul := mul_le_mul_of_nonneg_left halign (le_of_lt hMpos)
    have hLHS :
        M * ∑ x : α, q x / M * hinge ((∑ j : ι, w j * indQ (A j x)) - t)
        = ∑ x : α, q x * hinge ((∑ j : ι, w j * indQ (A j x)) - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      have hne : M ≠ 0 := ne_of_gt hMpos
      field_simp [hne]
    rw [hLHS] at hmul
    exact hmul

/-- Bijection splitting `Fin (n + 1)`-indexed tuples into `Fin n` prefix and `Fin.last n` coordinate. -/
private def piSnocLastEquiv {n : ℕ} (α : Fin (n + 1) → Type) :
    (∀ i : Fin (n + 1), α i) ≃ (∀ j : Fin n, α j.castSucc) × α (Fin.last n) where
  toFun x := (fun j => x j.castSucc, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := by
    funext i
    exact Fin.snoc_init_self x |> fun h => congrFun h i
  right_inv p := by
    ext j
    · simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

private lemma snoc_castSucc_last {n : ℕ} {α : Fin (n + 1) → Type} (x : ∀ i, α i) :
    Fin.snoc (fun j : Fin n => x j.castSucc) (x (Fin.last n)) = x :=
  Fin.snoc_init_self x

private lemma snoc_piSnocLastEquiv {n : ℕ} {α : Fin (n + 1) → Type} (x : ∀ i, α i) :
    Fin.snoc (piSnocLastEquiv α x).1 (piSnocLastEquiv α x).2 = x :=
  Fin.snoc_init_self x

private theorem multi_coord_convex_alignment_proof : MultiCoordConvexAlignmentProp := by
  intro n
  induction n with
  | zero =>
    intro α _ _ ι _ P w t A _ r G hw hr hcov hcond
    unfold FinProb.exp gridProdWeight
    -- On Fin 0, every product is 1, and there is a unique tuple `Fin.elim0`!
    have hprod_one : ∀ (x : ∀ i : Fin 0, α i) (c : ι), (∏ i : Fin 0, indQ (A i c (x i))) = 1 :=
      fun _ _ => Finset.prod_empty
    have hprod_one2 : ∀ (u : ∀ i : Fin 0, Fin (G i).m) (c : ι),
        (∏ i : Fin 0, indQ ((G i).b (u i).succ ≤ r i c)) = 1 :=
      fun _ _ => Finset.prod_empty
    have hprod_len : ∀ (u : ∀ i : Fin 0, Fin (G i).m), (∏ i : Fin 0, (G i).len (u i)) = 1 :=
      fun _ => Finset.prod_empty
    simp only [hprod_one, hprod_one2, hprod_len, mul_one, one_mul]
    rw [← Finset.sum_mul, P.sum_eq_one, one_mul]
    conv_rhs => rw [Fintype.sum_unique]
  | succ n ih =>
    intro α _ _ ι _ P w t A _ r G hw hr hcov hcond
    -- Prefix types α' : Fin n → Type, grids G' : Fin n → UnitGrid
    let α' : Fin n → Type := fun j => α j.castSucc
    let A' : ∀ j : Fin n, ι → α' j → Prop := fun j c x => A j.castSucc c x
    let r' : Fin n → ι → ℚ := fun j c => r j.castSucc c
    let G' : Fin n → UnitGrid := fun j => G j.castSucc
    -- Marginal probability on prefix space `∀ j : Fin n, α' j`
    let P_marg : FinProb (∀ j : Fin n, α' j) := {
      pmf := fun x_pre => ∑ y : α (Fin.last n), P.pmf (Fin.snoc x_pre y)
      nonneg := fun x_pre => Finset.sum_nonneg (fun y _ => P.nonneg _)
      sum_eq_one := by
        have h1 : (∑ x_pre : (∀ j : Fin n, α' j), ∑ y : α (Fin.last n), P.pmf (Fin.snoc x_pre y))
            = ∑ p : (∀ j : Fin n, α' j) × α (Fin.last n), P.pmf (Fin.snoc p.1 p.2) :=
          (Fintype.sum_prod_type
            (fun p : (∀ j : Fin n, α' j) × α (Fin.last n) => P.pmf (Fin.snoc p.1 p.2))).symm
        rw [h1]
        rw [← Fintype.sum_equiv (piSnocLastEquiv α) (fun x => P.pmf x)
          (fun p => P.pmf (Fin.snoc p.1 p.2)) (fun x => by
            dsimp [piSnocLastEquiv]
            rw [snoc_castSucc_last x])]
        exact P.sum_eq_one
    }
    -- Step 1: Split LHS sum into ∑ x_pre, ∑ y using piSnocLastEquiv α
    have hLHS_split :
        P.exp (fun x => hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ (A i c (x i))) - t))
        = ∑ x_pre : (∀ j : Fin n, α' j),
            ∑ y : α (Fin.last n),
              P.pmf (Fin.snoc x_pre y) *
                hinge ((∑ c : ι, (w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) *
                  indQ (A (Fin.last n) c y)) - t) := by
      unfold FinProb.exp
      rw [Fintype.sum_equiv (piSnocLastEquiv α)
        (fun x => P.pmf x * hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ (A i c (x i))) - t))
        (fun p => P.pmf (Fin.snoc p.1 p.2) *
          hinge ((∑ c : ι, (w c * ∏ j : Fin n, indQ (A' j c (p.1 j))) *
            indQ (A (Fin.last n) c p.2)) - t))]
      · rw [Fintype.sum_prod_type]
      · intro x
        dsimp [piSnocLastEquiv]
        rw [snoc_castSucc_last x]
        refine congrArg (fun z => P.pmf x * hinge (z - t)) ?_
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [Fin.prod_univ_castSucc, mul_assoc]
        rfl
    -- Step 2: Apply one_coord_hinge_unnorm at coordinate `Fin.last n` for each fixed `x_pre`
    have hstep_last :
        ∑ x_pre : (∀ j : Fin n, α' j),
          ∑ y : α (Fin.last n),
            P.pmf (Fin.snoc x_pre y) *
              hinge ((∑ c : ι, (w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) *
                indQ (A (Fin.last n) c y)) - t)
        ≤ ∑ x_pre : (∀ j : Fin n, α' j),
            P_marg.pmf x_pre *
              ∑ k : Fin (G (Fin.last n)).m,
                (G (Fin.last n)).len k *
                  hinge ((∑ c : ι, (w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) *
                    indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) - t) := by
      refine Finset.sum_le_sum ?_
      intro x_pre _
      have hw_pre : ∀ c : ι, 0 ≤ w c * ∏ j : Fin n, indQ (A' j c (x_pre j)) := by
        intro c
        refine mul_nonneg (hw c) (Finset.prod_nonneg (fun j _ => ?_))
        unfold indQ
        split_ifs <;> norm_num
      have hcond_last : ∀ c : ι,
          (∑ y ∈ Finset.univ.filter (A (Fin.last n) c), P.pmf (Fin.snoc x_pre y))
            ≤ r (Fin.last n) c * P_marg.pmf x_pre := by
        intro c
        -- Extract from hcond at i = Fin.last n and prefix x_pre!
        let x_p : ∀ j : Fin (n + 1), j < Fin.last n → α j := fun j hj =>
          cast (congrArg α (Fin.castSucc_castLT j hj)) (x_pre (j.castLT hj))
        have hraw := hcond (Fin.last n) c x_p
        -- Identify both filtered sums over `∀ k, α k` with sums over `y : α (Fin.last n)`!
        have hsum_all :
            (∑ x ∈ Finset.univ.filter (fun x : ∀ k, α k => ∀ j (h : j < Fin.last n), x j = x_p j h),
              P.pmf x) = P_marg.pmf x_pre := by
          dsimp only [P_marg]
          rw [Finset.sum_filter]
          rw [Fintype.sum_equiv (piSnocLastEquiv α) _
            (fun p => if (∀ j (h : j < Fin.last n), Fin.snoc p.1 p.2 j = x_p j h)
              then P.pmf (Fin.snoc p.1 p.2) else 0)
            (fun x => by
              have hsnoc := snoc_piSnocLastEquiv x
              exact if_congr (by simp only [hsnoc]) (by rw [hsnoc]) rfl)]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro y _
          rw [Finset.sum_eq_single x_pre]
          · have hmatch : ∀ j (h : j < Fin.last n), Fin.snoc x_pre y j = x_p j h := by
              intro j hj
              dsimp only [x_p]
              have hgen : ∀ (j' : Fin (n + 1)) (heq : (j.castLT hj).castSucc = j'),
                  Fin.snoc x_pre y j' = cast (congrArg α heq) (x_pre (j.castLT hj)) := by
                intro j' heq
                cases heq
                exact Fin.snoc_castSucc y x_pre (j.castLT hj)
              exact hgen j (Fin.castSucc_castLT j hj)
            split_ifs with h
            · rfl
            · exact absurd hmatch h
          · intro x1 _ hne
            have hnomatch : ¬ (∀ j (h : j < Fin.last n), Fin.snoc x1 y j = x_p j h) := by
              intro hall
              apply hne
              funext j
              have h1 := hall j.castSucc (Fin.castSucc_lt_last j)
              have h2 : Fin.snoc x1 y j.castSucc = x1 j := Fin.snoc_castSucc y x1 j
              have h3 : x_p j.castSucc (Fin.castSucc_lt_last j) = x_pre j := by
                dsimp only [x_p]
                simp
              rw [h2, h3] at h1
              exact h1
            split_ifs with h
            · exact absurd h hnomatch
            · rfl
          · intro hnot
            exact absurd (Finset.mem_univ x_pre) hnot
        have hsum_A :
            (∑ x ∈ Finset.univ.filter (fun x : ∀ k, α k =>
                (∀ j (h : j < Fin.last n), x j = x_p j h) ∧ A (Fin.last n) c (x (Fin.last n))),
              P.pmf x)
            = ∑ y ∈ Finset.univ.filter (A (Fin.last n) c), P.pmf (Fin.snoc x_pre y) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          rw [Fintype.sum_equiv (piSnocLastEquiv α) _
            (fun p => if ((∀ j (h : j < Fin.last n), Fin.snoc p.1 p.2 j = x_p j h)
                ∧ A (Fin.last n) c (Fin.snoc p.1 p.2 (Fin.last n)))
              then P.pmf (Fin.snoc p.1 p.2) else 0)
            (fun x => by
              have hsnoc := snoc_piSnocLastEquiv x
              exact if_congr (by simp only [hsnoc]) (by rw [hsnoc]) rfl)]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro y _
          rw [Finset.sum_eq_single x_pre]
          · have hmatch : ∀ j (h : j < Fin.last n), Fin.snoc x_pre y j = x_p j h := by
              intro j hj
              dsimp only [x_p]
              have hgen : ∀ (j' : Fin (n + 1)) (heq : (j.castLT hj).castSucc = j'),
                  Fin.snoc x_pre y j' = cast (congrArg α heq) (x_pre (j.castLT hj)) := by
                intro j' heq
                cases heq
                exact Fin.snoc_castSucc y x_pre (j.castLT hj)
              exact hgen j (Fin.castSucc_castLT j hj)
            exact if_congr
              ⟨fun h => by simpa [Fin.snoc_last] using h.2,
               fun h => ⟨hmatch, by simpa [Fin.snoc_last] using h⟩⟩ rfl rfl
          · intro x1 _ hne
            have hnomatch : ¬ (∀ j (h : j < Fin.last n), Fin.snoc x1 y j = x_p j h) := by
              intro hall
              apply hne
              funext j
              have h1 := hall j.castSucc (Fin.castSucc_lt_last j)
              have h2 : Fin.snoc x1 y j.castSucc = x1 j := Fin.snoc_castSucc y x1 j
              have h3 : x_p j.castSucc (Fin.castSucc_lt_last j) = x_pre j := by
                dsimp only [x_p]
                simp
              rw [h2, h3] at h1
              exact h1
            split_ifs with h
            · exact absurd h.1 hnomatch
            · rfl
          · intro hnot
            exact absurd (Finset.mem_univ x_pre) hnot
        rw [hsum_all, hsum_A] at hraw
        exact hraw
      exact one_coord_hinge_unnorm (fun y => P.pmf (Fin.snoc x_pre y))
        (fun y => P.nonneg _)
        (fun c => w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) t
        (A (Fin.last n)) (r (Fin.last n)) (G (Fin.last n))
        hw_pre (hr (Fin.last n)) hcond_last (hcov (Fin.last n))
    -- Step 3: Verify CondCapHyp for P_marg on Fin n
    have hcond_marg : CondCapHyp P_marg A' r' := by
      intro i c x_pre
      -- Lift x_pre to Fin (n + 1) for j < i.castSucc
      let x_p : ∀ j : Fin (n + 1), j < i.castSucc → α j := fun j hj =>
        have hj_lt : j < Fin.last n := lt_trans hj (Fin.castSucc_lt_last i)
        cast (congrArg α (Fin.castSucc_castLT j hj_lt)) (x_pre (j.castLT hj_lt) (by
          exact Fin.lt_def.mpr hj))
      have hraw := hcond i.castSucc c x_p
      have hiff_pre : ∀ (x : ∀ k : Fin n, α' k) (y : α (Fin.last n)),
          (∀ j (h : j < i.castSucc), Fin.snoc x y j = x_p j h) ↔ (∀ j (h : j < i), x j = x_pre j h) := by
        intro x y
        constructor
        · intro hall j hj
          have h1 := hall j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
          have h2 : Fin.snoc x y j.castSucc = x j := Fin.snoc_castSucc y x j
          have h3 : x_p j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj) = x_pre j hj := by
            dsimp only [x_p]
            simp
          rw [h2, h3] at h1
          exact h1
        · intro hall j hj
          have hj_lt : j < Fin.last n := lt_trans hj (Fin.castSucc_lt_last i)
          have hlt_i : j.castLT hj_lt < i := Fin.lt_def.mpr hj
          have h1 := hall (j.castLT hj_lt) hlt_i
          dsimp only [x_p]
          have hgen : ∀ (j' : Fin (n + 1)) (heq : (j.castLT hj_lt).castSucc = j'),
              Fin.snoc x y j' = cast (congrArg α heq) (x_pre (j.castLT hj_lt) hlt_i) := by
            intro j' heq
            cases heq
            rw [← h1]
            exact Fin.snoc_castSucc y x (j.castLT hj_lt)
          exact hgen j (Fin.castSucc_castLT j hj_lt)
      have hsum_all :
          (∑ x ∈ Finset.univ.filter (fun x : ∀ k, α k => ∀ j (h : j < i.castSucc), x j = x_p j h),
            P.pmf x)
          = ∑ x ∈ Finset.univ.filter (fun x : ∀ k, α' k => ∀ j (h : j < i), x j = x_pre j h),
              P_marg.pmf x := by
        rw [Finset.sum_filter, Finset.sum_filter]
        rw [Fintype.sum_equiv (piSnocLastEquiv α) _
          (fun p => if (∀ j (h : j < i.castSucc), Fin.snoc p.1 p.2 j = x_p j h)
            then P.pmf (Fin.snoc p.1 p.2) else 0)
          (fun x => by
            have hsnoc := snoc_piSnocLastEquiv x
            exact if_congr (by simp only [hsnoc]) (by rw [hsnoc]) rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro x _
        simp only [hiff_pre]
        split_ifs <;> simp [P_marg]
      have hsum_A :
          (∑ x ∈ Finset.univ.filter (fun x : ∀ k, α k =>
              (∀ j (h : j < i.castSucc), x j = x_p j h) ∧ A i.castSucc c (x i.castSucc)),
            P.pmf x)
          = ∑ x ∈ Finset.univ.filter (fun x : ∀ k, α' k =>
              (∀ j (h : j < i), x j = x_pre j h) ∧ A' i c (x i)),
              P_marg.pmf x := by
        rw [Finset.sum_filter, Finset.sum_filter]
        rw [Fintype.sum_equiv (piSnocLastEquiv α) _
          (fun p => if ((∀ j (h : j < i.castSucc), Fin.snoc p.1 p.2 j = x_p j h)
              ∧ A i.castSucc c (Fin.snoc p.1 p.2 i.castSucc))
            then P.pmf (Fin.snoc p.1 p.2) else 0)
          (fun x => by
            have hsnoc := snoc_piSnocLastEquiv x
            exact if_congr (by simp only [hsnoc]) (by rw [hsnoc]) rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro x _
        simp only [hiff_pre, Fin.snoc_castSucc]
        split_ifs <;> simp [P_marg]
      rw [hsum_all, hsum_A] at hraw
      exact hraw
    -- Step 4: Swap sums over x_pre and k, apply IH for each fixed k, and reassemble product grid!
    have hstep_ih :
        ∑ x_pre : (∀ j : Fin n, α' j),
          P_marg.pmf x_pre *
            ∑ k : Fin (G (Fin.last n)).m,
              (G (Fin.last n)).len k *
                hinge ((∑ c : ι, (w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) *
                  indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) - t)
        ≤ ∑ u : (∀ i : Fin (n + 1), Fin (G i).m),
            gridProdWeight G u *
              hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
      have hswap :
          ∑ x_pre : (∀ j : Fin n, α' j),
            P_marg.pmf x_pre *
              ∑ k : Fin (G (Fin.last n)).m,
                (G (Fin.last n)).len k *
                  hinge ((∑ c : ι, (w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) *
                    indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) - t)
          = ∑ k : Fin (G (Fin.last n)).m,
              (G (Fin.last n)).len k *
                P_marg.exp (fun x_pre =>
                  hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) *
                    ∏ j : Fin n, indQ (A' j c (x_pre j))) - t)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro k _
        unfold FinProb.exp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x_pre _
        have hc : ∀ c : ι,
            (w c * ∏ j : Fin n, indQ (A' j c (x_pre j))) *
              indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)
            = (w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) *
              ∏ j : Fin n, indQ (A' j c (x_pre j)) := fun c => by ring
        simp_rw [hc]
        ring
      rw [hswap]
      have hbound_k :
          ∑ k : Fin (G (Fin.last n)).m,
            (G (Fin.last n)).len k *
              P_marg.exp (fun x_pre =>
                hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) *
                  ∏ j : Fin n, indQ (A' j c (x_pre j))) - t))
          ≤ ∑ k : Fin (G (Fin.last n)).m,
              (G (Fin.last n)).len k *
                ∑ u_pre : (∀ j : Fin n, Fin (G' j).m),
                  gridProdWeight G' u_pre *
                    hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) *
                      ∏ j : Fin n, indQ ((G' j).b (u_pre j).succ ≤ r' j c)) - t) := by
        refine Finset.sum_le_sum ?_
        intro k _
        have hlen_nn : 0 ≤ (G (Fin.last n)).len k :=
          sub_nonneg.mpr ((G (Fin.last n)).mono (Fin.castSucc_le_succ k))
        refine mul_le_mul_of_nonneg_left ?_ hlen_nn
        have hwk : ∀ c : ι, 0 ≤ w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c) := by
          intro c
          unfold indQ
          split_ifs
          · exact mul_nonneg (hw c) zero_le_one
          · simp
        exact ih α' ι P_marg (fun c => w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c))
          t A' r' G' hwk (fun j c => hr j.castSucc c) (fun j c => hcov j.castSucc c) hcond_marg
      have hreassemble :
          ∑ k : Fin (G (Fin.last n)).m,
            (G (Fin.last n)).len k *
              ∑ u_pre : (∀ j : Fin n, Fin (G' j).m),
                gridProdWeight G' u_pre *
                  hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b k.succ ≤ r (Fin.last n) c)) *
                    ∏ j : Fin n, indQ ((G' j).b (u_pre j).succ ≤ r' j c)) - t)
          = ∑ u : (∀ i : Fin (n + 1), Fin (G i).m),
              gridProdWeight G u *
                hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
        symm
        rw [Fintype.sum_equiv (piSnocLastEquiv (fun i => Fin (G i).m))
          (fun u => gridProdWeight G u *
            hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t))
          (fun p => ((G (Fin.last n)).len p.2 * gridProdWeight G' p.1) *
            hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b p.2.succ ≤ r (Fin.last n) c)) *
              ∏ j : Fin n, indQ ((G' j).b (p.1 j).succ ≤ r' j c)) - t))]
        · rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro u_pre _
          exact mul_assoc _ _ _
        · intro u
          dsimp [piSnocLastEquiv]
          unfold gridProdWeight
          rw [Fin.prod_univ_castSucc]
          have hc : ∀ c : ι,
              w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)
              = (w c * indQ ((G (Fin.last n)).b (u (Fin.last n)).succ ≤ r (Fin.last n) c)) *
                ∏ j : Fin n, indQ ((G' j).b (u j.castSucc).succ ≤ r' j c) := by
            intro c
            rw [Fin.prod_univ_castSucc]
            dsimp only [G', r']
            ring
          simp_rw [hc]
          refine congrArg (fun z => z * _) ?_
          exact mul_comm _ _
      exact le_trans hbound_k (le_of_eq hreassemble)
    rw [hLHS_split]
    exact le_trans hstep_last hstep_ih

theorem fixed_fibre_convex_comparison :
    DistortionKernelProp
    ∧ UnitGridExistsProp
    ∧ OneCoordHingeAlignmentProp
    ∧ MultiCoordConvexAlignmentProp :=
  ⟨distortion_kernel_proof, unit_grid_exists_proof,
   one_coord_hinge_alignment_proof, multi_coord_convex_alignment_proof⟩

end E7
