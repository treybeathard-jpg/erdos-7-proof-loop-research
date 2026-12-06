import WaterFillLiveDigit

open scoped BigOperators

namespace GlobalDhiWaterFill

open WaterFillLiveDigit

/-! ## Section 1: Simplex-Concavity Vertex Lemma -/

/-- Two-point concavity of `t ↦ min u1 (lam * (a - t))` on `[0, D]`. -/
theorem min_affine_concave {u1 lam a D θ : ℚ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * min u1 (lam * a) + θ * min u1 (lam * (a - D)) ≤
      min u1 (lam * (a - θ * D)) := by
  apply le_min
  · have h1 : (1 - θ) * min u1 (lam * a) ≤ (1 - θ) * u1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : θ * min u1 (lam * (a - D)) ≤ θ * u1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hθ0
    linarith
  · have h1 : (1 - θ) * min u1 (lam * a) ≤ (1 - θ) * (lam * a) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h2 : θ * min u1 (lam * (a - D)) ≤ θ * (lam * (a - D)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0
    have hlin : (1 - θ) * (lam * a) + θ * (lam * (a - D)) = lam * (a - θ * D) := by ring
    linarith

/-- The water-filling mass sum at perturbation vector `d : Fin L → ℚ`. -/
def wfSum {L : ℕ} (u1 lam : ℚ) (base d : Fin L → ℚ) : ℚ :=
  ∑ r : Fin L, min u1 (lam * (base r - d r))

/-- The water-filling mass sum at simplex vertex `j : Fin L`
(all `D_hi` budget concentrated on coordinate `j`). -/
def vertexSum {L : ℕ} (u1 lam Dhi : ℚ) (base : Fin L → ℚ) (j : Fin L) : ℚ :=
  ∑ r : Fin L, min u1 (lam * (base r - if r = j then Dhi else 0))

/-- Exact decomposition of `vertexSum` relative to the unperturbed sum `d = 0`. -/
theorem vertexSum_eq_baseSum_sub {L : ℕ} (u1 lam Dhi : ℚ) (base : Fin L → ℚ) (j : Fin L) :
    vertexSum u1 lam Dhi base j =
      (∑ r : Fin L, min u1 (lam * base r)) -
        (min u1 (lam * base j) - min u1 (lam * (base j - Dhi))) := by
  unfold vertexSum
  have hdiff :
      (∑ r : Fin L, min u1 (lam * base r)) -
        (∑ r : Fin L, min u1 (lam * (base r - if r = j then Dhi else 0))) =
      min u1 (lam * base j) - min u1 (lam * (base j - Dhi)) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  linarith

/-- **Simplex-Concavity Vertex Lemma**:
if `M ≤ vertexSum u1 lam Dhi base j` for every vertex `j : Fin L` (`L > 0`),
then `M ≤ wfSum u1 lam base d` for every `d : Fin L → ℚ` on the simplex
`{d ≥ 0, ∑ r, d r ≤ Dhi}`. -/
theorem simplex_concavity_vertex_lower {L : ℕ} (hL : 0 < L)
    (u1 lam Dhi M : ℚ) (hlam : 0 ≤ lam) (hDhi : 0 ≤ Dhi)
    (base d : Fin L → ℚ)
    (hd0 : ∀ r, 0 ≤ d r)
    (hdSum : ∑ r : Fin L, d r ≤ Dhi)
    (hvert : ∀ j : Fin L, M ≤ vertexSum u1 lam Dhi base j) :
    M ≤ wfSum u1 lam base d := by
  let j0 : Fin L := ⟨0, hL⟩
  rcases eq_or_lt_of_le hDhi with rfl | hDhiPos
  · have hdZero : ∀ r, d r = 0 := by
      intro r
      have hle : d r ≤ ∑ i : Fin L, d i :=
        Finset.single_le_sum (fun i _ => hd0 i) (Finset.mem_univ r)
      linarith [hd0 r]
    have hEq : wfSum u1 lam base d = vertexSum u1 lam 0 base j0 := by
      unfold wfSum vertexSum
      apply Finset.sum_congr rfl
      intro r _
      simp [hdZero r]
    rw [hEq]
    exact hvert j0
  · let B0 : ℚ := ∑ r : Fin L, min u1 (lam * base r)
    let θ : Fin L → ℚ := fun r => d r / Dhi
    have hθ0 : ∀ r, 0 ≤ θ r := fun r => div_nonneg (hd0 r) hDhiPos.le
    have hθSum : ∑ r : Fin L, θ r ≤ 1 := by
      have hEq : ∑ r : Fin L, θ r = (∑ r : Fin L, d r) / Dhi := by
        unfold θ
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp only [← div_eq_mul_inv]
      rw [hEq]
      exact (div_le_one hDhiPos).mpr hdSum
    have hθ1 : ∀ r, θ r ≤ 1 := fun r =>
      (Finset.single_le_sum (fun i _ => hθ0 i) (Finset.mem_univ r)).trans hθSum
    have hterm : ∀ r : Fin L,
        min u1 (lam * base r) - θ r * (min u1 (lam * base r) - min u1 (lam * (base r - Dhi))) ≤
          min u1 (lam * (base r - d r)) := by
      intro r
      have hdr : d r = θ r * Dhi := by
        unfold θ
        field_simp [hDhiPos.ne']
      rw [hdr]
      have hc := min_affine_concave (u1 := u1) (lam := lam) (a := base r) (D := Dhi)
        (hθ0 r) (hθ1 r)
      linarith
    have hsum1 :
        B0 - ∑ r : Fin L, θ r * (min u1 (lam * base r) - min u1 (lam * (base r - Dhi))) ≤
          wfSum u1 lam base d := by
      unfold wfSum B0
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun r _ => hterm r)
    have hB0_ge_M : M ≤ B0 := by
      have hv := hvert j0
      rw [vertexSum_eq_baseSum_sub] at hv
      have hmono : min u1 (lam * (base j0 - Dhi)) ≤ min u1 (lam * base j0) := by
        apply min_le_min_left
        exact mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    have hdrop :
        ∑ r : Fin L, θ r * (min u1 (lam * base r) - min u1 (lam * (base r - Dhi))) ≤
          B0 - M := by
      calc
        ∑ r : Fin L, θ r * (min u1 (lam * base r) - min u1 (lam * (base r - Dhi)))
            ≤ ∑ r : Fin L, θ r * (B0 - M) := by
              apply Finset.sum_le_sum
              intro r _
              have hvr := hvert r
              rw [vertexSum_eq_baseSum_sub] at hvr
              exact mul_le_mul_of_nonneg_left (by linarith) (hθ0 r)
        _ = (∑ r : Fin L, θ r) * (B0 - M) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (B0 - M) := mul_le_mul_of_nonneg_right hθSum (by linarith)
        _ = B0 - M := one_mul _
    linarith

/-! ## Section 2: Adaptive Water-Filling Weights & Integration with `WaterFillLiveDigit` -/

/-- Adaptive water-filling probability weights on `Fin p`, supported on `Live`
(indexed via `embed : Fin L ↪ Fin p` with `Live = Finset.univ.map embed`),
obtained by scaling `min u1 (lam * (base i - d i))` by `1 / wfSum`. -/
def adaptiveWeights {L : ℕ} (u1 lam : ℚ) (base d : Fin L → ℚ) : Fin L → ℚ :=
  fun r => min u1 (lam * (base r - d r)) / wfSum u1 lam base d

/-- Complete algebraic specification of `adaptiveWeights` whenever every simplex
vertex has `vertexSum ≥ 1`. -/
theorem adaptiveWeights_spec {L : ℕ} (hL : 0 < L) (p : ℕ)
    (u1 lam Dhi : ℚ) (hu1 : 0 ≤ u1) (hlam : 0 ≤ lam) (hDhi : 0 ≤ Dhi)
    (base d : Fin L → ℚ)
    (hd0 : ∀ r, 0 ≤ d r)
    (hdSum : ∑ r : Fin L, d r ≤ Dhi)
    (hbase_pos : ∀ r, 0 < base r - d r)
    (hvert : ∀ j : Fin L, 1 ≤ vertexSum u1 lam Dhi base j) :
    let w := adaptiveWeights u1 lam base d
    (∀ r, 0 ≤ w r) ∧
    (∑ r : Fin L, w r = 1) ∧
    (∀ r, w r ≤ u1) ∧
    (∀ r, (p : ℚ) * w r / (base r - d r) ≤ (p : ℚ) * lam) := by
  dsimp only
  have hS_ge1 : 1 ≤ wfSum u1 lam base d :=
    simplex_concavity_vertex_lower hL u1 lam Dhi 1 hlam hDhi base d hd0 hdSum hvert
  have hS_pos : 0 < wfSum u1 lam base d := by linarith
  have hnum_nonneg : ∀ r, 0 ≤ min u1 (lam * (base r - d r)) := by
    intro r
    exact le_min hu1 (mul_nonneg hlam (hbase_pos r).le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact div_nonneg (hnum_nonneg r) hS_pos.le
  · unfold adaptiveWeights
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS_pos.ne'
  · intro r
    unfold adaptiveWeights
    have h1 : min u1 (lam * (base r - d r)) / wfSum u1 lam base d ≤
        min u1 (lam * (base r - d r)) := div_le_self (hnum_nonneg r) hS_ge1
    exact h1.trans (min_le_left _ _)
  · intro r
    unfold adaptiveWeights
    have hs := hbase_pos r
    have h1 : min u1 (lam * (base r - d r)) / wfSum u1 lam base d ≤
        lam * (base r - d r) :=
      (div_le_self (hnum_nonneg r) hS_ge1).trans (min_le_right _ _)
    have hp_nonneg : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
    have h2 : (p : ℚ) * (min u1 (lam * (base r - d r)) / wfSum u1 lam base d) ≤
        (p : ℚ) * (lam * (base r - d r)) := mul_le_mul_of_nonneg_left h1 hp_nonneg
    calc
      (p : ℚ) * (min u1 (lam * (base r - d r)) / wfSum u1 lam base d) / (base r - d r)
          ≤ ((p : ℚ) * (lam * (base r - d r))) / (base r - d r) :=
            div_le_div_of_nonneg_right h2 hs.le
      _ = (p : ℚ) * lam := by field_simp [hs.ne']

/-- End-to-end integration with `WaterFillLiveDigit`:
given `L` live digits `{0, ..., L-1} ⊆ Fin p` (`L ≤ p`), simplex vertex feasibility
`1 ≤ vertexSum u1 lam Dhi base j` produces a normalized, pure-avoiding probability
measure on `Fin (p ^ e)` with depth-1 cap `u1` and depth-`k` cap `(p * lam) / p^k`
for EVERY `d` on the simplex `{d ≥ 0, ∑ d_r ≤ Dhi}`. -/
theorem globalDhi_waterFillMeasure_spec {p e L : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (hL : 0 < L) (hLp : L ≤ p)
    (u1 lam Dhi : ℚ) (hu1 : 0 ≤ u1) (hlam : 0 ≤ lam) (hDhi : 0 ≤ Dhi)
    (base d : Fin L → ℚ)
    (hd0 : ∀ r, 0 ≤ d r)
    (hdSum : ∑ r : Fin L, d r ≤ Dhi)
    (hbase_pos : ∀ r, 0 < base r - d r)
    (hvert : ∀ j : Fin L, 1 ≤ vertexSum u1 lam Dhi base j)
    (pure : Fin (p ^ e) → Bool)
    (hs_le : ∀ r : Fin L, base r - d r ≤ relSurvival p e hp pure ⟨r.val, by omega⟩) :
    let w : Fin p → ℚ := fun x =>
      if h : x.val < L then adaptiveWeights u1 lam base d ⟨x.val, h⟩ else 0
    let μ := waterFillMeasure p e hp pure w
    (∀ x, 0 ≤ μ x) ∧
    (∑ x, μ x = 1) ∧
    (∀ x, pure x = true → μ x = 0) ∧
    (∀ a : ℤ, mass μ (fun x => decide ((x.val : ℤ) ≡ a [ZMOD (p : ℤ)])) ≤ u1) ∧
    (∀ k, k ≤ e → ∀ a : ℤ,
      mass μ (fun x => decide ((x.val : ℤ) ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)])) ≤
        ((p : ℚ) * lam) / (p : ℚ) ^ k) := by
  dsimp only
  obtain ⟨hw0, hw1, hwu1, hwγ⟩ :=
    adaptiveWeights_spec hL p u1 lam Dhi hu1 hlam hDhi base d hd0 hdSum hbase_pos hvert
  let Live : Finset (Fin p) := Finset.univ.filter (fun x : Fin p => x.val < L)
  let w : Fin p → ℚ := fun x =>
    if h : x.val < L then adaptiveWeights u1 lam base d ⟨x.val, h⟩ else 0
  let s_min : Fin p → ℚ := fun x =>
    if h : x.val < L then base ⟨x.val, h⟩ - d ⟨x.val, h⟩ else 0
  have hw_nonneg : ∀ x, 0 ≤ w x := by
    intro x; dsimp [w]; split_ifs with h; exacts [hw0 ⟨x.val, h⟩, le_rfl]
  have hw_out : ∀ x, x ∉ Live → w x = 0 := by
    intro x hx
    have hnot : ¬ x.val < L := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    simp [w, hnot]
  have hs_pos : ∀ x ∈ Live, 0 < s_min x := by
    intro x hx
    have hlt : x.val < L := (Finset.mem_filter.mp hx).2
    simpa [s_min, hlt] using hbase_pos ⟨x.val, hlt⟩
  have hs_rel : ∀ x ∈ Live, s_min x ≤ relSurvival p e hp pure x := by
    intro x hx
    have hlt : x.val < L := (Finset.mem_filter.mp hx).2
    simpa [s_min, hlt] using hs_le ⟨x.val, hlt⟩
  have hw_sum : ∑ x ∈ Live, w x = 1 := by
    have hbij : ∑ x ∈ Live, w x = ∑ r : Fin L, adaptiveWeights u1 lam base d r := by
      symm
      apply Finset.sum_nbij (fun r : Fin L => (⟨r.val, by omega⟩ : Fin p))
      · intro r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) heq)
      · intro x hx
        have hlt : x.val < L := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        exact ⟨⟨x.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; rfl⟩
      · intro r _
        simp [w, r.isLt]
    rw [hbij, hw1]
  have hw_cap : ∀ x ∈ Live, w x ≤ u1 := by
    intro x hx
    have hlt : x.val < L := (Finset.mem_filter.mp hx).2
    simpa [w, hlt] using hwu1 ⟨x.val, hlt⟩
  have hγ_cap : ∀ x ∈ Live, (p : ℚ) * w x / s_min x ≤ (p : ℚ) * lam := by
    intro x hx
    have hlt : x.val < L := (Finset.mem_filter.mp hx).2
    simpa [w, s_min, hlt] using hwγ ⟨x.val, hlt⟩
  have hγ_nn : 0 ≤ (p : ℚ) * lam := mul_nonneg (Nat.cast_nonneg p) hlam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact waterFillMeasure_nonneg hp pure w hw_nonneg
  · exact waterFillMeasure_sum_one hp pure Live w s_min hw_sum hw_out hs_pos hs_rel
  · exact waterFillMeasure_pure_zero hp pure w
  · intro a
    exact waterFillMeasure_depth1_cap hp pure Live w s_min u1 hu1 hw_cap hw_out hs_pos hs_rel a
  · intro k hk a
    exact waterFillMeasure_depthk_cap hp he hk pure Live w s_min ((p : ℚ) * lam) hγ_nn
      hw_nonneg hw_out hs_pos hs_rel hγ_cap a

/-! ## Section 3: Exact Vertex-Verified Instantiations for `p = 11, 13, 17, 19` -/

/-- Helper to evaluate `∑ r : Fin L, f r` when `f r` is constant on blocks
`r < n1`, `n1 ≤ r < n2`, `n2 ≤ r < L`. -/
private theorem sum_fin_three_blocks {L n1 n2 : ℕ} (h12 : n1 ≤ n2) (h2L : n2 ≤ L)
    (v0 v1 v2 : ℚ) :
    (∑ r : Fin L, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
      (n1 : ℚ) * v0 + ((n2 - n1 : ℕ) : ℚ) * v1 + ((L - n2 : ℕ) : ℚ) * v2 := by
  let S0 : Finset (Fin L) := Finset.univ.filter (fun r => r.val < n1)
  let S1 : Finset (Fin L) := Finset.univ.filter (fun r => n1 ≤ r.val ∧ r.val < n2)
  let S2 : Finset (Fin L) := Finset.univ.filter (fun r => n2 ≤ r.val)
  have hcard0 : S0.card = n1 := by
    have hbij : S0.card = (Finset.range n1).card := by
      apply Finset.card_bij (fun (r : Fin L) _ => r.val)
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        have hkn1 : k < n1 := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkn1⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard1 : S1.card = n2 - n1 := by
    have hbij : S1.card = (Finset.Ico n1 n2).card := by
      apply Finset.card_bij (fun (r : Fin L) _ => r.val)
      · intro r hr; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        have hIco := Finset.mem_Ico.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIco⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hcard2 : S2.card = L - n2 := by
    have hbij : S2.card = (Finset.Ico n2 L).card := by
      apply Finset.card_bij (fun (r : Fin L) _ => r.val)
      · intro r hr; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro k hk
        have hIco := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hIco.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIco.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro r h0 h1
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro r h01 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have huniv : (Finset.univ : Finset (Fin L)) = (S0 ∪ S1) ∪ S2 := by
    ext r; simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]; omega
  rw [huniv, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hsum0 : (∑ r ∈ S0, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
      (n1 : ℚ) * v0 := by
    have hc : (∑ r ∈ S0, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
        ∑ _r ∈ S0, v0 := Finset.sum_congr rfl fun r hr => by
      rw [ite_eq_left (Finset.mem_filter.mp hr).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard0]
  have hsum1 : (∑ r ∈ S1, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
      ((n2 - n1 : ℕ) : ℚ) * v1 := by
    have hc : (∑ r ∈ S1, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
        ∑ _r ∈ S1, v1 := Finset.sum_congr rfl fun r hr => by
      have h := (Finset.mem_filter.mp hr).2
      rw [ite_eq_right (by omega), ite_eq_left h.2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard1]
  have hsum2 : (∑ r ∈ S2, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
      ((L - n2 : ℕ) : ℚ) * v2 := by
    have hc : (∑ r ∈ S2, if r.val < n1 then v0 else if r.val < n2 then v1 else v2) =
        ∑ _r ∈ S2, v2 := Finset.sum_congr rfl fun r hr => by
      have h := (Finset.mem_filter.mp hr).2
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hcard2]
  rw [hsum0, hsum1, hsum2]

/-- Base survival profile `1 - c_r / p` for a 3-block partition `(n1 copies of c0,
n2 - n1 copies of c1, L - n2 copies of c2)`. -/
def blockBase (L n1 n2 : ℕ) (b0 b1 b2 : ℚ) (r : Fin L) : ℚ :=
  if r.val < n1 then b0 else if r.val < n2 then b1 else b2

private theorem vertex_check_three_blocks {L n1 n2 : ℕ} (h12 : n1 ≤ n2) (h2L : n2 ≤ L)
    (u1 lam Dhi b0 b1 b2 : ℚ)
    (h0 : 1 ≤ ((n1 : ℚ) * min u1 (lam * b0) + ((n2 - n1 : ℕ) : ℚ) * min u1 (lam * b1) +
        ((L - n2 : ℕ) : ℚ) * min u1 (lam * b2)) -
        (min u1 (lam * b0) - min u1 (lam * (b0 - Dhi))))
    (h1 : 1 ≤ ((n1 : ℚ) * min u1 (lam * b0) + ((n2 - n1 : ℕ) : ℚ) * min u1 (lam * b1) +
        ((L - n2 : ℕ) : ℚ) * min u1 (lam * b2)) -
        (min u1 (lam * b1) - min u1 (lam * (b1 - Dhi))))
    (h2 : 1 ≤ ((n1 : ℚ) * min u1 (lam * b0) + ((n2 - n1 : ℕ) : ℚ) * min u1 (lam * b1) +
        ((L - n2 : ℕ) : ℚ) * min u1 (lam * b2)) -
        (min u1 (lam * b2) - min u1 (lam * (b2 - Dhi))))
    (j : Fin L) :
    1 ≤ vertexSum u1 lam Dhi (blockBase L n1 n2 b0 b1 b2) j := by
  rw [vertexSum_eq_baseSum_sub]
  have hB0 : (∑ r : Fin L, min u1 (lam * blockBase L n1 n2 b0 b1 b2 r)) =
      (n1 : ℚ) * min u1 (lam * b0) + ((n2 - n1 : ℕ) : ℚ) * min u1 (lam * b1) +
        ((L - n2 : ℕ) : ℚ) * min u1 (lam * b2) := by
    have hfun : (fun r : Fin L => min u1 (lam * blockBase L n1 n2 b0 b1 b2 r)) =
        (fun r : Fin L =>
          if r.val < n1 then min u1 (lam * b0)
          else if r.val < n2 then min u1 (lam * b1)
          else min u1 (lam * b2)) := by
      funext r
      unfold blockBase
      split_ifs <;> rfl
    rw [hfun]
    exact sum_fin_three_blocks h12 h2L _ _ _
  rw [hB0]
  unfold blockBase
  split_ifs
  · exact h0
  · exact h1
  · exact h2

/-! ### Verified `(u_1, γ)` vertex certificates for all 7 prime/partition instances -/

/-- `p = 11`, `(1,1,1,1)`: `u_1 = 166/1155`, `γ = 73/42` (`λ = 73/462`, `D_hi = 4/110`). -/
theorem cert_p11_1111 (j : Fin 7) :
    1 ≤ vertexSum (166 / 1155) ((73 / 42) / 11) (4 / (11 * 10))
      (blockBase 7 4 4 (10 / 11) (10 / 11) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-- `p = 11`, `(2,1,1)`: `u_1 = 337/2310`, `γ = 37/21` (`λ = 37/231`, `D_hi = 4/110`). -/
theorem cert_p11_211 (j : Fin 7) :
    1 ≤ vertexSum (337 / 2310) ((37 / 21) / 11) (4 / (11 * 10))
      (blockBase 7 1 3 (9 / 11) (10 / 11) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-- `p = 11`, `(2,2)`: `u_1 = 166/1155`, `γ = 583/301` (`λ = 53/301`, `D_hi = 4/110`). -/
theorem cert_p11_22 (j : Fin 7) :
    1 ≤ vertexSum (166 / 1155) ((583 / 301) / 11) (4 / (11 * 10))
      (blockBase 7 2 2 (9 / 11) (9 / 11) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-- `p = 13`, `(1,1,1,1)`: `u_1 = 29/260`, `γ = 69/44` (`D_hi = 4/156`). -/
theorem cert_p13_1111 (j : Fin 9) :
    1 ≤ vertexSum (29 / 260) ((69 / 44) / 13) (4 / (13 * 12))
      (blockBase 9 4 4 (12 / 13) (12 / 13) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-- `p = 13`, `(2,1,1)`: `u_1 = 527/4680`, `γ = 253/160` (`D_hi = 4/156`). -/
theorem cert_p13_211 (j : Fin 9) :
    1 ≤ vertexSum (527 / 4680) ((253 / 160) / 13) (4 / (13 * 12))
      (blockBase 9 1 3 (11 / 13) (12 / 13) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-- `p = 17`, `(1,1,1,1)`: `u_1 = 1021/13260`, `γ = 272/195` (`D_hi = 4/272`). -/
theorem cert_p17_1111 (j : Fin 13) :
    1 ≤ vertexSum (1021 / 13260) ((272 / 195) / 17) (4 / (17 * 16))
      (blockBase 13 4 4 (16 / 17) (16 / 17) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-- `p = 19`, `(1,1,1,1)`: `u_1 = 1331/19950`, `γ = 2679/2000` (`D_hi = 4/342`). -/
theorem cert_p19_1111 (j : Fin 15) :
    1 ≤ vertexSum (1331 / 19950) ((2679 / 2000) / 19) (4 / (19 * 18))
      (blockBase 15 4 4 (18 / 19) (18 / 19) 1) j :=
  vertex_check_three_blocks (by decide) (by decide) _ _ _ _ _ _
    (by norm_num) (by norm_num) (by norm_num) j

/-! ## Section 4: Global Higher-Power Counting Lemma (`∑_{r ∈ Live} d_hi r ≤ b_hi / (p*(p-1))`) -/

/-- Exact telescoping identity for `∑_{j=2}^m 1 / p^j` (`1 ≤ m`). -/
private theorem inv_pow_tail_eq {p : ℕ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ((p : ℚ) - 1) * (∑ j ∈ Finset.Icc 2 m, (1 : ℚ) / (p : ℚ) ^ j) =
      1 / (p : ℚ) - 1 / (p : ℚ) ^ m := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 2 n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hpq
    rw [pow_succ]
    field_simp [hpq, hpn]
    ring

private theorem inv_pow_tail_le {p : ℕ} (hp : 1 < p) (m : ℕ) :
    ∑ j ∈ Finset.Icc 2 m, (1 : ℚ) / (p : ℚ) ^ j ≤
      1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [show Finset.Icc 2 0 = ∅ by decide, Finset.sum_empty]
    positivity
  · have hEq := inv_pow_tail_eq hp hm
    have hterm_nonneg : (0 : ℚ) ≤ 1 / (p : ℚ) ^ m := by positivity
    have hle : ((p : ℚ) - 1) * (∑ j ∈ Finset.Icc 2 m, (1 : ℚ) / (p : ℚ) ^ j) ≤ 1 / (p : ℚ) := by
      linarith
    have hdiv := (le_div_iff₀' hpm1).mpr hle
    have hrhs : (1 / (p : ℚ)) / ((p : ℚ) - 1) = 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
      field_simp [hp0.ne', hpm1.ne']
    rwa [hrhs] at hdiv

/-- Residues inside digit fibre `r : Fin p` hit by some higher-power (`k ≥ 3`) phase in `Q`. -/
def hiHitInFibre (p e : ℕ) (hp : 0 < p) (Q : Finset Phase) (r : Fin p) : Finset (Fin (p ^ e)) :=
  (digitFibre p e hp r).filter
    (fun x => pureHit (Q.filter (fun q' => q'.1 ≠ p ^ 2)) p e x = true)

/-- Exact per-digit higher-power (`k ≥ 3`) relative Haar loss inside digit `r`. -/
def d_hi (p e : ℕ) (hp : 0 < p) (Q : Finset Phase) (r : Fin p) : ℚ :=
  ((hiHitInFibre p e hp Q r).card : ℚ) / ((p ^ (e - 1) : ℕ) : ℚ)

theorem d_hi_nonneg {p e : ℕ} (hp : 0 < p) (Q : Finset Phase) (r : Fin p) :
    0 ≤ d_hi p e hp Q r :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Per-digit survival decomposed into depth-2 count `c_r` plus exact higher-power loss `d_hi r`:
`1 - c_r / p - d_hi r ≤ relSurvival r`. -/
theorem relSurvival_ge_base_sub_d_hi {p e : ℕ} (hp : 1 < p) (he : 1 ≤ e)
    (Q : Finset Phase) (r : Fin p) (c_r : ℕ)
    (hQ : ∀ q ∈ Q, ∃ k ∈ Finset.Icc 2 e, q.1 = p ^ k)
    (h2 : (Q.filter (fun q => q.1 = p ^ 2 ∧ (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)])).card ≤ c_r) :
    1 - (c_r : ℚ) / (p : ℚ) - d_hi p e (by omega) Q r ≤
      relSurvival p e (by omega) (pureHit Q p e) r := by
  have hp0 : 0 < p := by omega
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
  have hpe1_pos : (0 : ℚ) < (p : ℚ) ^ (e - 1) := pow_pos hpq (e - 1)
  let hitInFibre := (digitFibre p e hp0 r).filter (fun x => pureHit Q p e x = true)
  have hpart : (survFibre p e hp0 (pureHit Q p e) r).card + hitInFibre.card = p ^ (e - 1) := by
    have hsum : (survFibre p e hp0 (pureHit Q p e) r).card + hitInFibre.card =
        (digitFibre p e hp0 r).card := by
      have hEq : survFibre p e hp0 (pureHit Q p e) r =
          (digitFibre p e hp0 r).filter (fun x => ¬ (pureHit Q p e x = true)) := by
        ext x; simp [survFibre]
      rw [hEq, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    rw [hsum, digitFibre_card hp0 he r]
  have hRelEq : relSurvival p e hp0 (pureHit Q p e) r =
      1 - (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1) := by
    unfold relSurvival
    rw [Nat.cast_pow]
    have hpartQ : ((survFibre p e hp0 (pureHit Q p e) r).card : ℚ) + (hitInFibre.card : ℚ) =
        (p : ℚ) ^ (e - 1) := by exact_mod_cast hpart
    have hsub : ((survFibre p e hp0 (pureHit Q p e) r).card : ℚ) =
        (p : ℚ) ^ (e - 1) - (hitInFibre.card : ℚ) := by linarith
    rw [hsub]
    field_simp [hpe1_pos.ne']
  rw [hRelEq]
  unfold d_hi
  rw [Nat.cast_pow]
  by_cases he2 : e < 2
  · have hQempty : Q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      rcases hQ q hq with ⟨k, hk, _⟩
      have := (Finset.mem_Icc.mp hk).1
      have := (Finset.mem_Icc.mp hk).2
      omega
    have hhit0 : hitInFibre = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxHit := (Finset.mem_filter.mp hx).2
      rcases decide_eq_true_eq.mp hxHit with ⟨q, hq, _⟩
      simp [hQempty] at hq
    rw [hhit0, Finset.card_empty, Nat.cast_zero, zero_div]
    have hnn1 : (0 : ℚ) ≤ (c_r : ℚ) / (p : ℚ) := by positivity
    have hnn2 : (0 : ℚ) ≤ ((hiHitInFibre p e hp0 Q r).card : ℚ) / (p : ℚ) ^ (e - 1) := by
      positivity
    linarith
  · have he2' : 2 ≤ e := by omega
    let Q2 := Q.filter (fun q => q.1 = p ^ 2 ∧ (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)])
    have hSub : hitInFibre ⊆
        Q2.biUnion (fun q => powerClass p e 2 q.2) ∪ hiHitInFibre p e hp0 Q r := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxDig, hxHit⟩
      rcases decide_eq_true_eq.mp hxHit with ⟨q, hqQ, hqx⟩
      by_cases hq2 : q.1 = p ^ 2
      · apply Finset.mem_union_left
        have hxMod : x.val % p = r.val := congrArg Fin.val (Finset.mem_filter.mp hxDig).2
        have hxr : (r.val : ℤ) ≡ (x.val : ℤ) [ZMOD (p : ℤ)] := by
          change (r.val : ℤ) % (p : ℤ) = (x.val : ℤ) % (p : ℤ)
          rw [← Int.natCast_emod, ← Int.natCast_emod, hxMod, Nat.mod_eq_of_lt r.isLt]
        have hpDvd : ((p : ℕ) : ℤ) ∣ (q.1 : ℤ) := by
          rw [hq2]; exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)
        have hrq : (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)] := hxr.trans (hqx.of_dvd hpDvd)
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hq2, hrq⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simpa [phaseHits, hq2] using hqx⟩
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr
          ⟨hxDig, decide_eq_true ⟨q, Finset.mem_filter.mpr ⟨hqQ, hq2⟩, hqx⟩⟩
    have hCardLe : hitInFibre.card ≤
        c_r * p ^ (e - 2) + (hiHitInFibre p e hp0 Q r).card := by
      calc
        hitInFibre.card
            ≤ (Q2.biUnion (fun q => powerClass p e 2 q.2) ∪ hiHitInFibre p e hp0 Q r).card :=
              Finset.card_le_card hSub
        _ ≤ (Q2.biUnion (fun q => powerClass p e 2 q.2)).card + (hiHitInFibre p e hp0 Q r).card :=
              Finset.card_union_le _ _
        _ ≤ (∑ q ∈ Q2, (powerClass p e 2 q.2).card) + (hiHitInFibre p e hp0 Q r).card :=
              Nat.add_le_add_right Finset.card_biUnion_le _
        _ = Q2.card * p ^ (e - 2) + (hiHitInFibre p e hp0 Q r).card := by
              congr 1
              have hconst : ∑ q ∈ Q2, (powerClass p e 2 q.2).card = ∑ _q ∈ Q2, p ^ (e - 2) :=
                Finset.sum_congr rfl fun q _ => powerClass_card hp0 he2' q.2
              rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        _ ≤ c_r * p ^ (e - 2) + (hiHitInFibre p e hp0 Q r).card :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _
    have hCardQ : (hitInFibre.card : ℚ) ≤
        (c_r : ℚ) * (p : ℚ) ^ (e - 2) + ((hiHitInFibre p e hp0 Q r).card : ℚ) := by
      exact_mod_cast hCardLe
    have hdiv : (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1) ≤
        (c_r : ℚ) / (p : ℚ) + ((hiHitInFibre p e hp0 Q r).card : ℚ) / (p : ℚ) ^ (e - 1) := by
      calc
        (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1)
            ≤ ((c_r : ℚ) * (p : ℚ) ^ (e - 2) + ((hiHitInFibre p e hp0 Q r).card : ℚ)) /
                (p : ℚ) ^ (e - 1) := div_le_div_of_nonneg_right hCardQ hpe1_pos.le
        _ = (c_r : ℚ) * (p : ℚ) ^ (e - 2) / (p : ℚ) ^ (e - 1) +
              ((hiHitInFibre p e hp0 Q r).card : ℚ) / (p : ℚ) ^ (e - 1) := add_div _ _ _
        _ = (c_r : ℚ) / (p : ℚ) +
              ((hiHitInFibre p e hp0 Q r).card : ℚ) / (p : ℚ) ^ (e - 1) := by
              congr 1
              have hpow : (p : ℚ) ^ (e - 1) = (p : ℚ) ^ (e - 2) * (p : ℚ) := by
                rw [← pow_succ]; congr 1; omega
              rw [hpow]
              field_simp [hpq.ne', pow_ne_zero (e - 2) hpq.ne']
    linarith

/-- **Global Higher-Power Counting Lemma**:
summing `d_hi r` over any subset `Live ⊆ Fin p` pays `b_hi` **once** across all digits
(not `|Live|` times), because distinct digit fibres are disjoint in `Fin (p ^ e)`:
`∑ r ∈ Live, d_hi r ≤ b_hi / (p * (p - 1))`. -/
theorem global_hi_budget_le {p e : ℕ} (hp : 1 < p) (Q : Finset Phase)
    (Live : Finset (Fin p)) (b_hi : ℕ)
    (hQ : ∀ q ∈ Q, ∃ k ∈ Finset.Icc 2 e, q.1 = p ^ k)
    (h3 : ∀ k, 3 ≤ k → k ≤ e → (Q.filter (fun q => q.1 = p ^ k)).card ≤ b_hi) :
    ∑ r ∈ Live, d_hi p e (by omega) Q r ≤
      (b_hi : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
  have hp0 : 0 < p := by omega
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
  have hpe1_pos : (0 : ℚ) < (p : ℚ) ^ (e - 1) := pow_pos hpq (e - 1)
  let Qhi := Q.filter (fun q => q.1 ≠ p ^ 2)
  have hDisjFib : Set.PairwiseDisjoint (Live : Set (Fin p)) (hiHitInFibre p e hp0 Q) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hf1 : firstDigit p e hp0 x = r₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hf2 : firstDigit p e hp0 x = r₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    exact hne (hf1.symm.trans hf2)
  have hUnionSub : Live.biUnion (hiHitInFibre p e hp0 Q) ⊆
      Qhi.biUnion (fun q => Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
    rcases decide_eq_true_eq.mp (Finset.mem_filter.mp hxr).2 with ⟨q, hqHi, hqx⟩
    exact Finset.mem_biUnion.mpr ⟨q, hqHi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hqx⟩⟩
  have hQhiDecomp : Qhi = (Finset.Icc 3 e).biUnion (fun k => Qhi.filter fun q => q.1 = p ^ k) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hq
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      have hne2 : q.1 ≠ p ^ 2 := (Finset.mem_filter.mp hq).2
      rcases hQ q hqQ with ⟨k, hkIcc, hqk⟩
      have hk2 := (Finset.mem_Icc.mp hkIcc).1
      have hke := (Finset.mem_Icc.mp hkIcc).2
      have hk3 : 3 ≤ k := by
        by_contra hlt
        have hk_eq : k = 2 := by omega
        exact hne2 (hk_eq ▸ hqk)
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk3, hke⟩, hq, hqk⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hDisjK : Set.PairwiseDisjoint (Finset.Icc 3 e : Set ℕ)
      (fun k => Qhi.filter fun q => q.1 = p ^ k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq1 : q.1 = p ^ k₁ := (Finset.mem_filter.mp h1).2
    have hq2 : q.1 = p ^ k₂ := (Finset.mem_filter.mp h2).2
    exact hne (Nat.pow_right_injective hp (hq1.symm.trans hq2))
  have hCardSum : ∑ r ∈ Live, (hiHitInFibre p e hp0 Q r).card ≤
      ∑ k ∈ Finset.Icc 3 e, b_hi * p ^ (e - k) := by
    calc
      ∑ r ∈ Live, (hiHitInFibre p e hp0 Q r).card
          = (Live.biUnion (hiHitInFibre p e hp0 Q)).card := (Finset.card_biUnion hDisjFib).symm
      _ ≤ (Qhi.biUnion (fun q =>
            Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val))).card :=
          Finset.card_le_card hUnionSub
      _ ≤ ∑ q ∈ Qhi, (Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc 3 e,
            ∑ q ∈ Qhi.filter (fun q => q.1 = p ^ k),
              (Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)).card := by
            conv_lhs => rw [hQhiDecomp]
            rw [Finset.sum_biUnion hDisjK]
      _ = ∑ k ∈ Finset.Icc 3 e, (Qhi.filter fun q => q.1 = p ^ k).card * p ^ (e - k) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
            have hconst :
                ∑ q ∈ Qhi.filter (fun q => q.1 = p ^ k),
                  (Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)).card =
                ∑ _q ∈ Qhi.filter (fun q => q.1 = p ^ k), p ^ (e - k) := by
              apply Finset.sum_congr rfl
              intro q hq
              have hqk : q.1 = p ^ k := (Finset.mem_filter.mp hq).2
              have hEq : Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val) =
                  powerClass p e k q.2 := by
                ext x; simp [phaseHits, powerClass, hqk]
              rw [hEq]
              exact powerClass_card hp0 hke q.2
            rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ k ∈ Finset.Icc 3 e, b_hi * p ^ (e - k) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk3 := (Finset.mem_Icc.mp hk).1
            have hke := (Finset.mem_Icc.mp hk).2
            have hsub : Qhi.filter (fun q => q.1 = p ^ k) ⊆ Q.filter (fun q => q.1 = p ^ k) := by
              intro q hq
              simp only [Qhi, Finset.mem_filter] at hq ⊢
              exact ⟨hq.1.1, hq.2⟩
            exact Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (h3 k hk3 hke))
  have hCardSumQ : (∑ r ∈ Live, ((hiHitInFibre p e hp0 Q r).card : ℚ)) ≤
      ∑ k ∈ Finset.Icc 3 e, (b_hi : ℚ) * (p : ℚ) ^ (e - k) := by
    exact_mod_cast hCardSum
  have hLhsEq : ∑ r ∈ Live, d_hi p e hp0 Q r =
      (∑ r ∈ Live, ((hiHitInFibre p e hp0 Q r).card : ℚ)) / (p : ℚ) ^ (e - 1) := by
    unfold d_hi
    simp only [Nat.cast_pow, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hLhsEq]
  have hshift :
      ∑ k ∈ Finset.Icc 3 e, (1 : ℚ) / (p : ℚ) ^ (k - 1) =
        ∑ j ∈ Finset.Icc 2 (e - 1), (1 : ℚ) / (p : ℚ) ^ j := by
    apply Finset.sum_nbij (fun k => k - 1)
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨j + 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · intro _ _; rfl
  calc
    (∑ r ∈ Live, ((hiHitInFibre p e hp0 Q r).card : ℚ)) / (p : ℚ) ^ (e - 1)
        ≤ (∑ k ∈ Finset.Icc 3 e, (b_hi : ℚ) * (p : ℚ) ^ (e - k)) / (p : ℚ) ^ (e - 1) :=
          div_le_div_of_nonneg_right hCardSumQ hpe1_pos.le
    _ = ∑ k ∈ Finset.Icc 3 e, ((b_hi : ℚ) * (p : ℚ) ^ (e - k)) / (p : ℚ) ^ (e - 1) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          simp only [← div_eq_mul_inv]
    _ = ∑ k ∈ Finset.Icc 3 e, (b_hi : ℚ) * ((1 : ℚ) / (p : ℚ) ^ (k - 1)) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk3 := (Finset.mem_Icc.mp hk).1
          have hke := (Finset.mem_Icc.mp hk).2
          have hpow : (p : ℚ) ^ (e - 1) = (p : ℚ) ^ (e - k) * (p : ℚ) ^ (k - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          field_simp [pow_ne_zero (e - k) hpq.ne', pow_ne_zero (k - 1) hpq.ne']
    _ = (b_hi : ℚ) * (∑ k ∈ Finset.Icc 3 e, (1 : ℚ) / (p : ℚ) ^ (k - 1)) := by
          rw [← Finset.mul_sum]
    _ = (b_hi : ℚ) * (∑ j ∈ Finset.Icc 2 (e - 1), (1 : ℚ) / (p : ℚ) ^ j) := by
          rw [hshift]
    _ ≤ (b_hi : ℚ) * (1 / ((p : ℚ) * ((p : ℚ) - 1))) :=
          mul_le_mul_of_nonneg_left (inv_pow_tail_le hp (e - 1)) (Nat.cast_nonneg _)
    _ = (b_hi : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by ring

#print axioms min_affine_concave
#print axioms vertexSum_eq_baseSum_sub
#print axioms simplex_concavity_vertex_lower
#print axioms adaptiveWeights_spec
#print axioms globalDhi_waterFillMeasure_spec
#print axioms cert_p11_1111
#print axioms cert_p11_211
#print axioms cert_p11_22
#print axioms cert_p13_1111
#print axioms cert_p13_211
#print axioms cert_p17_1111
#print axioms cert_p19_1111
#print axioms d_hi_nonneg
#print axioms relSurvival_ge_base_sub_d_hi
#print axioms global_hi_budget_le

end GlobalDhiWaterFill
