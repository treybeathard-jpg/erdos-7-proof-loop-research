import Flights.F20261205EndToEndCovering.Target

open scoped BigOperators

namespace E7

/-!
# Flight 8 (`F20261205EndToEndCovering`) Solution
Proves `E7.end_to_end_covering_to_gsh_closure : EndToEndCoveringBridgeProp`
using strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
100% self-contained with zero cross-flight imports.
-/

-- ============================================================================
-- Section A: Core Hinge, UnitGrid, Distortion Kernel, & Sequential/Product
--            Multi-Coordinate Convex Alignment Utilities
-- ============================================================================

private lemma hinge_nonneg (z : ℚ) : 0 ≤ hinge z := le_max_left 0 z

private lemma hinge_mono {a b : ℚ} (h : a ≤ b) : hinge a ≤ hinge b :=
  max_le_max_left 0 h

private lemma hinge_add_le (a b : ℚ) : hinge (a + b) ≤ hinge a + hinge b := by
  unfold hinge
  exact max_le (add_nonneg (le_max_left 0 a) (le_max_left 0 b))
    (add_le_add (le_max_right 0 a) (le_max_right 0 b))

private lemma hinge_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    hinge (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hinge (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hinge]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hinge_add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add (le_refl (hinge (f a))) ih)

private lemma hinge_mul_nonneg {c : ℚ} (hc : 0 ≤ c) (z : ℚ) :
    hinge (c * z) = c * hinge z := by
  unfold hinge
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

private lemma indQ_nonneg (P : Prop) [Decidable P] : 0 ≤ indQ P := by
  unfold indQ; split_ifs <;> norm_num

private lemma indQ_le_one (P : Prop) [Decidable P] : indQ P ≤ 1 := by
  unfold indQ; split_ifs <;> norm_num

private lemma finprob_prob_le_one {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : μ.prob P ≤ 1 := by
  unfold FinProb.prob
  calc ∑ x ∈ Finset.univ.filter P, μ.pmf x
      ≤ ∑ x : α, μ.pmf x := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.sum_one

private lemma finprob_prob_nonneg {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : 0 ≤ μ.prob P :=
  Finset.sum_nonneg (fun x _ => μ.nonneg x)

private lemma finprob_prob_mono {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) : μ.prob P ≤ μ.prob Q := by
  unfold FinProb.prob
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => μ.nonneg x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

private lemma finprob_prob_exists_le_sum {α ι : Type*} [Fintype α]
    (μ : FinProb α) (s : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    μ.prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, μ.prob (P i) := by
  unfold FinProb.prob
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro x _
  by_cases hx : ∃ i ∈ s, P i x
  · rcases hx with ⟨i0, hi0, hPx⟩
    have hex : ∃ i ∈ s, P i x := ⟨i0, hi0, hPx⟩
    simp only [hex, ↓reduceIte]
    calc μ.pmf x = (if P i0 x then μ.pmf x else 0) := by simp [hPx]
      _ ≤ ∑ i ∈ s, if P i x then μ.pmf x else 0 :=
          Finset.single_le_sum (f := fun i => if P i x then μ.pmf x else 0)
            (fun i _ => by split_ifs <;> [exact μ.nonneg x; exact le_refl 0]) hi0
  · simp only [hx, ↓reduceIte]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact μ.nonneg x; exact le_refl 0])

private lemma telescope_fin {m : ℕ} (f : Fin (m + 1) → ℚ) :
    ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h1 ⊢
    rw [hlast]
    linarith

private lemma unitGrid_sum_len (G : UnitGrid) : ∑ k : Fin G.m, G.len k = 1 := by
  unfold UnitGrid.len
  rw [telescope_fin, G.b_last, G.b_zero]
  ring

private lemma unitGrid_len_nonneg (G : UnitGrid) (k : Fin G.m) : 0 ≤ G.len k :=
  sub_nonneg.mpr (G.mono (Fin.castSucc_le_succ k))

private lemma unitGrid_interval_le_len (G : UnitGrid) (v : ℚ) (k : Fin G.m) :
    0 ≤ min v (G.b k.succ) - min v (G.b k.castSucc) ∧
    min v (G.b k.succ) - min v (G.b k.castSucc) ≤ G.len k := by
  have hle : G.b k.castSucc ≤ G.b k.succ := G.mono (Fin.castSucc_le_succ k)
  unfold UnitGrid.len
  constructor
  · exact sub_nonneg.mpr (min_le_min_left v hle)
  · rcases le_total v (G.b k.castSucc) with h1 | h1
    · have h2 : v ≤ G.b k.succ := le_trans h1 hle
      rw [min_eq_left h1, min_eq_left h2, sub_self]
      linarith
    · rw [min_eq_right h1]
      rcases le_total v (G.b k.succ) with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]

private lemma unitGrid_min_sum (G : UnitGrid) {r v : ℚ}
    (hv0 : 0 ≤ v) (hcov : G.covers r) :
    ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) * indQ (G.b k.succ ≤ r)
      = min v r := by
  rcases hcov with ⟨q, hq⟩
  have hterm : ∀ k : Fin G.m,
      (min v (G.b k.succ) - min v (G.b k.castSucc)) * indQ (G.b k.succ ≤ r) =
      min v (min r (G.b k.succ)) - min v (min r (G.b k.castSucc)) := by
    intro k
    have hle : G.b k.castSucc ≤ G.b k.succ := G.mono (Fin.castSucc_le_succ k)
    unfold indQ
    by_cases h1 : G.b k.succ ≤ r
    · simp only [h1, ↓reduceIte, mul_one, min_eq_right h1, min_eq_right (le_trans hle h1)]
    · simp only [h1, ↓reduceIte, mul_zero]
      have hgt : r < G.b k.succ := lt_of_not_ge h1
      have hq_le_cast : q ≤ k.castSucc := by
        by_contra hlt
        have hsucc_le : k.succ ≤ q := Nat.succ_le_of_lt (lt_of_not_ge hlt)
        have : G.b k.succ ≤ r := hq ▸ G.mono hsucc_le
        linarith
      have hr_le_cast : r ≤ G.b k.castSucc := hq ▸ G.mono hq_le_cast
      rw [min_eq_left (le_of_lt hgt), min_eq_left hr_le_cast, sub_self]
  simp_rw [hterm]
  rw [telescope_fin (fun i => min v (min r (G.b i))), G.b_last, G.b_zero]
  have hr1 : r ≤ 1 := by
    have : G.b q ≤ G.b (Fin.last G.m) := G.mono (Fin.le_last q)
    rw [hq, G.b_last] at this
    exact this
  have hr0 : 0 ≤ r := by
    have : G.b 0 ≤ G.b q := G.mono (Fin.zero_le q)
    rw [G.b_zero, hq] at this
    exact this
  rw [min_eq_left hr1, min_eq_right hr0, min_eq_right hv0, sub_zero]

private lemma one_coord_hinge_alignment {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : FinProb α) (w : ι → ℚ) (t : ℚ)
    (A : ι → α → Prop) [∀ j, DecidablePred (A j)]
    (r : ι → ℚ) (G : UnitGrid)
    (hw : ∀ j, 0 ≤ w j)
    (hprob : ∀ j, μ.prob (A j) ≤ r j)
    (hcov : ∀ j, G.covers (r j)) :
    μ.exp (fun x => hinge ((∑ j : ι, w j * indQ (A j x)) - t))
      ≤ ∑ k : Fin G.m, G.len k * hinge ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) := by
  let f : α → ℚ := fun x => (∑ j : ι, w j * indQ (A j x)) - t
  let E : α → Prop := fun x => 0 < f x
  let v : ℚ := μ.prob E
  have hv0 : 0 ≤ v := finprob_prob_nonneg μ E
  have hv1 : v ≤ 1 := finprob_prob_le_one μ E
  have hLHS : μ.exp (fun x => hinge (f x)) = ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x := by
    unfold FinProb.exp hinge
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ E (fun x => μ.pmf x * max 0 (f x))]
    have h1 : ∑ x ∈ Finset.univ.filter E, μ.pmf x * max 0 (f x) =
        ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hpos : 0 ≤ f x := le_of_lt (Finset.mem_filter.mp hx).2
      rw [max_eq_right hpos]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ E x), μ.pmf x * max 0 (f x) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hle : f x ≤ 0 := not_lt.mp (Finset.mem_filter.mp hx).2
      rw [max_eq_left hle, mul_zero]
    rw [h1, h2, add_zero]
  have hstep1 : ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x ≤
      (∑ j : ι, w j * min v (r j)) - t * v := by
    have hexpand : ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x =
        (∑ j : ι, w j * ∑ x ∈ Finset.univ.filter (fun x => E x ∧ A j x), μ.pmf x) - t * v := by
      have hsplit : ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x =
          (∑ x ∈ Finset.univ.filter E, ∑ j : ι, μ.pmf x * (w j * indQ (A j x))) -
          ∑ x ∈ Finset.univ.filter E, μ.pmf x * t := by
        simp only [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hswap : (∑ x ∈ Finset.univ.filter E, ∑ j : ι, μ.pmf x * (w j * indQ (A j x))) =
          ∑ j : ι, w j * ∑ x ∈ Finset.univ.filter (fun x => E x ∧ A j x), μ.pmf x := by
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
    refine sub_le_sub_right (Finset.sum_le_sum (fun j _ => ?_)) (t * v)
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    rw [le_min_iff]
    refine ⟨?_, ?_⟩
    · exact finprob_prob_mono μ (fun x => E x ∧ A j x) E (fun _ h => h.1)
    · exact (finprob_prob_mono μ (fun x => E x ∧ A j x) (A j) (fun _ h => h.2)).trans (hprob j)
  have hv_tel : ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) = v := by
    rw [telescope_fin (fun i => min v (G.b i)), G.b_last, G.b_zero,
      min_eq_left hv1, min_eq_right hv0, sub_zero]
  have hstep2 : (∑ j : ι, w j * min v (r j)) - t * v ≤
      ∑ k : Fin G.m, G.len k * hinge ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) := by
    have hrew : (∑ j : ι, w j * min v (r j)) - t * v =
        ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) *
          ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) := by
      have h1 : ∀ j : ι, w j * min v (r j) =
          ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) *
            (w j * indQ (G.b k.succ ≤ r j)) := by
        intro j
        rw [← unitGrid_min_sum G hv0 (hcov j), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : t * v = ∑ k : Fin G.m, (min v (G.b k.succ) - min v (G.b k.castSucc)) * t := by
        rw [← Finset.sum_mul, hv_tel, mul_comm]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum, ← mul_sub])
    rw [hrew]
    refine Finset.sum_le_sum ?_
    intro k _
    have hlen := unitGrid_interval_le_len G v k
    unfold hinge
    calc (min v (G.b k.succ) - min v (G.b k.castSucc)) *
            ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t)
        ≤ (min v (G.b k.succ) - min v (G.b k.castSucc)) *
            max 0 ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) hlen.1
      _ ≤ G.len k * max 0 ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t) :=
          mul_le_mul_of_nonneg_right hlen.2 (le_max_left 0 _)
  rw [hLHS]
  exact hstep1.trans hstep2

private lemma distortionWeight_le_cap {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : α) :
    distortionWeight μ B δ x ≤ 1 / (1 - δ) := by
  have h1d : 0 < 1 - δ := by linarith
  unfold distortionWeight
  dsimp only
  split_ifs with h1 _ _
  · positivity
  · have h1a : 0 < 1 - μ.prob B := by linarith
    have hden : 1 - δ ≤ 1 - μ.prob B := by linarith
    exact one_div_le_one_div_of_le h1d hden
  · have ha : 0 < μ.prob B := by linarith
    have hsub : μ.prob B - δ ≤ μ.prob B := by linarith
    rw [div_le_div_iff₀ (mul_pos ha h1d) h1d]
    nlinarith
  · exact le_refl _

private lemma distortProb_prob_B {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (distortProb μ B δ hδ0 hδ1).prob B = hinge (μ.prob B - δ) / (1 - δ) := by
  change ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x =
      max 0 (μ.prob B - δ) / (1 - δ)
  by_cases hle : μ.prob B ≤ δ
  · have h0 : μ.prob B - δ ≤ 0 := by linarith
    rw [max_eq_left h0, zero_div]
    refine Finset.sum_eq_zero ?_
    intro x hx
    have hBx : B x := (Finset.mem_filter.mp hx).2
    simp [distortionWeight, hle, hBx]
  · have hgt : δ < μ.prob B := lt_of_not_ge hle
    have hpos : 0 ≤ μ.prob B - δ := by linarith
    have ha : μ.prob B ≠ 0 := by linarith
    have h1d : 1 - δ ≠ 0 := by linarith
    rw [max_eq_right hpos]
    have hrew : ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x =
        ∑ x ∈ Finset.univ.filter B,
          ((μ.prob B - δ) / (μ.prob B * (1 - δ))) * μ.pmf x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hBx : B x := (Finset.mem_filter.mp hx).2
      simp [distortionWeight, hle, hBx]
    rw [hrew, ← Finset.mul_sum]
    change ((μ.prob B - δ) / (μ.prob B * (1 - δ))) * μ.prob B = _
    field_simp [ha, h1d]

private lemma distortProb_prob_le_cap {α : Type*} [Fintype α] (μ : FinProb α)
    (B C : α → Prop) [DecidablePred B] [DecidablePred C]
    (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (distortProb μ B δ hδ0 hδ1).prob C ≤ min 1 ((1 / (1 - δ)) * μ.prob C) := by
  rw [le_min_iff]
  refine ⟨finprob_prob_le_one _ _, ?_⟩
  unfold FinProb.prob distortProb
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro x _
  exact mul_le_mul_of_nonneg_right (distortionWeight_le_cap μ B δ hδ0 hδ1 x) (μ.nonneg x)

/-- Direct backward-induction multi-coordinate convex alignment for `seqDistProb`:
    zero `Fin.snoc` / dependent casts thanks to `extPrefixEquiv`. -/
private lemma seqDistProb_convex_alignment {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) (hq : ∀ k, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace P H S) :
    ∀ (k : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℚ) (t : ℚ)
      (A : ∀ i : Fin k, ι → Fin (StageMod qAt eAt i.val) → Prop)
      [∀ i c, DecidablePred (A i c)]
      (r : Fin k → ι → ℚ) (G : Fin k → UnitGrid),
      (∀ c, 0 ≤ w c) →
      (∀ i c, (G i).covers (r i c)) →
      (∀ (i : Fin k) (c : ι) (y_pre : ExtPrefix qAt eAt i.val),
        (distortProb (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hq i.val) (eAt i.val)))
          (StageHit P H qAt eAt m S x i.val y_pre) (δ i.val) (hδ i.val).1 (hδ i.val).2).prob
          (A i c) ≤ r i c) →
      (seqDistProb P H qAt eAt m S hq δ hδ x k).exp
        (fun y => hinge ((∑ c : ι, w c * ∏ i : Fin k, indQ (A i c (y i))) - t))
        ≤ ∑ u : (∀ i : Fin k, Fin (G i).m),
            gridProdWeight G u *
              hinge ((∑ c : ι, w c * ∏ i : Fin k, indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
  intro k
  induction k with
  | zero =>
    intro ι _ w t A _ r G _ _ _
    unfold FinProb.exp gridProdWeight seqDistProb pointProbExtPrefix
    dsimp only
    let y0 : ExtPrefix qAt eAt 0 := fun i => Fin.elim0 i
    let u0 : (∀ i : Fin 0, Fin (G i).m) := fun i => Fin.elim0 i
    have hy : (Finset.univ : Finset (ExtPrefix qAt eAt 0)) = {y0} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim y y0
    have hu : (Finset.univ : Finset (∀ i : Fin 0, Fin (G i).m)) = {u0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim u u0
    rw [hy, hu, Finset.sum_singleton, Finset.sum_singleton]
    simp
  | succ k ih =>
    intro ι _ w t A _ r G hw hcov hcap
    let A' : ∀ i : Fin k, ι → Fin (StageMod qAt eAt i.val) → Prop := fun i => A i.castSucc
    let r' : Fin k → ι → ℚ := fun i => r i.castSucc
    let G' : Fin k → UnitGrid := fun i => G i.castSucc
    let cond_k : ExtPrefix qAt eAt k → FinProb (Fin (StageMod qAt eAt k)) :=
      fun y_pre => distortProb
        (unifFinProb (StageMod qAt eAt k) (pow_pos (hq k) (eAt k)))
        (StageHit P H qAt eAt m S x k y_pre) (δ k) (hδ k).1 (hδ k).2
    let μ_k := seqDistProb P H qAt eAt m S hq δ hδ x k
    have hsplit :
        (seqDistProb P H qAt eAt m S hq δ hδ x (k + 1)).exp
          (fun y => hinge ((∑ c : ι, w c * ∏ i : Fin (k + 1), indQ (A i c (y i))) - t))
        = ∑ y_pre : ExtPrefix qAt eAt k,
            μ_k.pmf y_pre *
              (cond_k y_pre).exp (fun z =>
                hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                  indQ (A (Fin.last k) c z)) - t)) := by
      change (extendExtPrefixProb μ_k cond_k).exp _ = _
      unfold FinProb.exp extendExtPrefixProb
      dsimp only
      rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt k) _
        (fun p => μ_k.pmf p.1 * (cond_k p.1).pmf p.2 *
          hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (p.1 i))) *
            indQ (A (Fin.last k) c p.2)) - t))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro y_pre _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => by ring)
      · intro y
        dsimp only [extPrefixEquiv, extInit, extLast, A']
        refine congrArg (fun s => μ_k.pmf (fun j => y j.castSucc) *
            (cond_k (fun j => y j.castSucc)).pmf (y (Fin.last k)) * hinge (s - t)) ?_
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [Fin.prod_univ_castSucc, mul_assoc]
        rfl
    have hstep1 :
        ∑ y_pre : ExtPrefix qAt eAt k,
          (seqDistProb P H qAt eAt m S hq δ hδ x k).pmf y_pre *
            (cond_k y_pre).exp (fun z =>
              hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                indQ (A (Fin.last k) c z)) - t))
        ≤ ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
            (seqDistProb P H qAt eAt m S hq δ hδ x k).exp (fun y_pre =>
              hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                ∏ i : Fin k, indQ (A' i c (y_pre i))) - t)) := by
      have h1 : ∀ y_pre : ExtPrefix qAt eAt k,
          (cond_k y_pre).exp (fun z =>
            hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
              indQ (A (Fin.last k) c z)) - t))
          ≤ ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
              hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) - t) := by
        intro y_pre
        refine one_coord_hinge_alignment (cond_k y_pre) _ t (A (Fin.last k))
          (r (Fin.last k)) (G (Fin.last k)) ?_ ?_ (hcov (Fin.last k))
        · intro c
          exact mul_nonneg (hw c) (Finset.prod_nonneg (fun i _ => indQ_nonneg _))
        · intro c
          exact hcap (Fin.last k) c y_pre
      calc ∑ y_pre : ExtPrefix qAt eAt k,
              (seqDistProb P H qAt eAt m S hq δ hδ x k).pmf y_pre *
                (cond_k y_pre).exp (fun z =>
                  hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                    indQ (A (Fin.last k) c z)) - t))
          ≤ ∑ y_pre : ExtPrefix qAt eAt k,
              (seqDistProb P H qAt eAt m S hq δ hδ x k).pmf y_pre *
                ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
                  hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                    indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) - t) := by
            refine Finset.sum_le_sum (fun y_pre _ =>
              mul_le_mul_of_nonneg_left (h1 y_pre) ((seqDistProb _ _ _ _ _ _ _ _ _ _ _).nonneg y_pre))
        _ = ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
              (seqDistProb P H qAt eAt m S hq δ hδ x k).exp (fun y_pre =>
                hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                  ∏ i : Fin k, indQ (A' i c (y_pre i))) - t)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold FinProb.exp
            refine Finset.sum_congr rfl ?_
            intro u_k _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro y_pre _
            have hcomm : ∀ c : ι,
                (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                  indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c) =
                (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                  ∏ i : Fin k, indQ (A' i c (y_pre i)) := fun c => by ring
            simp_rw [hcomm]
            ring
    have hstep2 :
        ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
          (seqDistProb P H qAt eAt m S hq δ hδ x k).exp (fun y_pre =>
            hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
              ∏ i : Fin k, indQ (A' i c (y_pre i))) - t))
        ≤ ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
            ∑ u_pre : (∀ i : Fin k, Fin (G' i).m),
              gridProdWeight G' u_pre *
                hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                  ∏ i : Fin k, indQ ((G' i).b (u_pre i).succ ≤ r' i c)) - t) := by
      refine Finset.sum_le_sum ?_
      intro u_k _
      refine mul_le_mul_of_nonneg_left ?_ (unitGrid_len_nonneg _ u_k)
      exact ih (fun c => w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) t A' r' G'
        (fun c => mul_nonneg (hw c) (indQ_nonneg _))
        (fun i c => hcov i.castSucc c)
        (fun i c y_pre => hcap i.castSucc c y_pre)
    have hrecomb :
        ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
          ∑ u_pre : (∀ i : Fin k, Fin (G' i).m),
            gridProdWeight G' u_pre *
              hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                ∏ i : Fin k, indQ ((G' i).b (u_pre i).succ ≤ r' i c)) - t)
        = ∑ u : (∀ i : Fin (k + 1), Fin (G i).m),
            gridProdWeight G u *
              hinge ((∑ c : ι, w c * ∏ i : Fin (k + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
      let eGrid : (∀ i : Fin (k + 1), Fin (G i).m) ≃
          (∀ i : Fin k, Fin (G i.castSucc).m) × Fin (G (Fin.last k)).m :=
        { toFun := fun u => (fun i => u i.castSucc, u (Fin.last k))
          invFun := fun p => Fin.snoc (α := fun i => Fin (G i).m) p.1 p.2
          left_inv := fun u => Fin.snoc_init_self (α := fun i => Fin (G i).m) u
          right_inv := fun p => by
            apply Prod.ext
            · funext i; exact Fin.snoc_castSucc (α := fun i => Fin (G i).m) p.2 p.1 i
            · exact Fin.snoc_last (α := fun i => Fin (G i).m) p.2 p.1 }
      symm
      rw [Fintype.sum_equiv eGrid _
        (fun p => (G (Fin.last k)).len p.2 * (gridProdWeight G' p.1 *
          hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b p.2.succ ≤ r (Fin.last k) c)) *
            ∏ i : Fin k, indQ ((G' i).b (p.1 i).succ ≤ r' i c)) - t)))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u_k _ => by rw [Finset.mul_sum])
      · intro u
        change gridProdWeight G u *
            hinge ((∑ c : ι, w c * ∏ i : Fin (k + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t) =
          (G (Fin.last k)).len (u (Fin.last k)) *
            (gridProdWeight G' (fun i => u i.castSucc) *
              hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b (u (Fin.last k)).succ ≤ r (Fin.last k) c)) *
                ∏ i : Fin k, indQ ((G' i).b (u i.castSucc).succ ≤ r' i c)) - t))
        unfold gridProdWeight
        dsimp only [G', r']
        rw [Fin.prod_univ_castSucc]
        have hsum : (∑ c : ι, w c * ∏ i : Fin (k + 1), indQ ((G i).b (u i).succ ≤ r i c)) =
            ∑ c : ι, (w c * indQ ((G (Fin.last k)).b (u (Fin.last k)).succ ≤ r (Fin.last k) c)) *
              ∏ i : Fin k, indQ ((G i.castSucc).b (u i.castSucc).succ ≤ r i.castSucc c) := by
          refine Finset.sum_congr rfl ?_
          intro c _
          rw [Fin.prod_univ_castSucc]
          ring
        rw [hsum]
        ring
    rw [hsplit]
    exact (hstep1.trans hstep2).trans (le_of_eq hrecomb)

/-- Direct backward-induction multi-coordinate convex alignment for any product measure `finProbPi μ`. -/
private lemma finProbPi_convex_alignment :
    ∀ (n : ℕ) (α : Fin n → Type*) [∀ i, Fintype (α i)]
      (μ : ∀ i : Fin n, FinProb (α i)) {ι : Type*} [Fintype ι]
      (w : ι → ℚ) (t : ℚ)
      (A : ∀ i : Fin n, ι → α i → Prop) [∀ i c, DecidablePred (A i c)]
      (r : Fin n → ι → ℚ) (G : Fin n → UnitGrid),
      (∀ c, 0 ≤ w c) →
      (∀ i c, (G i).covers (r i c)) →
      (∀ i c, (μ i).prob (A i c) ≤ r i c) →
      (finProbPi μ).exp
        (fun x => hinge ((∑ c : ι, w c * ∏ i : Fin n, indQ (A i c (x i))) - t))
        ≤ ∑ u : (∀ i : Fin n, Fin (G i).m),
            gridProdWeight G u *
              hinge ((∑ c : ι, w c * ∏ i : Fin n, indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
  intro n
  induction n with
  | zero =>
    intro α _ μ ι _ w t A _ r G _ _ _
    unfold FinProb.exp finProbPi gridProdWeight
    dsimp only
    let x0 : (∀ i : Fin 0, α i) := fun i => Fin.elim0 i
    let u0 : (∀ i : Fin 0, Fin (G i).m) := fun i => Fin.elim0 i
    have hx : (Finset.univ : Finset (∀ i : Fin 0, α i)) = {x0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x x0
    have hu : (Finset.univ : Finset (∀ i : Fin 0, Fin (G i).m)) = {u0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim u u0
    rw [hx, hu, Finset.sum_singleton, Finset.sum_singleton]
    simp
  | succ n ih =>
    intro α _ μ ι _ w t A _ r G hw hcov hcap
    let α' : Fin n → Type _ := fun i => α i.castSucc
    let μ' : ∀ i : Fin n, FinProb (α' i) := fun i => μ i.castSucc
    let A' : ∀ i : Fin n, ι → α' i → Prop := fun i => A i.castSucc
    let r' : Fin n → ι → ℚ := fun i => r i.castSucc
    let G' : Fin n → UnitGrid := fun i => G i.castSucc
    let ePi : (∀ i : Fin (n + 1), α i) ≃ (∀ i : Fin n, α' i) × α (Fin.last n) :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => Fin.snoc_init_self x
        right_inv := fun p => by
          apply Prod.ext
          · funext i; exact Fin.snoc_castSucc p.2 p.1 i
          · exact Fin.snoc_last p.2 p.1 }
    have hsplit :
        (finProbPi μ).exp (fun x => hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ (A i c (x i))) - t))
        = ∑ x_pre : (∀ i : Fin n, α' i), (finProbPi μ').pmf x_pre *
            (μ (Fin.last n)).exp (fun z =>
              hinge ((∑ c : ι, (w c * ∏ i : Fin n, indQ (A' i c (x_pre i))) *
                indQ (A (Fin.last n) c z)) - t)) := by
      unfold FinProb.exp finProbPi
      dsimp only
      rw [Fintype.sum_equiv ePi _
        (fun p => (∏ i : Fin n, (μ' i).pmf (p.1 i)) * (μ (Fin.last n)).pmf p.2 *
          hinge ((∑ c : ι, (w c * ∏ i : Fin n, indQ (A' i c (p.1 i))) *
            indQ (A (Fin.last n) c p.2)) - t))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro x_pre _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => by ring)
      · intro x
        dsimp only [ePi, μ', A']
        rw [Fin.prod_univ_castSucc]
        refine congrArg (fun s => (∏ i : Fin n, (μ i.castSucc).pmf (x i.castSucc)) *
            (μ (Fin.last n)).pmf (x (Fin.last n)) * hinge (s - t)) ?_
        refine Finset.sum_congr rfl (fun c _ => by rw [Fin.prod_univ_castSucc, mul_assoc]; rfl)
    have hstep1 :
        ∑ x_pre : (∀ i : Fin n, α' i), (finProbPi μ').pmf x_pre *
          (μ (Fin.last n)).exp (fun z =>
            hinge ((∑ c : ι, (w c * ∏ i : Fin n, indQ (A' i c (x_pre i))) *
              indQ (A (Fin.last n) c z)) - t))
        ≤ ∑ u_n : Fin (G (Fin.last n)).m, (G (Fin.last n)).len u_n *
            (finProbPi μ').exp (fun x_pre =>
              hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) *
                ∏ i : Fin n, indQ (A' i c (x_pre i))) - t)) := by
      have h1 : ∀ x_pre : (∀ i : Fin n, α' i),
          (μ (Fin.last n)).exp (fun z =>
            hinge ((∑ c : ι, (w c * ∏ i : Fin n, indQ (A' i c (x_pre i))) *
              indQ (A (Fin.last n) c z)) - t))
          ≤ ∑ u_n : Fin (G (Fin.last n)).m, (G (Fin.last n)).len u_n *
              hinge ((∑ c : ι, (w c * ∏ i : Fin n, indQ (A' i c (x_pre i))) *
                indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) - t) := by
        intro x_pre
        exact one_coord_hinge_alignment (μ (Fin.last n)) _ t (A (Fin.last n))
          (r (Fin.last n)) (G (Fin.last n))
          (fun c => mul_nonneg (hw c) (Finset.prod_nonneg (fun i _ => indQ_nonneg _)))
          (hcap (Fin.last n)) (hcov (Fin.last n))
      calc _ ≤ ∑ x_pre : (∀ i : Fin n, α' i), (finProbPi μ').pmf x_pre *
              ∑ u_n : Fin (G (Fin.last n)).m, (G (Fin.last n)).len u_n *
                hinge ((∑ c : ι, (w c * ∏ i : Fin n, indQ (A' i c (x_pre i))) *
                  indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) - t) :=
            Finset.sum_le_sum (fun x_pre _ =>
              mul_le_mul_of_nonneg_left (h1 x_pre) ((finProbPi μ').nonneg x_pre))
        _ = _ := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold FinProb.exp
            refine Finset.sum_congr rfl ?_
            intro u_n _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro x_pre _
            have hcomm : ∀ c : ι,
                (w c * ∏ i : Fin n, indQ (A' i c (x_pre i))) *
                  indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c) =
                (w c * indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) *
                  ∏ i : Fin n, indQ (A' i c (x_pre i)) := fun c => by ring
            simp_rw [hcomm]
            ring
    have hstep2 :
        ∑ u_n : Fin (G (Fin.last n)).m, (G (Fin.last n)).len u_n *
          (finProbPi μ').exp (fun x_pre =>
            hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) *
              ∏ i : Fin n, indQ (A' i c (x_pre i))) - t))
        ≤ ∑ u_n : Fin (G (Fin.last n)).m, (G (Fin.last n)).len u_n *
            ∑ u_pre : (∀ i : Fin n, Fin (G' i).m),
              gridProdWeight G' u_pre *
                hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) *
                  ∏ i : Fin n, indQ ((G' i).b (u_pre i).succ ≤ r' i c)) - t) := by
      refine Finset.sum_le_sum ?_
      intro u_n _
      refine mul_le_mul_of_nonneg_left ?_ (unitGrid_len_nonneg _ u_n)
      exact ih α' μ' (fun c => w c * indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) t
        A' r' G' (fun c => mul_nonneg (hw c) (indQ_nonneg _))
        (fun i c => hcov i.castSucc c) (fun i c => hcap i.castSucc c)
    have hrecomb :
        ∑ u_n : Fin (G (Fin.last n)).m, (G (Fin.last n)).len u_n *
          ∑ u_pre : (∀ i : Fin n, Fin (G' i).m),
            gridProdWeight G' u_pre *
              hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b u_n.succ ≤ r (Fin.last n) c)) *
                ∏ i : Fin n, indQ ((G' i).b (u_pre i).succ ≤ r' i c)) - t)
        = ∑ u : (∀ i : Fin (n + 1), Fin (G i).m),
            gridProdWeight G u *
              hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
      let eGrid : (∀ i : Fin (n + 1), Fin (G i).m) ≃
          (∀ i : Fin n, Fin (G i.castSucc).m) × Fin (G (Fin.last n)).m :=
        { toFun := fun u => (fun i => u i.castSucc, u (Fin.last n))
          invFun := fun p => Fin.snoc (α := fun i => Fin (G i).m) p.1 p.2
          left_inv := fun u => Fin.snoc_init_self (α := fun i => Fin (G i).m) u
          right_inv := fun p => by
            apply Prod.ext
            · funext i; exact Fin.snoc_castSucc (α := fun i => Fin (G i).m) p.2 p.1 i
            · exact Fin.snoc_last (α := fun i => Fin (G i).m) p.2 p.1 }
      symm
      rw [Fintype.sum_equiv eGrid _
        (fun p => (G (Fin.last n)).len p.2 * (gridProdWeight G' p.1 *
          hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b p.2.succ ≤ r (Fin.last n) c)) *
            ∏ i : Fin n, indQ ((G' i).b (p.1 i).succ ≤ r' i c)) - t)))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u_n _ => by rw [Finset.mul_sum])
      · intro u
        change gridProdWeight G u *
            hinge ((∑ c : ι, w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)) - t) =
          (G (Fin.last n)).len (u (Fin.last n)) *
            (gridProdWeight G' (fun i => u i.castSucc) *
              hinge ((∑ c : ι, (w c * indQ ((G (Fin.last n)).b (u (Fin.last n)).succ ≤ r (Fin.last n) c)) *
                ∏ i : Fin n, indQ ((G' i).b (u i.castSucc).succ ≤ r' i c)) - t))
        unfold gridProdWeight
        dsimp only [G', r']
        rw [Fin.prod_univ_castSucc]
        have hsum : (∑ c : ι, w c * ∏ i : Fin (n + 1), indQ ((G i).b (u i).succ ≤ r i c)) =
            ∑ c : ι, (w c * indQ ((G (Fin.last n)).b (u (Fin.last n)).succ ≤ r (Fin.last n) c)) *
              ∏ i : Fin n, indQ ((G i.castSucc).b (u i.castSucc).succ ≤ r i.castSucc c) := by
          refine Finset.sum_congr rfl ?_
          intro c _
          rw [Fin.prod_univ_castSucc]
          ring
        rw [hsum]
        ring
    rw [hsplit]
    exact (hstep1.trans hstep2).trans (le_of_eq hrecomb)

-- ============================================================================
-- Section B: Clause 1 — `HeadSurvivorAndCanonDecompProp`
-- ============================================================================

private lemma card_fin_inClass_prime_pow (p h e : ℕ) (hp : 0 < p) (he : e ≤ h) (a : ℤ) :
    (Finset.univ.filter (fun u : Fin (p ^ h) => ((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a)).card
      = p ^ (h - e) := by
  have hpe_pos : 0 < p ^ e := pow_pos hp e
  have hpe_posZ : (0 : ℤ) < (p ^ e : ℕ) := by exact_mod_cast hpe_pos
  let rZ : ℤ := a % ((p ^ e : ℕ) : ℤ)
  have hrZ_nonneg : 0 ≤ rZ := Int.emod_nonneg a (ne_of_gt hpe_posZ)
  have hrZ_lt : rZ < ((p ^ e : ℕ) : ℤ) := Int.emod_lt_of_pos a hpe_posZ
  let r : ℕ := rZ.toNat
  have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nonneg
  have hr_lt : r < p ^ e := by omega
  have hiff : ∀ u : Fin (p ^ h),
      (((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a) ↔ u.val % p ^ e = r := by
    intro u
    have hmod_iff : (((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a) ↔
        (u.val : ℤ) % ((p ^ e : ℕ) : ℤ) = rZ := by
      rw [Int.dvd_iff_emod_eq_zero]
      constructor
      · intro h0
        have h1 : (u.val : ℤ) % (p ^ e : ℕ) = a % (p ^ e : ℕ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0
        exact h1
      · intro heq
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    rw [hmod_iff, ← hr_cast]
    have hnat : ((u.val % p ^ e : ℕ) : ℤ) = (u.val : ℤ) % ((p ^ e : ℕ) : ℤ) := by
      exact_mod_cast rfl
    rw [← hnat]
    exact Nat.cast_inj
  have hmul_pow : p ^ (h - e) * p ^ e = p ^ h := by
    rw [← pow_add, Nat.sub_add_cancel he]
  let f : Fin (p ^ (h - e)) → Fin (p ^ h) := fun q =>
    ⟨r + q.val * p ^ e, by
      have hq : q.val + 1 ≤ p ^ (h - e) := q.isLt
      calc r + q.val * p ^ e < p ^ e + q.val * p ^ e := Nat.add_lt_add_right hr_lt _
        _ = (q.val + 1) * p ^ e := by ring
        _ ≤ p ^ (h - e) * p ^ e := Nat.mul_le_mul_right _ hq
        _ = p ^ h := hmul_pow⟩
  have hfinj : Function.Injective f := by
    intro q1 q2 hq
    have hval : r + q1.val * p ^ e = r + q2.val * p ^ e := congrArg Fin.val hq
    have hmul : q1.val * p ^ e = q2.val * p ^ e := Nat.add_left_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpe_pos hmul)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun u : Fin (p ^ h) => ((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hiff]
    constructor
    · rintro ⟨q, rfl⟩
      dsimp only [f]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    · intro hmod
      have hdiv_lt : u.val / p ^ e < p ^ (h - e) := by
        rw [Nat.div_lt_iff_lt_mul hpe_pos, hmul_pow]
        exact u.isLt
      refine ⟨⟨u.val / p ^ e, hdiv_lt⟩, ?_⟩
      apply Fin.ext
      dsimp only [f]
      have hdm := Nat.mod_add_div u.val (p ^ e)
      rw [hmod] at hdm
      linarith
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma unifFinProb_inClass_prime_pow (p h e : ℕ) (hp : 0 < p) (he : e ≤ h) (a : ℤ) :
    (unifFinProb (p ^ h) (pow_pos hp h)).prob
      (fun u : Fin (p ^ h) => ((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a)
      = 1 / ((p : ℚ) ^ e) := by
  unfold FinProb.prob unifFinProb
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, card_fin_inClass_prime_pow p h e hp he a]
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpow : ((p ^ h : ℕ) : ℚ) = ((p ^ (h - e) : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) := by
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel he] : p ^ h = p ^ (h - e) * p ^ e)
  rw [hpow]
  push_cast
  field_simp [hpQ]

private lemma geom_sum_nat (p h : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (∑ e ∈ Finset.Icc 1 h, p ^ (h - e)) + 1 = p ^ h := by
  induction h with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
    have hscale : ∑ e ∈ Finset.Icc 1 n, p ^ (n + 1 - e) =
        p * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro e he
      have hen : e ≤ n := (Finset.mem_Icc.mp he).2
      have hsub : n + 1 - e = (n - e) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hscale]
    have h1 : (p - 1) * (1 + p * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + 1 =
        p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + p := by
      have hp1 : (p - 1) + 1 = p := by omega
      calc (p - 1) * (1 + p * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + 1
          = (p - 1) + p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + 1 := by ring
        _ = p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + ((p - 1) + 1) := by ring
        _ = p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + p := by rw [hp1]
    rw [h1]
    have h2 : p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + p =
        p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e) + 1) := by ring
    rw [h2, ih, pow_succ']

private lemma prime_odd_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hodd with ⟨k, rfl⟩
  omega

private lemma primeSurv_card_lower_bound (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (p h : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (p - 2) * p ^ h + 1 ≤ (p - 1) * (PrimeSurv p h S).card := by
  have hp3 : 3 ≤ p := prime_odd_ge_three hp hodd
  have hp_pos : 0 < p := by omega
  let S_p : Finset Row := S.filter (fun c => c.2 ∣ p ^ h)
  have hcov_kill : Finset.univ \ PrimeSurv p h S ⊆
      S_p.biUnion (fun c => Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ))) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, PrimeSurv, Finset.mem_filter,
      not_forall] at hu
    rcases hu with ⟨c, hcS, hdvd, hnot⟩
    have hin : InClass c (u.val : ℤ) := by tauto
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hdvd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hin⟩⟩
  have hkill_le : (Finset.univ \ PrimeSurv p h S).card ≤
      ∑ c ∈ S_p, (Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ))).card :=
    (Finset.card_le_card hcov_kill).trans Finset.card_biUnion_le
  have hmap_le : (∑ c ∈ S_p,
      (Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ))).card) ≤
      ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) := by
    let φ : Row → ℕ := fun c => c.2.factorization p
    have hmem : ∀ c ∈ S_p, φ c ∈ Finset.Icc 1 h ∧ c.2 = p ^ (φ c) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd⟩
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨e, heh, hceq⟩
      have hgt1 : 1 < c.2 := (hS.1 c hcS).1
      have he1 : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at hceq
        omega
      have hfac : φ c = e := by
        dsimp only [φ]
        rw [hceq, hp.factorization_pow, Finsupp.single_eq_same]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hfac, hceq]⟩
    have hinj : Set.InjOn φ S_p := by
      intro c1 hc1 c2 hc2 heq
      by_contra hne
      have h1 := (hmem c1 hc1).2
      have h2 := (hmem c2 hc2).2
      have hmod_ne := hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
      exact hmod_ne (by rw [h1, h2, heq])
    have hterm : ∀ c ∈ S_p,
        (Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ))).card =
          p ^ (h - φ c) := by
      intro c hc
      have hce := (hmem c hc).2
      have heh : φ c ≤ h := (Finset.mem_Icc.mp (hmem c hc).1).2
      have hfilt_eq : Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ)) =
          Finset.univ.filter (fun u : Fin (p ^ h) => ((p ^ (φ c) : ℕ) : ℤ) ∣ (u.val : ℤ) - c.1) := by
        ext u; simp [InClass, hce]
      rw [hfilt_eq]
      exact card_fin_inClass_prime_pow p h (φ c) hp_pos heh c.1
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_image (f := fun e => p ^ (h - e)) (g := φ) hinj]
    refine Finset.sum_le_sum_of_subset ?_
    intro e he
    rcases Finset.mem_image.mp he with ⟨c, hc, rfl⟩
    exact (hmem c hc).1
  have hsub_card : (Finset.univ \ PrimeSurv p h S).card = p ^ h - (PrimeSurv p h S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle_univ : (PrimeSurv p h S).card ≤ p ^ h := by
    calc (PrimeSurv p h S).card ≤ (Finset.univ : Finset (Fin (p ^ h))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = p ^ h := by simp
  have hkill : p ^ h - (PrimeSurv p h S).card ≤ ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) := by
    rw [← hsub_card]
    exact hkill_le.trans hmap_le
  have hgeom := geom_sum_nat p h (by omega)
  have hmul : (p - 1) * (p ^ h - (PrimeSurv p h S).card) ≤
      (p - 1) * ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) := Nat.mul_le_mul_left _ hkill
  have hdist : (p - 1) * (PrimeSurv p h S).card + (p - 1) * (p ^ h - (PrimeSurv p h S).card) =
      (p - 1) * p ^ h := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hle_univ]
  have hp_sub : (p - 1) * p ^ h = (p - 2) * p ^ h + p ^ h := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  omega

private lemma primeSurvProb_cylinder_le (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (p h : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hne : (PrimeSurv p h S).Nonempty) (e : ℕ) (he : e ≤ h) (r : ℤ) :
    (primeSurvProb p h S hne).prob (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
      ≤ if e = 0 then 1 else min 1 (headCap p / ((p : ℚ) ^ e)) := by
  by_cases he0 : e = 0
  · subst he0
    simp only [↓reduceIte]
    exact finprob_prob_le_one _ _
  · simp only [he0, ↓reduceIte, le_min_iff]
    refine ⟨finprob_prob_le_one _ _, ?_⟩
    have hp3 : 3 ≤ p := prime_odd_ge_three hp hodd
    have hp_pos : 0 < p := by omega
    have hlow := primeSurv_card_lower_bound S hS p h hp hodd
    have hcard_pos : 0 < (PrimeSurv p h S).card := hne.card_pos
    have hcard_posQ : (0 : ℚ) < (PrimeSurv p h S).card := by exact_mod_cast hcard_pos
    have hfilt_le :
        (Finset.univ.filter (fun u : {u : Fin (p ^ h) // u ∈ PrimeSurv p h S} =>
          ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ p ^ (h - e) := by
      rw [← card_fin_inClass_prime_pow p h e hp_pos he r]
      have hinj : Function.Injective (fun u : {u : Fin (p ^ h) // u ∈ PrimeSurv p h S} => u.1) :=
        Subtype.val_injective
      rw [← Finset.card_image_of_injective _ hinj]
      refine Finset.card_le_card ?_
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
    unfold FinProb.prob primeSurvProb headCap
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    have hlowQ : ((p : ℚ) - 2) * ((p : ℚ) ^ h) + 1 ≤
        ((p : ℚ) - 1) * ((PrimeSurv p h S).card : ℚ) := by
      have hp2 : 2 ≤ p := by omega
      have hp1 : 1 ≤ p := by omega
      have hcast : (((p - 2) * p ^ h + 1 : ℕ) : ℚ) ≤ (((p - 1) * (PrimeSurv p h S).card : ℕ) : ℚ) := by
        exact_mod_cast hlow
      push_cast [Nat.cast_sub hp2, Nat.cast_sub hp1] at hcast
      exact hcast
    have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (p ^ h) // u ∈ PrimeSurv p h S} =>
        ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (p : ℚ) ^ (h - e) := by
      exact_mod_cast hfilt_le
    have hpow_eq : (p : ℚ) ^ (h - e) * (p : ℚ) ^ e = (p : ℚ) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel he]
    have hp_sub2 : (0 : ℚ) < (p : ℚ) - 2 := by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      linarith
    have hpe_posQ : (0 : ℚ) < (p : ℚ) ^ e := by positivity
    calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv p h S).card : ℚ))
        ≤ ((p : ℚ) ^ (h - e)) * (1 / ((PrimeSurv p h S).card : ℚ)) :=
          mul_le_mul_of_nonneg_right hfiltQ (by positivity)
      _ = ((p : ℚ) ^ (h - e)) / ((PrimeSurv p h S).card : ℚ) := by ring
      _ ≤ (((p : ℚ) - 1) / ((p : ℚ) - 2)) / ((p : ℚ) ^ e) := by
          rw [div_div, div_le_div_iff₀ hcard_posQ (mul_pos hp_sub2 hpe_posQ)]
          have hmul : (p : ℚ) ^ (h - e) * (((p : ℚ) - 2) * (p : ℚ) ^ e) =
              ((p : ℚ) - 2) * (p : ℚ) ^ h := by
            rw [← hpow_eq]; ring
          rw [hmul]
          linarith

private lemma crtFibreMeasure_prob_coord {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty)
    (i0 : Fin n) (Q : {u : Fin ((P i0) ^ (H i0)) // u ∈ PrimeSurv (P i0) (H i0) S} → Prop)
    [DecidablePred Q] :
    (crtFibreMeasure P H S hne).prob (fun x => Q (x i0))
      = (primeSurvProb (P i0) (H i0) S (hne i0)).prob Q := by
  have heq_pi : crtFibreMeasure P H S hne =
      finProbPi (fun i => primeSurvProb (P i) (H i) S (hne i)) := by
    cases n <;> rfl
  rw [heq_pi]
  unfold FinProb.prob finProbPi
  dsimp only
  rw [Finset.sum_filter]
  have hrew : ∀ x : HeadSpace P H S,
      (if Q (x i0) then ∏ i : Fin n, (primeSurvProb (P i) (H i) S (hne i)).pmf (x i) else 0) =
      ∏ i : Fin n,
        if h : i = i0 then
          if Q (h ▸ x i) then (primeSurvProb (P i) (H i) S (hne i)).pmf (x i) else 0
        else (primeSurvProb (P i) (H i) S (hne i)).pmf (x i) := by
    intro x
    by_cases hQ : Q (x i0)
    · simp only [hQ, ↓reduceIte]
      refine Finset.prod_congr rfl ?_
      intro i _
      split_ifs with h1 h2
      · rfl
      · subst h1; exact (h2 hQ).elim
      · rfl
    · simp only [hQ, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [hQ]
  simp_rw [hrew]
  let g : ∀ i : Fin n, {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S} → ℚ :=
    fun i a =>
      if h : i = i0 then
        if Q (h ▸ a) then (primeSurvProb (P i) (H i) S (hne i)).pmf a else 0
      else (primeSurvProb (P i) (H i) S (hne i)).pmf a
  have hprod_sum :
      (∑ x : (∀ i : Fin n, {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S}),
        ∏ i : Fin n, g i (x i)) =
      ∏ i : Fin n, ∑ a : {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S}, g i a :=
    (Fintype.prod_sum g).symm
  change (∑ x : (∀ i : Fin n, {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S}),
      ∏ i : Fin n, g i (x i)) = _
  rw [hprod_sum]
  have hprod : ∀ i : Fin n,
      (∑ a : {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S}, g i a) =
      if i = i0 then (primeSurvProb (P i0) (H i0) S (hne i0)).prob Q else 1 := by
    intro i
    dsimp only [g]
    by_cases h : i = i0
    · subst h
      simp only [↓reduceDIte, ↓reduceIte, FinProb.prob, Finset.sum_filter]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      exact (primeSurvProb (P i) (H i) S (hne i)).sum_one
  simp_rw [hprod]
  rw [Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

private lemma geom_sum_rat_le (p : ℕ) (hp : 2 ≤ p) (k h : ℕ) (hk : 1 ≤ k) :
    ∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e)
      ≤ 1 / (((p : ℚ) - 1) * (p : ℚ) ^ (k - 1)) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hp_pos : (0 : ℚ) < p := by positivity
  by_cases hkh : h < k
  · have hemp : Finset.Icc k h = ∅ := Finset.Icc_eq_empty (not_le.mpr hkh)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hle : k ≤ h := not_lt.mp hkh
    have htel : ((p : ℚ) - 1) * ∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e) =
        1 / (p : ℚ) ^ (k - 1) - 1 / (p : ℚ) ^ h := by
      induction h, hle using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hk1 : (p : ℚ) ^ k = (p : ℚ) ^ (k - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hk1]
        have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
        field_simp [hp_ne]
      | succ n hkn ih =>
        have hsplit : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : n + 1 ∉ Finset.Icc k n := by
          simp only [Finset.mem_Icc, not_and_or, not_le]; right; omega
        rw [hsplit, Finset.sum_insert hnm, mul_add, ih (not_lt.mpr hkn)]
        have hp_ne : (p : ℚ) ≠ 0 := ne_of_gt hp_pos
        rw [pow_succ]
        field_simp [hp_ne]
        ring
    have hnonneg : (0 : ℚ) ≤ 1 / (p : ℚ) ^ h := by positivity
    rw [le_div_iff₀ (mul_pos hp1 (pow_pos hp_pos (k - 1)))]
    have h1 : (∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e)) *
        (((p : ℚ) - 1) * (p : ℚ) ^ (k - 1)) =
        (((p : ℚ) - 1) * ∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e)) * (p : ℚ) ^ (k - 1) := by
      ring
    rw [h1, htel]
    have h2 : (1 / (p : ℚ) ^ (k - 1) - 1 / (p : ℚ) ^ h) * (p : ℚ) ^ (k - 1) ≤
        (1 / (p : ℚ) ^ (k - 1)) * (p : ℚ) ^ (k - 1) := by
      refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hp_ne : (p : ℚ) ^ (k - 1) ≠ 0 := ne_of_gt (pow_pos hp_pos (k - 1))
    calc _ ≤ (1 / (p : ℚ) ^ (k - 1)) * (p : ℚ) ^ (k - 1) := h2
      _ = 1 := by field_simp [hp_ne]

private lemma mod9_cell_weights_from_S (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h : ℕ) (hh : 2 ≤ h) (r : Fin 5 → Fin 9) (hr_inj : Function.Injective r)
    (hmiss : ∀ c ∈ S, (c.2 = 3 ∨ c.2 = 9) → ∀ i : Fin 5, ¬ InClass c ((r i).val : ℤ)) :
    Mod9CellWeights (fun i =>
      (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ)
        / ((3 : ℚ) ^ h)) := by
  have h3pow : 3 ^ (h - 2) * 9 = 3 ^ h := by
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this, ← pow_add, Nat.sub_add_cancel hh]
  have hcell_all : ∀ i : Fin 5,
      (Finset.univ.filter (fun u : Fin (3 ^ h) => u.val % 9 = (r i).val)).card = 3 ^ (h - 2) := by
    intro i
    have hiff : ∀ u : Fin (3 ^ h),
        u.val % 9 = (r i).val ↔ ((3 ^ 2 : ℕ) : ℤ) ∣ (u.val : ℤ) - ((r i).val : ℤ) := by
      intro u
      have hr9 : (r i).val < 9 := (r i).isLt
      constructor
      · intro hm
        have : (9 : ℤ) ∣ (u.val : ℤ) - ((r i).val : ℤ) := by omega
        exact_mod_cast this
      · intro hd
        have : (9 : ℤ) ∣ (u.val : ℤ) - ((r i).val : ℤ) := by exact_mod_cast hd
        omega
    have hfilt_eq : Finset.univ.filter (fun u : Fin (3 ^ h) => u.val % 9 = (r i).val) =
        Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.val : ℤ) - ((r i).val : ℤ)) := by
      ext u; simp [hiff]
    rw [hfilt_eq]
    exact card_fin_inClass_prime_pow 3 h 2 (by decide) hh ((r i).val : ℤ)
  have hle_cell : ∀ i : Fin 5,
      ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card ≤ 3 ^ (h - 2) := by
    intro i
    rw [← hcell_all i]
    exact Finset.card_le_card (fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
  constructor
  · intro i
    have hq : (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ) ≤
        ((3 ^ (h - 2) : ℕ) : ℚ) := by exact_mod_cast hle_cell i
    have h3h_pos : (0 : ℚ) < (3 : ℚ) ^ h := by positivity
    rw [div_le_div_iff₀ h3h_pos (by norm_num)]
    have h3powQ : ((3 ^ (h - 2) : ℕ) : ℚ) * 9 = (3 : ℚ) ^ h := by exact_mod_cast h3pow
    linarith
  · -- Total removed elements across the 5 disjoint mod-9 cells are killed only by `3^e, e ≥ 3`.
    let cellAll : Fin 5 → Finset (Fin (3 ^ h)) :=
      fun i => Finset.univ.filter (fun u => u.val % 9 = (r i).val)
    let cellKilled : Fin 5 → Finset (Fin (3 ^ h)) :=
      fun i => cellAll i \ (PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) cellKilled := by
      intro i _ j _ hij
      change Disjoint (cellKilled i) (cellKilled j)
      rw [Finset.disjoint_left]
      intro u hui huj
      have hi := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hui).1).2
      have hj := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huj).1).2
      exact hij (hr_inj (Fin.ext (hi.symm.trans hj)))
    let S_hi : Finset Row := S.filter (fun c => c.2 ∣ 3 ^ h ∧ c.2 ≠ 3 ∧ c.2 ≠ 9)
    have hsub_hi : Finset.univ.biUnion cellKilled ⊆
        S_hi.biUnion (fun c => Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))) := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨i, _, hui⟩
      rcases Finset.mem_sdiff.mp hui with ⟨hu_all, hu_not⟩
      have hmod9 : u.val % 9 = (r i).val := (Finset.mem_filter.mp hu_all).2
      have hnot_surv : u ∉ PrimeSurv 3 h S := fun hs =>
        hu_not (Finset.mem_filter.mpr ⟨hs, hmod9⟩)
      simp only [PrimeSurv, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot_surv
      rcases hnot_surv with ⟨c, hcS, hdvd, hnot_in⟩
      have hin : InClass c (u.val : ℤ) := by tauto
      have hne3 : c.2 ≠ 3 := by
        intro hc3
        apply hmiss c hcS (Or.inl hc3) i
        unfold InClass at hin ⊢
        rw [hc3] at hin ⊢
        omega
      have hne9 : c.2 ≠ 9 := by
        intro hc9
        apply hmiss c hcS (Or.inr hc9) i
        unfold InClass at hin ⊢
        rw [hc9] at hin ⊢
        omega
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hdvd, hne3, hne9⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hin⟩⟩
    have hhi_bound : (Finset.univ.biUnion cellKilled).card ≤
        ∑ e ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - e) := by
      have h1 : (Finset.univ.biUnion cellKilled).card ≤
          ∑ c ∈ S_hi, (Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))).card :=
        (Finset.card_le_card hsub_hi).trans Finset.card_biUnion_le
      let φ : Row → ℕ := fun c => c.2.factorization 3 - 2
      have hmem : ∀ c ∈ S_hi, φ c ∈ Finset.Icc 1 (h - 2) ∧ c.2 = 3 ^ (φ c + 2) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd, hne3, hne9⟩
        rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd with ⟨e, heh, hceq⟩
        have hgt1 : 1 < c.2 := (hS.1 c hcS).1
        have he3 : 3 ≤ e := by
          by_contra hlt
          have hcases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · simp at hceq; omega
          · simp at hceq; exact hne3 hceq
          · norm_num at hceq; exact hne9 hceq
        have hfac : c.2.factorization 3 = e := by
          rw [hceq, (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same]
        refine ⟨Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩, ?_⟩
        dsimp only [φ]
        rw [hfac, Nat.sub_add_cancel (by omega : 2 ≤ e), hceq]
      have hinj : Set.InjOn φ S_hi := by
        intro c1 hc1 c2 hc2 heq
        by_contra hne
        have h1' := (hmem c1 hc1).2
        have h2' := (hmem c2 hc2).2
        exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
          (by rw [h1', h2', heq])
      have hterm : ∀ c ∈ S_hi,
          (Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))).card =
            3 ^ (h - 2 - φ c) := by
        intro c hc
        have hce := (hmem c hc).2
        have hle' : φ c + 2 ≤ h := by
          have := (Finset.mem_Icc.mp (hmem c hc).1).2; omega
        have hfilt_eq : Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ)) =
            Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ (φ c + 2) : ℕ) : ℤ) ∣ (u.val : ℤ) - c.1) := by
          ext u; simp [InClass, hce]
        rw [hfilt_eq, card_fin_inClass_prime_pow 3 h (φ c + 2) (by decide) hle' c.1]
        have hsub_eq : h - (φ c + 2) = h - 2 - φ c := by omega
        rw [hsub_eq]
      calc (Finset.univ.biUnion cellKilled).card
          ≤ ∑ c ∈ S_hi, 3 ^ (h - 2 - φ c) := by
            have hsc : ∑ c ∈ S_hi, (Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))).card =
                ∑ c ∈ S_hi, 3 ^ (h - 2 - φ c) := Finset.sum_congr rfl hterm
            rw [← hsc]; exact h1
        _ = ∑ k ∈ S_hi.image φ, 3 ^ (h - 2 - k) :=
            (Finset.sum_image (f := fun k => 3 ^ (h - 2 - k)) (g := φ)
              (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - k) :=
            Finset.sum_le_sum_of_subset (fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
    have hsum_killed : ∑ i : Fin 5, (3 ^ (h - 2) -
        ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card) ≤
        ∑ e ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - e) := by
      have hcard_eq : ∀ i : Fin 5,
          (cellKilled i).card = 3 ^ (h - 2) -
            ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card := by
        intro i
        have hsub : (PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val) ⊆ cellAll i :=
          fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
        rw [Finset.card_sdiff_of_subset hsub, hcell_all i]
      simp_rw [← hcard_eq]
      rw [← Finset.card_biUnion hdisj]
      exact hhi_bound
    have hgeom3 := geom_sum_nat 3 (h - 2) (by decide)
    have h2mul : 2 * ∑ i : Fin 5, (3 ^ (h - 2) -
        ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card) ≤ 3 ^ (h - 2) := by
      have hmul := Nat.mul_le_mul_left 2 hsum_killed
      omega
    have h2mulQ : 2 * ∑ i : Fin 5,
        (((3 ^ (h - 2) : ℕ) : ℚ) -
          (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ)) ≤
        ((3 ^ (h - 2) : ℕ) : ℚ) := by
      have hcast : ((2 * ∑ i : Fin 5, (3 ^ (h - 2) -
          ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card) : ℕ) : ℚ) ≤
          ((3 ^ (h - 2) : ℕ) : ℚ) := by exact_mod_cast h2mul
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hcast
      have hsub_cast : ∀ i : Fin 5,
          (((3 ^ (h - 2) - ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℕ) : ℚ)) =
          ((3 ^ (h - 2) : ℕ) : ℚ) -
            (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ) :=
        fun i => Nat.cast_sub (hle_cell i)
      simp_rw [hsub_cast] at hcast
      exact hcast
    have h3h_pos : (0 : ℚ) < (3 : ℚ) ^ h := by positivity
    have h3powQ : ((3 ^ (h - 2) : ℕ) : ℚ) * 9 = (3 : ℚ) ^ h := by exact_mod_cast h3pow
    have hrew : ∑ i : Fin 5, ((1 / 9 : ℚ) -
        (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ) / (3 : ℚ) ^ h) =
        (∑ i : Fin 5, (((3 ^ (h - 2) : ℕ) : ℚ) -
          (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ))) / (3 : ℚ) ^ h := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _
      have h19 : (1 / 9 : ℚ) = ((3 ^ (h - 2) : ℕ) : ℚ) / (3 : ℚ) ^ h := by
        rw [eq_div_iff (ne_of_gt h3h_pos)]; linarith
      rw [h19, sub_div]
    rw [hrew, div_le_iff₀ h3h_pos]
    linarith

private lemma prime_dvd_headMod_iff {n : ℕ} (P H : Fin n → ℕ) (hP : ValidHeadPrimes P)
    {p : ℕ} (hp : p.Prime) :
    p ∣ headMod P H ↔ ∃ i : Fin n, p = P i ∧ 1 ≤ H i := by
  unfold headMod
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, _, hdvd⟩
    have hp_eq : p = P i := (Nat.prime_dvd_prime_iff_eq hp (hP.1 i).1).mp (hp.dvd_of_dvd_pow hdvd)
    have hH1 : 1 ≤ H i := by
      by_contra h0
      have hH0 : H i = 0 := by omega
      rw [hH0, pow_zero] at hdvd
      exact hp.not_dvd_one hdvd
    exact ⟨i, hp_eq, hH1⟩
  · rintro ⟨i, rfl, hH1⟩
    exact ⟨i, Finset.mem_univ i, dvd_pow_self (P i) (by omega)⟩

private lemma factorization_headMod {n : ℕ} (P H : Fin n → ℕ) (hP : ValidHeadPrimes P) (i : Fin n) :
    (headMod P H).factorization (P i) = H i := by
  unfold headMod
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hP.1 j).1.ne_zero)]
  simp only [Finset.sum_apply']
  rw [Finset.sum_eq_single i]
  · rw [(hP.1 i).1.factorization_pow, Finsupp.single_eq_same]
  · intro j _ hji
    rw [(hP.1 j).1.factorization_pow, Finsupp.single_eq_of_ne (fun h => hji (hP.2 h).symm)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma factorization_extMod (qAt eAt : ℕ → ℕ) (m : ℕ)
    (hq_prime : ∀ j : Fin m, (qAt j.val).Prime)
    (hq_inj : ∀ i j : Fin m, i < j → qAt i.val < qAt j.val)
    (j0 : Fin m) :
    (extMod qAt eAt m).factorization (qAt j0.val) = eAt j0.val := by
  unfold extMod StageMod
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hq_prime j).ne_zero)]
  simp only [Finset.sum_apply']
  rw [Finset.sum_eq_single j0]
  · rw [(hq_prime j0).factorization_pow, Finsupp.single_eq_same]
  · intro j _ hne
    have hqne : qAt j.val ≠ qAt j0.val := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hq_inj j j0 hlt)
      · exact ne_of_gt (hq_inj j0 j hgt)
    rw [(hq_prime j).factorization_pow, Finsupp.single_eq_of_ne hqne.symm]
  · intro hj; exact (hj (Finset.mem_univ j0)).elim

private lemma exists_canon_stage_decomp {n : ℕ} (P : Fin n → ℕ) (S : Finset Row)
    (hP : ValidHeadPrimes P) (hS : DistinctOddModuliGtOne S) :
    ∃ (H : Fin n → ℕ) (m : ℕ) (qAt eAt : ℕ → ℕ),
      ValidStageDecomp P H qAt eAt m S ∧
      (3 ∈ Set.range P → 5 ∈ Set.range P → ∀ j : Fin m, 7 ≤ qAt j.val) := by
  classical
  let H : Fin n → ℕ := fun i => S.sup (fun c => c.2.factorization (P i))
  let extSet : Finset ℕ := (S.biUnion (fun c => c.2.primeFactors)).filter (fun q => q ∉ Set.range P)
  let extList : List ℕ := extSet.sort (· ≤ ·)
  let m : ℕ := extList.length
  let qAt : ℕ → ℕ := fun k => if hk : k < m then extList.get ⟨k, hk⟩ else 1
  let eAt : ℕ → ℕ := fun k => if hk : k < m then S.sup (fun c => c.2.factorization (extList.get ⟨k, hk⟩)) else 1
  have hq_mem : ∀ j : Fin m, qAt j.val ∈ extSet := by
    intro j
    have : qAt j.val = extList.get j := by simp [qAt, j.isLt]
    rw [this]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem extList j)
  have hq_props : ∀ j : Fin m,
      (qAt j.val).Prime ∧ Odd (qAt j.val) ∧ 1 ≤ eAt j.val ∧ qAt j.val ∉ Set.range P := by
    intro j
    have hmem := hq_mem j
    rcases Finset.mem_filter.mp hmem with ⟨hbi, hnotP⟩
    rcases Finset.mem_biUnion.mp hbi with ⟨c, hcS, hpf⟩
    have hprime : (qAt j.val).Prime := Nat.prime_of_mem_primeFactors hpf
    have hdvd : qAt j.val ∣ c.2 := Nat.dvd_of_mem_primeFactors hpf
    have hodd : Odd (qAt j.val) := Odd.of_dvd_nat (hS.1 c hcS).2 hdvd
    have he1 : 1 ≤ eAt j.val := by
      have hpos : 0 < c.2.factorization (qAt j.val) :=
        hprime.factorization_pos_of_dvd (by have := (hS.1 c hcS).1; omega) hdvd
      have hle : c.2.factorization (qAt j.val) ≤ eAt j.val := by
        have hqeq : qAt j.val = extList.get j := by simp [qAt, j.isLt]
        have heeq : eAt j.val = S.sup (fun c => c.2.factorization (extList.get j)) := by
          simp [eAt, j.isLt]
        rw [heeq, hqeq]
        exact Finset.le_sup (f := fun c => c.2.factorization (extList.get j)) hcS
      omega
    exact ⟨hprime, hodd, he1, hnotP⟩
  have hq_strict : ∀ i j : Fin m, i < j → qAt i.val < qAt j.val := by
    intro i j hij
    have hsorted : extList.Pairwise (· ≤ ·) := Finset.pairwise_sort extSet (· ≤ ·)
    have hnodup : extList.Nodup := Finset.sort_nodup extSet (· ≤ ·)
    have hle := List.pairwise_iff_get.mp hsorted i j hij
    have hne := List.pairwise_iff_get.mp hnodup i j hij
    have hlt : extList.get i < extList.get j := lt_of_le_of_ne hle hne
    simpa [qAt, i.isLt, j.isLt] using hlt
  have hq_pos : ∀ k : ℕ, 0 < qAt k := by
    intro k
    by_cases hk : k < m
    · exact (hq_props ⟨k, hk⟩).1.pos
    · simp [qAt, hk]
  have hdvd_all : ∀ c ∈ S, c.2 ∣ headMod P H * extMod qAt eAt m := by
    intro c hcS
    have hc_ne : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hhm_ne : headMod P H ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hP.1 i).1.ne_zero)
    have hem_ne : extMod qAt eAt m ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hq_props j).1.ne_zero)
    rw [← Nat.factorization_le_iff_dvd hc_ne (mul_ne_zero hhm_ne hem_ne)]
    intro p
    rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply]
    by_cases hpf : p ∈ c.2.primeFactors
    · by_cases hpP : p ∈ Set.range P
      · rcases hpP with ⟨i, rfl⟩
        have hle : c.2.factorization (P i) ≤ H i :=
          Finset.le_sup (f := fun c => c.2.factorization (P i)) hcS
        rw [factorization_headMod P H hP i]
        omega
      · have hp_ext : p ∈ extSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, hcS, hpf⟩, hpP⟩
        have hp_list : p ∈ extList := (Finset.mem_sort (· ≤ ·)).mpr hp_ext
        rcases List.mem_iff_get.mp hp_list with ⟨j, hj⟩
        have hjlt : j.val < m := j.isLt
        have hqeq : qAt j.val = p := by
          dsimp only [qAt]
          simp only [hjlt, ↓reduceDIte]
          exact hj
        have hle : c.2.factorization p ≤ eAt j.val := by
          have heeq : eAt j.val = S.sup (fun c => c.2.factorization (extList.get j)) := by
            dsimp only [eAt]
            simp only [hjlt, ↓reduceDIte]
          rw [heeq, hj]
          exact Finset.le_sup (f := fun c => c.2.factorization p) hcS
        rw [← hqeq, factorization_extMod qAt eAt m (fun k => (hq_props k).1) hq_strict j]
        rw [hqeq]
        omega
    · have h0 : c.2.factorization p = 0 := by
        by_contra hne0
        exact hpf (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (by
              have hm : p ∈ c.2.factorization.support := Finsupp.mem_support_iff.mpr hne0
              rw [Nat.support_factorization] at hm
              exact hm),
           Nat.dvd_of_factorization_pos hne0, hc_ne⟩)
      rw [h0]
      exact Nat.zero_le _
  refine ⟨H, m, qAt, eAt, ⟨hP, hq_pos, hq_props, hq_strict, hdvd_all⟩, ?_⟩
  intro h3 h5 j
  have hp := (hq_props j).1
  have hodd := (hq_props j).2.1
  have hnotP := (hq_props j).2.2.2
  have hge3 : 3 ≤ qAt j.val := prime_odd_ge_three hp hodd
  have hne3 : qAt j.val ≠ 3 := fun h => hnotP (h ▸ h3)
  have hne5 : qAt j.val ≠ 5 := fun h => hnotP (h ▸ h5)
  rcases hodd with ⟨k, hk⟩
  omega

private theorem clause1_head_survivor_and_canon_decomp : HeadSurvivorAndCanonDecompProp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS p h hp hodd
    have hlow := primeSurv_card_lower_bound S hS p h hp hodd
    have hp3 : 3 ≤ p := prime_odd_ge_three hp hodd
    have hcard_pos : 0 < (PrimeSurv p h S).card := by
      have : 0 < (p - 2) * p ^ h + 1 := Nat.succ_pos _
      have : 0 < (p - 1) * (PrimeSurv p h S).card := lt_of_lt_of_le this hlow
      exact Nat.pos_of_mul_pos_left this
    refine ⟨hlow, Finset.card_pos.mp hcard_pos, ?_⟩
    have hlowQ : ((p : ℚ) - 2) * ((p : ℚ) ^ h) + 1 ≤
        ((p : ℚ) - 1) * ((PrimeSurv p h S).card : ℚ) := by
      have hp2 : 2 ≤ p := by omega
      have hp1 : 1 ≤ p := by omega
      have hcast : (((p - 2) * p ^ h + 1 : ℕ) : ℚ) ≤ (((p - 1) * (PrimeSurv p h S).card : ℕ) : ℚ) := by
        exact_mod_cast hlow
      push_cast [Nat.cast_sub hp2, Nat.cast_sub hp1] at hcast
      exact hcast
    have hp_sub1 : (0 : ℚ) < (p : ℚ) - 1 := by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
      linarith
    have hph_pos : (0 : ℚ) < (p : ℚ) ^ h := by positivity
    rw [div_lt_div_iff₀ hp_sub1 hph_pos]
    linarith
  · intro n P H S hne hP hS i e he r
    rw [crtFibreMeasure_prob_coord P H S hne i (fun u => (((P i) ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)]
    exact primeSurvProb_cylinder_le S hS (P i) (H i) (hP.1 i).1 (hP.1 i).2 (hne i) e he r
  · intro S hS p h hp hp5 hne a
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have hterm : ∀ e ∈ Finset.Icc 1 h,
        (primeSurvProb p h S hne).prob (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e) ≤
          headCap p * (1 / ((p : ℚ) ^ e)) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have heh : e ≤ h := (Finset.mem_Icc.mp he).2
      have hle := primeSurvProb_cylinder_le S hS p h hp hodd hne e heh (a e)
      have hene : e ≠ 0 := by omega
      simp only [hene, ↓reduceIte] at hle
      calc (primeSurvProb p h S hne).prob (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e)
          ≤ min 1 (headCap p / (p : ℚ) ^ e) := hle
        _ ≤ headCap p / (p : ℚ) ^ e := min_le_right _ _
        _ = headCap p * (1 / (p : ℚ) ^ e) := by ring
    calc ∑ e ∈ Finset.Icc 1 h,
            (primeSurvProb p h S hne).prob (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e)
        ≤ ∑ e ∈ Finset.Icc 1 h, headCap p * (1 / ((p : ℚ) ^ e)) := Finset.sum_le_sum hterm
      _ = headCap p * ∑ e ∈ Finset.Icc 1 h, (1 : ℚ) / ((p : ℚ) ^ e) := by rw [← Finset.mul_sum]
      _ ≤ headCap p * (1 / (((p : ℚ) - 1) * (p : ℚ) ^ (1 - 1))) := by
          have hcap0 : 0 ≤ headCap p := by
            unfold headCap
            have hp5Q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
            exact div_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left (geom_sum_rat_le p (by omega) 1 h le_rfl) hcap0
      _ = headBudget p := by
          unfold headCap headBudget
          have hp5Q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
          have hp_sub1 : ((p : ℚ) - 1) ≠ 0 := by linarith
          have hp_sub2 : ((p : ℚ) - 2) ≠ 0 := by linarith
          simp only [Nat.sub_self, pow_zero, mul_one]
          field_simp [hp_sub1, hp_sub2]
  · intro S hS h hh hne a
    have hp5 : Nat.Prime 5 := by norm_num
    have hodd5 : Odd 5 := ⟨2, by norm_num⟩
    constructor
    · have hle := primeSurvProb_cylinder_le S hS 5 h hp5 hodd5 hne 1 hh (a 1)
      simp only [Nat.one_ne_zero, ↓reduceIte, pow_one, headCap, Nat.cast_ofNat] at hle
      have hcap : (((5 : ℚ) - 1) / ((5 : ℚ) - 2)) / 5 = 4 / 15 := by norm_num
      rw [hcap] at hle
      exact hle.trans (min_le_right _ _)
    · have hterm : ∀ e ∈ Finset.Icc 2 h,
          (primeSurvProb 5 h S hne).prob (fun u => ((5 ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e) ≤
            (4 / 3 : ℚ) * (1 / ((5 : ℚ) ^ e)) := by
        intro e he
        have he2 : 2 ≤ e := (Finset.mem_Icc.mp he).1
        have heh : e ≤ h := (Finset.mem_Icc.mp he).2
        have hle := primeSurvProb_cylinder_le S hS 5 h hp5 hodd5 hne e heh (a e)
        have hene : e ≠ 0 := by omega
        simp only [hene, ↓reduceIte] at hle
        have hcap5 : headCap 5 = 4 / 3 := by unfold headCap; norm_num
        rw [hcap5] at hle
        calc (primeSurvProb 5 h S hne).prob (fun u => ((5 ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e)
            ≤ min 1 ((4 / 3 : ℚ) / (5 : ℚ) ^ e) := hle
          _ ≤ (4 / 3 : ℚ) / (5 : ℚ) ^ e := min_le_right _ _
          _ = (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ e) := by ring
      calc ∑ e ∈ Finset.Icc 2 h,
              (primeSurvProb 5 h S hne).prob (fun u => ((5 ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e)
          ≤ ∑ e ∈ Finset.Icc 2 h, (4 / 3 : ℚ) * (1 / ((5 : ℚ) ^ e)) := Finset.sum_le_sum hterm
        _ = (4 / 3 : ℚ) * ∑ e ∈ Finset.Icc 2 h, (1 : ℚ) / ((5 : ℚ) ^ e) := by rw [← Finset.mul_sum]
        _ ≤ (4 / 3 : ℚ) * (1 / (((5 : ℚ) - 1) * (5 : ℚ) ^ (2 - 1))) :=
            mul_le_mul_of_nonneg_left (geom_sum_rat_le 5 (by decide) 2 h (by decide)) (by norm_num)
        _ = 1 / 15 := by norm_num
  · exact mod9_cell_weights_from_S
  · exact fun P S hP hS => exists_canon_stage_decomp P S hP hS

-- ============================================================================
-- Section C: Clause 2 — `SeqDistMeasureAndMasterCoveringProp`
-- ============================================================================

private lemma seqDistProb_marginal {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) (hq : ∀ k, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace P H S)
    {k r : ℕ} (hkr : k ≤ r) (f : ExtPrefix qAt eAt k → ℚ) :
    (seqDistProb P H qAt eAt m S hq δ hδ x r).exp (fun y => f (extTrunc k hkr y))
      = (seqDistProb P H qAt eAt m S hq δ hδ x k).exp f := by
  induction r, hkr using Nat.le_induction with
  | base =>
    unfold FinProb.exp
    refine Finset.sum_congr rfl (fun y _ => rfl)
  | succ r hkr ih =>
    let μ_r := seqDistProb P H qAt eAt m S hq δ hδ x r
    let cond_r := fun y_pre => distortProb
      (unifFinProb (StageMod qAt eAt r) (pow_pos (hq r) (eAt r)))
      (StageHit P H qAt eAt m S x r y_pre) (δ r) (hδ r).1 (hδ r).2
    have hstep : (extendExtPrefixProb μ_r cond_r).exp
        (fun y => f (extTrunc k (Nat.le_succ_of_le hkr) y)) =
        μ_r.exp (fun y_pre => f (extTrunc k hkr y_pre)) := by
      unfold FinProb.exp extendExtPrefixProb
      dsimp only
      rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt r) _
        (fun p => μ_r.pmf p.1 * (cond_r p.1).pmf p.2 * f (extTrunc k hkr p.1))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro y_pre _
        have hrew : ∀ z : Fin (StageMod qAt eAt r),
            μ_r.pmf y_pre * (cond_r y_pre).pmf z * f (extTrunc k hkr y_pre) =
            (μ_r.pmf y_pre * f (extTrunc k hkr y_pre)) * (cond_r y_pre).pmf z := fun z => by ring
        simp_rw [hrew, ← Finset.mul_sum, (cond_r y_pre).sum_one, mul_one]
      · intro y; rfl
    exact hstep.trans ih

private lemma seqDistProb_extMatchesDiv_le {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp P H qAt eAt m S)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace P H S) :
    ∀ (k : ℕ) (_hk : k ≤ m) (d : ℕ) (_hd0 : 0 < d) (_hdd : d ∣ extMod qAt eAt k) (a : ℤ),
      (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x k).prob (ExtMatchesDiv qAt eAt d a)
        ≤ ∏ i : Fin k, stageCap qAt δ i.val (d.factorization (qAt i.val)) := by
  intro k
  induction k with
  | zero =>
    intro _ d _ _ a
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact finprob_prob_le_one _ _
  | succ k ih =>
    intro hkm d hd0 hdd a
    have hk_lt : k < m := hkm
    have hk_le : k ≤ m := Nat.le_of_lt hk_lt
    have hq_prime_k : (qAt k).Prime := (hvd.2.2.1 ⟨k, hk_lt⟩).1
    have hq_pos_k : 0 < qAt k := hvd.2.1 k
    have he_le : d.factorization (qAt k) ≤ eAt k := by
      have hem_ne : extMod qAt eAt (k + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hvd.2.1 j.val).ne')
      have hfac_le := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hd0) hem_ne).mpr hdd (qAt k)
      have hfac_em : (extMod qAt eAt (k + 1)).factorization (qAt k) = eAt k :=
        factorization_extMod qAt eAt (k + 1)
          (fun j => (hvd.2.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩).1)
          (fun i j hij => hvd.2.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ hij)
          (Fin.last k)
      rw [hfac_em] at hfac_le
      exact hfac_le
    -- Split `d = d_pre * (qAt k)^(v_k(d))` with `d_pre ∣ extMod qAt eAt k`
    let e_k := d.factorization (qAt k)
    let d_pre := d / (qAt k) ^ e_k
    have hpow_dvd : (qAt k) ^ e_k ∣ d := Nat.ordProj_dvd d (qAt k)
    have hd_eq : d_pre * (qAt k) ^ e_k = d := Nat.div_mul_cancel hpow_dvd
    have hd_pre_pos : 0 < d_pre := by
      by_contra h0
      have hd_pre_0 : d_pre = 0 := Nat.eq_zero_of_not_pos h0
      rw [hd_pre_0, zero_mul] at hd_eq
      exact (Nat.ne_of_gt hd0) hd_eq.symm
    have hcop_k : Nat.Coprime ((qAt k) ^ e_k) (extMod qAt eAt k) := by
      refine Nat.Coprime.pow_left e_k ?_
      unfold extMod StageMod
      refine Nat.Coprime.prod_right ?_
      intro i _
      refine Nat.Coprime.pow_right _ ?_
      have hi_lt : i.val < k := i.isLt
      have hq_lt : qAt i.val < qAt k :=
        hvd.2.2.2.1 ⟨i.val, lt_trans hi_lt hk_lt⟩ ⟨k, hk_lt⟩ hi_lt
      exact (Nat.coprime_primes hq_prime_k (hvd.2.2.1 ⟨i.val, lt_trans hi_lt hk_lt⟩).1).mpr
        (ne_of_gt hq_lt)
    have hd_pre_dvd : d_pre ∣ extMod qAt eAt k := by
      have hem_split : extMod qAt eAt (k + 1) = extMod qAt eAt k * (qAt k) ^ (eAt k) := by
        unfold extMod StageMod
        rw [Fin.prod_univ_castSucc]
        rfl
      rw [hem_split, ← hd_eq] at hdd
      have hcop_dpre : Nat.Coprime d_pre ((qAt k) ^ (eAt k)) := by
        refine Nat.Coprime.pow_right _ ?_
        rw [Nat.coprime_comm, hq_prime_k.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hq_prime_k (Nat.ne_of_gt hd0)
      have h1 : d_pre ∣ extMod qAt eAt k * (qAt k) ^ (eAt k) :=
        dvd_trans (dvd_mul_right d_pre _) hdd
      exact hcop_dpre.dvd_of_dvd_mul_right h1
    have hfac_pre : ∀ i : Fin k, d_pre.factorization (qAt i.val) = d.factorization (qAt i.val) := by
      intro i
      have hqi_ne : qAt i.val ≠ qAt k :=
        ne_of_lt (hvd.2.2.2.1 ⟨i.val, lt_trans i.isLt hk_lt⟩ ⟨k, hk_lt⟩ i.isLt)
      rw [← hd_eq, Nat.factorization_mul (Nat.ne_of_gt hd_pre_pos) (pow_ne_zero _ hq_pos_k.ne'),
        Finsupp.add_apply, hq_prime_k.factorization_pow, Finsupp.single_eq_of_ne hqi_ne,
        add_zero]
    -- Split probability via `extPrefixEquiv`
    let μ_k := seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x k
    let cond_k := fun y_pre => distortProb
      (unifFinProb (StageMod qAt eAt k) (pow_pos hq_pos_k (eAt k)))
      (StageHit P H qAt eAt m S x k y_pre) (δ k) (hδ k).1 (hδ k).2
    have hprob_split :
        (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x (k + 1)).prob (ExtMatchesDiv qAt eAt d a) =
        ∑ y_pre ∈ Finset.univ.filter (ExtMatchesDiv qAt eAt d_pre a),
          μ_k.pmf y_pre *
            (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a) := by
      change (extendExtPrefixProb μ_k cond_k).prob (ExtMatchesDiv qAt eAt d a) = _
      unfold FinProb.prob extendExtPrefixProb
      dsimp only
      rw [Finset.sum_filter, Finset.sum_filter]
      rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt k) _
        (fun p => if ExtMatchesDiv qAt eAt d_pre a p.1 ∧
            (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (p.2.val : ℤ) - a
          then μ_k.pmf p.1 * (cond_k p.1).pmf p.2
          else 0)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro y_pre _
        by_cases hy : ExtMatchesDiv qAt eAt d_pre a y_pre
        · simp only [hy, true_and, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => by split_ifs <;> ring)
        · simp [hy]
      · intro y
        refine if_congr ?_ rfl rfl
        dsimp only [extPrefixEquiv, extInit, extLast, ExtMatchesDiv]
        constructor
        · intro hall
          refine ⟨fun i => ?_, hall (Fin.last k)⟩
          rw [hfac_pre i]
          exact hall i.castSucc
        · rintro ⟨hpre, hlast⟩ i
          refine Fin.lastCases hlast (fun j => ?_) i
          dsimp only [Fin.val_castSucc]
          rw [← hfac_pre j]
          exact hpre j
    have hcond_cap : ∀ y_pre : ExtPrefix qAt eAt k,
        (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a)
          ≤ stageCap qAt δ k e_k := by
      intro y_pre
      unfold stageCap
      by_cases he0 : e_k = 0
      · simp only [he0, ↓reduceIte]
        exact finprob_prob_le_one _ _
      · simp only [he0, ↓reduceIte]
        have hcap := distortProb_prob_le_cap
          (unifFinProb (StageMod qAt eAt k) (pow_pos hq_pos_k (eAt k)))
          (StageHit P H qAt eAt m S x k y_pre)
          (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a)
          (δ k) (hδ k).1 (hδ k).2
        have hunif := unifFinProb_inClass_prime_pow (qAt k) (eAt k) e_k hq_pos_k he_le a
        have hcap' : (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a) ≤
            min 1 ((1 / (1 - δ k)) * (1 / ((qAt k : ℚ) ^ e_k))) := by
          unfold StageMod at hcap
          rw [hunif] at hcap
          exact hcap
        have heq : (1 / (1 - δ k)) * (1 / (qAt k : ℚ) ^ e_k) =
            (1 / (1 - δ k)) / (qAt k : ℚ) ^ e_k := by ring
        rw [heq] at hcap'
        exact hcap'
    have hcap_nonneg : 0 ≤ stageCap qAt δ k e_k := by
      unfold stageCap
      split_ifs
      · norm_num
      · refine le_min zero_le_one ?_
        have h1d : 0 < 1 - δ k := by linarith [(hδ k).2]
        positivity
    rw [hprob_split, Fin.prod_univ_castSucc]
    calc ∑ y_pre ∈ Finset.univ.filter (ExtMatchesDiv qAt eAt d_pre a),
            (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x k).pmf y_pre *
              (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a)
        ≤ ∑ y_pre ∈ Finset.univ.filter (ExtMatchesDiv qAt eAt d_pre a),
            (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x k).pmf y_pre * stageCap qAt δ k e_k :=
          Finset.sum_le_sum (fun y_pre _ =>
            mul_le_mul_of_nonneg_left (hcond_cap y_pre) ((seqDistProb _ _ _ _ _ _ _ _ _ _ _).nonneg y_pre))
      _ = (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x k).prob (ExtMatchesDiv qAt eAt d_pre a) *
            stageCap qAt δ k e_k := by rw [← Finset.sum_mul]; rfl
      _ ≤ (∏ i : Fin k, stageCap qAt δ i.val (d_pre.factorization (qAt i.val))) *
            stageCap qAt δ k e_k :=
          mul_le_mul_of_nonneg_right (ih hk_le d_pre hd_pre_pos hd_pre_dvd a) hcap_nonneg
      _ = (∏ i : Fin k, stageCap qAt δ i.val (d.factorization (qAt i.val))) *
            stageCap qAt δ k e_k := by
          congr 1; exact Finset.prod_congr rfl (fun i _ => by rw [hfac_pre i])

private lemma coprime_prod_snd (a : ℕ) :
    ∀ (l : List (ℤ × ℕ)), (∀ b ∈ l, Nat.Coprime a b.2) → Nat.Coprime a (l.map Prod.snd).prod
  | [], _ => Nat.coprime_one_right a
  | b :: bs, h => by
    rw [List.map_cons, List.prod_cons]
    exact Nat.Coprime.mul_right (h b (List.mem_cons_self ..))
      (coprime_prod_snd a bs (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Elementary list Chinese Remainder Theorem via Bézout coefficients (zero `ZMod` friction). -/
private lemma exists_crt_list :
    ∀ (L : List (ℤ × ℕ)),
      L.Pairwise (fun a b => Nat.Coprime a.2 b.2) →
      ∃ z : ℤ, ∀ p ∈ L, (p.2 : ℤ) ∣ z - p.1 := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, by simp⟩
  | cons hd tl ih =>
    intro hpw
    rcases List.pairwise_cons.mp hpw with ⟨hcop_hd, hpw_tl⟩
    rcases ih hpw_tl with ⟨z_tl, hz_tl⟩
    let M : ℕ := (tl.map Prod.snd).prod
    have hcop_M : Nat.Coprime hd.2 M := coprime_prod_snd hd.2 tl hcop_hd
    have hbez : (hd.2 : ℤ) * Nat.gcdA hd.2 M + (M : ℤ) * Nat.gcdB hd.2 M = 1 := by
      have hg := Nat.gcd_eq_gcd_ab hd.2 M
      rw [hcop_M.gcd_eq_one] at hg
      push_cast at hg
      linarith
    let z : ℤ := hd.1 + (hd.2 : ℤ) * Nat.gcdA hd.2 M * (z_tl - hd.1)
    refine ⟨z, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with hp_eq | hptl
    · rw [hp_eq]
      refine ⟨Nat.gcdA hd.2 M * (z_tl - hd.1), ?_⟩
      dsimp only [z]; ring
    · have hpM : p.2 ∣ M := List.dvd_prod (List.mem_map.mpr ⟨p, hptl, rfl⟩)
      have hz_diff : (M : ℤ) ∣ z - z_tl := by
        refine ⟨Nat.gcdB hd.2 M * (hd.1 - z_tl), ?_⟩
        dsimp only [z]
        have h1 : (hd.2 : ℤ) * Nat.gcdA hd.2 M - 1 = -((M : ℤ) * Nat.gcdB hd.2 M) := by linarith
        calc hd.1 + (hd.2 : ℤ) * Nat.gcdA hd.2 M * (z_tl - hd.1) - z_tl
            = ((hd.2 : ℤ) * Nat.gcdA hd.2 M - 1) * (z_tl - hd.1) := by ring
          _ = -((M : ℤ) * Nat.gcdB hd.2 M) * (z_tl - hd.1) := by rw [h1]
          _ = (M : ℤ) * (Nat.gcdB hd.2 M * (hd.1 - z_tl)) := by ring
      have hp_diff : (p.2 : ℤ) ∣ z - z_tl := dvd_trans (Int.ofNat_dvd.mpr hpM) hz_diff
      have hp_tl := hz_tl p hptl
      have hsum : z - p.1 = (z - z_tl) + (z_tl - p.1) := by ring
      rw [hsum]
      exact dvd_add hp_diff hp_tl

private lemma exists_crt_lift_head_ext {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp P H qAt eAt m S)
    (x : HeadSpace P H S) (y : ExtPrefix qAt eAt m) :
    ∃ z : ℤ,
      (∀ i : Fin n, (((P i) ^ (H i) : ℕ) : ℤ) ∣ z - ((x i).1.val : ℤ)) ∧
      (∀ j : Fin m, (((qAt j.val) ^ (eAt j.val) : ℕ) : ℤ) ∣ z - ((y j).val : ℤ)) := by
  let L_H : List (ℤ × ℕ) := (List.finRange n).map (fun i => (((x i).1.val : ℤ), (P i) ^ (H i)))
  let L_E : List (ℤ × ℕ) := (List.finRange m).map (fun j => (((y j).val : ℤ), (qAt j.val) ^ (eAt j.val)))
  have hpw_H : L_H.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp_of_mem ?_
    intro i j _ _ hne
    refine Nat.Coprime.pow (H i) (H j) ?_
    exact (Nat.coprime_primes (hvd.1.1 i).1 (hvd.1.1 j).1).mpr (fun h => hne (hvd.1.2 h))
  have hpw_E : L_E.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp_of_mem ?_
    intro i j _ _ hne
    refine Nat.Coprime.pow (eAt i.val) (eAt j.val) ?_
    have hqne : qAt i.val ≠ qAt j.val := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hvd.2.2.2.1 i j hlt)
      · exact ne_of_gt (hvd.2.2.2.1 j i hgt)
    exact (Nat.coprime_primes (hvd.2.2.1 i).1 (hvd.2.2.1 j).1).mpr hqne
  have hpw_cross : ∀ a ∈ L_H, ∀ b ∈ L_E, Nat.Coprime a.2 b.2 := by
    intro a ha b hb
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    refine Nat.Coprime.pow (H i) (eAt j.val) ?_
    exact (Nat.coprime_primes (hvd.1.1 i).1 (hvd.2.2.1 j).1).mpr
      (fun h => (hvd.2.2.1 j).2.2.2 ⟨i, h⟩)
  have hpw : (L_H ++ L_E).Pairwise (fun a b => Nat.Coprime a.2 b.2) :=
    List.pairwise_append.mpr ⟨hpw_H, hpw_E, hpw_cross⟩
  rcases exists_crt_list (L_H ++ L_E) hpw with ⟨z, hz⟩
  refine ⟨z, ?_, ?_⟩
  · intro i
    exact hz (((x i).1.val : ℤ), (P i) ^ (H i))
      (List.mem_append_left L_E (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  · intro j
    exact hz (((y j).val : ℤ), (qAt j.val) ^ (eAt j.val))
      (List.mem_append_right L_H (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

private lemma active_head_and_ext_of_inClass_crt {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp P H qAt eAt m S)
    (x : HeadSpace P H S) (y : ExtPrefix qAt eAt m) (z : ℤ)
    (hzH : ∀ i : Fin n, (((P i) ^ (H i) : ℕ) : ℤ) ∣ z - ((x i).1.val : ℤ))
    (hzE : ∀ j : Fin m, (((qAt j.val) ^ (eAt j.val) : ℕ) : ℤ) ∣ z - ((y j).val : ℤ))
    (c : Row) (hcS : c ∈ S) (hc_pos : 0 < c.2) (hin : InClass c z) :
    ActiveOnHead P H S x c ∧
    ∀ j : Fin m, (((qAt j.val) ^ (c.2.factorization (qAt j.val)) : ℕ) : ℤ) ∣ ((y j).val : ℤ) - c.1 := by
  have hdvd_tot := hvd.2.2.2.2 c hcS
  have hhm_ne : headMod P H ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hvd.1.1 i).1.ne_zero)
  have hem_ne : extMod qAt eAt m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hvd.2.2.1 j).1.ne_zero)
  have hfac_le := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hc_pos)
    (mul_ne_zero hhm_ne hem_ne)).mpr hdvd_tot
  constructor
  · intro i
    have hle_i : c.2.factorization (P i) ≤ H i := by
      have h1 := hfac_le (P i)
      rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply,
        factorization_headMod P H hvd.1 i] at h1
      have h0 : (extMod qAt eAt m).factorization (P i) = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd ?_
        intro hd
        unfold extMod StageMod at hd
        rw [(hvd.1.1 i).1.prime.dvd_finsetProd_iff] at hd
        rcases hd with ⟨j, _, hdj⟩
        have heq := (Nat.prime_dvd_prime_iff_eq (hvd.1.1 i).1 (hvd.2.2.1 j).1).mp
          ((hvd.1.1 i).1.dvd_of_dvd_pow hdj)
        exact (hvd.2.2.1 j).2.2.2 ⟨i, heq⟩
      omega
    have hd1 : (((P i) ^ (c.2.factorization (P i)) : ℕ) : ℤ) ∣ z - c.1 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.ordProj_dvd c.2 (P i))) hin
    have hd2 : (((P i) ^ (c.2.factorization (P i)) : ℕ) : ℤ) ∣ z - ((x i).1.val : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow (P i) hle_i)) (hzH i)
    have hsub : ((x i).1.val : ℤ) - c.1 = (z - c.1) - (z - ((x i).1.val : ℤ)) := by ring
    rw [hsub]
    exact dvd_sub hd1 hd2
  · intro j
    have hle_j : c.2.factorization (qAt j.val) ≤ eAt j.val := by
      have h1 := hfac_le (qAt j.val)
      rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply,
        factorization_extMod qAt eAt m (fun k => (hvd.2.2.1 k).1) hvd.2.2.2.1 j] at h1
      have h0 : (headMod P H).factorization (qAt j.val) = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd ?_
        intro hd
        rw [prime_dvd_headMod_iff P H hvd.1 (hvd.2.2.1 j).1] at hd
        rcases hd with ⟨i, heq, _⟩
        exact (hvd.2.2.1 j).2.2.2 ⟨i, heq.symm⟩
      omega
    have hd1 : (((qAt j.val) ^ (c.2.factorization (qAt j.val)) : ℕ) : ℤ) ∣ z - c.1 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.ordProj_dvd c.2 (qAt j.val))) hin
    have hd2 : (((qAt j.val) ^ (c.2.factorization (qAt j.val)) : ℕ) : ℤ) ∣ z - ((y j).val : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow (qAt j.val) hle_j)) (hzE j)
    have hsub : ((y j).val : ℤ) - c.1 = (z - c.1) - (z - ((y j).val : ℤ)) := by ring
    rw [hsub]
    exact dvd_sub hd1 hd2

private lemma live_fibre_stage_union_covers {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp P H qAt eAt m S)
    (hcov : CoversAllInt S) (hS : DistinctOddModuliGtOne S)
    (x : HeadSpace P H S) (hlive : liveHeadFibre P H S x)
    (y : ExtPrefix qAt eAt m) :
    ∃ j : Fin m, StageHit P H qAt eAt m S x j.val
      (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j) := by
  rcases exists_crt_lift_head_ext P H qAt eAt m S hvd x y with ⟨z, hzH, hzE⟩
  rcases hcov z with ⟨c, hcS, hin⟩
  have hc_gt1 : 1 < c.2 := (hS.1 c hcS).1
  have hc_pos : 0 < c.2 := by omega
  rcases active_head_and_ext_of_inClass_crt P H qAt eAt m S hvd x y z hzH hzE c hcS hc_pos hin with
    ⟨hact, hext⟩
  have hnot_head : ¬ (c.2 ∣ headMod P H) := by
    intro hdvd_H
    by_cases hpure : ∃ i : Fin n, c.2 ∣ (P i) ^ (H i)
    · rcases hpure with ⟨i, hpi⟩
      have hsurv := (Finset.mem_filter.mp (x i).2).2 c hcS hpi
      have hd_in : InClass c ((x i).1.val : ℤ) := by
        have hce : c.2 = (P i) ^ (c.2.factorization (P i)) := by
          rcases (Nat.dvd_prime_pow (hvd.1.1 i).1).mp hpi with ⟨e, _, hceq⟩
          rw [hceq, (hvd.1.1 i).1.factorization_pow, Finsupp.single_eq_same]
        unfold InClass
        rw [hce]
        exact hact i
      exact hsurv hd_in
    · push Not at hpure
      exact hlive ⟨c, hcS, hdvd_H, hpure, hact⟩
  -- Hence some exterior prime `qAt j` divides `c.2`.
  let activeStages : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => qAt j.val ∣ c.2)
  have hne_st : activeStages.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcop_E : Nat.Coprime c.2 (extMod qAt eAt m) := by
      unfold extMod StageMod
      refine Nat.Coprime.prod_right ?_
      intro j _
      refine Nat.Coprime.pow_right _ ?_
      rw [Nat.coprime_comm, (hvd.2.2.1 j).1.coprime_iff_not_dvd]
      intro hd
      have hmem : j ∈ activeStages := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty j hmem
    exact hnot_head (hcop_E.dvd_of_dvd_mul_right (hvd.2.2.2.2 c hcS))
  let jmax : Fin m := activeStages.max' hne_st
  have hjmax_mem : jmax ∈ activeStages := Finset.max'_mem activeStages hne_st
  have hjmax_dvd : qAt jmax.val ∣ c.2 := (Finset.mem_filter.mp hjmax_mem).2
  have hjmax_max : ∀ j : Fin m, jmax.val < j.val → ¬ (qAt j.val ∣ c.2) := by
    intro j hlt hd
    have hj_mem : j ∈ activeStages := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩
    have hle : j ≤ jmax := Finset.le_max' activeStages j hj_mem
    exact absurd hlt (not_lt.mpr hle)
  refine ⟨jmax, c, hcS, hact, ⟨jmax.isLt, hjmax_dvd, hjmax_max⟩, ?_, hext jmax⟩
  intro i
  exact hext ⟨i.val, lt_trans i.isLt jmax.isLt⟩

private lemma seqDistProb_prob_fullHit {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) (hq : ∀ k, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace P H S) (j : Fin m) :
    (seqDistProb P H qAt eAt m S hq δ hδ x m).prob
        (fun y => StageHit P H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j))
      = (seqDistProb P H qAt eAt m S hq δ hδ x j.val).exp
          (fun y_pre =>
            hinge (stageCovFrac P H qAt eAt m S hq x j.val y_pre - δ j.val) / (1 - δ j.val)) := by
  have hj1 : j.val + 1 ≤ m := j.isLt
  let μ_m := seqDistProb P H qAt eAt m S hq δ hδ x m
  let μ_j := seqDistProb P H qAt eAt m S hq δ hδ x j.val
  let cond_j := fun y_pre => distortProb
    (unifFinProb (StageMod qAt eAt j.val) (pow_pos (hq j.val) (eAt j.val)))
    (StageHit P H qAt eAt m S x j.val y_pre) (δ j.val) (hδ j.val).1 (hδ j.val).2
  let g : ExtPrefix qAt eAt (j.val + 1) → ℚ := fun y1 =>
    indQ (StageHit P H qAt eAt m S x j.val (extInit y1) (extLast y1))
  have hprob_exp : μ_m.prob
      (fun y => StageHit P H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j)) =
      μ_m.exp (fun y => g (extTrunc (j.val + 1) hj1 y)) := by
    unfold FinProb.prob FinProb.exp g indQ
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro y _
    have hiff : StageHit P H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j) ↔
        StageHit P H qAt eAt m S x j.val (extInit (extTrunc (j.val + 1) hj1 y))
          (extLast (extTrunc (j.val + 1) hj1 y)) := Iff.rfl
    by_cases h : StageHit P H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j)
    · have h' := hiff.mp h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬ StageHit P H qAt eAt m S x j.val (extInit (extTrunc (j.val + 1) hj1 y))
          (extLast (extTrunc (j.val + 1) hj1 y)) := fun hc => h (hiff.mpr hc)
      simp only [h, h', ↓reduceIte]; ring
  have hmarg := seqDistProb_marginal P H qAt eAt m S hq δ hδ x hj1 g
  have hstep : (extendExtPrefixProb μ_j cond_j).exp g =
      μ_j.exp (fun y_pre =>
        hinge (stageCovFrac P H qAt eAt m S hq x j.val y_pre - δ j.val) / (1 - δ j.val)) := by
    unfold FinProb.exp extendExtPrefixProb g
    dsimp only
    rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt j.val) _
      (fun p => μ_j.pmf p.1 * (cond_j p.1).pmf p.2 *
        indQ (StageHit P H qAt eAt m S x j.val p.1 p.2))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl ?_
      intro y_pre _
      have hinner : ∑ z : Fin (StageMod qAt eAt j.val),
          μ_j.pmf y_pre * (cond_j y_pre).pmf z *
            indQ (StageHit P H qAt eAt m S x j.val y_pre z) =
          μ_j.pmf y_pre * (cond_j y_pre).prob (StageHit P H qAt eAt m S x j.val y_pre) := by
        unfold FinProb.prob indQ
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => by split_ifs <;> ring)
      rw [hinner, distortProb_prob_B]
      rfl
    · intro y; rfl
  exact hprob_exp.trans (hmarg.trans hstep)

private theorem clause2_seq_dist_and_master_covering : SeqDistMeasureAndMasterCoveringProp := by
  intro n P H qAt eAt m S hne hvd δ hδ hcov hS
  refine ⟨fun x k hk d hd0 hdd a => seqDistProb_extMatchesDiv_le P H qAt eAt m S hvd δ hδ x k hk d hd0 hdd a, ?_⟩
  have hlive_bound : ∀ x : HeadSpace P H S, liveHeadFibre P H S x →
      1 ≤ ∑ j : Fin m,
        (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
          (fun y_pre =>
            hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val)
              / (1 - δ j.val)) := by
    intro x hlive
    let μ_m := seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x m
    let FullHit : Fin m → ExtPrefix qAt eAt m → Prop := fun j y =>
      StageHit P H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j)
    have h1 : (1 : ℚ) ≤ ∑ j : Fin m, μ_m.prob (FullHit j) := by
      rw [← μ_m.sum_one]
      unfold FinProb.prob
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro y _
      rcases live_fibre_stage_union_covers P H qAt eAt m S hvd hcov hS x hlive y with ⟨j0, hj0⟩
      calc μ_m.pmf y = (if FullHit j0 y then μ_m.pmf y else 0) := by simp [FullHit, hj0]
        _ ≤ ∑ j : Fin m, if FullHit j y then μ_m.pmf y else 0 :=
            Finset.single_le_sum (f := fun j : Fin m => if FullHit j y then μ_m.pmf y else 0)
              (fun j _ => by split_ifs <;> [exact μ_m.nonneg y; exact le_refl 0]) (Finset.mem_univ j0)
    have hterm : ∀ j : Fin m, μ_m.prob (FullHit j) =
        (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
          (fun y_pre => hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val)
            / (1 - δ j.val)) :=
      fun j => seqDistProb_prob_fullHit P H qAt eAt m S hvd.2.1 δ hδ x j
    simp_rw [← hterm]
    exact h1
  let μ_H := crtFibreMeasure P H S hne
  have hpart : μ_H.prob (hitHeadMixed P H S) + μ_H.prob (liveHeadFibre P H S) = 1 := by
    unfold FinProb.prob liveHeadFibre
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (hitHeadMixed P H S) μ_H.pmf]
    exact μ_H.sum_one
  change 1 ≤ μ_H.prob (hitHeadMixed P H S) + _
  conv_lhs => rw [← hpart]
  refine add_le_add (le_refl (μ_H.prob (hitHeadMixed P H S))) ?_
  unfold FinProb.prob
  refine Finset.sum_le_sum ?_
  intro x hx
  have hlive : liveHeadFibre P H S x := (Finset.mem_filter.mp hx).2
  calc μ_H.pmf x
      = μ_H.pmf x * 1 := by ring
    _ ≤ μ_H.pmf x * _ := mul_le_mul_of_nonneg_left (hlive_bound x hlive) (μ_H.nonneg x)

-- ============================================================================
-- Section D: Clause 3 — `NoRepeatDecoupledMasterProp`
-- ============================================================================

private lemma fac_zero_of_not_prime (n p : ℕ) (hp : ¬ p.Prime) : n.factorization p = 0 := by
  by_contra h
  exact hp (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr h))

private lemma extPart_mul_headPart {n : ℕ} (P H : Fin n → ℕ) (m : ℕ) :
    headPart P H m * extPart P H m = m :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left m (headMod P H))

private lemma extPart_dvd_extMod {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (hvd : ValidStageDecomp P H qAt eAt m S) (c : Row) (hcS : c ∈ S) :
    extPart P H c.2 ∣ extMod qAt eAt m ∧
    ∀ i : Fin n, Nat.Coprime (P i) (extPart P H c.2) := by
  have hcop_HM : Nat.Coprime (headMod P H) (extMod qAt eAt m) := by
    unfold headMod extMod StageMod
    refine Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_right (fun j _ => ?_))
    refine Nat.Coprime.pow (H i) (eAt j.val) ?_
    exact (Nat.coprime_primes (hvd.1.1 i).1 (hvd.2.2.1 j).1).mpr
      (fun h => (hvd.2.2.1 j).2.2.2 ⟨i, h⟩)
  have hdvd := hvd.2.2.2.2 c hcS
  have hhm_ne : headMod P H ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hvd.1.1 i).1.ne_zero)
  -- `headPart c.2 = gcd c.2 headMod`, and `c.2 ∣ headMod * extMod` implies `extPart c.2 ∣ extMod`!
  have hext_dvd : extPart P H c.2 ∣ extMod qAt eAt m := by
    have hmul : headPart P H c.2 * extPart P H c.2 ∣ headMod P H * extMod qAt eAt m := by
      rw [extPart_mul_headPart]; exact hdvd
    -- Write `headMod = headPart * rem`; since `gcd(extPart, rem) = 1`? Directly via `factorization`!
    have hext_ne : extPart P H c.2 ≠ 0 := by
      intro h0
      have := extPart_mul_headPart P H c.2
      rw [h0, mul_zero] at this
      -- Wait: what if c.2 = 0? If c.2 = 0, `0 ∣ headMod * extMod` impossible since both ≠ 0!
      have hem_ne : extMod qAt eAt m ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hvd.2.2.1 j).1.ne_zero)
      rw [← this] at hdvd
      exact mul_ne_zero hhm_ne hem_ne (zero_dvd_iff.mp hdvd)
    have hem_ne : extMod qAt eAt m ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hvd.2.2.1 j).1.ne_zero)
    have hc_ne : c.2 ≠ 0 := by
      intro hc0; rw [hc0] at hdvd; exact mul_ne_zero hhm_ne hem_ne (zero_dvd_iff.mp hdvd)
    rw [← Nat.factorization_le_iff_dvd hext_ne hem_ne]
    intro p
    have hfac_tot := (Nat.factorization_le_iff_dvd hc_ne (mul_ne_zero hhm_ne hem_ne)).mpr hdvd p
    rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply] at hfac_tot
    have hfac_split : c.2.factorization p =
        (headPart P H c.2).factorization p + (extPart P H c.2).factorization p := by
      have hp_ne : headPart P H c.2 ≠ 0 :=
        Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc_ne))
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hp_ne hext_ne, extPart_mul_headPart]
    have hfac_gcd : (headPart P H c.2).factorization p =
        min (c.2.factorization p) ((headMod P H).factorization p) := by
      unfold headPart
      rw [Nat.factorization_gcd hc_ne hhm_ne, Finsupp.inf_apply]
    by_cases hle : c.2.factorization p ≤ (headMod P H).factorization p
    · rw [min_eq_left hle] at hfac_gcd
      omega
    · have hlt : (headMod P H).factorization p < c.2.factorization p := lt_of_not_ge hle
      rw [min_eq_right (le_of_lt hlt)] at hfac_gcd
      omega
  refine ⟨hext_dvd, ?_⟩
  intro i
  have hcop_i : Nat.Coprime (P i) (extMod qAt eAt m) := by
    unfold extMod StageMod
    refine Nat.Coprime.prod_right (fun j _ => Nat.Coprime.pow_right _ ?_)
    exact (Nat.coprime_primes (hvd.1.1 i).1 (hvd.2.2.1 j).1).mpr
      (fun h => (hvd.2.2.1 j).2.2.2 ⟨i, h⟩)
  exact Nat.Coprime.coprime_dvd_right hext_dvd hcop_i

private lemma stageRow_extPart_decomp {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (hvd : ValidStageDecomp P H qAt eAt m S)
    (hS : DistinctOddModuliGtOne S) (c : Row) (hcS : c ∈ S) (j : Fin m)
    (hstage : IsStageRow qAt m c j.val) :
    let e := c.2.factorization (qAt j.val)
    e ∈ Finset.Icc 1 (eAt j.val) ∧
    (qAt j.val) ^ e ∣ extPart P H c.2 ∧
    (extPart P H c.2 / (qAt j.val) ^ e) ∣ extMod qAt eAt j.val := by
  intro e
  have hc_pos : 0 < c.2 := by have := (hS.1 c hcS).1; omega
  have hqj_prime : (qAt j.val).Prime := (hvd.2.2.1 j).1
  rcases extPart_dvd_extMod P H qAt eAt m S hvd c hcS with ⟨hext_dvd, _⟩
  have hext_ne : extPart P H c.2 ≠ 0 := by
    intro h0
    have := extPart_mul_headPart P H c.2
    rw [h0, mul_zero] at this
    omega
  have hp_ne : headPart P H c.2 ≠ 0 :=
    Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hc_pos)
  have hcop_qj_H : Nat.Coprime (qAt j.val) (headPart P H c.2) := by
    refine Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right c.2 (headMod P H)) ?_
    unfold headMod
    refine Nat.Coprime.prod_right (fun i _ => Nat.Coprime.pow_right _ ?_)
    exact (Nat.coprime_primes hqj_prime (hvd.1.1 i).1).mpr
      (fun h => (hvd.2.2.1 j).2.2.2 ⟨i, h.symm⟩)
  have hfac_ext_qj : (extPart P H c.2).factorization (qAt j.val) = e := by
    have hsplit : c.2.factorization (qAt j.val) =
        (headPart P H c.2).factorization (qAt j.val) + (extPart P H c.2).factorization (qAt j.val) := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hp_ne hext_ne, extPart_mul_headPart]
    have h0 : (headPart P H c.2).factorization (qAt j.val) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hqj_prime.coprime_iff_not_dvd.mp hcop_qj_H)
    omega
  have he1 : 1 ≤ e := hqj_prime.factorization_pos_of_dvd (Nat.ne_of_gt hc_pos) hstage.2.1
  have hem_ne : extMod qAt eAt m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (hvd.2.2.1 k).1.ne_zero)
  have he_le : e ≤ eAt j.val := by
    have h1 := (Nat.factorization_le_iff_dvd hext_ne hem_ne).mpr hext_dvd (qAt j.val)
    rw [hfac_ext_qj, factorization_extMod qAt eAt m (fun k => (hvd.2.2.1 k).1) hvd.2.2.2.1 j] at h1
    exact h1
  have hpow_dvd : (qAt j.val) ^ e ∣ extPart P H c.2 := by
    rw [← hfac_ext_qj]
    exact Nat.ordProj_dvd (extPart P H c.2) (qAt j.val)
  have hd'_ne : extPart P H c.2 / (qAt j.val) ^ e ≠ 0 := by
    intro h0
    have h1 := Nat.mul_div_cancel' hpow_dvd
    rw [h0, mul_zero] at h1
    exact hext_ne h1.symm
  have hemj_ne : extMod qAt eAt j.val ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ =>
      pow_ne_zero _ (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1.ne_zero)
  have hd'_dvd : extPart P H c.2 / (qAt j.val) ^ e ∣ extMod qAt eAt j.val := by
    rw [← Nat.factorization_le_iff_dvd hd'_ne hemj_ne]
    intro p
    have hfac_d' : (extPart P H c.2 / (qAt j.val) ^ e).factorization p +
        ((qAt j.val) ^ e).factorization p = (extPart P H c.2).factorization p := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hd'_ne (pow_ne_zero _ hqj_prime.ne_zero),
        Nat.div_mul_cancel hpow_dvd]
    by_cases hp_dvd : p ∣ extPart P H c.2 / (qAt j.val) ^ e
    · by_cases hpp : p.Prime
      · have hp_dvd_em : p ∣ extMod qAt eAt m :=
          dvd_trans (dvd_trans hp_dvd (Nat.div_dvd_of_dvd hpow_dvd)) hext_dvd
        unfold extMod StageMod at hp_dvd_em
        rw [hpp.prime.dvd_finsetProd_iff] at hp_dvd_em
        rcases hp_dvd_em with ⟨k, _, hpk⟩
        have hp_eq : p = qAt k.val :=
          (Nat.prime_dvd_prime_iff_eq hpp (hvd.2.2.1 k).1).mp (hpp.dvd_of_dvd_pow hpk)
        subst hp_eq
        have hk_lt : k.val < j.val := by
          by_contra hge
          have hle_jk : j.val ≤ k.val := not_lt.mp hge
          rcases eq_or_lt_of_le hle_jk with heq | hgt
          · have hkj : k = j := Fin.ext heq.symm
            subst hkj
            rw [hqj_prime.factorization_pow, Finsupp.single_eq_same] at hfac_d'
            have hpos := hqj_prime.factorization_pos_of_dvd hd'_ne hp_dvd
            omega
          · have hqkdvd : qAt k.val ∣ c.2 := by
              have h1 := dvd_trans hp_dvd (Nat.div_dvd_of_dvd hpow_dvd)
              have h2 : extPart P H c.2 ∣ c.2 := ⟨headPart P H c.2, by rw [mul_comm, extPart_mul_headPart]⟩
              exact dvd_trans h1 h2
            exact hstage.2.2 k hgt hqkdvd
        have hfac_em := (Nat.factorization_le_iff_dvd hext_ne hem_ne).mpr hext_dvd (qAt k.val)
        rw [factorization_extMod qAt eAt m (fun l => (hvd.2.2.1 l).1) hvd.2.2.2.1 k] at hfac_em
        have hfac_emj : (extMod qAt eAt j.val).factorization (qAt k.val) = eAt k.val :=
          factorization_extMod qAt eAt j.val
            (fun l => (hvd.2.2.1 ⟨l.val, lt_trans l.isLt j.isLt⟩).1)
            (fun a b hab => hvd.2.2.2.1 ⟨a.val, lt_trans a.isLt j.isLt⟩
              ⟨b.val, lt_trans b.isLt j.isLt⟩ hab)
            ⟨k.val, hk_lt⟩
        rw [hfac_emj]
        omega
      · rw [fac_zero_of_not_prime _ _ hpp]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hp_dvd]
      exact Nat.zero_le _
  exact ⟨Finset.mem_Icc.mpr ⟨he1, he_le⟩, hpow_dvd, hd'_dvd⟩

private lemma exists_two_ext_primes_of_mixed {n : ℕ} {P H : Fin n → ℕ} {qAt eAt : ℕ → ℕ}
    {m : ℕ} {S : Finset Row} (hvd : ValidStageDecomp P H qAt eAt m S) (j : Fin m) (d' e : ℕ)
    (hd'1 : 1 < d') (hd'_dvd : d' ∣ extMod qAt eAt j.val) (he1 : 1 ≤ e) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
      q₁ ∉ Set.range P ∧ q₂ ∉ Set.range P ∧ q₁ * q₂ ∣ d' * (qAt j.val) ^ e := by
  obtain ⟨q₁, hq1_prime, hq1_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d' ≠ 1)
  have hq1_em : q₁ ∣ extMod qAt eAt j.val := dvd_trans hq1_dvd hd'_dvd
  unfold extMod StageMod at hq1_em
  rw [hq1_prime.prime.dvd_finsetProd_iff] at hq1_em
  rcases hq1_em with ⟨i, _, hq1i⟩
  have hq1_eq : q₁ = qAt i.val :=
    (Nat.prime_dvd_prime_iff_eq hq1_prime (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1).mp
      (hq1_prime.dvd_of_dvd_pow hq1i)
  subst hq1_eq
  have hne : qAt i.val ≠ qAt j.val :=
    ne_of_lt (hvd.2.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩ j i.isLt)
  refine ⟨qAt i.val, qAt j.val, hq1_prime, (hvd.2.2.1 j).1, hne,
    (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).2.2.2, (hvd.2.2.1 j).2.2.2, ?_⟩
  exact mul_dvd_mul hq1_dvd (dvd_pow_self (qAt j.val) (by omega))

private lemma stageCovFrac_le_pure_plus_mixed {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp P H qAt eAt m S) (hS : DistinctOddModuliGtOne S)
    (hnorep : ¬ HasRepeatedMixedCofactorOnLiveFibre P H S)
    (x : HeadSpace P H S) (hlive : liveHeadFibre P H S x)
    (j : Fin m) (y_pre : ExtPrefix qAt eAt j.val) :
    stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre
      ≤ ∑ e ∈ Finset.Icc 1 (eAt j.val),
          ((pureStageCount P H qAt S x j.val e : ℚ)
            + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ))
          / ((qAt j.val : ℚ) ^ e) := by
  let q := qAt j.val
  let E := eAt j.val
  have hq_pos : 0 < q := hvd.2.1 j.val
  let μ := unifFinProb (StageMod qAt eAt j.val) (pow_pos hq_pos E)
  let stageRows : Finset Row := S.filter (fun c =>
    ActiveOnHead P H S x c ∧ IsStageRow qAt m c j.val ∧ MatchesExtPrefix qAt eAt c y_pre)
  have hcov : μ.prob (StageHit P H qAt eAt m S x j.val y_pre) ≤
      ∑ c ∈ stageRows,
        μ.prob (fun z => (((q ^ (c.2.factorization q) : ℕ) : ℤ) ∣ (z.val : ℤ) - c.1)) := by
    have himp : ∀ z : Fin (StageMod qAt eAt j.val),
        StageHit P H qAt eAt m S x j.val y_pre z →
        ∃ c ∈ stageRows, (((q ^ (c.2.factorization q) : ℕ) : ℤ) ∣ (z.val : ℤ) - c.1) := by
      rintro z ⟨c, hcS, hact, hst, hmat, hz⟩
      exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hact, hst, hmat⟩, hz⟩
    exact (finprob_prob_mono μ _ _ himp).trans (finprob_prob_exists_le_sum μ stageRows _)
  have hprob_c : ∀ c ∈ stageRows,
      μ.prob (fun z => (((q ^ (c.2.factorization q) : ℕ) : ℤ) ∣ (z.val : ℤ) - c.1)) =
        1 / ((q : ℚ) ^ (c.2.factorization q)) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, _, hst, _⟩
    have he_mem := (stageRow_extPart_decomp P H qAt eAt m S hvd hS c hcS j hst).1
    exact unifFinProb_inClass_prime_pow q E (c.2.factorization q) hq_pos
      (Finset.mem_Icc.mp he_mem).2 c.1
  -- Partition `stageRows` by `e = c.2.factorization q ∈ Icc 1 E`:
  have hpart : ∑ c ∈ stageRows, (1 : ℚ) / ((q : ℚ) ^ (c.2.factorization q)) =
      ∑ e ∈ Finset.Icc 1 E,
        ((stageRows.filter (fun c => c.2.factorization q = e)).card : ℚ) / ((q : ℚ) ^ e) := by
    have hmaps : ∀ c ∈ stageRows, c.2.factorization q ∈ Finset.Icc 1 E := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcS, _, hst, _⟩
      exact (stageRow_extPart_decomp P H qAt eAt m S hvd hS c hcS j hst).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl ?_
    intro e _
    have hcongr : ∑ c ∈ stageRows.filter (fun c => c.2.factorization q = e),
        (1 : ℚ) / ((q : ℚ) ^ (c.2.factorization q)) =
        ∑ _c ∈ stageRows.filter (fun c => c.2.factorization q = e), (1 : ℚ) / ((q : ℚ) ^ e) :=
      Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  -- Bound `(stageRows.filter (v_q = e)).card ≤ pureStageCount + (mixedStageCofactors).card`
  have hcard_le : ∀ e ∈ Finset.Icc 1 E,
      (stageRows.filter (fun c => c.2.factorization q = e)).card ≤
        pureStageCount P H qAt S x j.val e +
          (mixedStageCofactors P H qAt eAt S x j.val y_pre e).card := by
    intro e he
    let Fe := stageRows.filter (fun c => c.2.factorization q = e)
    let Fpure := S.filter (fun c => ActiveOnHead P H S x c ∧ extPart P H c.2 = q ^ e)
    let Fmix := S.filter (fun c =>
      ActiveOnHead P H S x c ∧ MatchesExtPrefix qAt eAt c y_pre ∧
      (q ^ e ∣ extPart P H c.2) ∧ 1 < extPart P H c.2 / q ^ e ∧
      (extPart P H c.2 / q ^ e) ∣ extMod qAt eAt j.val)
    have hsub : Fe ⊆ Fpure ∪ Fmix := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_st, hfe⟩
      rcases Finset.mem_filter.mp hc_st with ⟨hcS, hact, hst, hmat⟩
      have hdec := stageRow_extPart_decomp P H qAt eAt m S hvd hS c hcS j hst
      rw [hfe] at hdec
      rcases hdec with ⟨_, hpow_dvd, hd'_dvd⟩
      have hd'_pos : 0 < extPart P H c.2 / q ^ e := by
        have hc_pos : 0 < c.2 := by have := (hS.1 c hcS).1; omega
        have hext_pos : 0 < extPart P H c.2 := by
          by_contra h0
          have hext0 : extPart P H c.2 = 0 := by omega
          have hmul := extPart_mul_headPart P H c.2
          rw [hext0, mul_zero] at hmul
          omega
        exact Nat.div_pos (Nat.le_of_dvd hext_pos hpow_dvd) (pow_pos hq_pos e)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd'_pos) with hd1 | hdgt1
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcS, hact, ?_⟩)
        have hd1' : extPart P H c.2 / q ^ e = 1 := by omega
        have hmul := Nat.mul_div_cancel' hpow_dvd
        rw [hd1', mul_one] at hmul
        exact hmul.symm
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hcS, hact, hmat, hpow_dvd, hdgt1, hd'_dvd⟩)
    -- Injectivity of `c ↦ extPart P H c.2 / q^e` on `Fmix` via `¬ HasRepeatedMixedCofactorOnLiveFibre`:
    have hinj : Set.InjOn (fun c : Row => extPart P H c.2 / q ^ e) Fmix := by
      intro c1 hc1 c2 hc2 heq_div
      dsimp only at heq_div
      by_contra hne
      rcases Finset.mem_filter.mp hc1 with ⟨hc1S, hact1, _, hpow1, hd1, hdvd1⟩
      rcases Finset.mem_filter.mp hc2 with ⟨hc2S, hact2, _, hpow2, _, _⟩
      have hext_eq : extPart P H c1.2 = extPart P H c2.2 := by
        calc extPart P H c1.2 = q ^ e * (extPart P H c1.2 / q ^ e) := (Nat.mul_div_cancel' hpow1).symm
          _ = q ^ e * (extPart P H c2.2 / q ^ e) := by rw [heq_div]
          _ = extPart P H c2.2 := Nat.mul_div_cancel' hpow2
      have hmod_ne : c1.2 ≠ c2.2 := hS.2 c1 hc1S c2 hc2S hne
      have h2p := exists_two_ext_primes_of_mixed hvd j
        (extPart P H c1.2 / q ^ e) e hd1 hdvd1 (Finset.mem_Icc.mp he).1
      rcases h2p with ⟨q1, q2, hq1p, hq2p, hqne, hq1nP, hq2nP, hq12dvd⟩
      rw [Nat.div_mul_cancel hpow1] at hq12dvd
      exact hnorep ⟨x, hlive, c1, hc1S, c2, hc2S, hmod_ne, hact1, hact2, hext_eq,
        q1, q2, hq1p, hq2p, hqne, hq1nP, hq2nP, hq12dvd⟩
    have hmix_card : Fmix.card = (mixedStageCofactors P H qAt eAt S x j.val y_pre e).card := by
      unfold mixedStageCofactors
      exact (Finset.card_image_of_injOn hinj).symm
    calc Fe.card ≤ (Fpure ∪ Fmix).card := Finset.card_le_card hsub
      _ ≤ Fpure.card + Fmix.card := Finset.card_union_le Fpure Fmix
      _ = pureStageCount P H qAt S x j.val e +
            (mixedStageCofactors P H qAt eAt S x j.val y_pre e).card := by
          rw [hmix_card]; rfl
  unfold stageCovFrac
  calc μ.prob (StageHit P H qAt eAt m S x j.val y_pre)
      ≤ ∑ c ∈ stageRows, (1 : ℚ) / ((q : ℚ) ^ (c.2.factorization q)) := by
        rw [← Finset.sum_congr rfl hprob_c]; exact hcov
    _ = ∑ e ∈ Finset.Icc 1 E,
          ((stageRows.filter (fun c => c.2.factorization q = e)).card : ℚ) / ((q : ℚ) ^ e) := hpart
    _ ≤ ∑ e ∈ Finset.Icc 1 E,
          ((pureStageCount P H qAt S x j.val e : ℚ)
            + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) / ((q : ℚ) ^ e) := by
        refine Finset.sum_le_sum ?_
        intro e he
        have hleQ : ((stageRows.filter (fun c => c.2.factorization q = e)).card : ℚ) ≤
            (pureStageCount P H qAt S x j.val e : ℚ) +
              ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ) := by
          exact_mod_cast hcard_le e he
        exact div_le_div_of_nonneg_right hleQ (by positivity)

private lemma hinge_e_jensen (q E : ℕ) (hq : 2 ≤ q) (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (a : ℕ → ℚ) :
    hinge ((∑ e ∈ Finset.Icc 1 E, a e / ((q : ℚ) ^ e)) - δ) / (1 - δ)
      ≤ ∑ e ∈ Finset.Icc 1 E,
          ((1 / (1 - δ)) / ((q : ℚ) ^ e)) * hinge (a e - ((q : ℚ) - 1) * δ) := by
  have h1d : 0 < 1 - δ := by linarith
  have hgeom_le : ∑ e ∈ Finset.Icc 1 E, ((q : ℚ) - 1) / ((q : ℚ) ^ e) ≤ 1 := by
    have hg := geom_sum_rat_le q hq 1 E le_rfl
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
      have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
      linarith
    simp only [Nat.sub_self, pow_zero, mul_one] at hg
    have hmul := mul_le_mul_of_nonneg_left hg (le_of_lt hq1)
    rw [Finset.mul_sum] at hmul
    have h1 : ((q : ℚ) - 1) * (1 / ((q : ℚ) - 1)) = 1 := by field_simp [ne_of_gt hq1]
    rw [h1] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl (fun e _ => by ring)
  have hsub_le :
      (∑ e ∈ Finset.Icc 1 E, a e / ((q : ℚ) ^ e)) - δ ≤
      ∑ e ∈ Finset.Icc 1 E, (a e - ((q : ℚ) - 1) * δ) / ((q : ℚ) ^ e) := by
    have hmul : (∑ e ∈ Finset.Icc 1 E, ((q : ℚ) - 1) / ((q : ℚ) ^ e)) * δ ≤ 1 * δ :=
      mul_le_mul_of_nonneg_right hgeom_le hδ0
    rw [Finset.sum_mul, one_mul] at hmul
    have hrew : ∑ e ∈ Finset.Icc 1 E, (a e - ((q : ℚ) - 1) * δ) / ((q : ℚ) ^ e) =
        (∑ e ∈ Finset.Icc 1 E, a e / ((q : ℚ) ^ e)) -
        ∑ e ∈ Finset.Icc 1 E, ((q : ℚ) - 1) / ((q : ℚ) ^ e) * δ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e _ => by ring)
    rw [hrew]
    linarith
  have hhinge_le :
      hinge ((∑ e ∈ Finset.Icc 1 E, a e / ((q : ℚ) ^ e)) - δ) ≤
      ∑ e ∈ Finset.Icc 1 E, (1 / ((q : ℚ) ^ e)) * hinge (a e - ((q : ℚ) - 1) * δ) := by
    calc hinge ((∑ e ∈ Finset.Icc 1 E, a e / ((q : ℚ) ^ e)) - δ)
        ≤ hinge (∑ e ∈ Finset.Icc 1 E, (a e - ((q : ℚ) - 1) * δ) / ((q : ℚ) ^ e)) :=
          hinge_mono hsub_le
      _ ≤ ∑ e ∈ Finset.Icc 1 E, hinge ((a e - ((q : ℚ) - 1) * δ) / ((q : ℚ) ^ e)) :=
          hinge_sum_le _ _
      _ = ∑ e ∈ Finset.Icc 1 E, (1 / ((q : ℚ) ^ e)) * hinge (a e - ((q : ℚ) - 1) * δ) := by
          refine Finset.sum_congr rfl ?_
          intro e _
          have hqe_pos : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ e) := by positivity
          rw [← hinge_mul_nonneg hqe_pos]
          congr 1; ring
  calc hinge ((∑ e ∈ Finset.Icc 1 E, a e / ((q : ℚ) ^ e)) - δ) / (1 - δ)
      ≤ (∑ e ∈ Finset.Icc 1 E, (1 / ((q : ℚ) ^ e)) * hinge (a e - ((q : ℚ) - 1) * δ)) / (1 - δ) :=
        div_le_div_of_nonneg_right hhinge_le (le_of_lt h1d)
    _ = ∑ e ∈ Finset.Icc 1 E, ((1 / (1 - δ)) / ((q : ℚ) ^ e)) * hinge (a e - ((q : ℚ) - 1) * δ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun e _ => by ring)

private lemma mixed_stage_bound_by_extVec {n : ℕ} (P H : Fin n → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp P H qAt eAt m S) (hS : DistinctOddModuliGtOne S)
    (hnorep : ¬ HasRepeatedMixedCofactorOnLiveFibre P H S)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1)
    (x : HeadSpace P H S) (hlive : liveHeadFibre P H S x)
    (j : Fin m) (e : ℕ) (he : e ∈ Finset.Icc 1 (eAt j.val))
    (G_j : Fin j.val → UnitGrid)
    (hcov : ∀ (i : Fin j.val) (a : Fin (eAt i.val + 1)), (G_j i).covers (stageCap qAt δ i.val a.val))
    (t : ℚ) :
    (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
      (fun y_pre => hinge ((1 + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) - t))
      ≤ ∑ u : (∀ i : Fin j.val, Fin (G_j i).m),
          gridProdWeight G_j u * hinge (alignedExtProd qAt eAt δ j.val G_j u - t) := by
  classical
  let ι := ∀ i : Fin j.val, Fin (eAt i.val + 1)
  let divOf : ι → ℕ := fun v => ∏ i : Fin j.val, (qAt i.val) ^ (v i).val
  let v0 : ι := fun _ => ⟨0, Nat.succ_pos _⟩
  let A : ∀ i : Fin j.val, ι → Fin (StageMod qAt eAt i.val) → Prop := fun i v z =>
    if v = v0 then True
    else ∃ c ∈ S, ActiveOnHead P H S x c ∧ extPart P H c.2 = divOf v * (qAt j.val) ^ e ∧
      (((qAt i.val) ^ (v i).val : ℕ) : ℤ) ∣ (z.val : ℤ) - c.1
  let r : Fin j.val → ι → ℚ := fun i v => stageCap qAt δ i.val (v i).val
  -- Verify `1 + |mixedStageCofactors| ≤ ∑ v : ι, ∏ i, indQ (A i v (y_pre i))`
  have hpointwise : ∀ y_pre : ExtPrefix qAt eAt j.val,
      (1 : ℚ) + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ) ≤
        ∑ v : ι, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y_pre i)) := by
    intro y_pre
    have hv0_term : (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v0 (y_pre i)) = 1 := by
      simp [A, indQ]
    let vecOf : ℕ → ι := fun d' i =>
      ⟨min (d'.factorization (qAt i.val)) (eAt i.val), Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hvec_mem : ∀ d' ∈ mixedStageCofactors P H qAt eAt S x j.val y_pre e,
        vecOf d' ≠ v0 ∧ divOf (vecOf d') = d' ∧
        (1 : ℚ) * ∏ i : Fin j.val, indQ (A i (vecOf d') (y_pre i)) = 1 := by
      intro d' hd'
      unfold mixedStageCofactors at hd'
      rcases Finset.mem_image.mp hd' with ⟨c, hcF, rfl⟩
      rcases Finset.mem_filter.mp hcF with ⟨hcS, hact, hmat, hpow_dvd, hd1, hdvd_em⟩
      set d0 := extPart P H c.2 / (qAt j.val) ^ e
      have hd0_ne : d0 ≠ 0 := by omega
      have hemj_ne : extMod qAt eAt j.val ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ =>
          pow_ne_zero _ (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1.ne_zero)
      have hfac_le : ∀ i : Fin j.val, d0.factorization (qAt i.val) ≤ eAt i.val := by
        intro i
        have h1 := (Nat.factorization_le_iff_dvd hd0_ne hemj_ne).mpr hdvd_em (qAt i.val)
        have h2 := factorization_extMod qAt eAt j.val
          (fun l => (hvd.2.2.1 ⟨l.val, lt_trans l.isLt j.isLt⟩).1)
          (fun a b hab => hvd.2.2.2.1 ⟨a.val, lt_trans a.isLt j.isLt⟩
            ⟨b.val, lt_trans b.isLt j.isLt⟩ hab) i
        rw [h2] at h1
        exact h1
      have hdiv_eq : divOf (vecOf d0) = d0 := by
        have hdiv_ne : divOf (vecOf d0) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i _ =>
            pow_ne_zero _ (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1.ne_zero)
        apply Nat.eq_of_factorization_eq hdiv_ne hd0_ne
        intro p
        by_cases hp_in : ∃ i : Fin j.val, p = qAt i.val
        · rcases hp_in with ⟨i, rfl⟩
          have h1 : (divOf (vecOf d0)).factorization (qAt i.val) = (vecOf d0 i).val := by
            dsimp only [divOf]
            rw [Nat.factorization_prod (fun k _ =>
              pow_ne_zero _ (hvd.2.2.1 ⟨k.val, lt_trans k.isLt j.isLt⟩).1.ne_zero)]
            simp only [Finset.sum_apply']
            rw [Finset.sum_eq_single i]
            · rw [(hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1.factorization_pow,
                Finsupp.single_eq_same]
            · intro k _ hki
              have hqne : qAt k.val ≠ qAt i.val := by
                rcases lt_or_gt_of_ne hki with hlt | hgt
                · exact ne_of_lt (hvd.2.2.2.1 ⟨k.val, lt_trans k.isLt j.isLt⟩
                    ⟨i.val, lt_trans i.isLt j.isLt⟩ hlt)
                · exact ne_of_gt (hvd.2.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩
                    ⟨k.val, lt_trans k.isLt j.isLt⟩ hgt)
              rw [(hvd.2.2.1 ⟨k.val, lt_trans k.isLt j.isLt⟩).1.factorization_pow,
                Finsupp.single_eq_of_ne hqne.symm]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          rw [h1]
          dsimp only [vecOf]
          exact min_eq_left (hfac_le i)
        · by_cases hpp : p.Prime
          · have h0L : (divOf (vecOf d0)).factorization p = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd ?_
              intro hd
              dsimp only [divOf] at hd
              rw [hpp.prime.dvd_finsetProd_iff] at hd
              rcases hd with ⟨i, _, hdi⟩
              have heq := (Nat.prime_dvd_prime_iff_eq hpp
                (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1).mp (hpp.dvd_of_dvd_pow hdi)
              exact hp_in ⟨i, heq⟩
            have h0R : d0.factorization p = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd ?_
              intro hd
              have hd_em := dvd_trans hd hdvd_em
              unfold extMod StageMod at hd_em
              rw [hpp.prime.dvd_finsetProd_iff] at hd_em
              rcases hd_em with ⟨i, _, hdi⟩
              have heq := (Nat.prime_dvd_prime_iff_eq hpp
                (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1).mp (hpp.dvd_of_dvd_pow hdi)
              exact hp_in ⟨i, heq⟩
            rw [h0L, h0R]
          · rw [fac_zero_of_not_prime _ _ hpp,
              fac_zero_of_not_prime _ _ hpp]
      have hv_ne : vecOf d0 ≠ v0 := by
        intro heq
        rw [heq] at hdiv_eq
        have : divOf v0 = 1 := by simp [divOf, v0]
        rw [this] at hdiv_eq
        omega
      refine ⟨hv_ne, hdiv_eq, ?_⟩
      rw [one_mul]
      refine Finset.prod_eq_one ?_
      intro i _
      have hAi : A i (vecOf d0) (y_pre i) := by
        dsimp only [A]
        simp only [hv_ne, ↓reduceIte]
        refine ⟨c, hcS, hact, ?_, ?_⟩
        · rw [hdiv_eq, mul_comm, Nat.mul_div_cancel' hpow_dvd]
        · have hv_le : (vecOf d0 i).val ≤ c.2.factorization (qAt i.val) := by
            dsimp only [vecOf]
            rw [min_eq_left (hfac_le i)]
            have hd0_dvd_c : d0 ∣ c.2 := by
              have h1 : d0 ∣ extPart P H c.2 := Nat.div_dvd_of_dvd hpow_dvd
              have h2 : extPart P H c.2 ∣ c.2 := ⟨headPart P H c.2, by rw [mul_comm, extPart_mul_headPart]⟩
              exact dvd_trans h1 h2
            have hc_ne : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
            exact (Nat.factorization_le_iff_dvd hd0_ne hc_ne).mpr hd0_dvd_c (qAt i.val)
          exact dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow (qAt i.val) hv_le)) (hmat i)
      simp [indQ, hAi]
    -- Fix the clean `hdiv_eq` proof without the unreachable branch by handling `p.Prime` cleanly:
    let S_img : Finset ι :=
      insert v0 ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).image vecOf)
    have hcard_img : S_img.card =
        1 + (mixedStageCofactors P H qAt eAt S x j.val y_pre e).card := by
      have hv0_not : v0 ∉ (mixedStageCofactors P H qAt eAt S x j.val y_pre e).image vecOf := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨d', hd', heq⟩
        exact (hvec_mem d' hd').1 heq
      have hinj_vec : Set.InjOn vecOf (mixedStageCofactors P H qAt eAt S x j.val y_pre e) := by
        intro d1 hd1 d2 hd2 heq
        have h1 := (hvec_mem d1 hd1).2.1
        have h2 := (hvec_mem d2 hd2).2.1
        rw [← h1, ← h2, heq]
      rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injOn hinj_vec, add_comm]
    have hsum_img : ∑ v ∈ S_img, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y_pre i)) =
        (S_img.card : ℚ) := by
      have hall1 : ∀ v ∈ S_img, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y_pre i)) = 1 := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hmem
        · exact hv0_term
        · rcases Finset.mem_image.mp hmem with ⟨d', hd', rfl⟩
          exact (hvec_mem d' hd').2.2
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc (1 : ℚ) + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)
        = (S_img.card : ℚ) := by exact_mod_cast hcard_img.symm
      _ = ∑ v ∈ S_img, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y_pre i)) := hsum_img.symm
      _ ≤ ∑ v : ι, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y_pre i)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun v =>
            mul_nonneg zero_le_one (Finset.prod_nonneg (fun i _ => indQ_nonneg _)))
  -- Verify per-stage conditional cap on `A i v` using `¬ HasRepeatedMixedCofactorOnLiveFibre`:
  have hcap : ∀ (i : Fin j.val) (v : ι) (y_pre : ExtPrefix qAt eAt i.val),
      (distortProb (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hvd.2.1 i.val) (eAt i.val)))
        (StageHit P H qAt eAt m S x i.val y_pre) (δ i.val) (hδ i.val).1 (hδ i.val).2).prob
        (A i v) ≤ r i v := by
    intro i v y_pre
    dsimp only [r, stageCap]
    by_cases hv_i0 : (v i).val = 0
    · simp only [hv_i0, ↓reduceIte]
      exact finprob_prob_le_one _ _
    · simp only [hv_i0, ↓reduceIte]
      by_cases hv_eq : v = v0
      · subst hv_eq; simp [v0] at hv_i0
      · by_cases hex : ∃ c ∈ S, ActiveOnHead P H S x c ∧ extPart P H c.2 = divOf v * (qAt j.val) ^ e
        · rcases hex with ⟨c0, hc0S, hact0, hext0⟩
          have hsub_A : ∀ z : Fin (StageMod qAt eAt i.val),
              A i v z → (((qAt i.val) ^ (v i).val : ℕ) : ℤ) ∣ (z.val : ℤ) - c0.1 := by
            intro z hAz
            dsimp only [A] at hAz
            simp only [hv_eq, ↓reduceIte] at hAz
            rcases hAz with ⟨c1, hc1S, hact1, hext1, hz1⟩
            have hc_eq : c1 = c0 := by
              by_contra hne
              have hmod_ne := hS.2 c1 hc1S c0 hc0S hne
              have hd_gt1 : 1 < divOf v := by
                have hqi_gt1 : 1 < qAt i.val := (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1.one_lt
                have hpow_gt1 : 1 < (qAt i.val) ^ (v i).val :=
                  one_lt_pow₀ hqi_gt1 hv_i0
                have hpow_dvd : (qAt i.val) ^ (v i).val ∣ divOf v :=
                  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
                have hdiv_pos : 0 < divOf v :=
                  Finset.prod_pos (fun l _ => pow_pos (hvd.2.1 l.val) _)
                exact lt_of_lt_of_le hpow_gt1 (Nat.le_of_dvd hdiv_pos hpow_dvd)
              have hd_dvd : divOf v ∣ extMod qAt eAt j.val := by
                unfold extMod StageMod
                refine Finset.prod_dvd_prod_of_dvd _ _ (fun l _ =>
                  Nat.pow_dvd_pow (qAt l.val) (Nat.lt_succ_iff.mp (v l).isLt))
              rcases exists_two_ext_primes_of_mixed hvd j (divOf v) e
                hd_gt1 hd_dvd (Finset.mem_Icc.mp he).1 with
                ⟨q1, q2, hq1p, hq2p, hqne, hq1nP, hq2nP, hq12⟩
              exact hnorep ⟨x, hlive, c1, hc1S, c0, hc0S, hmod_ne, hact1, hact0,
                hext1.trans hext0.symm, q1, q2, hq1p, hq2p, hqne, hq1nP, hq2nP, by rw [hext1]; exact hq12⟩
            subst hc_eq
            exact hz1
          have hle1 := finprob_prob_mono
            (distortProb (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hvd.2.1 i.val) (eAt i.val)))
              (StageHit P H qAt eAt m S x i.val y_pre) (δ i.val) (hδ i.val).1 (hδ i.val).2)
            (A i v) (fun z => (((qAt i.val) ^ (v i).val : ℕ) : ℤ) ∣ (z.val : ℤ) - c0.1) hsub_A
          have hle2 := distortProb_prob_le_cap
            (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hvd.2.1 i.val) (eAt i.val)))
            (StageHit P H qAt eAt m S x i.val y_pre)
            (fun z => (((qAt i.val) ^ (v i).val : ℕ) : ℤ) ∣ (z.val : ℤ) - c0.1)
            (δ i.val) (hδ i.val).1 (hδ i.val).2
          have hunif := unifFinProb_inClass_prime_pow (qAt i.val) (eAt i.val) (v i).val
            (hvd.2.1 i.val) (Nat.lt_succ_iff.mp (v i).isLt) c0.1
          have hle2' : (distortProb (unifFinProb (StageMod qAt eAt i.val)
                (pow_pos (hvd.2.1 i.val) (eAt i.val)))
              (StageHit P H qAt eAt m S x i.val y_pre) (δ i.val) (hδ i.val).1 (hδ i.val).2).prob
              (fun z => (((qAt i.val) ^ (v i).val : ℕ) : ℤ) ∣ (z.val : ℤ) - c0.1) ≤
              min 1 ((1 / (1 - δ i.val)) / ((qAt i.val : ℚ) ^ (v i).val)) := by
            unfold StageMod at hle2
            rw [hunif] at hle2
            have heq : (1 / (1 - δ i.val)) * (1 / (qAt i.val : ℚ) ^ (v i).val) =
                (1 / (1 - δ i.val)) / (qAt i.val : ℚ) ^ (v i).val := by ring
            rw [heq] at hle2
            exact hle2
          exact hle1.trans hle2'
        · have hemp : ∀ z, ¬ A i v z := by
            intro z hAz
            dsimp only [A] at hAz
            simp only [hv_eq, ↓reduceIte] at hAz
            rcases hAz with ⟨c, hcS, hact, hext, _⟩
            exact hex ⟨c, hcS, hact, hext⟩
          have h0 : (distortProb (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hvd.2.1 i.val) (eAt i.val)))
              (StageHit P H qAt eAt m S x i.val y_pre) (δ i.val) (hδ i.val).1 (hδ i.val).2).prob (A i v) = 0 := by
            unfold FinProb.prob
            have hf : Finset.univ.filter (A i v) = ∅ := by
              ext z; simp [hemp z]
            rw [hf, Finset.sum_empty]
          rw [h0]
          refine le_min zero_le_one ?_
          have h1d : 0 < 1 - δ i.val := by linarith [(hδ i.val).2]
          positivity
  let μ_j := seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val
  have halign : μ_j.exp (fun y => hinge ((∑ v : ι, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y i))) - t)) ≤
      ∑ u : (∀ i : Fin j.val, Fin (G_j i).m),
        gridProdWeight G_j u * hinge (alignedExtProd qAt eAt δ j.val G_j u - t) := by
    have h0 := seqDistProb_convex_alignment P H qAt eAt m S hvd.2.1 δ hδ x j.val
      (fun _ : ι => (1 : ℚ)) t A r G_j (fun _ => zero_le_one) (fun i v => hcov i (v i)) hcap
    have hfactor : ∀ u : (∀ i : Fin j.val, Fin (G_j i).m),
        (∑ v : ι, (1 : ℚ) * ∏ i : Fin j.val, indQ ((G_j i).b (u i).succ ≤ r i v)) =
          alignedExtProd qAt eAt δ j.val G_j u := by
      intro u
      let f : ∀ i : Fin j.val, Fin (eAt i.val + 1) → ℚ :=
        fun i a => indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val a.val)
      have hps : (∑ v : ι, ∏ i : Fin j.val, f i (v i)) =
          ∏ i : Fin j.val, ∑ a : Fin (eAt i.val + 1), f i a := (Fintype.prod_sum f).symm
      have hlhs : (∑ v : ι, (1 : ℚ) * ∏ i : Fin j.val, indQ ((G_j i).b (u i).succ ≤ r i v)) =
          ∑ v : ι, ∏ i : Fin j.val, f i (v i) :=
        Finset.sum_congr rfl (fun v _ => one_mul _)
      rw [hlhs, hps]
      rfl
    simp_rw [hfactor] at h0
    exact h0
  have hmono : μ_j.exp
        (fun y_pre => hinge ((1 + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) - t)) ≤
      μ_j.exp (fun y_pre => hinge ((∑ v : ι, (1 : ℚ) * ∏ i : Fin j.val, indQ (A i v (y_pre i))) - t)) := by
    unfold FinProb.exp
    refine Finset.sum_le_sum (fun y_pre _ =>
      mul_le_mul_of_nonneg_left (hinge_mono (sub_le_sub_right (hpointwise y_pre) t)) (μ_j.nonneg y_pre))
  exact hmono.trans halign

private theorem clause3_no_repeat_decoupled_master : NoRepeatDecoupledMasterProp := by
  intro n P H qAt eAt m S hne hvd δ hδ G hcov hS hGcov
  constructor
  · intro hnorep
    refine ⟨fun x hlive j y_pre =>
      stageCovFrac_le_pure_plus_mixed P H qAt eAt m S hvd hS hnorep x hlive j y_pre, ?_⟩
    have hmaster := (clause2_seq_dist_and_master_covering P H qAt eAt m S hne hvd δ hδ hcov hS).2
    -- Bound each `(x, j)` stage expectation via `stageCovFrac_le`, `hinge_e_jensen`, and `mixed_stage_bound_by_extVec`!
    have hstage_le : ∀ x : HeadSpace P H S, liveHeadFibre P H S x → ∀ j : Fin m,
        (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
          (fun y_pre => hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val)
            / (1 - δ j.val)) ≤
        ∑ e ∈ Finset.Icc 1 (eAt j.val),
          ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
            ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
              gridProdWeight (G j) u *
                hinge ((pureStageCount P H qAt S x j.val e : ℚ) +
                  alignedExtProd qAt eAt δ j.val (G j) u -
                  ((((qAt j.val : ℚ) - 1) * δ j.val) + 1)) := by
      intro x hlive j
      have hq2 : 2 ≤ qAt j.val := (hvd.2.2.1 j).1.two_le
      have h1d : 0 < 1 - δ j.val := by linarith [(hδ j.val).2]
      have hpw : ∀ y_pre : ExtPrefix qAt eAt j.val,
          hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val) / (1 - δ j.val) ≤
          ∑ e ∈ Finset.Icc 1 (eAt j.val),
            ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
              hinge ((1 + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) -
                ((((qAt j.val : ℚ) - 1) * δ j.val + 1) - (pureStageCount P H qAt S x j.val e : ℚ))) := by
        intro y_pre
        have h1 := stageCovFrac_le_pure_plus_mixed P H qAt eAt m S hvd hS hnorep x hlive j y_pre
        have h2 := hinge_e_jensen (qAt j.val) (eAt j.val) hq2 (δ j.val) (hδ j.val).1 (hδ j.val).2
          (fun e => (pureStageCount P H qAt S x j.val e : ℚ) +
            ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ))
        calc hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val) / (1 - δ j.val)
            ≤ hinge ((∑ e ∈ Finset.Icc 1 (eAt j.val),
                ((pureStageCount P H qAt S x j.val e : ℚ) +
                  ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) /
                ((qAt j.val : ℚ) ^ e)) - δ j.val) / (1 - δ j.val) :=
              div_le_div_of_nonneg_right (hinge_mono (sub_le_sub_right h1 _)) (le_of_lt h1d)
          _ ≤ ∑ e ∈ Finset.Icc 1 (eAt j.val),
                ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
                  hinge (((pureStageCount P H qAt S x j.val e : ℚ) +
                    ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) -
                    ((qAt j.val : ℚ) - 1) * δ j.val) := h2
          _ = _ := by
              refine Finset.sum_congr rfl (fun e _ => by congr 2; ring)
      calc (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre => hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val)
                / (1 - δ j.val))
          ≤ ∑ y_pre : ExtPrefix qAt eAt j.val,
              (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).pmf y_pre *
                ∑ e ∈ Finset.Icc 1 (eAt j.val),
                  ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
                    hinge ((1 + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) -
                      ((((qAt j.val : ℚ) - 1) * δ j.val + 1) - (pureStageCount P H qAt S x j.val e : ℚ))) :=
            Finset.sum_le_sum (fun y_pre _ =>
              mul_le_mul_of_nonneg_left (hpw y_pre) ((seqDistProb _ _ _ _ _ _ _ _ _ _ _).nonneg y_pre))
        _ = ∑ e ∈ Finset.Icc 1 (eAt j.val),
              ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
                (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                  (fun y_pre =>
                    hinge ((1 + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ)) -
                      ((((qAt j.val : ℚ) - 1) * δ j.val + 1) - (pureStageCount P H qAt S x j.val e : ℚ)))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            unfold FinProb.exp
            refine Finset.sum_congr rfl (fun e _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y_pre _ => by ring))
        _ ≤ ∑ e ∈ Finset.Icc 1 (eAt j.val),
              ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
                ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                  gridProdWeight (G j) u *
                    hinge (alignedExtProd qAt eAt δ j.val (G j) u -
                      ((((qAt j.val : ℚ) - 1) * δ j.val + 1) - (pureStageCount P H qAt S x j.val e : ℚ))) := by
            refine Finset.sum_le_sum ?_
            intro e he
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mixed_stage_bound_by_extVec P H qAt eAt m S hvd hS hnorep δ hδ x hlive j e he
              (G j) (hGcov j) _
        _ = _ := by
            refine Finset.sum_congr rfl (fun e _ => congrArg _ (Finset.sum_congr rfl (fun u _ => by
              congr 2; ring)))
    -- Swap finite sums cleanly via an algebraic sum-commutation helper:
    let μ_H := crtFibreMeasure P H S hne
    let sLive := Finset.univ.filter (liveHeadFibre P H S)
    have hstep_sum :
        ∑ x ∈ sLive, μ_H.pmf x *
          ∑ j : Fin m,
            (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre => hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val)
                / (1 - δ j.val)) ≤
        ∑ x ∈ sLive, μ_H.pmf x *
          ∑ j : Fin m, ∑ e ∈ Finset.Icc 1 (eAt j.val),
            ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
              ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                gridProdWeight (G j) u *
                  hinge ((pureStageCount P H qAt S x j.val e : ℚ) +
                    alignedExtProd qAt eAt δ j.val (G j) u -
                    ((((qAt j.val : ℚ) - 1) * δ j.val) + 1)) := by
      refine Finset.sum_le_sum (fun x hx =>
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun j _ => hstage_le x (Finset.mem_filter.mp hx).2 j))
          (μ_H.nonneg x))
    have hswap_all :
        ∑ x ∈ sLive, μ_H.pmf x *
          ∑ j : Fin m, ∑ e ∈ Finset.Icc 1 (eAt j.val),
            ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
              ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                gridProdWeight (G j) u *
                  hinge ((pureStageCount P H qAt S x j.val e : ℚ) +
                    alignedExtProd qAt eAt δ j.val (G j) u -
                    ((((qAt j.val : ℚ) - 1) * δ j.val) + 1)) =
        ∑ j : Fin m, ∑ e ∈ Finset.Icc 1 (eAt j.val),
          ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
            ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
              gridProdWeight (G j) u *
                ∑ x ∈ sLive, μ_H.pmf x *
                  hinge ((pureStageCount P H qAt S x j.val e : ℚ) +
                    alignedExtProd qAt eAt δ j.val (G j) u -
                    ((((qAt j.val : ℚ) - 1) * δ j.val) + 1)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro e _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro u _
      refine Finset.sum_congr rfl (fun x _ => by ring)
    unfold CoupledMasterRHS
    have h1 : (1 : ℚ) ≤ μ_H.prob (hitHeadMixed P H S) +
        ∑ x ∈ sLive, μ_H.pmf x *
          ∑ j : Fin m, ∑ e ∈ Finset.Icc 1 (eAt j.val),
            ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) ^ e)) *
              ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                gridProdWeight (G j) u *
                  hinge ((pureStageCount P H qAt S x j.val e : ℚ) +
                    alignedExtProd qAt eAt δ j.val (G j) u -
                    ((((qAt j.val : ℚ) - 1) * δ j.val) + 1)) :=
      hmaster.trans (add_le_add (le_refl (μ_H.prob (hitHeadMixed P H S))) hstep_sum)
    rw [hswap_all] at h1
    exact h1
  · -- Clause 3b: Pure Head Excess Domination on `G_H` by `alignedHeadProd`
    intro G_H hGHcov j e _he t
    classical
    let ι := ∀ i : Fin n, Fin (H i + 1)
    let hModOf : ι → ℕ := fun v => ∏ i : Fin n, (P i) ^ (v i).val
    let A : ∀ i : Fin n, ι → {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S} → Prop :=
      fun i v u => ∃ c ∈ S, headPart P H c.2 = hModOf v ∧ extPart P H c.2 = (qAt j.val) ^ e ∧
        (((P i) ^ (v i).val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1
    let r : Fin n → ι → ℚ := fun i v => headCapAt P i (v i).val
    have hpw_head : ∀ x : HeadSpace P H S,
        (pureStageCount P H qAt S x j.val e : ℚ) ≤
          ∑ v : ι, (1 : ℚ) * ∏ i : Fin n, indQ (A i v (x i)) := by
      intro x
      let Fpure := S.filter (fun c => ActiveOnHead P H S x c ∧ extPart P H c.2 = (qAt j.val) ^ e)
      let vecH : Row → ι := fun c i =>
        ⟨min (c.2.factorization (P i)) (H i), Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hfac_H : ∀ c ∈ Fpure, ∀ i : Fin n, c.2.factorization (P i) ≤ H i := by
        intro c hc i
        have hcS := (Finset.mem_filter.mp hc).1
        have hc_ne : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
        have hhm_ne : headMod P H ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hvd.1.1 l).1.ne_zero)
        have hem_ne : extMod qAt eAt m ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hvd.2.2.1 l).1.ne_zero)
        have h1 := (Nat.factorization_le_iff_dvd hc_ne (mul_ne_zero hhm_ne hem_ne)).mpr
          (hvd.2.2.2.2 c hcS) (P i)
        rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply,
          factorization_headMod P H hvd.1 i] at h1
        have h0 : (extMod qAt eAt m).factorization (P i) = 0 := by
          refine Nat.factorization_eq_zero_of_not_dvd ?_
          intro hd
          unfold extMod StageMod at hd
          rw [(hvd.1.1 i).1.prime.dvd_finsetProd_iff] at hd
          rcases hd with ⟨l, _, hdl⟩
          have heq := (Nat.prime_dvd_prime_iff_eq (hvd.1.1 i).1 (hvd.2.2.1 l).1).mp
            ((hvd.1.1 i).1.dvd_of_dvd_pow hdl)
          exact (hvd.2.2.1 l).2.2.2 ⟨i, heq⟩
        omega
      have hhead_eq : ∀ c ∈ Fpure, headPart P H c.2 = hModOf (vecH c) := by
        intro c hc
        have hcS := (Finset.mem_filter.mp hc).1
        have hc_ne : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
        have hp_ne : headPart P H c.2 ≠ 0 :=
          Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hc_ne))
        have hm_ne : hModOf (vecH c) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hvd.1.1 i).1.ne_zero)
        have hhm_ne : headMod P H ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hvd.1.1 l).1.ne_zero)
        apply Nat.eq_of_factorization_eq hp_ne hm_ne
        intro p
        unfold headPart
        rw [Nat.factorization_gcd hc_ne hhm_ne, Finsupp.inf_apply]
        by_cases hpp : p.Prime
        · by_cases hpP : ∃ i : Fin n, p = P i
          · rcases hpP with ⟨i, rfl⟩
            rw [factorization_headMod P H hvd.1 i, min_eq_left (hfac_H c hc i)]
            dsimp only [hModOf]
            rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ (hvd.1.1 k).1.ne_zero)]
            simp only [Finset.sum_apply']
            rw [Finset.sum_eq_single i]
            · rw [(hvd.1.1 i).1.factorization_pow, Finsupp.single_eq_same]
              dsimp only [vecH]
              exact (min_eq_left (hfac_H c hc i)).symm
            · intro k _ hki
              rw [(hvd.1.1 k).1.factorization_pow,
                Finsupp.single_eq_of_ne (fun h => hki (hvd.1.2 h).symm)]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · have h0H : (headMod P H).factorization p = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd ?_
              intro hd
              rw [prime_dvd_headMod_iff P H hvd.1 hpp] at hd
              rcases hd with ⟨i, rfl, _⟩
              exact hpP ⟨i, rfl⟩
            have h0M : (hModOf (vecH c)).factorization p = 0 := by
              refine Nat.factorization_eq_zero_of_not_dvd ?_
              intro hd
              dsimp only [hModOf] at hd
              rw [hpp.prime.dvd_finsetProd_iff] at hd
              rcases hd with ⟨i, _, hdi⟩
              have heq := (Nat.prime_dvd_prime_iff_eq hpp (hvd.1.1 i).1).mp (hpp.dvd_of_dvd_pow hdi)
              exact hpP ⟨i, heq⟩
            rw [h0H, min_eq_right (Nat.zero_le _), h0M]
        · rw [fac_zero_of_not_prime _ _ hpp,
            fac_zero_of_not_prime _ _ hpp,
            fac_zero_of_not_prime _ _ hpp, min_self]
      have hinj_vec : Set.InjOn vecH Fpure := by
        intro c1 hc1 c2 hc2 heq
        by_contra hne
        have hmod_ne := hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
        have h1 := extPart_mul_headPart P H c1.2
        have h2 := extPart_mul_headPart P H c2.2
        rw [hhead_eq c1 hc1, (Finset.mem_filter.mp hc1).2.2] at h1
        rw [hhead_eq c2 hc2, (Finset.mem_filter.mp hc2).2.2] at h2
        rw [heq] at h1
        exact hmod_ne (h1.symm.trans h2)
      have hall1 : ∀ v ∈ Fpure.image vecH, (1 : ℚ) * ∏ i : Fin n, indQ (A i v (x i)) = 1 := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
        rw [one_mul]
        refine Finset.prod_eq_one ?_
        intro i _
        have hAi : A i (vecH c) (x i) := by
          refine ⟨c, (Finset.mem_filter.mp hc).1, hhead_eq c hc,
            (Finset.mem_filter.mp hc).2.2, ?_⟩
          dsimp only [vecH]
          rw [min_eq_left (hfac_H c hc i)]
          exact (Finset.mem_filter.mp hc).2.1 i
        simp [indQ, hAi]
      have hcard : (Fpure.image vecH).card = pureStageCount P H qAt S x j.val e :=
        Finset.card_image_of_injOn hinj_vec
      calc (pureStageCount P H qAt S x j.val e : ℚ)
          = ((Fpure.image vecH).card : ℚ) := by exact_mod_cast hcard.symm
        _ = ∑ v ∈ Fpure.image vecH, (1 : ℚ) * ∏ i : Fin n, indQ (A i v (x i)) := by
            rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ v : ι, (1 : ℚ) * ∏ i : Fin n, indQ (A i v (x i)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v =>
              mul_nonneg zero_le_one (Finset.prod_nonneg (fun i _ => indQ_nonneg _)))
    -- Verify per-coordinate cap on `primeSurvProb` using `DistinctOddModuliGtOne S`:
    have hcap_H : ∀ (i : Fin n) (v : ι),
        (primeSurvProb (P i) (H i) S (hne i)).prob (A i v) ≤ r i v := by
      intro i v
      by_cases hex : ∃ c ∈ S, headPart P H c.2 = hModOf v ∧ extPart P H c.2 = (qAt j.val) ^ e
      · rcases hex with ⟨c0, hc0S, hh0, he0⟩
        have hsub : ∀ u : {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S},
            A i v u → (((P i) ^ (v i).val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1 := by
          rintro u ⟨c1, hc1S, hh1, he1, hu1⟩
          have hceq : c1 = c0 := by
            by_contra hne'
            have hmod_ne := hS.2 c1 hc1S c0 hc0S hne'
            have h1 := extPart_mul_headPart P H c1.2
            have h2 := extPart_mul_headPart P H c0.2
            rw [hh1, he1] at h1
            rw [hh0, he0] at h2
            exact hmod_ne (h1.symm.trans h2)
          subst hceq
          exact hu1
        exact (finprob_prob_mono _ (A i v) _ hsub).trans
          (primeSurvProb_cylinder_le S hS (P i) (H i) (hvd.1.1 i).1 (hvd.1.1 i).2 (hne i)
            (v i).val (Nat.lt_succ_iff.mp (v i).isLt) c0.1)
      · have h0 : (primeSurvProb (P i) (H i) S (hne i)).prob (A i v) = 0 := by
          unfold FinProb.prob
          have hf : Finset.univ.filter (A i v) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨c, hcS, hh, he', _⟩
            exact hex ⟨c, hcS, hh, he'⟩
          rw [hf, Finset.sum_empty]
        rw [h0]
        dsimp only [r, headCapAt, headCap]
        split_ifs
        · norm_num
        · refine le_min zero_le_one ?_
          have hp3 : 3 ≤ P i := prime_odd_ge_three (hvd.1.1 i).1 (hvd.1.1 i).2
          have hp3Q : (3 : ℚ) ≤ P i := by exact_mod_cast hp3
          exact div_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
    have halign := finProbPi_convex_alignment n
      (fun i => {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S})
      (fun i => primeSurvProb (P i) (H i) S (hne i))
      (fun _ : ι => (1 : ℚ)) t A r G_H (fun _ => zero_le_one)
      (fun i v => hGHcov i (v i)) hcap_H
    have hfactor : ∀ v : (∀ i : Fin n, Fin (G_H i).m),
        (∑ w : ι, (1 : ℚ) * ∏ i : Fin n, indQ ((G_H i).b (v i).succ ≤ r i w)) =
          alignedHeadProd P H G_H v := by
      intro v
      let f : ∀ i : Fin n, Fin (H i + 1) → ℚ :=
        fun i a => indQ ((G_H i).b (v i).succ ≤ headCapAt P i a.val)
      have hps : (∑ w : ι, ∏ i : Fin n, f i (w i)) =
          ∏ i : Fin n, ∑ a : Fin (H i + 1), f i a := (Fintype.prod_sum f).symm
      have hlhs : (∑ w : ι, (1 : ℚ) * ∏ i : Fin n, indQ ((G_H i).b (v i).succ ≤ r i w)) =
          ∑ w : ι, ∏ i : Fin n, f i (w i) :=
        Finset.sum_congr rfl (fun w _ => one_mul _)
      rw [hlhs, hps]
      rfl
    simp_rw [hfactor] at halign
    let μ_H := crtFibreMeasure P H S hne
    let μ_pi := finProbPi (fun i => primeSurvProb (P i) (H i) S (hne i))
    have heq_pi : μ_H = μ_pi := by
      cases n <;> rfl
    have hstep_sub : ∑ x ∈ Finset.univ.filter (liveHeadFibre P H S),
        μ_H.pmf x * hinge ((pureStageCount P H qAt S x j.val e : ℚ) - t) ≤
        μ_H.exp (fun x => hinge ((pureStageCount P H qAt S x j.val e : ℚ) - t)) :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => mul_nonneg (μ_H.nonneg x) (hinge_nonneg _))
    have hstep_pw : μ_pi.exp (fun x => hinge ((pureStageCount P H qAt S x j.val e : ℚ) - t)) ≤
        μ_pi.exp (fun x => hinge ((∑ v : ι, (1 : ℚ) * ∏ i : Fin n, indQ (A i v (x i))) - t)) := by
      unfold FinProb.exp
      refine Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (hinge_mono (sub_le_sub_right (hpw_head x) t)) (μ_pi.nonneg x))
    rw [heq_pi] at hstep_sub
    exact (hstep_sub.trans hstep_pw).trans halign

-- ============================================================================
-- Section E: Clauses 4 & 5 — Concrete `G_sh(S)` Equivalence, Edge Forcing,
--            & End-to-End Unique `{11, 13}` Closure Directly on `S`
-- ============================================================================

private lemma prime_ge7_of_odd_ne35 {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hne3 : q ≠ 3) (hne5 : q ≠ 5) : 7 ≤ q := by
  have hge3 := prime_odd_ge_three hq hodd
  rcases hodd with ⟨k, hk⟩
  omega

private theorem clause4_concrete_gsh_equiv_and_edge_forcing :
    ConcreteGshEquivAndEdgeForcingProp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (4a) Concrete `GshEdges` finiteness equivalence
    intro S A hgt1
    constructor
    · intro e he
      classical
      unfold GshEdges at he
      rcases Finset.mem_filter.mp he with ⟨hpow, q1, q2, rfl, hsh⟩
      refine ⟨(Finset.mem_powersetCard.mp hpow).2, ?_⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact ⟨hsh.1, hsh.2.2.1⟩
      · exact ⟨hsh.2.1, hsh.2.2.2.1⟩
    · constructor
      · intro hvc e he
        classical
        unfold GshEdges at he
        rcases Finset.mem_filter.mp he with ⟨_, q1, q2, rfl, hsh⟩
        rcases hvc q1 q2 hsh with h1 | h2
        · exact ⟨q1, by simp, h1⟩
        · exact ⟨q2, by simp, h2⟩
      · intro hcov q1 q2 hsh
        classical
        rcases hsh with ⟨hq1p, hq2p, hq17, hq27, hne, c1, hc1S, c2, hc2S, hmod_ne, hdvd⟩
        have hq1_mem : q1 ∈ coveringPrimesGe7 S := by
          unfold coveringPrimesGe7
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c1, hc1S, ?_⟩, hq17⟩
          refine Nat.mem_primeFactors.mpr ⟨hq1p, ?_, by have := hgt1 c1 hc1S; omega⟩
          exact dvd_trans (dvd_mul_right q1 q2) (dvd_trans hdvd (Nat.gcd_dvd_left c1.2 c2.2))
        have hq2_mem : q2 ∈ coveringPrimesGe7 S := by
          unfold coveringPrimesGe7
          refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c1, hc1S, ?_⟩, hq27⟩
          refine Nat.mem_primeFactors.mpr ⟨hq2p, ?_, by have := hgt1 c1 hc1S; omega⟩
          exact dvd_trans (dvd_mul_left q2 q1) (dvd_trans hdvd (Nat.gcd_dvd_left c1.2 c2.2))
        have he_mem : ({q1, q2} : Finset ℕ) ∈ GshEdges S := by
          unfold GshEdges
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
            q1, q2, rfl, hq1p, hq2p, hq17, hq27, hne, c1, hc1S, c2, hc2S, hmod_ne, hdvd⟩
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        rcases hcov {q1, q2} he_mem with ⟨q, hq_in, hqA⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
        rcases hq_in with rfl | rfl
        · exact Or.inl hqA
        · exact Or.inr hqA
  · -- (4b-1) `IsExactRepeatedHFreeCofactor → SharedModPrimeEdge` avoiding `Set.range P`
    intro n P S d _ h3 h5 hS hex
    rcases hex with ⟨_, hcop, ⟨q1, q2, hq1p, hq2p, hne, hq1d, hq2d⟩,
      c1, hc1S, c2, hc2S, hmod_ne, ⟨h1, hc1eq, _⟩, ⟨h2, hc2eq, _⟩⟩
    have hd_dvd_gcd : d ∣ Nat.gcd c1.2 c2.2 :=
      Nat.dvd_gcd ⟨h1, by rw [hc1eq, mul_comm]⟩ ⟨h2, by rw [hc2eq, mul_comm]⟩
    have hq12_dvd_d : q1 * q2 ∣ d :=
      ((Nat.coprime_primes hq1p hq2p).mpr hne).mul_dvd_of_dvd_of_dvd hq1d hq2d
    have hq1_notP : q1 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have hci := hcop (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))
      rw [hi] at hci
      exact hq1p.not_dvd_one (hci.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq1d)
    have hq2_notP : q2 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have hci := hcop (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))
      rw [hi] at hci
      exact hq2p.not_dvd_one (hci.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq2d)
    have hq1_odd : Odd q1 :=
      Odd.of_dvd_nat (hS.1 c1 hc1S).2 (dvd_trans hq1d ⟨h1, by rw [hc1eq, mul_comm]⟩)
    have hq2_odd : Odd q2 :=
      Odd.of_dvd_nat (hS.1 c1 hc1S).2 (dvd_trans hq2d ⟨h1, by rw [hc1eq, mul_comm]⟩)
    have hq17 : 7 ≤ q1 := prime_ge7_of_odd_ne35 hq1p hq1_odd
      (fun h => hq1_notP (h ▸ h3)) (fun h => hq1_notP (h ▸ h5))
    have hq27 : 7 ≤ q2 := prime_ge7_of_odd_ne35 hq2p hq2_odd
      (fun h => hq2_notP (h ▸ h3)) (fun h => hq2_notP (h ▸ h5))
    exact ⟨q1, q2, ⟨hq1p, hq2p, hq17, hq27, hne, c1, hc1S, c2, hc2S, hmod_ne,
      dvd_trans hq12_dvd_d hd_dvd_gcd⟩, hq1_notP, hq2_notP⟩
  · -- (4b-2) `HasRepeatedMixedCofactorOnLiveFibre → IsExactRepeatedHFreeCofactor`
    intro n P H S hP _ _ hS hfac_H hrep
    rcases hrep with ⟨x, _, c1, hc1S, c2, hc2S, hmod_ne, _, _, hext_eq,
      q1, q2, hq1p, hq2p, hqne, _, _, hq12dvd⟩
    let d := extPart P H c1.2
    have hc1_pos : 0 < c1.2 := by have := (hS.1 c1 hc1S).1; omega
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hmul := extPart_mul_headPart P H c1.2
      rw [show extPart P H c1.2 = 0 from hd0, mul_zero] at hmul
      omega
    have hd_gt1 : 1 < d := by
      have hq12_gt1 : 1 < q1 * q2 := by
        have := hq1p.one_lt; have := hq2p.one_lt; nlinarith
      exact lt_of_lt_of_le hq12_gt1 (Nat.le_of_dvd hd_pos hq12dvd)
    have hcop_P : ∀ p ∈ Finset.univ.image P, Nat.Coprime p d := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rw [(hP.1 i).1.coprime_iff_not_dvd]
      intro hdvd_d
      have hp_ne : headPart P H c1.2 ≠ 0 :=
        Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hc1_pos)
      have hhm_ne : headMod P H ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hP.1 l).1.ne_zero)
      have hsplit : c1.2.factorization (P i) =
          (headPart P H c1.2).factorization (P i) + d.factorization (P i) := by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul hp_ne (Nat.ne_of_gt hd_pos),
          extPart_mul_headPart]
      have hgcd : (headPart P H c1.2).factorization (P i) = c1.2.factorization (P i) := by
        unfold headPart
        rw [Nat.factorization_gcd (Nat.ne_of_gt hc1_pos) hhm_ne, Finsupp.inf_apply,
          factorization_headMod P H hP i, min_eq_left (hfac_H c1 hc1S i)]
      have hpos_d : 0 < d.factorization (P i) :=
        (hP.1 i).1.factorization_pos_of_dvd (Nat.ne_of_gt hd_pos) hdvd_d
      omega
    have hsmooth : ∀ c : Row, ∀ p : ℕ, p.Prime → p ∣ headPart P H c.2 → p ∈ Finset.univ.image P := by
      intro c p hpp hpd
      have hpd_hm : p ∣ headMod P H := dvd_trans hpd (Nat.gcd_dvd_right c.2 (headMod P H))
      rcases (prime_dvd_headMod_iff P H hP hpp).mp hpd_hm with ⟨i, rfl, _⟩
      exact Finset.mem_image_of_mem P (Finset.mem_univ i)
    refine ⟨d, hd_gt1, hcop_P,
      ⟨q1, q2, hq1p, hq2p, hqne, dvd_trans (dvd_mul_right q1 q2) hq12dvd,
        dvd_trans (dvd_mul_left q2 q1) hq12dvd⟩,
      c1, hc1S, c2, hc2S, hmod_ne,
      ⟨headPart P H c1.2, (extPart_mul_headPart P H c1.2).symm, hsmooth c1⟩,
      ⟨headPart P H c2.2, by dsimp only [d]; rw [hext_eq]; exact (extPart_mul_headPart P H c2.2).symm, hsmooth c2⟩⟩
  · -- (4c) Direct Covering-to-Concrete-Edge Forcing Theorem
    intro n P S hP h3 h5 hcov hS hclosed
    rcases hclosed with ⟨H, hne, m, qAt, eAt, δ, G, hvd, hδ, hGcov, hlt1⟩
    have hrep : HasRepeatedMixedCofactorOnLiveFibre P H S := by
      by_contra hnorep
      have hge1 := ((clause3_no_repeat_decoupled_master P H qAt eAt m S hne hvd δ hδ G hcov hS hGcov).1 hnorep).2
      linarith
    have hfac_H : ∀ c ∈ S, ∀ i : Fin n, c.2.factorization (P i) ≤ H i := by
      intro c hcS i
      have hc_ne : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
      have hhm_ne : headMod P H ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hP.1 l).1.ne_zero)
      have hem_ne : extMod qAt eAt m ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hvd.2.2.1 l).1.ne_zero)
      have h1 := (Nat.factorization_le_iff_dvd hc_ne (mul_ne_zero hhm_ne hem_ne)).mpr
        (hvd.2.2.2.2 c hcS) (P i)
      rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply,
        factorization_headMod P H hP i] at h1
      have h0 : (extMod qAt eAt m).factorization (P i) = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd ?_
        intro hd
        unfold extMod StageMod at hd
        rw [(hP.1 i).1.prime.dvd_finsetProd_iff] at hd
        rcases hd with ⟨l, _, hdl⟩
        have heq := (Nat.prime_dvd_prime_iff_eq (hP.1 i).1 (hvd.2.2.1 l).1).mp
          ((hP.1 i).1.dvd_of_dvd_pow hdl)
        exact (hvd.2.2.1 l).2.2.2 ⟨i, heq⟩
      omega
    -- Combine (4b-2) and (4b-1) directly:
    have hex : ∃ d : ℕ, IsExactRepeatedHFreeCofactor (Finset.univ.image P) S d := by
      -- Reuse the proof of (4b-2) by factoring it or calling helper:
      rcases hrep with ⟨x, _, c1, hc1S, c2, hc2S, hmod_ne, _, _, hext_eq,
        q1, q2, hq1p, hq2p, hqne, _, _, hq12dvd⟩
      let d := extPart P H c1.2
      have hc1_pos : 0 < c1.2 := by have := (hS.1 c1 hc1S).1; omega
      have hd_pos : 0 < d := by
        by_contra h0
        have : d = 0 := by omega
        have hmul := extPart_mul_headPart P H c1.2
        rw [show extPart P H c1.2 = 0 from this, mul_zero] at hmul
        omega
      have hd_gt1 : 1 < d := by
        have hq12_gt1 : 1 < q1 * q2 := by
          have := hq1p.one_lt; have := hq2p.one_lt; nlinarith
        exact lt_of_lt_of_le hq12_gt1 (Nat.le_of_dvd hd_pos hq12dvd)
      have hcop_P : ∀ p ∈ Finset.univ.image P, Nat.Coprime p d := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        rw [(hP.1 i).1.coprime_iff_not_dvd]
        intro hdvd_d
        have hp_ne : headPart P H c1.2 ≠ 0 :=
          Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hc1_pos)
        have hhm_ne : headMod P H ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hP.1 l).1.ne_zero)
        have hsplit : c1.2.factorization (P i) =
            (headPart P H c1.2).factorization (P i) + d.factorization (P i) := by
          rw [← Finsupp.add_apply, ← Nat.factorization_mul hp_ne (Nat.ne_of_gt hd_pos),
            extPart_mul_headPart]
        have hgcd : (headPart P H c1.2).factorization (P i) = c1.2.factorization (P i) := by
          unfold headPart
          rw [Nat.factorization_gcd (Nat.ne_of_gt hc1_pos) hhm_ne, Finsupp.inf_apply,
            factorization_headMod P H hP i, min_eq_left (hfac_H c1 hc1S i)]
        have hpos_d : 0 < d.factorization (P i) :=
          (hP.1 i).1.factorization_pos_of_dvd (Nat.ne_of_gt hd_pos) hdvd_d
        omega
      have hsmooth : ∀ c : Row, ∀ p : ℕ, p.Prime → p ∣ headPart P H c.2 → p ∈ Finset.univ.image P := by
        intro c p hpp hpd
        rcases (prime_dvd_headMod_iff P H hP hpp).mp (dvd_trans hpd (Nat.gcd_dvd_right c.2 _)) with
          ⟨i, rfl, _⟩
        exact Finset.mem_image_of_mem P (Finset.mem_univ i)
      exact ⟨d, hd_gt1, hcop_P,
        ⟨q1, q2, hq1p, hq2p, hqne, dvd_trans (dvd_mul_right q1 q2) hq12dvd,
          dvd_trans (dvd_mul_left q2 q1) hq12dvd⟩,
        c1, hc1S, c2, hc2S, hmod_ne,
        ⟨headPart P H c1.2, (extPart_mul_headPart P H c1.2).symm, hsmooth c1⟩,
        ⟨headPart P H c2.2, by dsimp only [d]; rw [hext_eq]; exact (extPart_mul_headPart P H c2.2).symm, hsmooth c2⟩⟩
    rcases hex with ⟨d, hd⟩
    refine ⟨⟨d, hd⟩, ?_⟩
    rcases hd with ⟨_, hcop, ⟨q1, q2, hq1p, hq2p, hne, hq1d, hq2d⟩,
      c1, hc1S, c2, hc2S, hmod_ne, ⟨h1, hc1eq, _⟩, ⟨h2, hc2eq, _⟩⟩
    have hd_dvd_gcd : d ∣ Nat.gcd c1.2 c2.2 :=
      Nat.dvd_gcd ⟨h1, by rw [hc1eq, mul_comm]⟩ ⟨h2, by rw [hc2eq, mul_comm]⟩
    have hq12_dvd_d : q1 * q2 ∣ d :=
      ((Nat.coprime_primes hq1p hq2p).mpr hne).mul_dvd_of_dvd_of_dvd hq1d hq2d
    have hq1_notP : q1 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have hci := hcop (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))
      rw [hi] at hci
      exact hq1p.not_dvd_one (hci.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq1d)
    have hq2_notP : q2 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have hci := hcop (P i) (Finset.mem_image_of_mem P (Finset.mem_univ i))
      rw [hi] at hci
      exact hq2p.not_dvd_one (hci.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq2d)
    have hq1_odd : Odd q1 :=
      Odd.of_dvd_nat (hS.1 c1 hc1S).2 (dvd_trans hq1d ⟨h1, by rw [hc1eq, mul_comm]⟩)
    have hq2_odd : Odd q2 :=
      Odd.of_dvd_nat (hS.1 c1 hc1S).2 (dvd_trans hq2d ⟨h1, by rw [hc1eq, mul_comm]⟩)
    exact ⟨q1, q2, ⟨hq1p, hq2p,
      prime_ge7_of_odd_ne35 hq1p hq1_odd (fun h => hq1_notP (h ▸ h3)) (fun h => hq1_notP (h ▸ h5)),
      prime_ge7_of_odd_ne35 hq2p hq2_odd (fun h => hq2_notP (h ▸ h3)) (fun h => hq2_notP (h ▸ h5)),
      hne, c1, hc1S, c2, hc2S, hmod_ne, dvd_trans hq12_dvd_d hd_dvd_gcd⟩, hq1_notP, hq2_notP⟩

private lemma headTuple35_props (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 7 ≤ p) :
    ValidHeadPrimes (headTuple35 T) ∧
    3 ∈ Set.range (headTuple35 T) ∧
    5 ∈ Set.range (headTuple35 T) ∧
    ∀ q : ℕ, q ∈ Set.range (headTuple35 T) ↔ q = 3 ∨ q = 5 ∨ q ∈ T := by
  have hmem_iff : ∀ q : ℕ, q ∈ Set.range (headTuple35 T) ↔ q = 3 ∨ q = 5 ∨ q ∈ T := by
    intro q
    constructor
    · rintro ⟨i, rfl⟩
      have h1 : (headList35 T).get i ∈ headList35 T := List.get_mem _ i
      have h2 := (Finset.mem_sort (· ≤ ·)).mp h1
      simpa only [Finset.mem_insert, headTuple35] using h2
    · intro hq
      have h2 : q ∈ insert 3 (insert 5 T) := by simpa only [Finset.mem_insert] using hq
      have h1 : q ∈ headList35 T := (Finset.mem_sort (· ≤ ·)).mpr h2
      rcases List.mem_iff_get.mp h1 with ⟨i, hi⟩
      exact ⟨i, hi⟩
  have hsorted : (headList35 T).Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hnodup : (headList35 T).Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hinj : Function.Injective (headTuple35 T) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij (List.pairwise_iff_get.mp hnodup i j hlt)
    · exact absurd hij.symm (List.pairwise_iff_get.mp hnodup j i hgt)
  have hodd_prime : ∀ i, (headTuple35 T i).Prime ∧ Odd (headTuple35 T i) := by
    intro i
    have hq := (hmem_iff (headTuple35 T i)).mp ⟨i, rfl⟩
    rcases hq with h3 | h5 | hmem
    · rw [h3]; exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
    · rw [h5]; exact ⟨by norm_num, ⟨2, by norm_num⟩⟩
    · rcases hT _ hmem with ⟨hp, h7⟩
      exact ⟨hp, hp.odd_of_ne_two (by omega)⟩
  exact ⟨⟨hodd_prime, hinj⟩, (hmem_iff 3).mpr (Or.inl rfl),
    (hmem_iff 5).mpr (Or.inr (Or.inl rfl)), hmem_iff⟩

private lemma edge_avoiding_finset_of_closed (S : Finset Row)
    (hcov : CoversAllInt S) (hS : DistinctOddModuliGtOne S)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 7 ≤ p)
    (hclosed : HeadDistortionClosed (headTuple35 T) S) :
    ∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ∉ T ∧ q₂ ∉ T := by
  rcases headTuple35_props T hT with ⟨hP, h3, h5, hrange⟩
  rcases (clause4_concrete_gsh_equiv_and_edge_forcing.2.2.2 (headTuple35 T) S hP h3 h5 hcov hS hclosed).2 with
    ⟨q1, q2, hedge, hq1, hq2⟩
  refine ⟨q1, q2, hedge, ?_, ?_⟩
  · intro h1; exact hq1 ((hrange q1).mpr (Or.inr (Or.inr h1)))
  · intro h2; exact hq2 ((hrange q2).mpr (Or.inr (Or.inr h2)))

private lemma inv_sub_two_le {p p0 : ℕ} (hp0 : 3 ≤ p0) (hle : p0 ≤ p) :
    (1 : ℚ) / ((p : ℚ) - 2) ≤ 1 / ((p0 : ℚ) - 2) := by
  have hp0Q : (3 : ℚ) ≤ p0 := by exact_mod_cast hp0
  have hleQ' : (p0 : ℚ) ≤ p := by exact_mod_cast hle
  have hpos : (0 : ℚ) < (p0 : ℚ) - 2 := by linarith
  have hleQ : (p0 : ℚ) - 2 ≤ (p : ℚ) - 2 := by linarith
  exact one_div_le_one_div_of_le hpos hleQ

private lemma distinct_pair_closed_of_v4v6 (S : Finset Row)
    (hcov : CoversAllInt S) (hS : DistinctOddModuliGtOne S)
    (hv4v6 : V4V6HeadClosures S)
    (p₁ p₂ : ℕ) (hp1 : p₁.Prime) (hp2 : p₂.Prime) (h71 : 7 ≤ p₁) (hlt : p₁ < p₂)
    (hne1113 : ({p₁, p₂} : Finset ℕ) ≠ {11, 13}) :
    ∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₂ ≠ p₁ ∧ q₂ ≠ p₂ := by
  rcases hv4v6 with ⟨hexp, ht7, ht11, ht13, ht17, ht19, ht23, ht29⟩
  have hfrom_exp : ∀ (a b : ℕ), (a, b) ∈ v4v6ExplicitPairs → p₁ = a → p₂ = b →
      ∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₂ ≠ p₁ ∧ q₂ ≠ p₂ := by
    intro a b hab rfl rfl
    have hT : ∀ p ∈ ({p₁, p₂} : Finset ℕ), p.Prime ∧ 7 ≤ p := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> [exact ⟨hp1, h71⟩; exact ⟨hp2, by omega⟩]
    rcases edge_avoiding_finset_of_closed S hcov hS {p₁, p₂} hT (hexp (p₁, p₂) hab) with
      ⟨q1, q2, hedge, hq1, hq2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq1 hq2
    exact ⟨q1, q2, hedge, hq1.1, hq1.2, hq2.1, hq2.2⟩
  have hfrom_tail1 : ∀ (a pMin : ℕ) (B : ℚ), RecipTailClosed S {a} pMin B →
      p₁ = a → pMin ≤ p₂ → (1 : ℚ) / ((p₂ : ℚ) - 2) ≤ B →
      ∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₂ ≠ p₁ ∧ q₂ ≠ p₂ := by
    intro a pMin B hrt rfl hmin hbud
    have hcl := hrt {p₂} (by intro p hp; simp only [Finset.mem_singleton] at hp; subst hp; exact ⟨hp2, hmin⟩)
      (by simp only [Finset.sum_singleton]; exact hbud)
    have hT : ∀ p ∈ (({p₁} : Finset ℕ) ∪ {p₂}), p.Prime ∧ 7 ≤ p := by
      intro p hp; simp only [Finset.mem_union, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> [exact ⟨hp1, h71⟩; exact ⟨hp2, by omega⟩]
    rcases edge_avoiding_finset_of_closed S hcov hS ({p₁} ∪ {p₂}) hT hcl with
      ⟨q1, q2, hedge, hq1, hq2⟩
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hq1 hq2
    exact ⟨q1, q2, hedge, hq1.1, hq1.2, hq2.1, hq2.2⟩
  -- Case split on `p₁` (`7, 11, 13, 17, 19, 23, ≥ 29`) using primality to skip composites:
  have hp1_cases : p₁ = 7 ∨ p₁ = 11 ∨ p₁ = 13 ∨ p₁ = 17 ∨ p₁ = 19 ∨ p₁ = 23 ∨ 29 ≤ p₁ := by
    by_contra h
    push Not at h
    rcases h with ⟨h7, h11, h13, h17, h19, h23, hlt29⟩
    interval_cases p₁ <;> first | omega | exact absurd hp1 (by decide)
  rcases hp1_cases with rfl | rfl | rfl | rfl | rfl | rfl | h29
  · -- p₁ = 7
    have hp2_cases : p₂ = 11 ∨ p₂ = 13 ∨ p₂ = 17 ∨ p₂ = 19 ∨ p₂ = 23 ∨ 29 ≤ p₂ := by
      by_contra h; push Not at h; rcases h with ⟨h11, h13, h17, h19, h23, hlt29⟩
      interval_cases p₂ <;> first | omega | exact absurd hp2 (by decide)
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl | hge
    · exact hfrom_exp 7 11 (by decide) rfl rfl
    · exact hfrom_exp 7 13 (by decide) rfl rfl
    · exact hfrom_exp 7 17 (by decide) rfl rfl
    · exact hfrom_exp 7 19 (by decide) rfl rfl
    · exact hfrom_exp 7 23 (by decide) rfl rfl
    · exact hfrom_tail1 7 29 (21 / 500) ht7 rfl hge
        ((inv_sub_two_le (by decide) hge).trans (by norm_num))
  · -- p₁ = 11 (`p₂ ≠ 13`!)
    have hne13 : p₂ ≠ 13 := by intro h; subst h; exact hne1113 rfl
    have hp2_cases : p₂ = 17 ∨ p₂ = 19 ∨ p₂ = 23 ∨ p₂ = 29 ∨ p₂ = 31 ∨ 37 ≤ p₂ := by
      by_contra h; push Not at h; rcases h with ⟨h17, h19, h23, h29, h31, hlt37⟩
      interval_cases p₂ <;> first | omega | exact absurd hp2 (by decide)
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl | hge
    · exact hfrom_exp 11 17 (by decide) rfl rfl
    · exact hfrom_exp 11 19 (by decide) rfl rfl
    · exact hfrom_exp 11 23 (by decide) rfl rfl
    · exact hfrom_exp 11 29 (by decide) rfl rfl
    · exact hfrom_exp 11 31 (by decide) rfl rfl
    · exact hfrom_tail1 11 37 (29 / 1000) ht11 rfl hge
        ((inv_sub_two_le (by decide) hge).trans (by norm_num))
  · -- p₁ = 13
    have hp2_cases : p₂ = 17 ∨ p₂ = 19 ∨ p₂ = 23 ∨ 29 ≤ p₂ := by
      by_contra h; push Not at h; rcases h with ⟨h17, h19, h23, hlt29⟩
      interval_cases p₂ <;> first | omega | exact absurd hp2 (by decide)
    rcases hp2_cases with rfl | rfl | rfl | hge
    · exact hfrom_exp 13 17 (by decide) rfl rfl
    · exact hfrom_exp 13 19 (by decide) rfl rfl
    · exact hfrom_exp 13 23 (by decide) rfl rfl
    · exact hfrom_tail1 13 29 (19 / 500) ht13 rfl hge
        ((inv_sub_two_le (by decide) hge).trans (by norm_num))
  · -- p₁ = 17
    have hp2_cases : p₂ = 19 ∨ p₂ = 23 ∨ 29 ≤ p₂ := by
      by_contra h; push Not at h; rcases h with ⟨h19, h23, hlt29⟩
      interval_cases p₂ <;> first | omega | exact absurd hp2 (by decide)
    rcases hp2_cases with rfl | rfl | hge
    · exact hfrom_exp 17 19 (by decide) rfl rfl
    · exact hfrom_exp 17 23 (by decide) rfl rfl
    · exact hfrom_tail1 17 29 (19 / 500) ht17 rfl hge
        ((inv_sub_two_le (by decide) hge).trans (by norm_num))
  · -- p₁ = 19
    have hge23 : 23 ≤ p₂ := by
      by_contra h; have : p₂ < 23 := not_le.mp h; interval_cases p₂ <;> exact absurd hp2 (by decide)
    exact hfrom_tail1 19 23 (6 / 125) ht19 rfl hge23
      ((inv_sub_two_le (by decide) hge23).trans (by norm_num))
  · -- p₁ = 23
    have hge29 : 29 ≤ p₂ := by
      by_contra h; have : p₂ < 29 := not_le.mp h; interval_cases p₂ <;> exact absurd hp2 (by decide)
    exact hfrom_tail1 23 29 (19 / 500) ht23 rfl hge29
      ((inv_sub_two_le (by decide) hge29).trans (by norm_num))
  · -- 29 ≤ p₁ < p₂ (hence 31 ≤ p₂)
    have hge31 : 31 ≤ p₂ := by
      by_contra h
      have hcases : p₂ = 30 := by omega
      subst hcases; norm_num at hp2
    have hsum : ∑ p ∈ ({p₁, p₂} : Finset ℕ), (1 : ℚ) / ((p : ℚ) - 2) ≤ 2 / 25 := by
      rw [Finset.sum_pair (ne_of_lt hlt)]
      have h1 : (1 : ℚ) / ((p₁ : ℚ) - 2) ≤ 1 / 27 :=
        (inv_sub_two_le (by decide) h29).trans (by norm_num)
      have h2 : (1 : ℚ) / ((p₂ : ℚ) - 2) ≤ 1 / 29 :=
        (inv_sub_two_le (by decide) hge31).trans (by norm_num)
      linarith
    have hcl := ht29 {p₁, p₂} (by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> [exact ⟨hp1, h29⟩; exact ⟨hp2, by omega⟩]) hsum
    have hT : ∀ p ∈ (∅ ∪ ({p₁, p₂} : Finset ℕ)), p.Prime ∧ 7 ≤ p := by
      intro p hp; simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> [exact ⟨hp1, h71⟩; exact ⟨hp2, by omega⟩]
    rcases edge_avoiding_finset_of_closed S hcov hS (∅ ∪ {p₁, p₂}) hT hcl with
      ⟨q1, q2, hedge, hq1, hq2⟩
    simp only [Finset.empty_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq1 hq2
    exact ⟨q1, q2, hedge, hq1.1, hq1.2, hq2.1, hq2.2⟩

private theorem clause5_end_to_end_unique_1113_closure : EndToEndUnique1113ClosureProp := by
  intro S hcov hS hv4v6
  have havoid_pair : ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → 7 ≤ p₁ → 7 ≤ p₂ →
      ({p₁, p₂} : Finset ℕ) ≠ {11, 13} →
      ∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₂ ≠ p₁ ∧ q₂ ≠ p₂ := by
    intro p1 p2 hp1 hp2 h71 h72 hne
    rcases lt_trichotomy p1 p2 with hlt | rfl | hgt
    · exact distinct_pair_closed_of_v4v6 S hcov hS hv4v6 p1 p2 hp1 hp2 h71 hlt hne
    · -- `p1 = p2`: pair `p1` with `7` (if `p1 ≠ 7`) or `11` (if `p1 = 7`), wait: if `p1 = 11` use `17`!
      by_cases h11 : p1 = 11
      · subst h11
        rcases distinct_pair_closed_of_v4v6 S hcov hS hv4v6 11 17 (by norm_num) (by norm_num)
          (by decide) (by decide) (by decide) with ⟨q1, q2, he, hq11, _, hq21, _⟩
        exact ⟨q1, q2, he, hq11, hq11, hq21, hq21⟩
      · by_cases h7 : p1 = 7
        · subst h7
          rcases distinct_pair_closed_of_v4v6 S hcov hS hv4v6 7 11 (by norm_num) (by norm_num)
            (by decide) (by decide) (by decide) with ⟨q1, q2, he, hq11, _, hq21, _⟩
          exact ⟨q1, q2, he, hq11, hq11, hq21, hq21⟩
        · have hlt7 : 7 < p1 := by omega
          have hne7 : ({7, p1} : Finset ℕ) ≠ {11, 13} := by
            intro heq
            have h7in : (7 : ℕ) ∈ ({11, 13} : Finset ℕ) := heq ▸ by simp
            simp at h7in
          rcases distinct_pair_closed_of_v4v6 S hcov hS hv4v6 7 p1 (by norm_num) hp1
            (by decide) hlt7 hne7 with ⟨q1, q2, he, _, hq12, _, hq22⟩
          exact ⟨q1, q2, he, hq12, hq12, hq22, hq22⟩
    · have hne_sw : ({p2, p1} : Finset ℕ) ≠ {11, 13} := by rw [Finset.pair_comm]; exact hne
      rcases distinct_pair_closed_of_v4v6 S hcov hS hv4v6 p2 p1 hp2 hp1 h72 hgt hne_sw with
        ⟨q1, q2, he, h1, h2, h3, h4⟩
      exact ⟨q1, q2, he, h2, h1, h4, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (5a) Avoiding concrete edge in both `SharedModPrimeEdge` and `GshEdges`
    intro p1 p2 hp1 hp2 h71 h72 hne
    rcases havoid_pair p1 p2 hp1 hp2 h71 h72 hne with ⟨q1, q2, hsh, h1, h2, h3, h4⟩
    refine ⟨⟨q1, q2, hsh, h1, h2, h3, h4⟩, ?_⟩
    classical
    rcases hsh with ⟨hq1p, hq2p, hq17, hq27, hqne, c1, hc1S, c2, hc2S, hmod_ne, hdvd⟩
    have hc1_gt1 : 1 < c1.2 := (hS.1 c1 hc1S).1
    have hq1_mem : q1 ∈ coveringPrimesGe7 S :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c1, hc1S, Nat.mem_primeFactors.mpr
        ⟨hq1p, dvd_trans (dvd_mul_right q1 q2) (dvd_trans hdvd (Nat.gcd_dvd_left _ _)), by omega⟩⟩, hq17⟩
    have hq2_mem : q2 ∈ coveringPrimesGe7 S :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨c1, hc1S, Nat.mem_primeFactors.mpr
        ⟨hq2p, dvd_trans (dvd_mul_left q2 q1) (dvd_trans hdvd (Nat.gcd_dvd_left _ _)), by omega⟩⟩, hq27⟩
    refine ⟨{q1, q2}, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hqne⟩,
      q1, q2, rfl, hq1p, hq2p, hq17, hq27, hqne, c1, hc1S, c2, hc2S, hmod_ne, hdvd⟩, ?_⟩
    · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · -- (5b) `2 ≤ A.card`, `A.card = 2 → A = {11, 13}`, `¬({11, 13} ⊆ A) → 3 ≤ A.card`
    intro A hvc
    let A' := A.filter (fun p => p.Prime ∧ 7 ≤ p)
    have hvc' : IsVertexCoverOfGsh S A' := by
      intro q1 q2 hsh
      rcases hvc q1 q2 hsh with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hsh.1, hsh.2.2.1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨h2, hsh.2.1, hsh.2.2.2.1⟩)
    have hcard_le : A'.card ≤ A.card := Finset.card_filter_le _ _
    have hge2' : 2 ≤ A'.card := by
      by_contra hlt2
      have hcases : A'.card = 0 ∨ A'.card = 1 := by omega
      rcases hcases with h0 | h1
      · rcases havoid_pair 7 11 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) with
          ⟨q1, q2, hsh, _, _, _, _⟩
        have hemp : A' = ∅ := Finset.card_eq_zero.mp h0
        rcases hvc' q1 q2 hsh with hq | hq <;> (rw [hemp] at hq; exact Finset.notMem_empty _ hq)
      · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
        have hpmem : p ∈ A' := hp ▸ Finset.mem_singleton_self p
        rcases (Finset.mem_filter.mp hpmem).2 with ⟨hpp, hp7⟩
        have hne : ({p, p} : Finset ℕ) ≠ {11, 13} := by
          intro heq
          have hcard := congrArg Finset.card heq
          simp at hcard
        rcases havoid_pair p p hpp hpp hp7 hp7 hne with ⟨q1, q2, hsh, hq1, _, hq2, _⟩
        rcases hvc' q1 q2 hsh with hq | hq
        · rw [hp] at hq; exact hq1 (Finset.mem_singleton.mp hq)
        · rw [hp] at hq; exact hq2 (Finset.mem_singleton.mp hq)
    have hge2 : 2 ≤ A.card := le_trans hge2' hcard_le
    have hcard2 : A.card = 2 → A = {11, 13} := by
      intro h2
      have hA'eqA : A' = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by omega)
      rcases Finset.card_eq_two.mp (hA'eqA.symm ▸ h2) with ⟨p1, p2, hne, hpair⟩
      have hp1m : p1 ∈ A' := hpair ▸ by simp
      have hp2m : p2 ∈ A' := hpair ▸ by simp
      rcases (Finset.mem_filter.mp hp1m).2 with ⟨hp1, h71⟩
      rcases (Finset.mem_filter.mp hp2m).2 with ⟨hp2, h72⟩
      by_contra hne1113
      have hne' : ({p1, p2} : Finset ℕ) ≠ {11, 13} := by rw [← hpair, hA'eqA]; exact hne1113
      rcases havoid_pair p1 p2 hp1 hp2 h71 h72 hne' with ⟨q1, q2, hsh, h1, h2', h3, h4⟩
      rcases hvc' q1 q2 hsh with hq | hq
      · rw [hpair] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> [exact h1 rfl; exact h2' rfl]
      · rw [hpair] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> [exact h3 rfl; exact h4 rfl]
    refine ⟨hge2, hcard2, ?_⟩
    intro hnotsub
    by_contra hlt3
    have h2 : A.card = 2 := by omega
    exact hnotsub (hcard2 h2 ▸ Finset.Subset.refl _)
  · -- (5c) `43/500` reciprocal-sum lower bound
    intro hrt43 A hAp hvc
    by_cases h7 : 7 ∈ A
    · have hterm : (1 : ℚ) / ((7 : ℚ) - 2) ≤ ∑ p ∈ A, (1 : ℚ) / ((p : ℚ) - 2) :=
        Finset.single_le_sum (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 2)) (fun p hp => by
          have : (7 : ℚ) ≤ p := by exact_mod_cast (hAp p hp).2
          exact div_nonneg zero_le_one (by linarith)) h7
      have hlt43 : (43 : ℚ) / 500 < (1 : ℚ) / ((7 : ℚ) - 2) := by norm_num
      exact lt_of_lt_of_le hlt43 hterm
    · by_contra hle
      have hsum_le : ∑ p ∈ A, (1 : ℚ) / ((p : ℚ) - 2) ≤ 43 / 500 := not_lt.mp hle
      have hge11 : ∀ p ∈ A, p.Prime ∧ 11 ≤ p := by
        intro p hp
        rcases hAp p hp with ⟨hpp, hp7⟩
        refine ⟨hpp, ?_⟩
        by_contra hlt11
        have hlt : p < 11 := not_le.mp hlt11
        interval_cases p
        · exact h7 hp
        · norm_num at hpp
        · norm_num at hpp
        · norm_num at hpp
      have hcl := hrt43 A hge11 hsum_le
      rw [Finset.empty_union] at hcl
      rcases edge_avoiding_finset_of_closed S hcov hS A hAp hcl with ⟨q1, q2, hsh, hq1, hq2⟩
      rcases hvc q1 q2 hsh with h1 | h2 <;> [exact hq1 h1; exact hq2 h2]
  · -- (5d) `{11, 13}` closure → `3 ≤ A.card`
    intro hcl1113 A hvc
    have hT : ∀ p ∈ ({11, 13} : Finset ℕ), p.Prime ∧ 7 ≤ p := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> exact ⟨by norm_num, by decide⟩
    rcases edge_avoiding_finset_of_closed S hcov hS {11, 13} hT hcl1113 with
      ⟨q1, q2, hsh, hq1, hq2⟩
    by_contra hlt3
    have hge2 : 2 ≤ A.card := by
      -- Reuse (5b) via `hvc`:
      let A' := A.filter (fun p => p.Prime ∧ 7 ≤ p)
      have hvc' : IsVertexCoverOfGsh S A' := by
        intro a b hs
        rcases hvc a b hs with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hs.1, hs.2.2.1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨h2, hs.2.1, hs.2.2.2.1⟩)
      have hle : A'.card ≤ A.card := Finset.card_filter_le A (fun p => p.Prime ∧ 7 ≤ p)
      by_contra hlt2
      have hc01 : A'.card = 0 ∨ A'.card = 1 := by omega
      rcases hc01 with h0 | h1
      · have hemp := Finset.card_eq_zero.mp h0
        rcases hvc' q1 q2 hsh with hq | hq <;> (rw [hemp] at hq; exact Finset.notMem_empty _ hq)
      · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
        rcases (Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)).2 with ⟨hpp, hp7⟩
        have hne : ({p, p} : Finset ℕ) ≠ {11, 13} := by
          intro heq; have hc := congrArg Finset.card heq; simp at hc
        rcases havoid_pair p p hpp hpp hp7 hp7 hne with ⟨a, b, hs, ha, _, hb, _⟩
        rcases hvc' a b hs with hq | hq <;> (rw [hp] at hq; exact absurd (Finset.mem_singleton.mp hq) ‹_›)
    have h2 : A.card = 2 := by omega
    have hA1113 : A = {11, 13} := by
      let A' := A.filter (fun p => p.Prime ∧ 7 ≤ p)
      have hvc' : IsVertexCoverOfGsh S A' := by
        intro a b hs
        rcases hvc a b hs with h1 | h2'
        · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hs.1, hs.2.2.1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨h2', hs.2.1, hs.2.2.2.1⟩)
      have hge2' : 2 ≤ A'.card := by
        by_contra hlt2
        have hc01 : A'.card = 0 ∨ A'.card = 1 := by omega
        rcases hc01 with h0 | h1
        · have hemp := Finset.card_eq_zero.mp h0
          rcases hvc' q1 q2 hsh with hq | hq <;> (rw [hemp] at hq; exact Finset.notMem_empty _ hq)
        · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
          rcases (Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)).2 with ⟨hpp, hp7⟩
          have hne : ({p, p} : Finset ℕ) ≠ {11, 13} := by
            intro heq; have hc := congrArg Finset.card heq; simp at hc
          rcases havoid_pair p p hpp hpp hp7 hp7 hne with ⟨a, b, hs, ha, _, hb, _⟩
          rcases hvc' a b hs with hq | hq <;> (rw [hp] at hq; exact absurd (Finset.mem_singleton.mp hq) ‹_›)
      have hA'eqA : A' = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ A) (by omega)
      rcases Finset.card_eq_two.mp (hA'eqA.symm ▸ h2) with ⟨p1, p2, _, hpair⟩
      rcases (Finset.mem_filter.mp (hpair ▸ by simp : p1 ∈ A')).2 with ⟨hp1, h71⟩
      rcases (Finset.mem_filter.mp (hpair ▸ by simp : p2 ∈ A')).2 with ⟨hp2, h72⟩
      by_contra hne1113
      have hne' : ({p1, p2} : Finset ℕ) ≠ {11, 13} := by rw [← hpair, hA'eqA]; exact hne1113
      rcases havoid_pair p1 p2 hp1 hp2 h71 h72 hne' with ⟨a, b, hs, h1, h2', h3, h4⟩
      rcases hvc' a b hs with hq | hq
      · rw [hpair] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> [exact h1 rfl; exact h2' rfl]
      · rw [hpair] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> [exact h3 rfl; exact h4 rfl]
    rw [hA1113] at hvc
    rcases hvc q1 q2 hsh with h1 | h2' <;> [exact hq1 h1; exact hq2 h2']

-- ============================================================================
-- Section F: Clause 6 — `ParametricTransversal35p1Prop`
-- ============================================================================

private lemma max5_ge (f : Fin 5 → ℚ) (i : Fin 5) : f i ≤ max5 f := by
  unfold max5
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma max5_le {f : Fin 5 → ℚ} {c : ℚ} (h : ∀ i, f i ≤ c) : max5 f ≤ c := by
  unfold max5
  exact max_le (h 0) (max_le (h 1) (max_le (h 2) (max_le (h 3) (h 4))))

private lemma max5_smul_of_nonneg (c : ℚ) (hc : 0 ≤ c) (f : Fin 5 → ℚ) :
    c * max5 f = max5 (fun i => c * f i) := by
  unfold max5
  simp only [mul_max_of_nonneg _ _ hc]

private lemma max5_convex (f g : Fin 5 → ℚ) (lam : ℚ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    max5 (fun i => (1 - lam) * f i + lam * g i) ≤ (1 - lam) * max5 f + lam * max5 g := by
  apply max5_le
  intro i
  have hf := max5_ge f i
  have hg := max5_ge g i
  nlinarith

private lemma max2_convex (a₁ b₁ a₂ b₂ lam : ℚ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    max ((1 - lam) * a₁ + lam * a₂) ((1 - lam) * b₁ + lam * b₂)
      ≤ (1 - lam) * max a₁ b₁ + lam * max a₂ b₂ := by
  have ha1 : a₁ ≤ max a₁ b₁ := le_max_left _ _
  have hb1 : b₁ ≤ max a₁ b₁ := le_max_right _ _
  have ha2 : a₂ ≤ max a₂ b₂ := le_max_left _ _
  have hb2 : b₂ ≤ max a₂ b₂ := le_max_right _ _
  exact max_le (by nlinarith) (by nlinarith)

private lemma mod9_props (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    (∀ i : Fin 5, (1 / 18 : ℚ) ≤ s i) ∧
    (1 / 2 : ℚ) ≤ mod9M3 s ∧
    (1 / 18 : ℚ) ≤ max5 s ∧
    max5 s ≤ 1 / 9 ∧
    (1 / 6 : ℚ) ≤ mod9SB s ∧
    mod9SB s ≤ 2 / 9 ∧
    (5 / 18 : ℚ) ≤ mod9SR s ∧
    mod9SR s ≤ 1 / 3 ∧
    max5 s < mod9SB s ∧
    mod9SB s < mod9SR s := by
  rcases hs with ⟨hle, hsum⟩
  have hsum5 : (1 / 9 - s 0) + (1 / 9 - s 1) + (1 / 9 - s 2) + (1 / 9 - s 3) + (1 / 9 - s 4) ≤ 1 / 18 := by
    rw [Fin.sum_univ_five] at hsum; exact hsum
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
  have hge : ∀ i : Fin 5, (1 / 18 : ℚ) ≤ s i := by
    intro i
    have hle_i : (1 / 9 : ℚ) - s i ≤ ∑ j : Fin 5, ((1 / 9 : ℚ) - s j) :=
      Finset.single_le_sum (f := fun j : Fin 5 => (1 / 9 : ℚ) - s j)
        (fun j _ => by linarith [hle j]) (Finset.mem_univ i)
    linarith
  have hM3 : (1 / 2 : ℚ) ≤ mod9M3 s := by
    unfold mod9M3; simp only [Fin.sum_univ_five]; linarith
  have hmax_lo : (1 / 18 : ℚ) ≤ max5 s := le_trans (hge 0) (max5_ge s 0)
  have hmax_hi : max5 s ≤ 1 / 9 := max5_le hle
  have hSB_lo : (1 / 6 : ℚ) ≤ mod9SB s := by unfold mod9SB; linarith
  have hSB_hi : mod9SB s ≤ 2 / 9 := by unfold mod9SB; linarith
  have hSR_lo : (5 / 18 : ℚ) ≤ mod9SR s := by unfold mod9SR; linarith
  have hSR_hi : mod9SR s ≤ 1 / 3 := by unfold mod9SR; linarith
  exact ⟨hge, hM3, hmax_lo, hmax_hi, hSB_lo, hSB_hi, hSR_lo, hSR_hi, by linarith, by linarith⟩

private lemma mod9_M3_pos {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) : 0 < mod9M3 s := by
  linarith [(mod9_props s hs).2.1]

private def sVert6 (k : Fin 6) (i : Fin 5) : ℚ :=
  if k.val = 0 then (1 / 9 : ℚ)
  else if i.val + 1 = k.val then (1 / 18 : ℚ)
  else (1 / 9 : ℚ)

private lemma sVert6_mem (sk : Fin 6) : Mod9CellWeights (sVert6 sk) := by
  constructor
  · intro i; fin_cases sk <;> fin_cases i <;> norm_num [sVert6]
  · fin_cases sk <;> norm_num [sVert6, Fin.sum_univ_five]

private lemma Mod9CellWeights_conv {s₁ s₂ : Fin 5 → ℚ} {lam : ℚ}
    (h1 : Mod9CellWeights s₁) (h2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Mod9CellWeights (fun i => (1 - lam) * s₁ i + lam * s₂ i) := by
  constructor
  · intro i
    have h1i := h1.1 i
    have h2i := h2.1 i
    nlinarith
  · have hs : ∑ i : Fin 5, (1 / 9 - ((1 - lam) * s₁ i + lam * s₂ i))
        = (1 - lam) * (∑ i : Fin 5, (1 / 9 - s₁ i)) + lam * (∑ i : Fin 5, (1 / 9 - s₂ i)) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hs]
    have h1s := h1.2
    have h2s := h2.2
    nlinarith

private lemma convex_comb_fin_le {n : ℕ} (g : (Fin 5 → ℚ) → ℚ)
    (P : (Fin 5 → ℚ) → Prop)
    (hP_conv : ∀ x y lam, P x → P y → 0 ≤ lam → lam ≤ 1 →
      P (fun i => (1 - lam) * x i + lam * y i))
    (hconv : ∀ x y lam, P x → P y → 0 ≤ lam → lam ≤ 1 →
      g (fun i => (1 - lam) * x i + lam * y i) ≤ (1 - lam) * g x + lam * g y) :
    ∀ (pts : Fin n → Fin 5 → ℚ) (w : Fin n → ℚ) (M : ℚ),
      (∀ k, P (pts k)) → (∀ k, 0 ≤ w k) → (∑ k : Fin n, w k = 1) →
      (∀ k, g (pts k) ≤ M) →
      P (fun i => ∑ k : Fin n, w k * pts k i) ∧
      g (fun i => ∑ k : Fin n, w k * pts k i) ≤ M := by
  induction n with
  | zero =>
    intro pts w M _ _ hsum _
    simp at hsum
  | succ m ih =>
    intro pts w M hP hw hsum hM
    by_cases hlast : w (Fin.last m) = 1
    · have hrest0 : ∀ j : Fin m, w j.castSucc = 0 := by
        have hsum' : (∑ j : Fin m, w j.castSucc) + w (Fin.last m) = 1 := by
          simpa [Fin.sum_univ_castSucc] using hsum
        have hsum0 : ∑ j : Fin m, w j.castSucc = 0 := by linarith
        intro j
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hw k.castSucc)).1 hsum0 j (Finset.mem_univ j)
      have heq : (fun i => ∑ k : Fin (m + 1), w k * pts k i) = pts (Fin.last m) := by
        ext i
        rw [Fin.sum_univ_castSucc]
        simp [hrest0, hlast]
      rw [heq]
      exact ⟨hP (Fin.last m), hM (Fin.last m)⟩
    · have hsum' : (∑ j : Fin m, w j.castSucc) + w (Fin.last m) = 1 := by
        simpa [Fin.sum_univ_castSucc] using hsum
      have hlam0 : 0 ≤ w (Fin.last m) := hw (Fin.last m)
      have hrem_nn : 0 ≤ ∑ j : Fin m, w j.castSucc :=
        Finset.sum_nonneg (fun j _ => hw j.castSucc)
      have hlam1 : w (Fin.last m) ≤ 1 := by linarith
      have hrem_pos : 0 < 1 - w (Fin.last m) := by
        have : w (Fin.last m) < 1 := lt_of_le_of_ne hlam1 hlast
        linarith
      set rem := 1 - w (Fin.last m)
      have hrem_eq : ∑ j : Fin m, w j.castSucc = rem := by linarith
      let w' : Fin m → ℚ := fun j => w j.castSucc / rem
      have hw' : ∀ j, 0 ≤ w' j := fun j => div_nonneg (hw j.castSucc) (le_of_lt hrem_pos)
      have hsum_w' : ∑ j : Fin m, w' j = 1 := by
        simp only [w', ← Finset.sum_div, hrem_eq]
        exact div_self (ne_of_gt hrem_pos)
      have hrec := ih (fun j => pts j.castSucc) w' M
        (fun j => hP j.castSucc) hw' hsum_w' (fun j => hM j.castSucc)
      have heq : (fun i => ∑ k : Fin (m + 1), w k * pts k i)
          = (fun i => (1 - w (Fin.last m)) * (∑ j : Fin m, w' j * pts j.castSucc i)
              + w (Fin.last m) * pts (Fin.last m) i) := by
        ext i
        rw [Fin.sum_univ_castSucc]
        have hmul : (1 - w (Fin.last m)) * (∑ j : Fin m, w' j * pts j.castSucc i)
            = ∑ j : Fin m, w j.castSucc * pts j.castSucc i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          dsimp only [w', rem]
          field_simp [ne_of_gt hrem_pos]
        linarith
      rw [heq]
      refine ⟨hP_conv _ _ _ hrec.1 (hP (Fin.last m)) hlam0 hlam1, ?_⟩
      have hc := hconv _ _ _ hrec.1 (hP (Fin.last m)) hlam0 hlam1
      have hlastM := hM (Fin.last m)
      nlinarith

private lemma sVert6_convex_nonpos (g : (Fin 5 → ℚ) → ℚ)
    (hconv : ∀ s₁ s₂ lam, Mod9CellWeights s₁ → Mod9CellWeights s₂ → 0 ≤ lam → lam ≤ 1 →
      g (fun i => (1 - lam) * s₁ i + lam * s₂ i) ≤ (1 - lam) * g s₁ + lam * g s₂)
    (hverts : ∀ sk : Fin 6, g (sVert6 sk) ≤ 0)
    (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    g s ≤ 0 := by
  let d : Fin 5 → ℚ := fun i => (1 / 9 : ℚ) - s i
  have hd_nn : ∀ i, 0 ≤ d i := fun i => by dsimp only [d]; linarith [hs.1 i]
  have hD_le : ∑ i : Fin 5, d i ≤ 1 / 18 := hs.2
  let w : Fin 6 → ℚ := fun k =>
    if h0 : k.val = 0 then 1 - 18 * (∑ i : Fin 5, d i)
    else 18 * d ⟨k.val - 1, by omega⟩
  have hw_nn : ∀ k : Fin 6, 0 ≤ w k := by
    intro k
    fin_cases k
    · simp only [w, ↓reduceDIte]; linarith
    · simp only [w]; exact mul_nonneg (by norm_num) (hd_nn 0)
    · simp only [w]; exact mul_nonneg (by norm_num) (hd_nn 1)
    · simp only [w]; exact mul_nonneg (by norm_num) (hd_nn 2)
    · simp only [w]; exact mul_nonneg (by norm_num) (hd_nn 3)
    · simp only [w]; exact mul_nonneg (by norm_num) (hd_nn 4)
  have hw_sum : ∑ k : Fin 6, w k = 1 := by
    simp only [Fin.sum_univ_six, w, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.sum_univ_five, d]
    norm_num
    ring
  have hs_eq : s = (fun i => ∑ k : Fin 6, w k * sVert6 k i) := by
    ext i
    fin_cases i <;>
    · simp only [Fin.sum_univ_six, w, sVert6, Fin.sum_univ_five, d]
      norm_num
      ring
  have hres := convex_comb_fin_le g Mod9CellWeights
    (fun x y lam hx hy hl0 hl1 => Mod9CellWeights_conv hx hy hl0 hl1)
    hconv sVert6 w 0 sVert6_mem hw_nn hw_sum hverts
  rw [hs_eq]
  exact hres.2

private lemma mod9_perm_invariants (σ : Equiv.Perm (Fin 5))
    (hbranch : ∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) (s : Fin 5 → ℚ) :
    mod9M3 (s ∘ σ) = mod9M3 s ∧
    max5 (s ∘ σ) = max5 s ∧
    mod9SR (s ∘ σ) = mod9SR s ∧
    mod9SB (s ∘ σ) = mod9SB s ∧
    mod9A3 (s ∘ σ) = mod9A3 s ∧
    mod9M3Tot (s ∘ σ) = mod9M3Tot s ∧
    (∀ i : Fin 5, mod9Q (s ∘ σ) i = mod9Q s (σ i)) ∧
    (∀ i : Fin 5, brOf (σ i) = brOf i) := by
  have hM3 : mod9M3 (s ∘ σ) = mod9M3 s := Equiv.sum_comp σ s
  have hmax : max5 (s ∘ σ) = max5 s := by
    apply le_antisymm
    · exact max5_le (fun i => max5_ge s (σ i))
    · exact max5_le (fun i => by have h := max5_ge (s ∘ σ) (σ.symm i); simpa using h)
  have hSR : mod9SR (s ∘ σ) = mod9SR s := by
    have hfilt : ∀ f : Fin 5 → ℚ, mod9SR f = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), f i := by
      intro f; unfold mod9SR
      have hset : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
      rw [hset]; simp [add_assoc]
    rw [hfilt, hfilt]
    refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hbranch i).2 hi
    · intro a _ b _ hab; exact σ.injective hab
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hbranch (σ.symm j)).1 (by simpa using hj)
    · intro _ _; rfl
  have hSB : mod9SB (s ∘ σ) = mod9SB s := by
    have h1 : mod9SR (s ∘ σ) + mod9SB (s ∘ σ) = mod9M3 (s ∘ σ) := by
      unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
    have h2 : mod9SR s + mod9SB s = mod9M3 s := by
      unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
    linarith
  have hA3 : mod9A3 (s ∘ σ) = mod9A3 s := by unfold mod9A3; rw [hM3]
  have hQ : ∀ i : Fin 5, mod9Q (s ∘ σ) i = mod9Q s (σ i) := fun i => by
    unfold mod9Q; rw [hM3]; rfl
  have hTot : mod9M3Tot (s ∘ σ) = mod9M3Tot s := by
    unfold mod9M3Tot
    have hQR : mod9Q (s ∘ σ) 0 + mod9Q (s ∘ σ) 1 + mod9Q (s ∘ σ) 2
        = mod9Q s 0 + mod9Q s 1 + mod9Q s 2 := by
      unfold mod9Q; rw [hM3]
      have : (s ∘ σ) 0 / mod9M3 s + (s ∘ σ) 1 / mod9M3 s + (s ∘ σ) 2 / mod9M3 s
          = mod9SR (s ∘ σ) / mod9M3 s := by unfold mod9SR; ring
      have h2 : s 0 / mod9M3 s + s 1 / mod9M3 s + s 2 / mod9M3 s
          = mod9SR s / mod9M3 s := by unfold mod9SR; ring
      rw [this, h2, hSR]
    have hQB : mod9Q (s ∘ σ) 3 + mod9Q (s ∘ σ) 4
        = mod9Q s 3 + mod9Q s 4 := by
      unfold mod9Q; rw [hM3]
      have : (s ∘ σ) 3 / mod9M3 s + (s ∘ σ) 4 / mod9M3 s
          = mod9SB (s ∘ σ) / mod9M3 s := by unfold mod9SB; ring
      have h2 : s 3 / mod9M3 s + s 4 / mod9M3 s
          = mod9SB s / mod9M3 s := by unfold mod9SB; ring
      rw [this, h2, hSB]
    have hmaxQ : max5 (mod9Q (s ∘ σ)) = max5 (mod9Q s) := by
      apply le_antisymm
      · exact max5_le (fun i => by rw [hQ i]; exact max5_ge (mod9Q s) (σ i))
      · exact max5_le (fun i => by
          have h := max5_ge (mod9Q (s ∘ σ)) (σ.symm i)
          rw [hQ (σ.symm i), σ.apply_symm_apply] at h; exact h)
    rw [hQR, hQB, hmaxQ, hA3]
  have hbr : ∀ i : Fin 5, brOf (σ i) = brOf i := fun i => by
    unfold brOf; simp only [hbranch i]
  exact ⟨hM3, hmax, hSR, hSB, hA3, hTot, hQ, hbr⟩

private lemma clause6a_exp_product_envelope {ι : Type} [Fintype ι]
    (s₀ s₁ σ : ℝ) (x : ι → ℝ)
    (hs0 : 0 ≤ s₀) (hs1 : 0 ≤ s₁) (hx : ∀ j, 0 ≤ x j) (hsum : (∑ j : ι, x j) ≤ σ) :
    (1 + s₀) * (1 + s₁) * (∏ j : ι, (1 + x j)) - 1 - (s₀ + s₁ + ∑ j : ι, x j)
      ≤ s₀ * s₁ + ((1 + s₀) * (1 + s₁) * (Real.exp σ - 1) - σ) := by
  set X : ℝ := ∑ j : ι, x j
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun j _ => hx j)
  have hprod_le_aux : ∀ (s : Finset ι), (∏ j ∈ s, (1 + x j)) ≤ Real.exp (∑ j ∈ s, x j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (x a)]) ih
        (Finset.prod_nonneg (fun j _ => by linarith [hx j])) (le_of_lt (Real.exp_pos (x a)))
  have hprod_le : (∏ j : ι, (1 + x j)) ≤ Real.exp X := hprod_le_aux Finset.univ
  have hexp_diff : σ - X ≤ Real.exp σ - Real.exp X := by
    have hsplit : Real.exp σ = Real.exp X * Real.exp (σ - X) := by
      rw [← Real.exp_add, add_sub_cancel]
    have h1 : 1 ≤ Real.exp X := Real.one_le_exp hX0
    have h2 : 1 + (σ - X) ≤ Real.exp (σ - X) := by linarith [Real.add_one_le_exp (σ - X)]
    rw [hsplit]
    nlinarith
  have hfac : (1 : ℝ) ≤ (1 + s₀) * (1 + s₁) := by nlinarith
  have hmul_prod : (1 + s₀) * (1 + s₁) * (∏ j : ι, (1 + x j)) ≤ (1 + s₀) * (1 + s₁) * Real.exp X :=
    mul_le_mul_of_nonneg_left hprod_le (by linarith)
  nlinarith

private lemma clause6b_mod9M3Tot_le_one (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    mod9M3Tot s ≤ 1 := by
  have hp := mod9_props s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hp.2.1]
  have hM3_ne : mod9M3 s ≠ 0 := ne_of_gt hM3_pos
  have hM3_nn : 0 ≤ mod9M3 s := le_of_lt hM3_pos
  have hmul : mod9M3 s * mod9M3Tot s = max (mod9SR s) (mod9SB s) + max5 s + 1 / 18 := by
    unfold mod9M3Tot mod9Q mod9A3
    have h1 : mod9M3 s * max (s 0 / mod9M3 s + s 1 / mod9M3 s + s 2 / mod9M3 s)
        (s 3 / mod9M3 s + s 4 / mod9M3 s) = max (mod9SR s) (mod9SB s) := by
      rw [mul_max_of_nonneg _ _ hM3_nn]
      unfold mod9SR mod9SB
      congr 1 <;> field_simp [hM3_ne]
    have h2 : mod9M3 s * max5 (fun i => s i / mod9M3 s) = max5 s := by
      rw [max5_smul_of_nonneg _ hM3_nn]
      congr 1; ext i; field_simp [hM3_ne]
    have h3 : mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s) = 1 / 18 := by field_simp [hM3_ne]
    linarith
  have hle : mod9M3 s * mod9M3Tot s ≤ mod9M3 s := by
    rw [hmul, max_eq_left (le_of_lt hp.2.2.2.2.2.2.2.2.2)]
    have htot : mod9M3 s = mod9SR s + mod9SB s := by
      unfold mod9M3 mod9SR mod9SB; simp only [Fin.sum_univ_five]; ring
    linarith [hp.2.2.2.1, hp.2.2.2.2.1]
  have hdiv : mod9M3 s * mod9M3Tot s ≤ mod9M3 s * 1 := by linarith
  exact le_of_mul_le_mul_left hdiv hM3_pos

private lemma validAlloc_le_one {B : ℚ} {v : Fin 2 → ℚ} {w : Fin 5 → ℚ}
    (hB1 : B ≤ 1 / 2) (hvw : ValidAlloc B v w) (i : Fin 5) :
    0 ≤ allocCell v w i ∧ allocCell v w i ≤ 1 := by
  unfold allocCell
  have hv_nn : 0 ≤ v (brOf i) := hvw.1 (brOf i)
  have hw_nn : 0 ≤ w i := hvw.2.2.1 i
  have hv_le : v (brOf i) ≤ B := by
    have h0 := hvw.1 0; have h1 := hvw.1 1; have hs := hvw.2.1
    unfold brOf; split_ifs <;> linarith
  have hw_le : w i ≤ B := by
    have hle : w i ≤ ∑ j : Fin 5, w j :=
      Finset.single_le_sum (fun j _ => hvw.2.2.1 j) (Finset.mem_univ i)
    linarith [hvw.2.2.2]
  exact ⟨by linarith, by linarith⟩

private lemma validAlloc_corners {B : ℚ} (hB0 : 0 ≤ B) (b : Fin 2) (c : Fin 5) :
    ValidAlloc B (brCorner B b) (cellCorner B c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b'; unfold brCorner; split_ifs <;> linarith
  · unfold brCorner; fin_cases b <;> simp
  · intro i; unfold cellCorner; split_ifs <;> linarith
  · unfold cellCorner; rw [Finset.sum_ite_eq']; simp

private lemma lin_alloc_corner_exists (c : Fin 5 → ℚ) (B : ℚ)
    (hc : ∀ i, 0 ≤ c i) (_hB0 : 0 ≤ B)
    (v : Fin 2 → ℚ) (w : Fin 5 → ℚ) (hvw : ValidAlloc B v w) :
    ∃ (b : Fin 2) (c0 : Fin 5),
      ∑ i : Fin 5, c i * allocCell v w i
        ≤ ∑ i : Fin 5, c i * allocCell (brCorner B b) (cellCorner B c0) i := by
  have hsplit : ∀ (v' : Fin 2 → ℚ) (w' : Fin 5 → ℚ),
      ∑ i : Fin 5, c i * allocCell v' w' i
        = ((c 0 + c 1 + c 2) * v' 0 + (c 3 + c 4) * v' 1) + ∑ i : Fin 5, c i * w' i := by
    intro v' w'
    unfold allocCell brOf
    simp only [Fin.sum_univ_five]
    norm_num
    ring
  have hv_ex : ∃ b : Fin 2,
      (c 0 + c 1 + c 2) * v 0 + (c 3 + c 4) * v 1
        ≤ (c 0 + c 1 + c 2) * brCorner B b 0 + (c 3 + c 4) * brCorner B b 1 := by
    have hR : 0 ≤ c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
    have hB' : 0 ≤ c 3 + c 4 := by linarith [hc 3, hc 4]
    rcases le_total (c 3 + c 4) (c 0 + c 1 + c 2) with h | h
    · refine ⟨0, ?_⟩
      unfold brCorner; simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have := hvw.1 0; have := hvw.1 1; have := hvw.2.1; nlinarith
    · refine ⟨1, ?_⟩
      unfold brCorner; simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have := hvw.1 0; have := hvw.1 1; have := hvw.2.1; nlinarith
  have hw_ex : ∃ c0 : Fin 5,
      ∑ i : Fin 5, c i * w i ≤ ∑ i : Fin 5, c i * cellCorner B c0 i := by
    obtain ⟨c0, _, hc0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) c Finset.univ_nonempty
    refine ⟨c0, ?_⟩
    have hrhs : ∑ i : Fin 5, c i * cellCorner B c0 i = c c0 * B := by
      unfold cellCorner
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hrhs]
    calc ∑ i : Fin 5, c i * w i
        ≤ ∑ i : Fin 5, c c0 * w i := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (hc0_max i (Finset.mem_univ i)) (hvw.2.2.1 i))
      _ = c c0 * ∑ i : Fin 5, w i := (Finset.mul_sum _ _ _).symm
      _ ≤ c c0 * B := mul_le_mul_of_nonneg_left hvw.2.2.2 (hc c0)
  rcases hv_ex with ⟨b, hb⟩
  rcases hw_ex with ⟨c0, hc0⟩
  refine ⟨b, c0, ?_⟩
  rw [hsplit v w, hsplit (brCorner B b) (cellCorner B c0)]
  linarith

private lemma clause6c_transversal_35p1_reduction
    (s₁ σ rem_non3_T K_bd : ℚ)
    (hs10 : 0 ≤ s₁) (hs11 : s₁ ≤ 1 / 2) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) (hrem : 0 ≤ rem_non3_T)
    (hverts : ∀ (vk : Fin 3) (b0 b1 b2 : Fin 2) (c0 c1 c2 : Fin 5),
      mod9TransvCase2_35p1 (mod9Vert3 vk) s₁ σ rem_non3_T
        (brCorner (1 / 3) b0) (brCorner s₁ b1) (brCorner σ b2)
        (cellCorner (1 / 3) c0) (cellCorner s₁ c1) (cellCorner σ c2) ≤ K_bd)
    (s : Fin 5 → ℚ) (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ)
    (hs : Mod9CellWeights s)
    (hvw0 : ValidAlloc (1 / 3) v₀ w₀) (hvw1 : ValidAlloc s₁ v₁ w₁) (hvw2 : ValidAlloc σ v₂ w₂) :
    mod9TransvCase2_35p1 s s₁ σ rem_non3_T v₀ v₁ v₂ w₀ w₁ w₂ ≤ K_bd := by
  have hM3_pos : 0 < mod9M3 s := mod9_M3_pos hs
  have hq_nn : ∀ i, 0 ≤ mod9Q s i := fun i =>
    div_nonneg (by linarith [(mod9_props s hs).1 i]) (le_of_lt hM3_pos)
  -- Step 1: Coordinate-wise linear replacement of `(v₀, w₀)`, `(v₁, w₁)`, `(v₂, w₂)` by corners.
  have hstep0 : ∃ (b0 : Fin 2) (c0 : Fin 5),
      mod9TransvCase2_35p1 s s₁ σ rem_non3_T v₀ v₁ v₂ w₀ w₁ w₂
        ≤ mod9TransvCase2_35p1 s s₁ σ rem_non3_T (brCorner (1 / 3) b0) v₁ v₂ (cellCorner (1 / 3) c0) w₁ w₂ := by
    let coeff : Fin 5 → ℚ := fun i => mod9Q s i * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)
    have hcoeff : ∀ i, 0 ≤ coeff i := fun i =>
      mul_nonneg (mul_nonneg (hq_nn i) (by linarith [(validAlloc_le_one hs11 hvw1 i).2]))
        (by linarith [(validAlloc_le_one hσ1 hvw2 i).2])
    obtain ⟨b0, c0, hle⟩ := lin_alloc_corner_exists coeff (1 / 3) hcoeff (by norm_num) v₀ w₀ hvw0
    refine ⟨b0, c0, ?_⟩
    unfold mod9TransvCase2_35p1
    have hdiff :
        (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
            * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
        - (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell v₀ w₀ i)
            * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
        = (∑ i : Fin 5, coeff i * allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
          - (∑ i : Fin 5, coeff i * allocCell v₀ w₀ i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by dsimp only [coeff]; ring)
    linarith
  rcases hstep0 with ⟨b0, c0, hle0⟩
  have hvw0' : ValidAlloc (1 / 3) (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) :=
    validAlloc_corners (by norm_num) b0 c0
  have hstep1 : ∃ (b1 : Fin 2) (c1 : Fin 5),
      mod9TransvCase2_35p1 s s₁ σ rem_non3_T (brCorner (1 / 3) b0) v₁ v₂ (cellCorner (1 / 3) c0) w₁ w₂
        ≤ mod9TransvCase2_35p1 s s₁ σ rem_non3_T
            (brCorner (1 / 3) b0) (brCorner s₁ b1) v₂ (cellCorner (1 / 3) c0) (cellCorner s₁ c1) w₂ := by
    let coeff : Fin 5 → ℚ := fun i =>
      mod9Q s i * (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i) * (1 - allocCell v₂ w₂ i)
    have hcoeff : ∀ i, 0 ≤ coeff i := fun i =>
      mul_nonneg (mul_nonneg (hq_nn i) (by linarith [(validAlloc_le_one (by norm_num) hvw0' i).2]))
        (by linarith [(validAlloc_le_one hσ1 hvw2 i).2])
    obtain ⟨b1, c1, hle⟩ := lin_alloc_corner_exists coeff s₁ hcoeff hs10 v₁ w₁ hvw1
    refine ⟨b1, c1, ?_⟩
    unfold mod9TransvCase2_35p1
    have hdiff :
        (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
            * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i) * (1 - allocCell v₂ w₂ i)))
        - (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
            * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
        = (∑ i : Fin 5, coeff i * allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i)
          - (∑ i : Fin 5, coeff i * allocCell v₁ w₁ i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by dsimp only [coeff]; ring)
    linarith
  rcases hstep1 with ⟨b1, c1, hle1⟩
  have hvw1' : ValidAlloc s₁ (brCorner s₁ b1) (cellCorner s₁ c1) := validAlloc_corners hs10 b1 c1
  have hstep2 : ∃ (b2 : Fin 2) (c2 : Fin 5),
      mod9TransvCase2_35p1 s s₁ σ rem_non3_T
          (brCorner (1 / 3) b0) (brCorner s₁ b1) v₂ (cellCorner (1 / 3) c0) (cellCorner s₁ c1) w₂
        ≤ mod9TransvCase2_35p1 s s₁ σ rem_non3_T
            (brCorner (1 / 3) b0) (brCorner s₁ b1) (brCorner σ b2)
            (cellCorner (1 / 3) c0) (cellCorner s₁ c1) (cellCorner σ c2) := by
    let coeff : Fin 5 → ℚ := fun i =>
      mod9Q s i * (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
        * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i)
    have hcoeff : ∀ i, 0 ≤ coeff i := fun i =>
      mul_nonneg (mul_nonneg (hq_nn i) (by linarith [(validAlloc_le_one (by norm_num) hvw0' i).2]))
        (by linarith [(validAlloc_le_one hs11 hvw1' i).2])
    obtain ⟨b2, c2, hle⟩ := lin_alloc_corner_exists coeff σ hcoeff hσ0 v₂ w₂ hvw2
    refine ⟨b2, c2, ?_⟩
    unfold mod9TransvCase2_35p1
    have hdiff :
        (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
            * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i)
            * (1 - allocCell (brCorner σ b2) (cellCorner σ c2) i)))
        - (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
            * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i) * (1 - allocCell v₂ w₂ i)))
        = (∑ i : Fin 5, coeff i * allocCell (brCorner σ b2) (cellCorner σ c2) i)
          - (∑ i : Fin 5, coeff i * allocCell v₂ w₂ i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by dsimp only [coeff]; ring)
    linarith
  rcases hstep2 with ⟨b2, c2, hle2⟩
  refine le_trans (le_trans hle0 (le_trans hle1 hle2)) ?_
  -- Step 2: With corners `(b0, b1, b2, c0, c1, c2)` fixed, reduce `s` via `M_3`-scaled convexity to `sVert6`.
  let F (s' : Fin 5 → ℚ) : ℚ :=
    mod9TransvCase2_35p1 s' s₁ σ rem_non3_T
      (brCorner (1 / 3) b0) (brCorner s₁ b1) (brCorner σ b2)
      (cellCorner (1 / 3) c0) (cellCorner s₁ c1) (cellCorner σ c2)
  suffices hscaled : mod9M3 s * (F s - K_bd) ≤ 0 by
    have : F s - K_bd ≤ 0 := nonpos_of_mul_nonpos_right hscaled hM3_pos
    linarith
  refine sVert6_convex_nonpos (fun s' => mod9M3 s' * (F s' - K_bd)) ?_ ?_ s hs
  · intro sA sB lam hsA hsB hl0 hl1
    set sM : Fin 5 → ℚ := fun i => (1 - lam) * sA i + lam * sB i
    have hsM := Mod9CellWeights_conv hsA hsB hl0 hl1
    have hMA : 0 < mod9M3 sA := mod9_M3_pos hsA
    have hMB : 0 < mod9M3 sB := mod9_M3_pos hsB
    have hMM : 0 < mod9M3 sM := mod9_M3_pos hsM
    let K_i : Fin 5 → ℚ := fun i =>
      1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
        * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i)
        * (1 - allocCell (brCorner σ b2) (cellCorner σ c2) i)
    have hmul_form : ∀ s' : Fin 5 → ℚ, 0 < mod9M3 s' →
        mod9M3 s' * (F s' - K_bd)
          = (∑ i : Fin 5, s' i * K_i i)
            + (1 / 18 : ℚ) * (1 / 3 + s₁ + σ)
            + (1 / 3 * s₁ + rem_non3_T) * (mod9M3 s' + max (mod9SR s') (mod9SB s') + max5 s' + 1 / 18)
            - K_bd * mod9M3 s' := by
      intro s' hM'
      have hne : mod9M3 s' ≠ 0 := ne_of_gt hM'
      have hnn : 0 ≤ mod9M3 s' := le_of_lt hM'
      have h1 : mod9M3 s' * (∑ i : Fin 5, mod9Q s' i * K_i i) = ∑ i : Fin 5, s' i * K_i i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by unfold mod9Q; field_simp [hne])
      have h2 : mod9M3 s' * mod9A3 s' = 1 / 18 := by unfold mod9A3; field_simp [hne]
      have h3 : mod9M3 s' * mod9M3Tot s' = max (mod9SR s') (mod9SB s') + max5 s' + 1 / 18 := by
        unfold mod9M3Tot mod9Q mod9A3
        have ha : mod9M3 s' * max (s' 0 / mod9M3 s' + s' 1 / mod9M3 s' + s' 2 / mod9M3 s')
            (s' 3 / mod9M3 s' + s' 4 / mod9M3 s') = max (mod9SR s') (mod9SB s') := by
          rw [mul_max_of_nonneg _ _ hnn]; unfold mod9SR mod9SB; congr 1 <;> field_simp [hne]
        have hb : mod9M3 s' * max5 (fun i => s' i / mod9M3 s') = max5 s' := by
          rw [max5_smul_of_nonneg _ hnn]; congr 1; ext i; field_simp [hne]
        have hc : mod9M3 s' * ((1 / 18 : ℚ) / mod9M3 s') = 1 / 18 := by field_simp [hne]
        linarith
      change mod9M3 s' * (((∑ i : Fin 5, mod9Q s' i * K_i i) + mod9A3 s' * (1 / 3 + s₁ + σ)
        + (1 / 3 * s₁ + rem_non3_T) * (1 + mod9M3Tot s')) - K_bd) = _
      linear_combination h1 + (1 / 3 + s₁ + σ) * h2 + (1 / 3 * s₁ + rem_non3_T) * h3
    rw [hmul_form sM hMM, hmul_form sA hMA, hmul_form sB hMB]
    have hlinK : ∑ i : Fin 5, sM i * K_i i
        = (1 - lam) * (∑ i : Fin 5, sA i * K_i i) + lam * (∑ i : Fin 5, sB i * K_i i) := by
      simp only [sM, Fin.sum_univ_five]; ring
    have hlinM3 : mod9M3 sM = (1 - lam) * mod9M3 sA + lam * mod9M3 sB := by
      unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
    have hmaxRB : max (mod9SR sM) (mod9SB sM)
        ≤ (1 - lam) * max (mod9SR sA) (mod9SB sA) + lam * max (mod9SR sB) (mod9SB sB) := by
      have hR : mod9SR sM = (1 - lam) * mod9SR sA + lam * mod9SR sB := by unfold mod9SR; dsimp only [sM]; ring
      have hB : mod9SB sM = (1 - lam) * mod9SB sA + lam * mod9SB sB := by unfold mod9SB; dsimp only [sM]; ring
      rw [hR, hB]; exact max2_convex _ _ _ _ lam hl0 hl1
    have hmax5_c : max5 sM ≤ (1 - lam) * max5 sA + lam * max5 sB := max5_convex sA sB lam hl0 hl1
    have hrem_nn : 0 ≤ 1 / 3 * s₁ + rem_non3_T := by linarith
    have hK_eq : K_bd * mod9M3 sM = (1 - lam) * (K_bd * mod9M3 sA) + lam * (K_bd * mod9M3 sB) := by
      rw [hlinM3]; ring
    have hrem_c : (1 / 3 * s₁ + rem_non3_T) * (mod9M3 sM + max (mod9SR sM) (mod9SB sM) + max5 sM + 1 / 18)
        ≤ (1 - lam) * ((1 / 3 * s₁ + rem_non3_T) * (mod9M3 sA + max (mod9SR sA) (mod9SB sA) + max5 sA + 1 / 18))
          + lam * ((1 / 3 * s₁ + rem_non3_T) * (mod9M3 sB + max (mod9SR sB) (mod9SB sB) + max5 sB + 1 / 18)) := by
      have hm := mul_le_mul_of_nonneg_left
        (show mod9M3 sM + max (mod9SR sM) (mod9SB sM) + max5 sM + 1 / 18
          ≤ (1 - lam) * (mod9M3 sA + max (mod9SR sA) (mod9SB sA) + max5 sA + 1 / 18)
            + lam * (mod9M3 sB + max (mod9SR sB) (mod9SB sB) + max5 sB + 1 / 18) by linarith) hrem_nn
      linarith
    linarith
  · -- Step 3: Reduce `sVert6` (`Fin 6`) to `mod9Vert3` (`Fin 3`) via branch-preserving permutations.
    intro sk
    have hM_nn : 0 ≤ mod9M3 (sVert6 sk) := le_of_lt (mod9_M3_pos (sVert6_mem sk))
    suffices hle : F (sVert6 sk) ≤ K_bd by exact mul_nonpos_of_nonneg_of_nonpos hM_nn (sub_nonpos.2 hle)
    have hperm : ∀ (σp : Equiv.Perm (Fin 5)) (s' : Fin 5 → ℚ),
        (∀ i : Fin 5, (σp i).val < 3 ↔ i.val < 3) →
        F (s' ∘ σp) = mod9TransvCase2_35p1 s' s₁ σ rem_non3_T
          (brCorner (1 / 3) b0) (brCorner s₁ b1) (brCorner σ b2)
          (cellCorner (1 / 3) (σp c0)) (cellCorner s₁ (σp c1)) (cellCorner σ (σp c2)) := by
      intro σp s' hbr
      have hinv := mod9_perm_invariants σp hbr s'
      have halloc : ∀ (B : ℚ) (b : Fin 2) (c : Fin 5) (i : Fin 5),
          allocCell (brCorner B b) (cellCorner B c) i
            = allocCell (brCorner B b) (cellCorner B (σp c)) (σp i) := by
        intro B b c i
        unfold allocCell brCorner cellCorner
        rw [hinv.2.2.2.2.2.2.2 i]
        have heq : (i = c) ↔ (σp i = σp c) := ⟨fun h => by subst h; rfl, fun h => σp.injective h⟩
        simp only [heq]
      dsimp only [F]
      unfold mod9TransvCase2_35p1
      rw [hinv.2.2.2.2.1, hinv.2.2.2.2.2.1]
      congr 2
      have hterm : ∀ i : Fin 5,
          mod9Q (s' ∘ σp) i *
            (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) c0) i)
               * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ c1) i)
               * (1 - allocCell (brCorner σ b2) (cellCorner σ c2) i))
          = mod9Q s' (σp i) *
            (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) (σp c0)) (σp i))
               * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ (σp c1)) (σp i))
               * (1 - allocCell (brCorner σ b2) (cellCorner σ (σp c2)) (σp i))) := fun i => by
        rw [hinv.2.2.2.2.2.2.1 i, halloc (1 / 3) b0 c0 i, halloc s₁ b1 c1 i, halloc σ b2 c2 i]
      simp_rw [hterm]
      exact Equiv.sum_comp σp (fun j => mod9Q s' j *
        (1 - (1 - allocCell (brCorner (1 / 3) b0) (cellCorner (1 / 3) (σp c0)) j)
           * (1 - allocCell (brCorner s₁ b1) (cellCorner s₁ (σp c1)) j)
           * (1 - allocCell (brCorner σ b2) (cellCorner σ (σp c2)) j)))
    fin_cases sk
    · have h0 : sVert6 0 = mod9Vert3 0 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change F (sVert6 0) ≤ K_bd; rw [h0]; exact hverts 0 b0 b1 b2 c0 c1 c2
    · have h1 : sVert6 1 = mod9Vert3 1 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change F (sVert6 1) ≤ K_bd; rw [h1]; exact hverts 1 b0 b1 b2 c0 c1 c2
    · have h2 : sVert6 2 = mod9Vert3 1 ∘ Equiv.swap (0 : Fin 5) (1 : Fin 5) := by
        ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3, Equiv.swap_apply_def]
      change F (sVert6 2) ≤ K_bd
      rw [h2, hperm (Equiv.swap (0 : Fin 5) (1 : Fin 5)) (mod9Vert3 1) (fun i => by fin_cases i <;> decide)]
      exact hverts 1 b0 b1 b2 _ _ _
    · have h3 : sVert6 3 = mod9Vert3 1 ∘ Equiv.swap (0 : Fin 5) (2 : Fin 5) := by
        ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3, Equiv.swap_apply_def]
      change F (sVert6 3) ≤ K_bd
      rw [h3, hperm (Equiv.swap (0 : Fin 5) (2 : Fin 5)) (mod9Vert3 1) (fun i => by fin_cases i <;> decide)]
      exact hverts 1 b0 b1 b2 _ _ _
    · have h4 : sVert6 4 = mod9Vert3 2 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change F (sVert6 4) ≤ K_bd; rw [h4]; exact hverts 2 b0 b1 b2 c0 c1 c2
    · have h5 : sVert6 5 = mod9Vert3 2 ∘ Equiv.swap (3 : Fin 5) (4 : Fin 5) := by
        ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3, Equiv.swap_apply_def]
      change F (sVert6 5) ≤ K_bd
      rw [h5, hperm (Equiv.swap (3 : Fin 5) (4 : Fin 5)) (mod9Vert3 2) (fun i => by fin_cases i <;> decide)]
      exact hverts 2 b0 b1 b2 _ _ _

private def piSnocEquiv {k : ℕ} (α : Fin (k + 1) → Type*) :
    (∀ i : Fin (k + 1), α i) ≃ (∀ i : Fin k, α i.castSucc) × α (Fin.last k) where
  toFun a := (fun i => a i.castSucc, a (Fin.last k))
  invFun p := Fin.snoc (α := α) p.1 p.2
  left_inv a := Fin.snoc_init_self (α := α) a
  right_inv p := by
    apply Prod.ext
    · funext i; exact Fin.snoc_castSucc (α := α) p.2 p.1 i
    · exact Fin.snoc_last (α := α) p.2 p.1

private lemma icxLe_scale {α β : Type*} [Fintype α] [Fintype β]
    {μ : FinProb α} {ν : FinProb β} {X : α → ℚ} {Y : β → ℚ}
    (c : ℚ) (hc : 0 ≤ c) (h : IcxLe μ X ν Y) :
    IcxLe μ (fun a => c * X a) ν (fun b => c * Y b) := by
  intro t
  by_cases hc0 : c = 0
  · subst hc0
    unfold FinProb.exp
    simp only [zero_mul, ← Finset.sum_mul, μ.sum_one, ν.sum_one, le_refl]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hrew : ∀ z : ℚ, hinge (c * z - t) = c * hinge (z - t / c) := fun z => by
      have heq : c * z - t = c * (z - t / c) := by field_simp [hc0]
      rw [heq, hinge_mul_nonneg hc]
    unfold FinProb.exp
    simp_rw [hrew, ← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h (t / c)) hc

private lemma clause6d_icx_prod_closure (k : ℕ) :
    ∀ (α β : Fin k → Type) [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
      (μ : ∀ i, FinProb (α i)) (ν : ∀ i, FinProb (β i))
      (X : ∀ i, α i → ℚ) (Y : ∀ i, β i → ℚ),
      (∀ i a, 0 ≤ X i a) → (∀ i b, 0 ≤ Y i b) →
      (∀ i, IcxLe (μ i) (X i) (ν i) (Y i)) →
      IcxLe (finProbPi μ) (fun a => ∏ i : Fin k, X i (a i))
            (finProbPi ν) (fun b => ∏ i : Fin k, Y i (b i)) := by
  induction k with
  | zero =>
    intro α β _ _ μ ν X Y _ _ _ t
    unfold FinProb.exp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ← Finset.sum_mul,
      (finProbPi μ).sum_one, (finProbPi ν).sum_one, le_refl]
  | succ n ih =>
    intro α β _ _ μ ν X Y hX hY hicx t
    let μ_pre := finProbPi (fun i : Fin n => μ i.castSucc)
    let ν_pre := finProbPi (fun i : Fin n => ν i.castSucc)
    let X_pre : (∀ i : Fin n, α i.castSucc) → ℚ := fun a => ∏ i : Fin n, X i.castSucc (a i)
    let Y_pre : (∀ i : Fin n, β i.castSucc) → ℚ := fun b => ∏ i : Fin n, Y i.castSucc (b i)
    have hX_pre : ∀ a, 0 ≤ X_pre a := fun a => Finset.prod_nonneg (fun i _ => hX i.castSucc (a i))
    have hY_pre : ∀ b, 0 ≤ Y_pre b := fun b => Finset.prod_nonneg (fun i _ => hY i.castSucc (b i))
    have hih : IcxLe μ_pre X_pre ν_pre Y_pre :=
      ih (fun i => α i.castSucc) (fun i => β i.castSucc)
        (fun i => μ i.castSucc) (fun i => ν i.castSucc)
        (fun i => X i.castSucc) (fun i => Y i.castSucc)
        (fun i a => hX i.castSucc a) (fun i b => hY i.castSucc b) (fun i => hicx i.castSucc)
    have hL : (finProbPi μ).exp (fun a => hinge ((∏ i : Fin (n + 1), X i (a i)) - t))
        = ∑ a_pre : (∀ i : Fin n, α i.castSucc), μ_pre.pmf a_pre *
            (μ (Fin.last n)).exp (fun a_last => hinge (X_pre a_pre * X (Fin.last n) a_last - t)) := by
      unfold FinProb.exp
      rw [Fintype.sum_equiv (piSnocEquiv α) _
        (fun p => μ_pre.pmf p.1 * ((μ (Fin.last n)).pmf p.2 *
          hinge (X_pre p.1 * X (Fin.last n) p.2 - t)))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun a_pre _ => by dsimp only; rw [← Finset.mul_sum])
      · intro a
        change (∏ i : Fin (n + 1), (μ i).pmf (a i)) *
            hinge ((∏ i : Fin (n + 1), X i (a i)) - t) =
          (∏ i : Fin n, (μ i.castSucc).pmf (a i.castSucc)) *
            ((μ (Fin.last n)).pmf (a (Fin.last n)) *
              hinge ((∏ i : Fin n, X i.castSucc (a i.castSucc)) * X (Fin.last n) (a (Fin.last n)) - t))
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; ring
    have hR : (finProbPi ν).exp (fun b => hinge ((∏ i : Fin (n + 1), Y i (b i)) - t))
        = ∑ b_last : β (Fin.last n), (ν (Fin.last n)).pmf b_last *
            ν_pre.exp (fun b_pre => hinge (Y (Fin.last n) b_last * Y_pre b_pre - t)) := by
      unfold FinProb.exp
      rw [Fintype.sum_equiv (piSnocEquiv β) _
        (fun p => (ν (Fin.last n)).pmf p.2 * (ν_pre.pmf p.1 *
          hinge (Y (Fin.last n) p.2 * Y_pre p.1 - t)))]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b_last _ => by dsimp only; rw [← Finset.mul_sum])
      · intro b
        change (∏ i : Fin (n + 1), (ν i).pmf (b i)) *
            hinge ((∏ i : Fin (n + 1), Y i (b i)) - t) =
          (ν (Fin.last n)).pmf (b (Fin.last n)) *
            ((∏ i : Fin n, (ν i.castSucc).pmf (b i.castSucc)) *
              hinge (Y (Fin.last n) (b (Fin.last n)) * (∏ i : Fin n, Y i.castSucc (b i.castSucc)) - t))
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_comm (∏ i : Fin n, Y i.castSucc (b i.castSucc))]
        ring
    rw [hL, hR]
    calc ∑ a_pre, μ_pre.pmf a_pre *
            (μ (Fin.last n)).exp (fun a_last => hinge (X_pre a_pre * X (Fin.last n) a_last - t))
        ≤ ∑ a_pre, μ_pre.pmf a_pre *
            (ν (Fin.last n)).exp (fun b_last => hinge (X_pre a_pre * Y (Fin.last n) b_last - t)) :=
          Finset.sum_le_sum (fun a_pre _ => mul_le_mul_of_nonneg_left
            (icxLe_scale (X_pre a_pre) (hX_pre a_pre) (hicx (Fin.last n)) t) (μ_pre.nonneg a_pre))
      _ = ∑ b_last, (ν (Fin.last n)).pmf b_last *
            μ_pre.exp (fun a_pre => hinge (Y (Fin.last n) b_last * X_pre a_pre - t)) := by
          unfold FinProb.exp
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b_last _ => Finset.sum_congr rfl (fun a_pre _ => by
            rw [mul_comm (X_pre a_pre) (Y (Fin.last n) b_last)]; ring))
      _ ≤ ∑ b_last, (ν (Fin.last n)).pmf b_last *
            ν_pre.exp (fun b_pre => hinge (Y (Fin.last n) b_last * Y_pre b_pre - t)) :=
          Finset.sum_le_sum (fun b_last _ => mul_le_mul_of_nonneg_left
            (icxLe_scale (Y (Fin.last n) b_last) (hY (Fin.last n) b_last) hih t)
            ((ν (Fin.last n)).nonneg b_last))

private lemma iidProdExpR_add {α : Type} [Fintype α] (μ_J : FinProb α) (J : α → ℚ)
    (a b : ℕ) (f : ℚ → ℝ) :
    ∑ x : (Fin a → α), ∑ y : (Fin b → α),
      (((finProbPi (fun _ : Fin a => μ_J)).pmf x : ℝ)
        * ((finProbPi (fun _ : Fin b => μ_J)).pmf y : ℝ)) *
        f ((∏ s : Fin a, J (x s)) * (∏ t : Fin b, J (y t)))
    = iidProdExpR μ_J J (a + b) f := by
  let e : (Fin a → α) × (Fin b → α) ≃ (Fin (a + b) → α) :=
    { toFun := fun p u => Sum.elim p.1 p.2 (finSumFinEquiv.symm u)
      invFun := fun f => (fun s => f (finSumFinEquiv (Sum.inl s)), fun t => f (finSumFinEquiv (Sum.inr t)))
      left_inv := fun p => by ext s <;> simp
      right_inv := fun f => by
        funext u
        cases h : finSumFinEquiv.symm u with
        | inl s =>
          have hu : u = finSumFinEquiv (Sum.inl s) := by rw [← h, finSumFinEquiv.apply_symm_apply]
          subst hu; simp
        | inr t =>
          have hu : u = finSumFinEquiv (Sum.inr t) := by rw [← h, finSumFinEquiv.apply_symm_apply]
          subst hu; simp }
  have hprod : ∀ (g : α → ℚ) (p : (Fin a → α) × (Fin b → α)),
      (∏ s : Fin a, g (p.1 s)) * (∏ t : Fin b, g (p.2 t)) = ∏ u : Fin (a + b), g (e p u) := by
    intro g p
    rw [← Equiv.prod_comp finSumFinEquiv (fun u : Fin (a + b) => g (e p u))]
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl (fun s _ => by simp [e])
    · refine Finset.prod_congr rfl (fun t _ => by simp [e])
  unfold iidProdExpR FinProb.expR
  rw [← Fintype.sum_prod_type (f := fun p : (Fin a → α) × (Fin b → α) =>
    (((finProbPi (fun _ : Fin a => μ_J)).pmf p.1 : ℝ)
      * ((finProbPi (fun _ : Fin b => μ_J)).pmf p.2 : ℝ)) *
      f ((∏ s : Fin a, J (p.1 s)) * (∏ t : Fin b, J (p.2 t))))]
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  dsimp only [finProbPi]
  rw [← Rat.cast_mul, hprod μ_J.pmf p, hprod J p]

private lemma cp_jump_collapse {α : Type} [Fintype α] (μ_J : FinProb α) (J : α → ℚ) :
    ∀ (k : ℕ) (n : Fin k → ℕ) (r : ℕ) (f : ℚ → ℝ),
      (∑ i : Fin k, n i) = r →
      (finProbPi (fun i : Fin k => finProbPi (fun _ : Fin (n i) => μ_J))).expR
        (fun a => f (∏ i : Fin k, ∏ s : Fin (n i), J (a i s)))
      = iidProdExpR μ_J J r f := by
  intro k
  induction k with
  | zero =>
    intro n r f hsum
    have hr0 : r = 0 := by simpa using hsum.symm
    subst hr0
    unfold iidProdExpR FinProb.expR finProbPi
    dsimp only
    let a0 : (∀ i : Fin 0, Fin (n i) → α) := fun i => Fin.elim0 i
    let b0 : Fin 0 → α := fun i => Fin.elim0 i
    have hL : (Finset.univ : Finset (∀ i : Fin 0, Fin (n i) → α)) = {a0} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim a a0
    have hR : (Finset.univ : Finset (Fin 0 → α)) = {b0} := by
      ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim b b0
    rw [hL, hR, Finset.sum_singleton, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro n r f hsum
    set r_pre := ∑ i : Fin m, n i.castSucc
    have hr_eq : r_pre + n (Fin.last m) = r := by
      simpa [r_pre, Fin.sum_univ_castSucc] using hsum
    subst hr_eq
    let α_f : Fin (m + 1) → Type := fun i => Fin (n i) → α
    let μ_pre := finProbPi (fun i : Fin m => finProbPi (fun _ : Fin (n i.castSucc) => μ_J))
    let μ_last := finProbPi (fun _ : Fin (n (Fin.last m)) => μ_J)
    unfold FinProb.expR
    rw [Fintype.sum_equiv (piSnocEquiv α_f) _
      (fun p => ((μ_last.pmf p.2 : ℝ) * ((μ_pre.pmf p.1 : ℝ) *
        f ((∏ i : Fin m, ∏ s : Fin (n i.castSucc), J (p.1 i s))
           * (∏ s : Fin (n (Fin.last m)), J (p.2 s))))))]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only [α_f]
      have hinner : ∀ a_last : Fin (n (Fin.last m)) → α,
          (∑ a_pre : (∀ i : Fin m, Fin (n i.castSucc) → α),
            (μ_last.pmf a_last : ℝ) * ((μ_pre.pmf a_pre : ℝ) *
              f ((∏ i : Fin m, ∏ s : Fin (n i.castSucc), J (a_pre i s))
                 * (∏ s : Fin (n (Fin.last m)), J (a_last s)))))
          = (μ_last.pmf a_last : ℝ) *
              iidProdExpR μ_J J r_pre (fun q => f (q * ∏ s : Fin (n (Fin.last m)), J (a_last s))) := by
        intro a_last
        rw [← Finset.mul_sum]
        congr 1
        exact ih (fun i => n i.castSucc) r_pre
          (fun q => f (q * ∏ s : Fin (n (Fin.last m)), J (a_last s))) rfl
      rw [Finset.sum_congr rfl (fun a_last _ => hinner a_last)]
      unfold iidProdExpR FinProb.expR
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hrew :
          (∑ x : (Fin r_pre → α), ∑ y : (Fin (n (Fin.last m)) → α),
            (μ_last.pmf y : ℝ) * (((finProbPi (fun _ : Fin r_pre => μ_J)).pmf x : ℝ) *
              f ((∏ s : Fin r_pre, J (x s)) * (∏ s : Fin (n (Fin.last m)), J (y s)))))
          = ∑ x : (Fin r_pre → α), ∑ y : (Fin (n (Fin.last m)) → α),
            (((finProbPi (fun _ : Fin r_pre => μ_J)).pmf x : ℝ) * (μ_last.pmf y : ℝ)) *
              f ((∏ s : Fin r_pre, J (x s)) * (∏ s : Fin (n (Fin.last m)), J (y s))) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
      rw [hrew]
      exact iidProdExpR_add μ_J J r_pre (n (Fin.last m)) f
    · intro a
      change ((∏ i : Fin (m + 1), (finProbPi (fun _ : Fin (n i) => μ_J)).pmf (a i) : ℚ) : ℝ) *
          f (∏ i : Fin (m + 1), ∏ s : Fin (n i), J (a i s)) =
        (μ_last.pmf (a (Fin.last m)) : ℝ) * ((μ_pre.pmf (fun i => a i.castSucc) : ℝ) *
          f ((∏ i : Fin m, ∏ s : Fin (n i.castSucc), J (a i.castSucc s))
             * (∏ s : Fin (n (Fin.last m)), J (a (Fin.last m) s))))
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Rat.cast_mul]
      dsimp only [μ_pre, μ_last, finProbPi]
      ring

private lemma cpWt_conv_two (a b : ℝ) (r : ℕ) :
    ∑ m ∈ Finset.range (r + 1), cpWt a (r - m) * cpWt b m = cpWt (a + b) r := by
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hterm : ∀ m ∈ Finset.range (r + 1),
      cpWt a (r - m) * cpWt b m
        = (Real.exp (-(a + b)) / (r.factorial : ℝ)) * (b ^ m * a ^ (r - m) * (r.choose m : ℝ)) := by
    intro m hm
    have hmle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch : ((r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ)) = (r.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmle
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrm_ne : ((r - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - m))
    unfold cpWt
    have hexp : Real.exp (-a) * Real.exp (-b) = Real.exp (-(a + b)) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [hfac_ne, hm_ne, hrm_ne]
    calc Real.exp (-a) * a ^ (r - m) * Real.exp (-b) * b ^ m * (r.factorial : ℝ)
        = (Real.exp (-a) * Real.exp (-b)) * (b ^ m * a ^ (r - m)) * (r.factorial : ℝ) := by ring
      _ = Real.exp (-(a + b)) * (b ^ m * a ^ (r - m)) * ((r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ)) := by
          rw [hexp, hch]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow b a r, add_comm b a]
  unfold cpWt; ring

private lemma cpWt_conv_fin (k : ℕ) :
    ∀ (lam : Fin k → ℝ) (r : ℕ),
      ∑ c ∈ (Finset.univ : Finset (Fin k → Fin (r + 1))).filter
              (fun c => (∑ i : Fin k, (c i).val) = r),
        (∏ i : Fin k, cpWt (lam i) (c i).val)
      = cpWt (∑ i : Fin k, lam i) r := by
  induction k with
  | zero =>
    intro lam r
    cases r with
    | zero =>
      let c0 : Fin 0 → Fin 1 := fun i => Fin.elim0 i
      have hfilt : (Finset.univ : Finset (Fin 0 → Fin 1)).filter
          (fun c => (∑ i : Fin 0, (c i).val) = 0) = {c0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
          Finset.univ_eq_empty, Finset.sum_empty, true_iff]
        exact Subsingleton.elim c c0
      rw [hfilt, Finset.sum_singleton]
      simp [cpWt]
    | succ r' =>
      have hfilt : (Finset.univ : Finset (Fin 0 → Fin (r' + 2))).filter
          (fun c => (∑ i : Fin 0, (c i).val) = r' + 1) = ∅ := by
        ext c; simp
      rw [hfilt, Finset.sum_empty]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      unfold cpWt
      simp [zero_pow (Nat.succ_ne_zero r')]
  | succ n ih =>
    intro lam r
    let S_all : Finset (Fin (n + 1) → Fin (r + 1)) :=
      Finset.univ.filter (fun c => (∑ i : Fin (n + 1), (c i).val) = r)
    let fibre (m : ℕ) : Finset (Fin (n + 1) → Fin (r + 1)) :=
      S_all.filter (fun c => (c (Fin.last n)).val = m)
    have hpart : ∑ c ∈ S_all, (∏ i : Fin (n + 1), cpWt (lam i) (c i).val)
        = ∑ m ∈ Finset.range (r + 1), ∑ c ∈ fibre m, (∏ i : Fin (n + 1), cpWt (lam i) (c i).val) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_range, fibre, Finset.mem_filter]
        constructor
        · intro hc; exact ⟨(c (Fin.last n)).val, (c (Fin.last n)).isLt, hc, rfl⟩
        · rintro ⟨_, _, hc, _⟩; exact hc
      · intro m1 _ m2 _ hne
        change Disjoint (fibre m1) (fibre m2)
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have h1 := (Finset.mem_filter.mp hc1).2
        have h2 := (Finset.mem_filter.mp hc2).2
        exact hne (h1.symm.trans h2)
    have hfib : ∀ m ∈ Finset.range (r + 1),
        (∑ c ∈ fibre m, ∏ i : Fin (n + 1), cpWt (lam i) (c i).val)
        = cpWt (∑ i : Fin n, lam i.castSucc) (r - m) * cpWt (lam (Fin.last n)) m := by
      intro m hm
      have hmlt : m < r + 1 := Finset.mem_range.mp hm
      let S_pre : Finset (Fin n → Fin (r - m + 1)) :=
        Finset.univ.filter (fun c => (∑ i : Fin n, (c i).val) = r - m)
      have hbij : ∑ c ∈ fibre m, (∏ i : Fin (n + 1), cpWt (lam i) (c i).val)
          = ∑ c_pre ∈ S_pre, (∏ i : Fin n, cpWt (lam i.castSucc) (c_pre i).val) * cpWt (lam (Fin.last n)) m := by
        symm
        refine Finset.sum_bij
          (fun (c_pre : Fin n → Fin (r - m + 1)) (_ : c_pre ∈ S_pre) =>
            Fin.snoc (α := fun _ : Fin (n + 1) => Fin (r + 1))
              (fun i : Fin n => ⟨(c_pre i).val, by have := (c_pre i).isLt; omega⟩) ⟨m, hmlt⟩)
          ?_ ?_ ?_ ?_
        · intro c_pre hc_pre
          have hsum_pre : (∑ i : Fin n, (c_pre i).val) = r - m := (Finset.mem_filter.mp hc_pre).2
          simp only [fibre, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rw [Fin.sum_univ_castSucc]
            have hcast : ∀ i : Fin n,
                (Fin.snoc (α := fun _ : Fin (n + 1) => Fin (r + 1))
                  (fun j : Fin n => ⟨(c_pre j).val, by have := (c_pre j).isLt; omega⟩) ⟨m, hmlt⟩ i.castSucc).val
                = (c_pre i).val := fun i => by
              rw [Fin.snoc_castSucc]
            have hlast : (Fin.snoc (α := fun _ : Fin (n + 1) => Fin (r + 1))
                (fun j : Fin n => ⟨(c_pre j).val, by have := (c_pre j).isLt; omega⟩) ⟨m, hmlt⟩ (Fin.last n)).val
                = m := by
              rw [Fin.snoc_last]
            simp_rw [hcast, hlast]
            omega
          · rw [Fin.snoc_last]
        · intro a _ b _ heq
          funext i
          have hi := congrFun heq i.castSucc
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hi
          exact Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) hi)
        · intro c hc
          simp only [fibre, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rcases hc with ⟨hsum_c, hlast_c⟩
          rw [Fin.sum_univ_castSucc, hlast_c] at hsum_c
          have hpre_sum : (∑ i : Fin n, (c i.castSucc).val) = r - m := by omega
          have hle_i : ∀ i : Fin n, (c i.castSucc).val < r - m + 1 := fun i => by
            have hle := Finset.single_le_sum (f := fun j : Fin n => (c j.castSucc).val)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          let c_pre : Fin n → Fin (r - m + 1) := fun i => ⟨(c i.castSucc).val, hle_i i⟩
          refine ⟨c_pre, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre_sum⟩, ?_⟩
          funext j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]; exact Fin.ext hlast_c.symm
          · intro i; rw [Fin.snoc_castSucc]
        · intro c_pre _
          rw [Fin.prod_univ_castSucc, Fin.snoc_last]
          congr 1
          refine Finset.prod_congr rfl (fun i _ => by rw [Fin.snoc_castSucc])
      rw [hbij, ← Finset.sum_mul, ih (fun i => lam i.castSucc) (r - m)]
    change ∑ c ∈ S_all, (∏ i : Fin (n + 1), cpWt (lam i) (c i).val) = _
    rw [hpart, Finset.sum_congr rfl hfib, cpWt_conv_two, Fin.sum_univ_castSucc]

private theorem clause6_parametric_transversal_35p1 : ParametricTransversal35p1Prop := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ s₀ s₁ σ x hs0 hs1 hx hsum
    exact clause6a_exp_product_envelope s₀ s₁ σ x hs0 hs1 hx hsum
  · exact clause6b_mod9M3Tot_le_one
  · intro s₁ σ rem_non3_T K_bd hs10 hs11 hσ0 hσ1 hrem hverts s v₀ v₁ v₂ w₀ w₁ w₂ hs hvw0 hvw1 hvw2
    exact clause6c_transversal_35p1_reduction s₁ σ rem_non3_T K_bd hs10 hs11 hσ0 hσ1 hrem hverts
      s v₀ v₁ v₂ w₀ w₁ w₂ hs hvw0 hvw1 hvw2
  · intro k α β _ _ μ ν X Y hX hY hicx
    exact clause6d_icx_prod_closure k α β μ ν X Y hX hY hicx
  · intro α _ μ_J J f k lam r _hlam
    have hrew : ∀ c ∈ (Finset.univ : Finset (Fin k → Fin (r + 1))).filter
          (fun c => (∑ i : Fin k, (c i).val) = r),
        (∏ i : Fin k, cpWt (lam i) (c i).val) *
          (finProbPi (fun i : Fin k => finProbPi (fun _ : Fin (c i).val => μ_J))).expR
            (fun a => f (∏ i : Fin k, ∏ s : Fin (c i).val, J (a i s)))
        = (∏ i : Fin k, cpWt (lam i) (c i).val) * iidProdExpR μ_J J r f := by
      intro c hc
      congr 1
      exact cp_jump_collapse μ_J J k (fun i => (c i).val) r f (Finset.mem_filter.mp hc).2
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, cpWt_conv_fin k lam r]

-- ============================================================================
-- Section G: Clause 7 — `V4LiveBoxAndRescalingProp` & Final Master Theorem
-- ============================================================================

private lemma headBudget_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ headBudget p := by
  unfold headBudget
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  positivity

private lemma simplex3_max (g : ℚ × ℚ → ℚ) (S : ℚ) (hS : 0 ≤ S)
    (hconv : ∀ p₁ p₂ lam, 0 ≤ lam → lam ≤ 1 →
      0 ≤ p₁.1 → 0 ≤ p₁.2 → p₁.1 + p₁.2 ≤ S →
      0 ≤ p₂.1 → 0 ≤ p₂.2 → p₂.1 + p₂.2 ≤ S →
      g ((1 - lam) * p₁.1 + lam * p₂.1, (1 - lam) * p₁.2 + lam * p₂.2)
        ≤ (1 - lam) * g p₁ + lam * g p₂)
    (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ S) :
    g (x, y) ≤ max (g (0, 0)) (max (g (S, 0)) (g (0, S))) := by
  by_cases hS0 : S = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    exact le_max_left _ _
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
    by_cases hc0 : x + y = 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst hx0; subst hy0
      exact le_max_left _ _
    · have hcpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hc0)
      set c := x + y
      have hlam1_0 : 0 ≤ x / c := div_nonneg hx (le_of_lt hcpos)
      have hlam1_1 : x / c ≤ 1 := (div_le_one hcpos).2 (by linarith)
      have hdiag : ((1 - x / c) * 0 + (x / c) * c, (1 - x / c) * c + (x / c) * 0) = (x, y) := by
        ext <;> field_simp [ne_of_gt hcpos] <;> ring
      have hstep1 : g (x, y) ≤ (1 - x / c) * g (0, c) + (x / c) * g (c, 0) := by
        rw [← hdiag]
        exact hconv (0, c) (c, 0) (x / c) hlam1_0 hlam1_1
          le_rfl (le_of_lt hcpos) (by linarith) (le_of_lt hcpos) le_rfl (by linarith)
      have hlam2_0 : 0 ≤ c / S := div_nonneg (le_of_lt hcpos) (le_of_lt hSpos)
      have hlam2_1 : c / S ≤ 1 := (div_le_one hSpos).2 hxy
      have h0c : ((1 - c / S) * 0 + (c / S) * 0, (1 - c / S) * 0 + (c / S) * S) = (0, c) := by
        ext <;> field_simp [ne_of_gt hSpos] <;> ring
      have hc0' : ((1 - c / S) * 0 + (c / S) * S, (1 - c / S) * 0 + (c / S) * 0) = (c, 0) := by
        ext <;> field_simp [ne_of_gt hSpos] <;> ring
      have hstep2a : g (0, c) ≤ (1 - c / S) * g (0, 0) + (c / S) * g (0, S) := by
        rw [← h0c]
        exact hconv (0, 0) (0, S) (c / S) hlam2_0 hlam2_1
          le_rfl le_rfl (by linarith) le_rfl hS (by linarith)
      have hstep2b : g (c, 0) ≤ (1 - c / S) * g (0, 0) + (c / S) * g (S, 0) := by
        rw [← hc0']
        exact hconv (0, 0) (S, 0) (c / S) hlam2_0 hlam2_1
          le_rfl le_rfl (by linarith) hS le_rfl (by linarith)
      set M := max (g (0, 0)) (max (g (S, 0)) (g (0, S)))
      have hM00 : g (0, 0) ≤ M := le_max_left _ _
      have hMS0 : g (S, 0) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hM0S : g (0, S) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have h0cM : g (0, c) ≤ M := by nlinarith
      have hc0M : g (c, 0) ≤ M := by nlinarith
      nlinarith

private lemma simplex3_max_bound (g : ℚ × ℚ → ℚ) (S K : ℚ) (hS : 0 ≤ S)
    (hconv : ∀ p₁ p₂ lam, 0 ≤ lam → lam ≤ 1 →
      0 ≤ p₁.1 → 0 ≤ p₁.2 → p₁.1 + p₁.2 ≤ S →
      0 ≤ p₂.1 → 0 ≤ p₂.2 → p₂.1 + p₂.2 ≤ S →
      g ((1 - lam) * p₁.1 + lam * p₂.1, (1 - lam) * p₁.2 + lam * p₂.2)
        ≤ (1 - lam) * g p₁ + lam * g p₂)
    (hbd : ∀ k : Fin 3, g (simplexCorner3 S k) ≤ K)
    (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ S) :
    g (x, y) ≤ K := by
  have h00 : g (0, 0) ≤ K := by simpa [simplexCorner3] using hbd 0
  have hS0 : g (S, 0) ≤ K := by simpa [simplexCorner3] using hbd 1
  have h0S : g (0, S) ≤ K := by simpa [simplexCorner3] using hbd 2
  exact le_trans (simplex3_max g S hS hconv x y hx hy hxy) (max_le h00 (max_le hS0 h0S))

private lemma primeBranchAtom_nonneg (p B : ℕ) (v : ℚ) (b : ℕ)
    (hp : 5 ≤ p) (_hB : 1 ≤ B) (hv_le : v ≤ headBudget p) :
    0 ≤ primeBranchAtom p B v b := by
  unfold primeBranchAtom
  have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  have hcp : 0 < headCap p := by unfold headCap; exact div_pos (by linarith) hp2
  split_ifs with h0 hlt heq
  · unfold headCap; unfold headBudget at hv_le
    have hden : (0 : ℚ) < ((p : ℚ) - 2) * (p : ℚ) := by positivity
    have hsub : 1 - ((p : ℚ) - 1) / ((p : ℚ) - 2) / (p : ℚ) - 1 / ((p : ℚ) - 2)
        = ((p : ℚ) ^ 2 - 4 * (p : ℚ) + 1) / (((p : ℚ) - 2) * (p : ℚ)) := by
      field_simp; ring
    have hnum : (0 : ℚ) ≤ (p : ℚ) ^ 2 - 4 * (p : ℚ) + 1 := by nlinarith
    have hge : 0 ≤ 1 - ((p : ℚ) - 1) / ((p : ℚ) - 2) / (p : ℚ) - 1 / ((p : ℚ) - 2) := by
      rw [hsub]; exact div_nonneg hnum (le_of_lt hden)
    linarith
  · apply mul_nonneg (le_of_lt hcp)
    rw [pow_succ]
    have h1 : (p : ℚ) ^ b ≤ (p : ℚ) ^ b * (p : ℚ) := by
      have : (0 : ℚ) ≤ (p : ℚ) ^ b := by positivity
      nlinarith
    exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) h1)
  · positivity
  · exact le_rfl

private lemma primeBranchAtom_le_of_le (p B : ℕ) {v₁ v₂ : ℚ} (b : ℕ) (hv : v₁ ≤ v₂) :
    primeBranchAtom p B v₂ b ≤ primeBranchAtom p B v₁ b := by
  unfold primeBranchAtom; split_ifs <;> linarith

private lemma primeBranchAtom_aff (p B : ℕ) (b : ℕ) (x₁ x₂ lam : ℚ) :
    primeBranchAtom p B ((1 - lam) * x₁ + lam * x₂) b
      = (1 - lam) * primeBranchAtom p B x₁ b + lam * primeBranchAtom p B x₂ b := by
  unfold primeBranchAtom; split_ifs <;> ring

private lemma primeBranchAtom_max_concave (p B : ℕ) (b : ℕ)
    (x₁ y₁ x₂ y₂ lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * primeBranchAtom p B (max x₁ y₁) b + lam * primeBranchAtom p B (max x₂ y₂) b
      ≤ primeBranchAtom p B (max ((1 - lam) * x₁ + lam * x₂) ((1 - lam) * y₁ + lam * y₂)) b := by
  have hmax := max2_convex x₁ y₁ x₂ y₂ lam hl0 hl1
  calc (1 - lam) * primeBranchAtom p B (max x₁ y₁) b + lam * primeBranchAtom p B (max x₂ y₂) b
      = primeBranchAtom p B ((1 - lam) * max x₁ y₁ + lam * max x₂ y₂) b :=
        (primeBranchAtom_aff p B b _ _ lam).symm
    _ ≤ primeBranchAtom p B (max ((1 - lam) * x₁ + lam * x₂) ((1 - lam) * y₁ + lam * y₂)) b :=
        primeBranchAtom_le_of_le p B b hmax

private lemma prodBranchWeight12_props (P : Fin 2 → ℕ) (B : ℕ) (vR vB : Fin 2 → ℚ) (b : Fin 2 → ℕ)
    (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv : ∀ j, 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P j)) :
    0 ≤ prodBranchWeight12 P B (fun j => max (vR j) (vB j)) b ∧
    prodBranchWeight12 P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight12 P B vR b ∧
    prodBranchWeight12 P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight12 P B vB b := by
  unfold prodBranchWeight12; simp only [Fin.prod_univ_two]
  have hnn : ∀ j, 0 ≤ primeBranchAtom (P j) B (max (vR j) (vB j)) (b j) := fun j =>
    primeBranchAtom_nonneg (P j) B _ (b j) (hP j) hB
      (max_le (by linarith [(hv j).2.1, (hv j).2.2]) (by linarith [(hv j).1, (hv j).2.2]))
  have hleR : ∀ j, primeBranchAtom (P j) B (max (vR j) (vB j)) (b j)
      ≤ primeBranchAtom (P j) B (vR j) (b j) := fun j =>
    primeBranchAtom_le_of_le (P j) B (b j) (le_max_left _ _)
  have hleB : ∀ j, primeBranchAtom (P j) B (max (vR j) (vB j)) (b j)
      ≤ primeBranchAtom (P j) B (vB j) (b j) := fun j =>
    primeBranchAtom_le_of_le (P j) B (b j) (le_max_right _ _)
  exact ⟨mul_nonneg (hnn 0) (hnn 1),
    mul_le_mul (hleR 0) (hleR 1) (hnn 1) (le_trans (hnn 0) (hleR 0)),
    mul_le_mul (hleB 0) (hleB 1) (hnn 1) (le_trans (hnn 0) (hleB 0))⟩

private lemma prime5HighAtom_nonneg (B b : ℕ) : 0 ≤ prime5HighAtom B b := by
  unfold prime5HighAtom
  split_ifs with h1 h2
  · rw [pow_succ]
    have hpos : (0 : ℚ) < (5 : ℚ) ^ b := by positivity
    have hle : (5 : ℚ) ^ b ≤ (5 : ℚ) ^ b * 5 := by linarith
    exact mul_nonneg (by norm_num) (sub_nonneg.2 (one_div_le_one_div_of_le hpos hle))
  · positivity
  · exact le_rfl

private lemma cellPhiFin_mul_M3 (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (m t : ℚ)
    (hs : Mod9CellWeights s) :
    mod9M3 s * cellPhiFin s s_br A m t
      = (s_br - max5 s) * hinge (2 * m - t)
        + (max5 s - 1 / 27) * hinge (3 * m - t)
        + (∑ a ∈ Finset.Ico 3 A,
            (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
        + (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by
  have hMne : mod9M3 s ≠ 0 := ne_of_gt (mod9_M3_pos hs)
  unfold cellPhiFin
  dsimp only
  have h1 : mod9M3 s * ((s_br / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - t))
      = (s_br - max5 s) * hinge (2 * m - t) := by field_simp [hMne]
  have h2 : mod9M3 s * ((max5 s / mod9M3 s - 1 / mod9M3 s / 27) * hinge (3 * m - t))
      = (max5 s - 1 / 27) * hinge (3 * m - t) := by field_simp [hMne]
  have h3 : mod9M3 s * ∑ a ∈ Finset.Ico 3 A,
        (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t)
      = ∑ a ∈ Finset.Ico 3 A,
        (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by field_simp [hMne])
  have h4 : mod9M3 s * ((1 / mod9M3 s / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t))
      = (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by field_simp [hMne]
  linear_combination h1 + h2 + h3 + h4

private lemma cellPhiFin_ge_base (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (m t : ℚ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) (hm : 0 ≤ m) :
    (s_br / mod9M3 s) * hinge (m - t) ≤ cellPhiFin s s_br A m t := by
  have hMpos : 0 < mod9M3 s := mod9_M3_pos hs
  have hMne : mod9M3 s ≠ 0 := ne_of_gt hMpos
  have hp := mod9_props s hs
  suffices hmul : s_br * hinge (m - t) ≤ mod9M3 s * cellPhiFin s s_br A m t by
    have h1 : mod9M3 s * ((s_br / mod9M3 s) * hinge (m - t)) = s_br * hinge (m - t) := by
      field_simp [hMne]
    exact le_of_mul_le_mul_left (h1.symm ▸ hmul) hMpos
  rw [cellPhiFin_mul_M3 s s_br A m t hs]
  have htel : (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1))) + 1 / (3 : ℚ) ^ A
      = 1 / 27 := by
    induction A, hA using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      linarith
  have hsum_ge :
      (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1))) * hinge (m - t)
        ≤ ∑ a ∈ Finset.Ico 3 A,
            (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun a ha => ?_)
    have ha3 : 3 ≤ a := (Finset.mem_Ico.mp ha).1
    have hw_nn : 0 ≤ 1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1) := by
      rw [pow_succ]
      have hpos : (0 : ℚ) < (3 : ℚ) ^ a := by positivity
      exact sub_nonneg.2 (one_div_le_one_div_of_le hpos (by linarith))
    have haQ : (1 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ a + 1)
    exact mul_le_mul_of_nonneg_left (hinge_mono (by nlinarith)) hw_nn
  have h1 : (s_br - max5 s) * hinge (m - t) ≤ (s_br - max5 s) * hinge (2 * m - t) :=
    mul_le_mul_of_nonneg_left (hinge_mono (by linarith)) (by linarith)
  have h2 : (max5 s - 1 / 27) * hinge (m - t) ≤ (max5 s - 1 / 27) * hinge (3 * m - t) :=
    mul_le_mul_of_nonneg_left (hinge_mono (by linarith)) (by linarith [hp.2.2.1])
  have h4 : (1 / (3 : ℚ) ^ A) * hinge (m - t) ≤ (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by
    have hAQ : (1 : ℚ) ≤ ((A + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ A + 1)
    exact mul_le_mul_of_nonneg_left (hinge_mono (by nlinarith)) (by positivity)
  have htot : ((s_br - max5 s) + (max5 s - 1 / 27)
      + (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1))) + 1 / (3 : ℚ) ^ A) * hinge (m - t)
      = s_br * hinge (m - t) := by
    have : (s_br - max5 s) + (max5 s - 1 / 27)
        + (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1))) + 1 / (3 : ℚ) ^ A = s_br := by
      linarith
    rw [this]
  linarith

private lemma cellPairFin_eq_RB (s : Fin 5 → ℚ) (A : ℕ) (m t : ℚ) (hs : Mod9CellWeights s) :
    cellPairFin s (mod9SR s) (mod9SB s) A m t
      = cellPhiFin s (mod9SR s) A m t + (mod9SB s / mod9M3 s) * hinge (m - t) := by
  have hlt := (mod9_props s hs).2.2.2.2.2.2.2.2.2
  unfold cellPairFin
  rw [max_eq_left (le_of_lt hlt), min_eq_right (le_of_lt hlt)]

private lemma cellPhiFin_M3_convex_s (A : ℕ) (m t : ℚ) (s_br : (Fin 5 → ℚ) → ℚ)
    (hm : 0 ≤ m)
    (hlin : ∀ s₁ s₂ lam, s_br (fun i => (1 - lam) * s₁ i + lam * s₂ i) = (1 - lam) * s_br s₁ + lam * s_br s₂)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cellPhiFin sM (s_br sM) A m t
      ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (s_br s₁) A m t)
        + lam * (mod9M3 s₂ * cellPhiFin s₂ (s_br s₂) A m t) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  rw [cellPhiFin_mul_M3 sM _ A m t hsM, cellPhiFin_mul_M3 s₁ _ A m t hs1,
      cellPhiFin_mul_M3 s₂ _ A m t hs2, hlin s₁ s₂ lam]
  have hmax_c := max5_convex s₁ s₂ lam hl0 hl1
  have hcoeff : 0 ≤ hinge (3 * m - t) - hinge (2 * m - t) :=
    sub_nonneg.2 (hinge_mono (by linarith))
  nlinarith

private lemma v4LBZone3_eq_max2 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t v5R v5B : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hm : 0 ≤ m) (hwRB : 0 ≤ wRB) :
    let phiR := cellPhiFin s (mod9SR s) A m t
    let phiB := cellPhiFin s (mod9SB s) A m t
    let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
    let cA := wRB * pairRB + wRo * phiR + wBo * phiB
    v4LBZone3 s A wRB wRo wBo m t v5R v5B
      = max ((1 - v5B) * (cA - (wRB + wRo) * phiR) + (1 - v5R) * ((wRB + wRo) * phiR) - (4 / 15) * cA)
            ((1 - v5R) * (cA - (wRB + wBo) * phiB) + (1 - v5B) * ((wRB + wBo) * phiB) - (4 / 15) * cA) := by
  intro phiR phiB pairRB cA
  have hp := mod9_props s hs
  have hpair_eq : pairRB = phiR + (mod9SB s / mod9M3 s) * hinge (m - t) :=
    cellPairFin_eq_RB s A m t hs
  have hΔ : 0 ≤ wRB * (phiB - (mod9SB s / mod9M3 s) * hinge (m - t)) := by
    have hge := cellPhiFin_ge_base s (mod9SB s) A m t hs (le_of_lt hp.2.2.2.2.2.2.2.2.1) hA hm
    exact mul_nonneg hwRB (by linarith)
  set R1 := (1 - v5B) * (cA - (wRB + wRo) * phiR) + (1 - v5R) * ((wRB + wRo) * phiR) - (4 / 15) * cA
  set R2 := (1 - v5R) * (cA - (wRB + wBo) * phiB) + (1 - v5B) * ((wRB + wBo) * phiB) - (4 / 15) * cA
  have hdiff : R2 - R1 = (v5R - v5B) * (wRB * (phiB - (mod9SB s / mod9M3 s) * hinge (m - t))) := by
    dsimp only [R1, R2, cA]; rw [hpair_eq]; ring
  unfold v4LBZone3; dsimp only
  rcases le_total v5R v5B with h | h
  · have h21 : R2 ≤ R1 := by
      have hm' := mul_nonpos_of_nonpos_of_nonneg (show v5R - v5B ≤ 0 by linarith) hΔ
      linarith [hdiff]
    rw [max_eq_left h21, min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    dsimp only [R1, cA, pairRB, phiR, phiB]; ring
  · have h12 : R1 ≤ R2 := by
      have hm' := mul_nonneg (show 0 ≤ v5R - v5B by linarith) hΔ
      linarith [hdiff]
    rw [max_eq_right h12, min_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    dsimp only [R2, cA, pairRB, phiR, phiB]; ring

private lemma v4LBZone3_convex_v5 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hm : 0 ≤ m) (hwRB : 0 ≤ wRB)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    v4LBZone3 s A wRB wRo wBo m t ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2)
      ≤ (1 - lam) * v4LBZone3 s A wRB wRo wBo m t p₁.1 p₁.2
        + lam * v4LBZone3 s A wRB wRo wBo m t p₂.1 p₂.2 := by
  rw [v4LBZone3_eq_max2 s A wRB wRo wBo m t _ _ hs hA hm hwRB,
      v4LBZone3_eq_max2 s A wRB wRo wBo m t p₁.1 p₁.2 hs hA hm hwRB,
      v4LBZone3_eq_max2 s A wRB wRo wBo m t p₂.1 p₂.2 hs hA hm hwRB]
  set phiR := cellPhiFin s (mod9SR s) A m t
  set phiB := cellPhiFin s (mod9SB s) A m t
  set pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
  set cA := wRB * pairRB + wRo * phiR + wBo * phiB
  have h1 : (1 - ((1 - lam) * p₁.2 + lam * p₂.2)) * (cA - (wRB + wRo) * phiR)
        + (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) * ((wRB + wRo) * phiR) - (4 / 15) * cA
      = (1 - lam) * ((1 - p₁.2) * (cA - (wRB + wRo) * phiR) + (1 - p₁.1) * ((wRB + wRo) * phiR) - (4 / 15) * cA)
        + lam * ((1 - p₂.2) * (cA - (wRB + wRo) * phiR) + (1 - p₂.1) * ((wRB + wRo) * phiR) - (4 / 15) * cA) := by
    ring
  have h2 : (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) * (cA - (wRB + wBo) * phiB)
        + (1 - ((1 - lam) * p₁.2 + lam * p₂.2)) * ((wRB + wBo) * phiB) - (4 / 15) * cA
      = (1 - lam) * ((1 - p₁.1) * (cA - (wRB + wBo) * phiB) + (1 - p₁.2) * ((wRB + wBo) * phiB) - (4 / 15) * cA)
        + lam * ((1 - p₂.1) * (cA - (wRB + wBo) * phiB) + (1 - p₂.2) * ((wRB + wBo) * phiB) - (4 / 15) * cA) := by
    ring
  rw [h1, h2]
  exact max2_convex _ _ _ _ lam hl0 hl1

private lemma v4LBExp_convex_v5 (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j))
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    v4LBExp P A B s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12 t
      ≤ (1 - lam) * v4LBExp P A B s p₁.1 p₁.2 vR12 vB12 t
        + lam * v4LBExp P A B s p₂.1 p₂.2 vR12 vB12 t := by
  unfold v4LBExp
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun b12 _ => ?_)
  have hwp := prodBranchWeight12_props P B vR12 vB12 b12 hB hP hv12
  let wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
  let wRo := prodBranchWeight12 P B vR12 b12 - wRB
  let wBo := prodBranchWeight12 P B vB12 b12 - wRB
  have hz := v4LBZone3_convex_v5 s A wRB wRo wBo (((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)) t
    hs hA (by positivity) hwp.1 p₁ p₂ lam hl0 hl1
  dsimp only [wRB, wRo, wBo] at hz
  linarith

private lemma v4LBExp_convex_v12 (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2) (t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j))
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    v4LBExp P A B s v5R v5B
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) t
      ≤ (1 - lam) * v4LBExp P A B s v5R v5B
          (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) t
        + lam * v4LBExp P A B s v5R v5B
          (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) t := by
  have hp := mod9_props s hs
  have hlA_nn : 0 ≤ min (1 - v5R) (1 - v5B) - 4 / 15 := by
    have : (2 / 3 : ℚ) ≤ min (1 - v5R) (1 - v5B) := le_min (by linarith) (by linarith)
    linarith
  have hrew : ∀ (wR wB wRB m : ℚ),
      wRB * cellPairFin s (mod9SR s) (mod9SB s) A m t
        + (wR - wRB) * cellPhiFin s (mod9SR s) A m t
        + (wB - wRB) * cellPhiFin s (mod9SB s) A m t
      = wR * cellPhiFin s (mod9SR s) A m t + wB * cellPhiFin s (mod9SB s) A m t
        - wRB * (cellPhiFin s (mod9SB s) A m t - (mod9SB s / mod9M3 s) * hinge (m - t)) := fun wR wB wRB m => by
    rw [cellPairFin_eq_RB s A m t hs]; ring
  have hcoeff_nn : ∀ m : ℚ, 0 ≤ m →
      0 ≤ cellPhiFin s (mod9SB s) A m t - (mod9SB s / mod9M3 s) * hinge (m - t) := fun m hm => by
    have hge := cellPhiFin_ge_base s (mod9SB s) A m t hs (le_of_lt hp.2.2.2.2.2.2.2.2.1) hA hm
    linarith
  unfold v4LBExp
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun b12 _ => ?_)
  set m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
  have hm12 : 0 ≤ m12 := by positivity
  have hexp : ∀ (wR wB wRB : ℚ),
      v4LBZone3 s A wRB (wR - wRB) (wB - wRB) m12 t v5R v5B
        + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
            (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wR - wRB) * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wB - wRB) * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
      = wR * ((min (1 - v5R) (1 - v5B) - 4 / 15 + max 0 (v5B - v5R)) * cellPhiFin s (mod9SR s) A m12 t
              + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
        + wB * ((min (1 - v5R) (1 - v5B) - 4 / 15 + max 0 (v5R - v5B)) * cellPhiFin s (mod9SB s) A m12 t
              + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
        - wRB * ((min (1 - v5R) (1 - v5B) - 4 / 15)
              * (cellPhiFin s (mod9SB s) A m12 t - (mod9SB s / mod9M3 s) * hinge (m12 - t))
              + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5
                  * (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
                     - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t))) := by
    intro wR wB wRB
    unfold v4LBZone3; dsimp only
    rw [hrew wR wB wRB m12]
    have hsum5 : ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + (wR - wRB) * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + (wB - wRB) * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
        = wR * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
          + wB * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
          - wRB * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
              (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
               - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t))) := by
      have hpt : ∀ b5 ∈ Finset.Icc 1 B,
          prime5HighAtom B b5 *
            (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wR - wRB) * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wB - wRB) * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
          = wR * (prime5HighAtom B b5 * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
            + wB * (prime5HighAtom B b5 * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
            - wRB * (prime5HighAtom B b5 *
                (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
                 - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t))) := fun b5 _ => by
        rw [hrew wR wB wRB (m12 * ((b5 + 1 : ℕ) : ℚ))]; ring
      rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum5]; ring
  rw [hexp, hexp, hexp]
  have hwR_aff : prodBranchWeight12 P B (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1)) b12
      = (1 - lam) * prodBranchWeight12 P B (Function.update vR12 j₀ p₁.1) b12
        + lam * prodBranchWeight12 P B (Function.update vR12 j₀ p₂.1) b12 := by
    unfold prodBranchWeight12
    fin_cases j₀
    · simp only [Fin.zero_eta, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [primeBranchAtom_aff]; ring
    · simp only [Fin.mk_one, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [primeBranchAtom_aff]; ring
  have hwB_aff : prodBranchWeight12 P B (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) b12
      = (1 - lam) * prodBranchWeight12 P B (Function.update vB12 j₀ p₁.2) b12
        + lam * prodBranchWeight12 P B (Function.update vB12 j₀ p₂.2) b12 := by
    unfold prodBranchWeight12
    fin_cases j₀
    · simp only [Fin.zero_eta, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [primeBranchAtom_aff]; ring
    · simp only [Fin.mk_one, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [primeBranchAtom_aff]; ring
  have hwRB_conc :
      (1 - lam) * prodBranchWeight12 P B (fun j => max (Function.update vR12 j₀ p₁.1 j) (Function.update vB12 j₀ p₁.2 j)) b12
        + lam * prodBranchWeight12 P B (fun j => max (Function.update vR12 j₀ p₂.1 j) (Function.update vB12 j₀ p₂.2 j)) b12
      ≤ prodBranchWeight12 P B (fun j => max (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1) j)
          (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2) j)) b12 := by
    unfold prodBranchWeight12
    fin_cases j₀
    · simp only [Fin.zero_eta, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      have hother_nn : 0 ≤ primeBranchAtom (P 1) B (max (vR12 1) (vB12 1)) (b12 1) :=
        primeBranchAtom_nonneg (P 1) B _ (b12 1) (hP 1) hB
          (max_le (by linarith [(hv12 1).2.1, (hv12 1).2.2]) (by linarith [(hv12 1).1, (hv12 1).2.2]))
      have hc := primeBranchAtom_max_concave (P 0) B (b12 0) p₁.1 p₁.2 p₂.1 p₂.2 lam hl0 hl1
      nlinarith
    · simp only [Fin.mk_one, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hother_nn : 0 ≤ primeBranchAtom (P 0) B (max (vR12 0) (vB12 0)) (b12 0) :=
        primeBranchAtom_nonneg (P 0) B _ (b12 0) (hP 0) hB
          (max_le (by linarith [(hv12 0).2.1, (hv12 0).2.2]) (by linarith [(hv12 0).1, (hv12 0).2.2]))
      have hc := primeBranchAtom_max_concave (P 1) B (b12 1) p₁.1 p₁.2 p₂.1 p₂.2 lam hl0 hl1
      nlinarith
  have hK_nn : 0 ≤ (min (1 - v5R) (1 - v5B) - 4 / 15)
        * (cellPhiFin s (mod9SB s) A m12 t - (mod9SB s / mod9M3 s) * hinge (m12 - t))
      + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5
          * (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t)) := by
    have h1 := mul_nonneg hlA_nn (hcoeff_nn m12 hm12)
    have h2 : 0 ≤ ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5
          * (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t)) :=
      Finset.sum_nonneg (fun b5 _ =>
        mul_nonneg (prime5HighAtom_nonneg B b5) (hcoeff_nn _ (by positivity)))
    linarith
  have hmul_K := mul_le_mul_of_nonneg_right hwRB_conc hK_nn
  rw [hwR_aff, hwB_aff]
  linarith

private lemma v4LBExp_M3_convex_s (P : Fin 2 → ℕ) (A B : ℕ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j))
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * v4LBExp P A B sM v5R v5B vR12 vB12 t
      ≤ (1 - lam) * (mod9M3 s₁ * v4LBExp P A B s₁ v5R v5B vR12 vB12 t)
        + lam * (mod9M3 s₂ * v4LBExp P A B s₂ v5R v5B vR12 vB12 t) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hlinR : ∀ x y l, mod9SR (fun i => (1 - l) * x i + l * y i) = (1 - l) * mod9SR x + l * mod9SR y :=
    fun _ _ _ => by unfold mod9SR; ring
  have hlinB : ∀ x y l, mod9SB (fun i => (1 - l) * x i + l * y i) = (1 - l) * mod9SB x + l * mod9SB y :=
    fun _ _ _ => by unfold mod9SB; ring
  have hc_phiR : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPhiFin sM (mod9SR sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (mod9SR s₁) A m t)
          + lam * (mod9M3 s₂ * cellPhiFin s₂ (mod9SR s₂) A m t) :=
    fun m hm => cellPhiFin_M3_convex_s A m t mod9SR hm hlinR s₁ s₂ lam hs1 hs2 hl0 hl1
  have hc_phiB : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPhiFin sM (mod9SB sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (mod9SB s₁) A m t)
          + lam * (mod9M3 s₂ * cellPhiFin s₂ (mod9SB s₂) A m t) :=
    fun m hm => cellPhiFin_M3_convex_s A m t mod9SB hm hlinB s₁ s₂ lam hs1 hs2 hl0 hl1
  have hc_pairRB : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPairFin sM (mod9SR sM) (mod9SB sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPairFin s₁ (mod9SR s₁) (mod9SB s₁) A m t)
          + lam * (mod9M3 s₂ * cellPairFin s₂ (mod9SR s₂) (mod9SB s₂) A m t) := by
    intro m hm
    have hmul : ∀ s' : Fin 5 → ℚ, Mod9CellWeights s' →
        mod9M3 s' * cellPairFin s' (mod9SR s') (mod9SB s') A m t
          = mod9M3 s' * cellPhiFin s' (mod9SR s') A m t + mod9SB s' * hinge (m - t) := by
      intro s' hs'
      have hne : mod9M3 s' ≠ 0 := ne_of_gt (mod9_M3_pos hs')
      rw [cellPairFin_eq_RB s' A m t hs', mul_add]
      congr 1; field_simp [hne]
    rw [hmul sM hsM, hmul s₁ hs1, hmul s₂ hs2, hlinB s₁ s₂ lam]
    have := hc_phiR m hm
    linarith
  have hlA_nn : 0 ≤ min (1 - v5R) (1 - v5B) - 4 / 15 := by
    have : (2 / 3 : ℚ) ≤ min (1 - v5R) (1 - v5B) := le_min (by linarith) (by linarith)
    linarith
  have hlC_nn : 0 ≤ max 0 (v5B - v5R) := le_max_left _ _
  have hlE_nn : 0 ≤ max 0 (v5R - v5B) := le_max_left _ _
  unfold v4LBExp; dsimp only
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun b12 _ => ?_)
  have hwp := prodBranchWeight12_props P B vR12 vB12 b12 hB hP hv12
  set wR := prodBranchWeight12 P B vR12 b12
  set wB := prodBranchWeight12 P B vB12 b12
  set wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
  set wRo := wR - wRB
  set wBo := wB - wRB
  set m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
  have hwRB_nn : 0 ≤ wRB := hwp.1
  have hwRo_nn : 0 ≤ wRo := sub_nonneg.2 hwp.2.1
  have hwBo_nn : 0 ≤ wBo := sub_nonneg.2 hwp.2.2
  have hwR_nn : 0 ≤ wR := by linarith
  have hwB_nn : 0 ≤ wB := by linarith
  have hm12 : 0 ≤ m12 := by positivity
  have hform : ∀ s' : Fin 5 → ℚ,
      mod9M3 s' * (v4LBZone3 s' A wRB wRo wBo m12 t v5R v5B
        + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
            (wRB * cellPairFin s' (mod9SR s') (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + wRo * cellPhiFin s' (mod9SR s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + wBo * cellPhiFin s' (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t))
      = (min (1 - v5R) (1 - v5B) - 4 / 15) *
          (wRB * (mod9M3 s' * cellPairFin s' (mod9SR s') (mod9SB s') A m12 t)
           + wRo * (mod9M3 s' * cellPhiFin s' (mod9SR s') A m12 t)
           + wBo * (mod9M3 s' * cellPhiFin s' (mod9SB s') A m12 t))
        + max 0 (v5B - v5R) * wR * (mod9M3 s' * cellPhiFin s' (mod9SR s') A m12 t)
        + max 0 (v5R - v5B) * wB * (mod9M3 s' * cellPhiFin s' (mod9SB s') A m12 t)
        + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
            (wRB * (mod9M3 s' * cellPairFin s' (mod9SR s') (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
             + wRo * (mod9M3 s' * cellPhiFin s' (mod9SR s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
             + wBo * (mod9M3 s' * cellPhiFin s' (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)) := by
    intro s'; unfold v4LBZone3; dsimp only
    rw [mul_add, Finset.mul_sum]
    have hs5 : ∑ b5 ∈ Finset.Icc 1 B, mod9M3 s' * (prime5HighAtom B b5 *
          (wRB * cellPairFin s' (mod9SR s') (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + wRo * cellPhiFin s' (mod9SR s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + wBo * cellPhiFin s' (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t))
        = ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
            (wRB * (mod9M3 s' * cellPairFin s' (mod9SR s') (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
             + wRo * (mod9M3 s' * cellPhiFin s' (mod9SR s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
             + wBo * (mod9M3 s' * cellPhiFin s' (mod9SB s') A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)) :=
      Finset.sum_congr rfl (fun b5 _ => by ring)
    rw [hs5]
    have h1 : wRB + wRo = wR := by dsimp only [wRo]; ring
    have h2 : wRB + wBo = wB := by dsimp only [wBo]; ring
    rw [h1, h2]; ring
  have hL : mod9M3 sM * (v4LBZone3 sM A wRB wRo wBo m12 t v5R v5B + _) = _ := hform sM
  have h1 : mod9M3 s₁ * (v4LBZone3 s₁ A wRB wRo wBo m12 t v5R v5B + _) = _ := hform s₁
  have h2 : mod9M3 s₂ * (v4LBZone3 s₂ A wRB wRo wBo m12 t v5R v5B + _) = _ := hform s₂
  have hcomb3 : ∀ (c xM x1 x2 yM y1 y2 zM z1 z2 : ℚ),
      0 ≤ c → xM ≤ (1 - lam) * x1 + lam * x2 → yM ≤ (1 - lam) * y1 + lam * y2 →
      zM ≤ (1 - lam) * z1 + lam * z2 →
      c * (wRB * xM + wRo * yM + wBo * zM)
        ≤ (1 - lam) * (c * (wRB * x1 + wRo * y1 + wBo * z1))
          + lam * (c * (wRB * x2 + wRo * y2 + wBo * z2)) := by
    intro c xM x1 x2 yM y1 y2 zM z1 z2 hc hx hy hz
    have ha := mul_le_mul_of_nonneg_left hx hwRB_nn
    have hb := mul_le_mul_of_nonneg_left hy hwRo_nn
    have hd := mul_le_mul_of_nonneg_left hz hwBo_nn
    have hs' : wRB * xM + wRo * yM + wBo * zM
        ≤ (1 - lam) * (wRB * x1 + wRo * y1 + wBo * z1) + lam * (wRB * x2 + wRo * y2 + wBo * z2) := by linarith
    have hm' := mul_le_mul_of_nonneg_left hs' hc
    linarith
  have hsum5_c :
      (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (wRB * (mod9M3 sM * cellPairFin sM (mod9SR sM) (mod9SB sM) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
           + wRo * (mod9M3 sM * cellPhiFin sM (mod9SR sM) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
           + wBo * (mod9M3 sM * cellPhiFin sM (mod9SB sM) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)))
      ≤ (1 - lam) * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (wRB * (mod9M3 s₁ * cellPairFin s₁ (mod9SR s₁) (mod9SB s₁) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
           + wRo * (mod9M3 s₁ * cellPhiFin s₁ (mod9SR s₁) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
           + wBo * (mod9M3 s₁ * cellPhiFin s₁ (mod9SB s₁) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)))
        + lam * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (wRB * (mod9M3 s₂ * cellPairFin s₂ (mod9SR s₂) (mod9SB s₂) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
           + wRo * (mod9M3 s₂ * cellPhiFin s₂ (mod9SR s₂) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
           + wBo * (mod9M3 s₂ * cellPhiFin s₂ (mod9SB s₂) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b5 _ => ?_)
    have hmb : 0 ≤ m12 * ((b5 + 1 : ℕ) : ℚ) := by positivity
    exact hcomb3 _ _ _ _ _ _ _ _ _ _ (prime5HighAtom_nonneg B b5)
      (hc_pairRB _ hmb) (hc_phiR _ hmb) (hc_phiB _ hmb)
  have hA_c := hcomb3 (min (1 - v5R) (1 - v5B) - 4 / 15) _ _ _ _ _ _ _ _ _ hlA_nn
    (hc_pairRB m12 hm12) (hc_phiR m12 hm12) (hc_phiB m12 hm12)
  have hC_c := mul_le_mul_of_nonneg_left (hc_phiR m12 hm12) (mul_nonneg hlC_nn hwR_nn)
  have hE_c := mul_le_mul_of_nonneg_left (hc_phiB m12 hm12) (mul_nonneg hlE_nn hwB_nn)
  have hgoal := hform sM
  have hgoal1 := hform s₁
  have hgoal2 := hform s₂
  change mod9M3 sM * (v4LBZone3 sM A wRB wRo wBo m12 t v5R v5B + _) ≤ _
  rw [hgoal, hgoal1, hgoal2]
  linarith

private lemma discOf_convex_cov (q : Fin 5 → ℚ) (ps : ℚ) (hps : 0 ≤ ps)
    (c₁ c₂ : Fin 5 → ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let d (c : Fin 5 → ℚ) : ℚ :=
      ps * ((∑ i : Fin 5, q i * (1 - c i))
            + max (q 0 * (1 - c 0) + q 1 * (1 - c 1) + q 2 * (1 - c 2))
                  (q 3 * (1 - c 3) + q 4 * (1 - c 4))
            + max5 (fun i => q i * (1 - c i)))
    d (fun i => (1 - lam) * c₁ i + lam * c₂ i) ≤ (1 - lam) * d c₁ + lam * d c₂ := by
  intro d; dsimp only [d]
  have hsum : ∑ i : Fin 5, q i * (1 - ((1 - lam) * c₁ i + lam * c₂ i))
      = (1 - lam) * (∑ i : Fin 5, q i * (1 - c₁ i)) + lam * (∑ i : Fin 5, q i * (1 - c₂ i)) := by
    simp only [Fin.sum_univ_five]; ring
  have hmax2 :
      max (q 0 * (1 - ((1 - lam) * c₁ 0 + lam * c₂ 0))
            + q 1 * (1 - ((1 - lam) * c₁ 1 + lam * c₂ 1))
            + q 2 * (1 - ((1 - lam) * c₁ 2 + lam * c₂ 2)))
          (q 3 * (1 - ((1 - lam) * c₁ 3 + lam * c₂ 3))
            + q 4 * (1 - ((1 - lam) * c₁ 4 + lam * c₂ 4)))
      ≤ (1 - lam) * max (q 0 * (1 - c₁ 0) + q 1 * (1 - c₁ 1) + q 2 * (1 - c₁ 2))
                        (q 3 * (1 - c₁ 3) + q 4 * (1 - c₁ 4))
        + lam * max (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2))
                    (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4)) := by
    have ha : q 0 * (1 - ((1 - lam) * c₁ 0 + lam * c₂ 0))
          + q 1 * (1 - ((1 - lam) * c₁ 1 + lam * c₂ 1))
          + q 2 * (1 - ((1 - lam) * c₁ 2 + lam * c₂ 2))
        = (1 - lam) * (q 0 * (1 - c₁ 0) + q 1 * (1 - c₁ 1) + q 2 * (1 - c₁ 2))
          + lam * (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2)) := by ring
    have hb : q 3 * (1 - ((1 - lam) * c₁ 3 + lam * c₂ 3))
          + q 4 * (1 - ((1 - lam) * c₁ 4 + lam * c₂ 4))
        = (1 - lam) * (q 3 * (1 - c₁ 3) + q 4 * (1 - c₁ 4))
          + lam * (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4)) := by ring
    rw [ha, hb]; exact max2_convex _ _ _ _ lam hl0 hl1
  have hmax5 : max5 (fun i => q i * (1 - ((1 - lam) * c₁ i + lam * c₂ i)))
      ≤ (1 - lam) * max5 (fun i => q i * (1 - c₁ i)) + lam * max5 (fun i => q i * (1 - c₂ i)) := by
    have heq : (fun i => q i * (1 - ((1 - lam) * c₁ i + lam * c₂ i)))
        = (fun i => (1 - lam) * (q i * (1 - c₁ i)) + lam * (q i * (1 - c₂ i))) := by
      ext i; ring
    rw [heq]; exact max5_convex _ _ lam hl0 hl1
  nlinarith

private lemma v4LBLHAtom_convex_v5 (P : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (y5 y1 y2 : Fin 5) (hP0 : 3 ≤ P 0) (hP1 : 3 ≤ P 1)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    v4LBLHAtom P s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12 y5 y1 y2
      ≤ (1 - lam) * v4LBLHAtom P s p₁.1 p₁.2 vR12 vB12 y5 y1 y2
        + lam * v4LBLHAtom P s p₂.1 p₂.2 vR12 vB12 y5 y1 y2 := by
  unfold v4LBLHAtom; dsimp only
  let c1 : Fin 5 → ℚ := fun i => (if i.val < 3 then p₁.1 else p₁.2) + (if i = y5 then (1 / 3 : ℚ) else 0)
  let c2 : Fin 5 → ℚ := fun i => (if i.val < 3 then p₂.1 else p₂.2) + (if i = y5 then (1 / 3 : ℚ) else 0)
  have hcm : (fun i : Fin 5 => (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2 + lam * p₂.2)
        + (if i = y5 then (1 / 3 : ℚ) else 0))
      = fun i => (1 - lam) * c1 i + lam * c2 i := by
    ext i; dsimp only [c1, c2]; split_ifs <;> ring
  have hdisc := discOf_convex_cov (mod9Q s) (headBudget (P 0) * headBudget (P 1))
    (mul_nonneg (headBudget_nonneg hP0) (headBudget_nonneg hP1)) c1 c2 lam hl0 hl1
  dsimp only at hdisc
  have hv12 :
      ∑ i : Fin 5, mod9Q s i * (1 - (1 - ((1 - lam) * c1 i + lam * c2 i))
          * (1 - ((if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)))
          * (1 - ((if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))))
      = (1 - lam) * (∑ i : Fin 5, mod9Q s i * (1 - (1 - c1 i)
          * (1 - ((if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)))
          * (1 - ((if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0)))))
        + lam * (∑ i : Fin 5, mod9Q s i * (1 - (1 - c2 i)
          * (1 - ((if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)))
          * (1 - ((if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hcm_pt : ∀ i : Fin 5,
      (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2 + lam * p₂.2)
        + (if i = y5 then (1 / 3 : ℚ) else 0) = (1 - lam) * c1 i + lam * c2 i :=
    fun i => congrFun hcm i
  simp_rw [hcm_pt]
  change _ ≤ (1 - lam) * ((∑ i : Fin 5, mod9Q s i * (1 - (1 - c1 i) * _ * _)) + _ + _ + _ + _)
    + lam * ((∑ i : Fin 5, mod9Q s i * (1 - (1 - c2 i) * _ * _)) + _ + _ + _ + _)
  linarith

private lemma v4LBLHAtom_convex_v12 (P : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2) (y5 y1 y2 : Fin 5)
    (hP0 : 3 ≤ P 0) (hP1 : 3 ≤ P 1)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    v4LBLHAtom P s v5R v5B
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) y5 y1 y2
      ≤ (1 - lam) * v4LBLHAtom P s v5R v5B
          (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) y5 y1 y2
        + lam * v4LBLHAtom P s v5R v5B
          (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) y5 y1 y2 := by
  unfold v4LBLHAtom; dsimp only
  fin_cases j₀
  · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    let c1 : Fin 5 → ℚ := fun i => (if i.val < 3 then p₁.1 else p₁.2) + (if i = y1 then headBudget (P 0) else 0)
    let c2 : Fin 5 → ℚ := fun i => (if i.val < 3 then p₂.1 else p₂.2) + (if i = y1 then headBudget (P 0) else 0)
    have hcm_pt : ∀ i : Fin 5,
        (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2 + lam * p₂.2)
          + (if i = y1 then headBudget (P 0) else 0) = (1 - lam) * c1 i + lam * c2 i := fun i => by
      dsimp only [c1, c2]; split_ifs <;> ring
    have hdisc := discOf_convex_cov (mod9Q s) ((1 / 3 : ℚ) * headBudget (P 1))
      (mul_nonneg (by norm_num) (headBudget_nonneg hP1)) c1 c2 lam hl0 hl1
    dsimp only at hdisc
    have hv12 :
        ∑ i : Fin 5, mod9Q s i * (1 - (1 - ((if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)))
            * (1 - ((1 - lam) * c1 i + lam * c2 i))
            * (1 - ((if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))))
        = (1 - lam) * (∑ i : Fin 5, mod9Q s i * (1 - (1 - ((if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)))
            * (1 - c1 i)
            * (1 - ((if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0)))))
          + lam * (∑ i : Fin 5, mod9Q s i * (1 - (1 - ((if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)))
            * (1 - c2 i)
            * (1 - ((if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [hcm_pt]
    change _ ≤ (1 - lam) * ((∑ i : Fin 5, mod9Q s i * (1 - _ * (1 - c1 i) * _)) + _ + _ + _ + _)
      + lam * ((∑ i : Fin 5, mod9Q s i * (1 - _ * (1 - c2 i) * _)) + _ + _ + _ + _)
    linarith
  · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    let c1 : Fin 5 → ℚ := fun i => (if i.val < 3 then p₁.1 else p₁.2) + (if i = y2 then headBudget (P 1) else 0)
    let c2 : Fin 5 → ℚ := fun i => (if i.val < 3 then p₂.1 else p₂.2) + (if i = y2 then headBudget (P 1) else 0)
    have hcm_pt : ∀ i : Fin 5,
        (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2 + lam * p₂.2)
          + (if i = y2 then headBudget (P 1) else 0) = (1 - lam) * c1 i + lam * c2 i := fun i => by
      dsimp only [c1, c2]; split_ifs <;> ring
    have hdisc := discOf_convex_cov (mod9Q s) ((1 / 3 : ℚ) * headBudget (P 0))
      (mul_nonneg (by norm_num) (headBudget_nonneg hP0)) c1 c2 lam hl0 hl1
    dsimp only at hdisc
    have hv12 :
        ∑ i : Fin 5, mod9Q s i * (1 - (1 - ((if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)))
            * (1 - ((if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)))
            * (1 - ((1 - lam) * c1 i + lam * c2 i)))
        = (1 - lam) * (∑ i : Fin 5, mod9Q s i * (1 - (1 - ((if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)))
            * (1 - ((if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)))
            * (1 - c1 i)))
          + lam * (∑ i : Fin 5, mod9Q s i * (1 - (1 - ((if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)))
            * (1 - ((if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)))
            * (1 - c2 i))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [hcm_pt]
    change _ ≤ (1 - lam) * ((∑ i : Fin 5, mod9Q s i * (1 - _ * _ * (1 - c1 i))) + _ + _ + _ + _)
      + lam * ((∑ i : Fin 5, mod9Q s i * (1 - _ * _ * (1 - c2 i))) + _ + _ + _ + _)
    linarith

private lemma v4LBLHAtom_M3_convex_s (P : Fin 2 → ℕ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (y5 y1 y2 : Fin 5)
    (hP0 : 3 ≤ P 0) (hP1 : 3 ≤ P 1)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * v4LBLHAtom P sM v5R v5B vR12 vB12 y5 y1 y2
      ≤ (1 - lam) * (mod9M3 s₁ * v4LBLHAtom P s₁ v5R v5B vR12 vB12 y5 y1 y2)
        + lam * (mod9M3 s₂ * v4LBLHAtom P s₂ v5R v5B vR12 vB12 y5 y1 y2) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM1 : 0 < mod9M3 s₁ := mod9_M3_pos hs1
  have hM2 : 0 < mod9M3 s₂ := mod9_M3_pos hs2
  have hMM : 0 < mod9M3 sM := mod9_M3_pos hsM
  let cov0 : Fin 5 → ℚ := fun i => (if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)
  let cov1 : Fin 5 → ℚ := fun i => (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)
  let cov2 : Fin 5 → ℚ := fun i => (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0)
  have hform : ∀ s : Fin 5 → ℚ, 0 < mod9M3 s →
      mod9M3 s * v4LBLHAtom P s v5R v5B vR12 vB12 y5 y1 y2
      = (∑ i : Fin 5, s i * (1 - (1 - cov0 i) * (1 - cov1 i) * (1 - cov2 i)))
        + ((1 / 3 : ℚ) * headBudget (P 0)) * ((∑ i : Fin 5, s i * (1 - cov2 i))
            + max (s 0 * (1 - cov2 0) + s 1 * (1 - cov2 1) + s 2 * (1 - cov2 2))
                  (s 3 * (1 - cov2 3) + s 4 * (1 - cov2 4))
            + max5 (fun i => s i * (1 - cov2 i)))
        + ((1 / 3 : ℚ) * headBudget (P 1)) * ((∑ i : Fin 5, s i * (1 - cov1 i))
            + max (s 0 * (1 - cov1 0) + s 1 * (1 - cov1 1) + s 2 * (1 - cov1 2))
                  (s 3 * (1 - cov1 3) + s 4 * (1 - cov1 4))
            + max5 (fun i => s i * (1 - cov1 i)))
        + (headBudget (P 0) * headBudget (P 1)) * ((∑ i : Fin 5, s i * (1 - cov0 i))
            + max (s 0 * (1 - cov0 0) + s 1 * (1 - cov0 1) + s 2 * (1 - cov0 2))
                  (s 3 * (1 - cov0 3) + s 4 * (1 - cov0 4))
            + max5 (fun i => s i * (1 - cov0 i)))
        + (1 / 18 : ℚ) * ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1))
        + (1 / 18 : ℚ) * ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1)
            + headBudget (P 0) * headBudget (P 1))
        + ((1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1))
            * (mod9M3 s + max (mod9SR s) (mod9SB s) + max5 s + 1 / 18) := by
    intro s hMs
    have hMne : mod9M3 s ≠ 0 := ne_of_gt hMs
    have hMnn : 0 ≤ mod9M3 s := le_of_lt hMs
    unfold v4LBLHAtom; dsimp only
    have hv12 : mod9M3 s * ∑ i : Fin 5, mod9Q s i * (1 - (1 - cov0 i) * (1 - cov1 i) * (1 - cov2 i))
        = ∑ i : Fin 5, s i * (1 - (1 - cov0 i) * (1 - cov1 i) * (1 - cov2 i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by unfold mod9Q; field_simp [hMne])
    have hdisc : ∀ covL : Fin 5 → ℚ,
        mod9M3 s * ((∑ i : Fin 5, mod9Q s i * (1 - covL i))
          + max (mod9Q s 0 * (1 - covL 0) + mod9Q s 1 * (1 - covL 1) + mod9Q s 2 * (1 - covL 2))
                (mod9Q s 3 * (1 - covL 3) + mod9Q s 4 * (1 - covL 4))
          + max5 (fun i => mod9Q s i * (1 - covL i)))
        = (∑ i : Fin 5, s i * (1 - covL i))
          + max (s 0 * (1 - covL 0) + s 1 * (1 - covL 1) + s 2 * (1 - covL 2))
                (s 3 * (1 - covL 3) + s 4 * (1 - covL 4))
          + max5 (fun i => s i * (1 - covL i)) := by
      intro covL
      have h1 : mod9M3 s * ∑ i : Fin 5, mod9Q s i * (1 - covL i) = ∑ i : Fin 5, s i * (1 - covL i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by unfold mod9Q; field_simp [hMne])
      have h2 : mod9M3 s * max (mod9Q s 0 * (1 - covL 0) + mod9Q s 1 * (1 - covL 1) + mod9Q s 2 * (1 - covL 2))
            (mod9Q s 3 * (1 - covL 3) + mod9Q s 4 * (1 - covL 4))
          = max (s 0 * (1 - covL 0) + s 1 * (1 - covL 1) + s 2 * (1 - covL 2))
                (s 3 * (1 - covL 3) + s 4 * (1 - covL 4)) := by
        rw [mul_max_of_nonneg _ _ hMnn]; unfold mod9Q; congr 1 <;> field_simp [hMne]
      have h3 : mod9M3 s * max5 (fun i => mod9Q s i * (1 - covL i)) = max5 (fun i => s i * (1 - covL i)) := by
        rw [max5_smul_of_nonneg _ hMnn]; unfold mod9Q; congr 1; ext i; field_simp [hMne]
      linarith
    have hA3 : mod9M3 s * mod9A3 s = 1 / 18 := by unfold mod9A3; field_simp [hMne]
    have hTot : mod9M3 s * mod9M3Tot s = max (mod9SR s) (mod9SB s) + max5 s + 1 / 18 := by
      unfold mod9M3Tot mod9Q mod9A3
      have ha : mod9M3 s * max (s 0 / mod9M3 s + s 1 / mod9M3 s + s 2 / mod9M3 s)
          (s 3 / mod9M3 s + s 4 / mod9M3 s) = max (mod9SR s) (mod9SB s) := by
        rw [mul_max_of_nonneg _ _ hMnn]; unfold mod9SR mod9SB; congr 1 <;> field_simp [hMne]
      have hb : mod9M3 s * max5 (fun i => s i / mod9M3 s) = max5 s := by
        rw [max5_smul_of_nonneg _ hMnn]; congr 1; ext i; field_simp [hMne]
      have hc : mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s) = 1 / 18 := by field_simp [hMne]
      linarith
    have hd0 := hdisc cov0; have hd1 := hdisc cov1; have hd2 := hdisc cov2
    linear_combination hv12
      + ((1 / 3 : ℚ) * headBudget (P 0)) * hd2
      + ((1 / 3 : ℚ) * headBudget (P 1)) * hd1
      + (headBudget (P 0) * headBudget (P 1)) * hd0
      + ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1)) * hA3
      + ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1) + headBudget (P 0) * headBudget (P 1)) * hA3
      + ((1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1)) * hTot
  rw [hform sM hMM, hform s₁ hM1, hform s₂ hM2]
  have hs0_nn : 0 ≤ headBudget (P 0) := headBudget_nonneg hP0
  have hs1_nn : 0 ≤ headBudget (P 1) := headBudget_nonneg hP1
  have hlin : ∀ f : Fin 5 → ℚ,
      ∑ i : Fin 5, sM i * f i = (1 - lam) * (∑ i : Fin 5, s₁ i * f i) + lam * (∑ i : Fin 5, s₂ i * f i) := fun f => by
    simp only [sM, Fin.sum_univ_five]; ring
  have hdisc_c : ∀ covL : Fin 5 → ℚ,
      ((∑ i : Fin 5, sM i * (1 - covL i))
       + max (sM 0 * (1 - covL 0) + sM 1 * (1 - covL 1) + sM 2 * (1 - covL 2))
             (sM 3 * (1 - covL 3) + sM 4 * (1 - covL 4))
       + max5 (fun i => sM i * (1 - covL i)))
      ≤ (1 - lam) * ((∑ i : Fin 5, s₁ i * (1 - covL i))
          + max (s₁ 0 * (1 - covL 0) + s₁ 1 * (1 - covL 1) + s₁ 2 * (1 - covL 2))
                (s₁ 3 * (1 - covL 3) + s₁ 4 * (1 - covL 4))
          + max5 (fun i => s₁ i * (1 - covL i)))
        + lam * ((∑ i : Fin 5, s₂ i * (1 - covL i))
          + max (s₂ 0 * (1 - covL 0) + s₂ 1 * (1 - covL 1) + s₂ 2 * (1 - covL 2))
                (s₂ 3 * (1 - covL 3) + s₂ 4 * (1 - covL 4))
          + max5 (fun i => s₂ i * (1 - covL i))) := by
    intro covL
    rw [hlin]
    have hm2_eq :
        max (sM 0 * (1 - covL 0) + sM 1 * (1 - covL 1) + sM 2 * (1 - covL 2))
            (sM 3 * (1 - covL 3) + sM 4 * (1 - covL 4))
        = max ((1 - lam) * (s₁ 0 * (1 - covL 0) + s₁ 1 * (1 - covL 1) + s₁ 2 * (1 - covL 2))
               + lam * (s₂ 0 * (1 - covL 0) + s₂ 1 * (1 - covL 1) + s₂ 2 * (1 - covL 2)))
              ((1 - lam) * (s₁ 3 * (1 - covL 3) + s₁ 4 * (1 - covL 4))
               + lam * (s₂ 3 * (1 - covL 3) + s₂ 4 * (1 - covL 4))) := by
      dsimp only [sM]; congr 1 <;> ring
    have hm2 := max2_convex
      (s₁ 0 * (1 - covL 0) + s₁ 1 * (1 - covL 1) + s₁ 2 * (1 - covL 2))
      (s₁ 3 * (1 - covL 3) + s₁ 4 * (1 - covL 4))
      (s₂ 0 * (1 - covL 0) + s₂ 1 * (1 - covL 1) + s₂ 2 * (1 - covL 2))
      (s₂ 3 * (1 - covL 3) + s₂ 4 * (1 - covL 4)) lam hl0 hl1
    have hm5_eq : (fun i => sM i * (1 - covL i))
        = (fun i => (1 - lam) * (s₁ i * (1 - covL i)) + lam * (s₂ i * (1 - covL i))) := by
      ext i; dsimp only [sM]; ring
    have hm5 := max5_convex (fun i => s₁ i * (1 - covL i)) (fun i => s₂ i * (1 - covL i)) lam hl0 hl1
    rw [hm2_eq, hm5_eq]; linarith
  have hM3_lin : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
    unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
  have hRB_c : max (mod9SR sM) (mod9SB sM)
      ≤ (1 - lam) * max (mod9SR s₁) (mod9SB s₁) + lam * max (mod9SR s₂) (mod9SB s₂) := by
    have hR : mod9SR sM = (1 - lam) * mod9SR s₁ + lam * mod9SR s₂ := by unfold mod9SR; dsimp only [sM]; ring
    have hB : mod9SB sM = (1 - lam) * mod9SB s₁ + lam * mod9SB s₂ := by unfold mod9SB; dsimp only [sM]; ring
    rw [hR, hB]; exact max2_convex _ _ _ _ lam hl0 hl1
  have hmax5_c := max5_convex s₁ s₂ lam hl0 hl1
  have hv12_lin := hlin (fun i => 1 - (1 - cov0 i) * (1 - cov1 i) * (1 - cov2 i))
  have hc0 := hdisc_c cov0; have hc1 := hdisc_c cov1; have hc2 := hdisc_c cov2
  have hw0 : 0 ≤ (1 / 3 : ℚ) * headBudget (P 0) := by linarith
  have hw1 : 0 ≤ (1 / 3 : ℚ) * headBudget (P 1) := by linarith
  have hw2 : 0 ≤ headBudget (P 0) * headBudget (P 1) := mul_nonneg hs0_nn hs1_nn
  have hw3 : 0 ≤ (1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1) := by nlinarith
  nlinarith

private lemma v4LBLHAtom_perm_invariance (σ : Equiv.Perm (Fin 5))
    (hbranch : ∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3)
    (P : Fin 2 → ℕ) (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ)
    (y5 y1 y2 : Fin 5) :
    v4LBLHAtom P (s ∘ σ) v5R v5B vR12 vB12 (σ.symm y5) (σ.symm y1) (σ.symm y2)
      = v4LBLHAtom P s v5R v5B vR12 vB12 y5 y1 y2 := by
  have hinv := mod9_perm_invariants σ hbranch s
  have heq_iff : ∀ (i y : Fin 5), (i = σ.symm y) ↔ (σ i = y) := fun i y =>
    ⟨fun h => by subst h; simp, fun h => by rw [← h, σ.symm_apply_apply]⟩
  unfold v4LBLHAtom; dsimp only
  rw [hinv.2.2.2.2.1, hinv.2.2.2.2.2.1]
  have hc0 : ∀ i : Fin 5,
      (if i.val < 3 then v5R else v5B) + (if i = σ.symm y5 then (1 / 3 : ℚ) else 0)
        = (if (σ i).val < 3 then v5R else v5B) + (if σ i = y5 then (1 / 3 : ℚ) else 0) := fun i => by
    simp only [(hbranch i).symm, heq_iff]
  have hc1 : ∀ i : Fin 5,
      (if i.val < 3 then vR12 0 else vB12 0) + (if i = σ.symm y1 then headBudget (P 0) else 0)
        = (if (σ i).val < 3 then vR12 0 else vB12 0) + (if σ i = y1 then headBudget (P 0) else 0) := fun i => by
    simp only [(hbranch i).symm, heq_iff]
  have hc2 : ∀ i : Fin 5,
      (if i.val < 3 then vR12 1 else vB12 1) + (if i = σ.symm y2 then headBudget (P 1) else 0)
        = (if (σ i).val < 3 then vR12 1 else vB12 1) + (if σ i = y2 then headBudget (P 1) else 0) := fun i => by
    simp only [(hbranch i).symm, heq_iff]
  simp_rw [hinv.2.2.2.2.2.2.1, hc0, hc1, hc2]
  have hdisc_perm : ∀ f : Fin 5 → ℚ,
      ((∑ i : Fin 5, f (σ i))
       + max (f (σ 0) + f (σ 1) + f (σ 2)) (f (σ 3) + f (σ 4))
       + max5 (fun i => f (σ i)))
      = ((∑ i : Fin 5, f i) + max (f 0 + f 1 + f 2) (f 3 + f 4) + max5 f) := by
    intro f
    have h1 : ∑ i : Fin 5, f (σ i) = ∑ i : Fin 5, f i := Equiv.sum_comp σ f
    have h2 : f (σ 0) + f (σ 1) + f (σ 2) = f 0 + f 1 + f 2 := by
      have hfilt : ∀ g : Fin 5 → ℚ, g 0 + g 1 + g 2
          = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), g i := by
        intro g; have hset : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
        rw [hset]; simp [add_assoc]
      rw [hfilt (fun i => f (σ i)), hfilt f]
      refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hbranch i).2 hi
      · intro a _ b _ hab; exact σ.injective hab
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hbranch (σ.symm j)).1 (by simpa using hj)
      · intro _ _; rfl
    have h3 : f (σ 3) + f (σ 4) = f 3 + f 4 := by
      have ht1 : (f (σ 0) + f (σ 1) + f (σ 2)) + (f (σ 3) + f (σ 4)) = ∑ i : Fin 5, f (σ i) := by
        simp [Fin.sum_univ_five]; ring
      have ht2 : (f 0 + f 1 + f 2) + (f 3 + f 4) = ∑ i : Fin 5, f i := by
        simp [Fin.sum_univ_five]; ring
      linarith
    have h4 : max5 (fun i => f (σ i)) = max5 f := by
      apply le_antisymm
      · exact max5_le (fun i => max5_ge f (σ i))
      · exact max5_le (fun i => by have h := max5_ge (fun k => f (σ k)) (σ.symm i); simpa using h)
    rw [h1, h2, h3, h4]
  have hv12 := Equiv.sum_comp σ (fun j : Fin 5 => mod9Q s j *
    (1 - (1 - ((if j.val < 3 then v5R else v5B) + (if j = y5 then (1 / 3 : ℚ) else 0)))
       * (1 - ((if j.val < 3 then vR12 0 else vB12 0) + (if j = y1 then headBudget (P 0) else 0)))
       * (1 - ((if j.val < 3 then vR12 1 else vB12 1) + (if j = y2 then headBudget (P 1) else 0)))))
  have hd2 := hdisc_perm (fun j : Fin 5 => mod9Q s j *
    (1 - ((if j.val < 3 then vR12 1 else vB12 1) + (if j = y2 then headBudget (P 1) else 0))))
  have hd1 := hdisc_perm (fun j : Fin 5 => mod9Q s j *
    (1 - ((if j.val < 3 then vR12 0 else vB12 0) + (if j = y1 then headBudget (P 0) else 0))))
  have hd0 := hdisc_perm (fun j : Fin 5 => mod9Q s j *
    (1 - ((if j.val < 3 then v5R else v5B) + (if j = y5 then (1 / 3 : ℚ) else 0))))
  rw [hv12, hd2, hd1, hd0]

private lemma clause7a_rescaling_identity {ι : Type} [Fintype ι]
    (L_v M_br J_hi : ℚ) (c E : ι → ℚ) (hJ : J_hi ≠ 1) :
    L_v + (1 - L_v) * J_hi + (∑ k : ι, c k * E k) - M_br * J_hi
      = (1 - J_hi) * (L_v + (∑ k : ι, (c k / (1 - J_hi)) * E k)
          - M_br * (J_hi / (1 - J_hi))) + J_hi := by
  have hne : 1 - J_hi ≠ 0 := sub_ne_zero.mpr (Ne.symm hJ)
  have hsum : (1 - J_hi) * ∑ k : ι, (c k / (1 - J_hi)) * E k = ∑ k : ι, c k * E k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by field_simp [hne])
  have hM : (1 - J_hi) * (M_br * (J_hi / (1 - J_hi))) = M_br * J_hi := by field_simp [hne]
  linear_combination -hsum + hM

private lemma v4LB_unscaled_81_reduction (P : Fin 2 → ℕ) (A B : ℕ) {ι : Type} [Fintype ι]
    (c' t : ι → ℚ) (J' K' : ℚ)
    (hA : 3 ≤ A) (hB : 1 ≤ B) (hP0 : 11 ≤ P 0) (hP1 : 13 ≤ P 1) (hc' : ∀ k, 0 ≤ c' k)
    (hverts : ∀ (vk : Fin 3) (k5 k1 k2 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P 0)) k1
      let p2 := simplexCorner3 (headBudget (P 1)) k2
      let vR : Fin 2 → ℚ := fun j => if j = 0 then p1.1 else p2.1
      let vB : Fin 2 → ℚ := fun j => if j = 0 then p1.2 else p2.2
      v4LBLHUnsplit P (mod9Vert3 vk) p5.1 p5.2 vR vB
        + (∑ k : ι, c' k * v4LBExp P A B (mod9Vert3 vk) p5.1 p5.2 vR vB (t k))
        - v4LBMbr (mod9Vert3 vk) p5.1 p5.2 vR vB * J' ≤ K')
    (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ)
    (hs : Mod9CellWeights s)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j)) :
    v4LBLHUnsplit P s v5R v5B vR12 vB12
      + (∑ k : ι, c' k * v4LBExp P A B s v5R v5B vR12 vB12 (t k))
      - v4LBMbr s v5R v5B vR12 vB12 * J' ≤ K' := by
  let U (s' : Fin 5 → ℚ) (a5 b5 : ℚ) (aR aB : Fin 2 → ℚ) : ℚ :=
    v4LBLHUnsplit P s' a5 b5 aR aB
      + (∑ k : ι, c' k * v4LBExp P A B s' a5 b5 aR aB (t k))
      - v4LBMbr s' a5 b5 aR aB * J'
  have hP5 : ∀ j : Fin 2, 5 ≤ P j := fun j => by
    fin_cases j
    · exact le_trans (by decide) hP0
    · exact le_trans (by decide) hP1
  have hfixed_s : ∀ (s' : Fin 5 → ℚ), Mod9CellWeights s' →
      (∀ (k5 k1 k2 : Fin 3),
        let p5 := simplexCorner3 (1 / 3) k5
        let p1 := simplexCorner3 (headBudget (P 0)) k1
        let p2 := simplexCorner3 (headBudget (P 1)) k2
        U s' p5.1 p5.2 (fun j => if j = 0 then p1.1 else p2.1)
          (fun j => if j = 0 then p1.2 else p2.2) ≤ K') →
      U s' v5R v5B vR12 vB12 ≤ K' := by
    intro s' hs' h27
    -- Stage 4: reduce `(vR12 1, vB12 1)`
    have hstage4 : ∀ (v5R' v5B' vR0 vB0 : ℚ),
        0 ≤ v5R' → 0 ≤ v5B' → v5R' + v5B' ≤ 1 / 3 →
        0 ≤ vR0 → 0 ≤ vB0 → vR0 + vB0 ≤ headBudget (P 0) →
        (∀ k2 : Fin 3,
          let p2 := simplexCorner3 (headBudget (P 1)) k2
          U s' v5R' v5B' (fun j => if j = 0 then vR0 else p2.1)
            (fun j => if j = 0 then vB0 else p2.2) ≤ K') →
        U s' v5R' v5B' (fun j => if j = 0 then vR0 else vR12 1)
          (fun j => if j = 0 then vB0 else vB12 1) ≤ K' := by
      intro v5R' v5B' vR0 vB0 hv5R' hv5B' hv5s' hvR0 hvB0 hv0s hk2
      let vRbase : Fin 2 → ℚ := fun j => if j = 0 then vR0 else 0
      let vBbase : Fin 2 → ℚ := fun j => if j = 0 then vB0 else 0
      have hvbase : ∀ j, 0 ≤ vRbase j ∧ 0 ≤ vBbase j ∧ vRbase j + vBbase j ≤ headBudget (P j) := by
        intro j; fin_cases j
        · simpa [vRbase, vBbase] using ⟨hvR0, hvB0, hv0s⟩
        · simpa [vRbase, vBbase] using headBudget_nonneg (by omega : 3 ≤ P 1)
      have hupdR : ∀ a : ℚ, (fun j : Fin 2 => if j = 0 then vR0 else a) = Function.update vRbase 1 a := fun a => by
        ext j; fin_cases j <;> simp [vRbase]
      have hupdB : ∀ b : ℚ, (fun j : Fin 2 => if j = 0 then vB0 else b) = Function.update vBbase 1 b := fun b => by
        ext j; fin_cases j <;> simp [vBbase]
      refine simplex3_max_bound
        (fun p => U s' v5R' v5B' (fun j => if j = 0 then vR0 else p.1) (fun j => if j = 0 then vB0 else p.2))
        (headBudget (P 1)) K' (headBudget_nonneg (by omega)) ?_ hk2
        (vR12 1) (vB12 1) (hv12 1).1 (hv12 1).2.1 (hv12 1).2.2
      intro p₁ p₂ lam hl0 hl1 _ _ _ _ _ _
      simp only [hupdR, hupdB]
      dsimp only [U]
      have hLH : v4LBLHUnsplit P s' v5R' v5B'
            (Function.update vRbase 1 ((1 - lam) * p₁.1 + lam * p₂.1))
            (Function.update vBbase 1 ((1 - lam) * p₁.2 + lam * p₂.2))
          ≤ (1 - lam) * v4LBLHUnsplit P s' v5R' v5B' (Function.update vRbase 1 p₁.1) (Function.update vBbase 1 p₁.2)
            + lam * v4LBLHUnsplit P s' v5R' v5B' (Function.update vRbase 1 p₂.1) (Function.update vBbase 1 p₂.2) := by
        unfold v4LBLHUnsplit
        refine Finset.sup'_le _ _ (fun cfg _ => ?_)
        have hc0 := v4LBLHAtom_convex_v12 P s' v5R' v5B' vRbase vBbase 1 cfg.1 cfg.2.1 cfg.2.2
          (by omega) (by omega) p₁ p₂ lam hl0 hl1
        have hs1 := Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Fin 5 × Fin 5 × Fin 5 =>
            v4LBLHAtom P s' v5R' v5B' (Function.update vRbase 1 p₁.1) (Function.update vBbase 1 p₁.2)
              cfg.1 cfg.2.1 cfg.2.2) (Finset.mem_univ cfg)
        have hs2 := Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Fin 5 × Fin 5 × Fin 5 =>
            v4LBLHAtom P s' v5R' v5B' (Function.update vRbase 1 p₂.1) (Function.update vBbase 1 p₂.2)
              cfg.1 cfg.2.1 cfg.2.2) (Finset.mem_univ cfg)
        nlinarith
      have hExp : (∑ k : ι, c' k * v4LBExp P A B s' v5R' v5B'
            (Function.update vRbase 1 ((1 - lam) * p₁.1 + lam * p₂.1))
            (Function.update vBbase 1 ((1 - lam) * p₁.2 + lam * p₂.2)) (t k))
          ≤ (1 - lam) * (∑ k : ι, c' k * v4LBExp P A B s' v5R' v5B'
              (Function.update vRbase 1 p₁.1) (Function.update vBbase 1 p₁.2) (t k))
            + lam * (∑ k : ι, c' k * v4LBExp P A B s' v5R' v5B'
              (Function.update vRbase 1 p₂.1) (Function.update vBbase 1 p₂.2) (t k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun k _ => ?_)
        have he := v4LBExp_convex_v12 P A B s' v5R' v5B' vRbase vBbase 1 (t k)
          hs' hA hB hP5 hv5R' hv5B' hv5s' hvbase p₁ p₂ lam hl0 hl1
        have hck := hc' k; nlinarith
      have hMbr : v4LBMbr s' v5R' v5B'
            (Function.update vRbase 1 ((1 - lam) * p₁.1 + lam * p₂.1))
            (Function.update vBbase 1 ((1 - lam) * p₁.2 + lam * p₂.2))
          = (1 - lam) * v4LBMbr s' v5R' v5B' (Function.update vRbase 1 p₁.1) (Function.update vBbase 1 p₁.2)
            + lam * v4LBMbr s' v5R' v5B' (Function.update vRbase 1 p₂.1) (Function.update vBbase 1 p₂.2) := by
        unfold v4LBMbr
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
      linear_combination hLH + hExp - J' * hMbr
    -- Stage 3: reduce `(vR12 0, vB12 0)`
    have hstage3 : ∀ (v5R' v5B' : ℚ),
        0 ≤ v5R' → 0 ≤ v5B' → v5R' + v5B' ≤ 1 / 3 →
        (∀ (k1 k2 : Fin 3),
          let p1 := simplexCorner3 (headBudget (P 0)) k1
          let p2 := simplexCorner3 (headBudget (P 1)) k2
          U s' v5R' v5B' (fun j => if j = 0 then p1.1 else p2.1)
            (fun j => if j = 0 then p1.2 else p2.2) ≤ K') →
        U s' v5R' v5B' vR12 vB12 ≤ K' := by
      intro v5R' v5B' hv5R' hv5B' hv5s' hk12
      have hvR_eq : vR12 = fun j => if j = 0 then vR12 0 else vR12 1 := by ext j; fin_cases j <;> simp
      have hvB_eq : vB12 = fun j => if j = 0 then vB12 0 else vB12 1 := by ext j; fin_cases j <;> simp
      rw [hvR_eq, hvB_eq]
      let vRbase : Fin 2 → ℚ := fun j => if j = 0 then 0 else vR12 1
      let vBbase : Fin 2 → ℚ := fun j => if j = 0 then 0 else vB12 1
      have hvbase : ∀ j, 0 ≤ vRbase j ∧ 0 ≤ vBbase j ∧ vRbase j + vBbase j ≤ headBudget (P j) := by
        intro j; fin_cases j
        · simpa [vRbase, vBbase] using headBudget_nonneg (by omega : 3 ≤ P 0)
        · simpa [vRbase, vBbase] using hv12 1
      have hupdR : ∀ a : ℚ, (fun j : Fin 2 => if j = 0 then a else vR12 1) = Function.update vRbase 0 a := fun a => by
        ext j; fin_cases j <;> simp [vRbase]
      have hupdB : ∀ b : ℚ, (fun j : Fin 2 => if j = 0 then b else vB12 1) = Function.update vBbase 0 b := fun b => by
        ext j; fin_cases j <;> simp [vBbase]
      refine simplex3_max_bound
        (fun p => U s' v5R' v5B' (fun j => if j = 0 then p.1 else vR12 1) (fun j => if j = 0 then p.2 else vB12 1))
        (headBudget (P 0)) K' (headBudget_nonneg (by omega)) ?_ ?_
        (vR12 0) (vB12 0) (hv12 0).1 (hv12 0).2.1 (hv12 0).2.2
      · intro p₁ p₂ lam hl0 hl1 _ _ _ _ _ _
        simp only [hupdR, hupdB]
        dsimp only [U]
        have hLH : v4LBLHUnsplit P s' v5R' v5B'
              (Function.update vRbase 0 ((1 - lam) * p₁.1 + lam * p₂.1))
              (Function.update vBbase 0 ((1 - lam) * p₁.2 + lam * p₂.2))
            ≤ (1 - lam) * v4LBLHUnsplit P s' v5R' v5B' (Function.update vRbase 0 p₁.1) (Function.update vBbase 0 p₁.2)
              + lam * v4LBLHUnsplit P s' v5R' v5B' (Function.update vRbase 0 p₂.1) (Function.update vBbase 0 p₂.2) := by
          unfold v4LBLHUnsplit
          refine Finset.sup'_le _ _ (fun cfg _ => ?_)
          have hc0 := v4LBLHAtom_convex_v12 P s' v5R' v5B' vRbase vBbase 0 cfg.1 cfg.2.1 cfg.2.2
            (by omega) (by omega) p₁ p₂ lam hl0 hl1
          have hs1 := Finset.le_sup' (s := Finset.univ)
            (f := fun cfg : Fin 5 × Fin 5 × Fin 5 =>
              v4LBLHAtom P s' v5R' v5B' (Function.update vRbase 0 p₁.1) (Function.update vBbase 0 p₁.2)
                cfg.1 cfg.2.1 cfg.2.2) (Finset.mem_univ cfg)
          have hs2 := Finset.le_sup' (s := Finset.univ)
            (f := fun cfg : Fin 5 × Fin 5 × Fin 5 =>
              v4LBLHAtom P s' v5R' v5B' (Function.update vRbase 0 p₂.1) (Function.update vBbase 0 p₂.2)
                cfg.1 cfg.2.1 cfg.2.2) (Finset.mem_univ cfg)
          nlinarith
        have hExp : (∑ k : ι, c' k * v4LBExp P A B s' v5R' v5B'
              (Function.update vRbase 0 ((1 - lam) * p₁.1 + lam * p₂.1))
              (Function.update vBbase 0 ((1 - lam) * p₁.2 + lam * p₂.2)) (t k))
            ≤ (1 - lam) * (∑ k : ι, c' k * v4LBExp P A B s' v5R' v5B'
                (Function.update vRbase 0 p₁.1) (Function.update vBbase 0 p₁.2) (t k))
              + lam * (∑ k : ι, c' k * v4LBExp P A B s' v5R' v5B'
                (Function.update vRbase 0 p₂.1) (Function.update vBbase 0 p₂.2) (t k)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun k _ => ?_)
          have he := v4LBExp_convex_v12 P A B s' v5R' v5B' vRbase vBbase 0 (t k)
            hs' hA hB hP5 hv5R' hv5B' hv5s' hvbase p₁ p₂ lam hl0 hl1
          have hck := hc' k; nlinarith
        have hMbr : v4LBMbr s' v5R' v5B'
              (Function.update vRbase 0 ((1 - lam) * p₁.1 + lam * p₂.1))
              (Function.update vBbase 0 ((1 - lam) * p₁.2 + lam * p₂.2))
            = (1 - lam) * v4LBMbr s' v5R' v5B' (Function.update vRbase 0 p₁.1) (Function.update vBbase 0 p₁.2)
              + lam * v4LBMbr s' v5R' v5B' (Function.update vRbase 0 p₂.1) (Function.update vBbase 0 p₂.2) := by
          unfold v4LBMbr
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
        linear_combination hLH + hExp - J' * hMbr
      · intro k1
        have hp1_mem : 0 ≤ (simplexCorner3 (headBudget (P 0)) k1).1
            ∧ 0 ≤ (simplexCorner3 (headBudget (P 0)) k1).2
            ∧ (simplexCorner3 (headBudget (P 0)) k1).1 + (simplexCorner3 (headBudget (P 0)) k1).2 ≤ headBudget (P 0) := by
          have hb := headBudget_nonneg (by omega : 3 ≤ P 0)
          fin_cases k1 <;> simp [simplexCorner3, hb]
        exact hstage4 v5R' v5B' _ _ hv5R' hv5B' hv5s' hp1_mem.1 hp1_mem.2.1 hp1_mem.2.2 (hk12 k1)
    -- Stage 2: reduce `(v5R, v5B)`
    refine simplex3_max_bound
      (fun p => U s' p.1 p.2 vR12 vB12)
      (1 / 3) K' (by norm_num) ?_ ?_ v5R v5B hv5R hv5B hv5sum
    · intro p₁ p₂ lam hl0 hl1 _ _ _ _ _ _
      dsimp only [U]
      have hLH : v4LBLHUnsplit P s' ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12
          ≤ (1 - lam) * v4LBLHUnsplit P s' p₁.1 p₁.2 vR12 vB12
            + lam * v4LBLHUnsplit P s' p₂.1 p₂.2 vR12 vB12 := by
        unfold v4LBLHUnsplit
        refine Finset.sup'_le _ _ (fun cfg _ => ?_)
        have hc0 := v4LBLHAtom_convex_v5 P s' vR12 vB12 cfg.1 cfg.2.1 cfg.2.2
          (by omega) (by omega) p₁ p₂ lam hl0 hl1
        have hs1 := Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P s' p₁.1 p₁.2 vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
          (Finset.mem_univ cfg)
        have hs2 := Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P s' p₂.1 p₂.2 vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
          (Finset.mem_univ cfg)
        nlinarith
      have hExp : (∑ k : ι, c' k * v4LBExp P A B s'
            ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12 (t k))
          ≤ (1 - lam) * (∑ k : ι, c' k * v4LBExp P A B s' p₁.1 p₁.2 vR12 vB12 (t k))
            + lam * (∑ k : ι, c' k * v4LBExp P A B s' p₂.1 p₂.2 vR12 vB12 (t k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun k _ => ?_)
        have he := v4LBExp_convex_v5 P A B s' vR12 vB12 (t k) hs' hA hB hP5 hv12 p₁ p₂ lam hl0 hl1
        have hck := hc' k; nlinarith
      have hMbr : v4LBMbr s' ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12
          = (1 - lam) * v4LBMbr s' p₁.1 p₁.2 vR12 vB12 + lam * v4LBMbr s' p₂.1 p₂.2 vR12 vB12 := by
        unfold v4LBMbr; ring
      linear_combination hLH + hExp - J' * hMbr
    · intro k5
      have hp5 : 0 ≤ (simplexCorner3 (1 / 3) k5).1 ∧ 0 ≤ (simplexCorner3 (1 / 3) k5).2
          ∧ (simplexCorner3 (1 / 3) k5).1 + (simplexCorner3 (1 / 3) k5).2 ≤ 1 / 3 := by
        fin_cases k5 <;> norm_num [simplexCorner3]
      exact hstage3 _ _ hp5.1 hp5.2.1 hp5.2.2 (h27 k5)
  -- Stage 1: reduce `s` via `M_3`-scaled convexity to `sVert6`, then by branch-preserving symmetry to `mod9Vert3`.
  have hM3_pos : 0 < mod9M3 s := mod9_M3_pos hs
  change U s v5R v5B vR12 vB12 ≤ K'
  suffices hscaled : mod9M3 s * (U s v5R v5B vR12 vB12 - K') ≤ 0 by
    have : U s v5R v5B vR12 vB12 - K' ≤ 0 := nonpos_of_mul_nonpos_right hscaled hM3_pos
    linarith
  refine sVert6_convex_nonpos (fun s' => mod9M3 s' * (U s' v5R v5B vR12 vB12 - K')) ?_ ?_ s hs
  · intro s₁ s₂ lam hs1 hs2 hl0 hl1
    set sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
    have hM1 : 0 < mod9M3 s₁ := mod9_M3_pos hs1
    have hM2 : 0 < mod9M3 s₂ := mod9_M3_pos hs2
    have hMM : 0 < mod9M3 sM := mod9_M3_pos hsM
    have hLH_c : mod9M3 sM * v4LBLHUnsplit P sM v5R v5B vR12 vB12
        ≤ (1 - lam) * (mod9M3 s₁ * v4LBLHUnsplit P s₁ v5R v5B vR12 vB12)
          + lam * (mod9M3 s₂ * v4LBLHUnsplit P s₂ v5R v5B vR12 vB12) := by
      unfold v4LBLHUnsplit
      obtain ⟨cfg, _, hcfg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P sM v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
      rw [hcfg]
      have hc0 := v4LBLHAtom_M3_convex_s P v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2
        (by omega) (by omega) s₁ s₂ lam hs1 hs2 hl0 hl1
      have hle1 := Finset.le_sup' (s := Finset.univ)
        (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P s₁ v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
        (Finset.mem_univ cfg)
      have hle2 := Finset.le_sup' (s := Finset.univ)
        (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P s₂ v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
        (Finset.mem_univ cfg)
      have hmul1 := mul_le_mul_of_nonneg_left hle1 (le_of_lt hM1)
      have hmul2 := mul_le_mul_of_nonneg_left hle2 (le_of_lt hM2)
      dsimp only at hc0
      nlinarith
    have hExp_c :
        mod9M3 sM * (∑ k : ι, c' k * v4LBExp P A B sM v5R v5B vR12 vB12 (t k))
        ≤ (1 - lam) * (mod9M3 s₁ * ∑ k : ι, c' k * v4LBExp P A B s₁ v5R v5B vR12 vB12 (t k))
          + lam * (mod9M3 s₂ * ∑ k : ι, c' k * v4LBExp P A B s₂ v5R v5B vR12 vB12 (t k)) := by
      have hpush : ∀ s' : Fin 5 → ℚ,
          mod9M3 s' * ∑ k : ι, c' k * v4LBExp P A B s' v5R v5B vR12 vB12 (t k)
            = ∑ k : ι, c' k * (mod9M3 s' * v4LBExp P A B s' v5R v5B vR12 vB12 (t k)) := fun s' => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hpush sM, hpush s₁, hpush s₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have he := v4LBExp_M3_convex_s P A B v5R v5B vR12 vB12 (t k)
        hB hP5 hv5R hv5B hv5sum hv12 s₁ s₂ lam hs1 hs2 hl0 hl1
      dsimp only at he
      have hck := hc' k; nlinarith
    have hMbr_lin : ∀ s' : Fin 5 → ℚ, 0 < mod9M3 s' →
        mod9M3 s' * v4LBMbr s' v5R v5B vR12 vB12
          = mod9SR s' * (1 - v5R) * (1 - vR12 0) * (1 - vR12 1)
            + mod9SB s' * (1 - v5B) * (1 - vB12 0) * (1 - vB12 1) := fun s' hM' => by
      have hne : mod9M3 s' ≠ 0 := ne_of_gt hM'
      unfold v4LBMbr; field_simp [hne]
    have hMbr_aff : mod9M3 sM * v4LBMbr sM v5R v5B vR12 vB12
        = (1 - lam) * (mod9M3 s₁ * v4LBMbr s₁ v5R v5B vR12 vB12)
          + lam * (mod9M3 s₂ * v4LBMbr s₂ v5R v5B vR12 vB12) := by
      rw [hMbr_lin sM hMM, hMbr_lin s₁ hM1, hMbr_lin s₂ hM2]
      unfold mod9SR mod9SB; dsimp only [sM]; ring
    have hM3_aff : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
      unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
    dsimp only [U]
    linear_combination hLH_c + hExp_c - J' * hMbr_aff - K' * hM3_aff
  · intro sk
    have hM_nn : 0 ≤ mod9M3 (sVert6 sk) := le_of_lt (mod9_M3_pos (sVert6_mem sk))
    suffices hle : U (sVert6 sk) v5R v5B vR12 vB12 ≤ K' by
      exact mul_nonpos_of_nonneg_of_nonpos hM_nn (sub_nonpos.2 hle)
    have hperm : ∀ (σp : Equiv.Perm (Fin 5)) (s' : Fin 5 → ℚ),
        (∀ i : Fin 5, (σp i).val < 3 ↔ i.val < 3) →
        U (s' ∘ σp) v5R v5B vR12 vB12 = U s' v5R v5B vR12 vB12 := by
      intro σp s' hbr
      have hinv := mod9_perm_invariants σp hbr s'
      have hLH : v4LBLHUnsplit P (s' ∘ σp) v5R v5B vR12 vB12 = v4LBLHUnsplit P s' v5R v5B vR12 vB12 := by
        unfold v4LBLHUnsplit
        apply le_antisymm
        · refine Finset.sup'_le _ _ (fun cfg _ => ?_)
          have heq := v4LBLHAtom_perm_invariance σp hbr P s' v5R v5B vR12 vB12 (σp cfg.1) (σp cfg.2.1) (σp cfg.2.2)
          simp only [σp.symm_apply_apply] at heq
          rw [heq]
          exact Finset.le_sup' (s := Finset.univ)
            (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P s' v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
            (Finset.mem_univ (σp cfg.1, σp cfg.2.1, σp cfg.2.2))
        · refine Finset.sup'_le _ _ (fun cfg _ => ?_)
          have heq := v4LBLHAtom_perm_invariance σp hbr P s' v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2
          rw [← heq]
          exact Finset.le_sup' (s := Finset.univ)
            (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => v4LBLHAtom P (s' ∘ σp) v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
            (Finset.mem_univ (σp.symm cfg.1, σp.symm cfg.2.1, σp.symm cfg.2.2))
      have hExp : ∀ tk, v4LBExp P A B (s' ∘ σp) v5R v5B vR12 vB12 tk = v4LBExp P A B s' v5R v5B vR12 vB12 tk := fun tk => by
        unfold v4LBExp v4LBZone3 cellPairFin cellPhiFin
        simp only [hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1]
      have hMbr : v4LBMbr (s' ∘ σp) v5R v5B vR12 vB12 = v4LBMbr s' v5R v5B vR12 vB12 := by
        unfold v4LBMbr; simp only [hinv.1, hinv.2.2.1, hinv.2.2.2.1]
      dsimp only [U]
      simp_rw [hLH, hExp, hMbr]
    fin_cases sk
    · have h0 : sVert6 0 = mod9Vert3 0 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change U (sVert6 0) v5R v5B vR12 vB12 ≤ K'; rw [h0]
      exact hfixed_s (mod9Vert3 0) (h0 ▸ sVert6_mem 0) (hverts 0)
    · have h1 : sVert6 1 = mod9Vert3 1 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change U (sVert6 1) v5R v5B vR12 vB12 ≤ K'; rw [h1]
      exact hfixed_s (mod9Vert3 1) (h1 ▸ sVert6_mem 1) (hverts 1)
    · have h2 : sVert6 2 = mod9Vert3 1 ∘ Equiv.swap (0 : Fin 5) (1 : Fin 5) := by
        ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3, Equiv.swap_apply_def]
      have h1 : sVert6 1 = mod9Vert3 1 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change U (sVert6 2) v5R v5B vR12 vB12 ≤ K'
      rw [h2, hperm (Equiv.swap (0 : Fin 5) (1 : Fin 5)) (mod9Vert3 1) (fun i => by fin_cases i <;> decide)]
      exact hfixed_s (mod9Vert3 1) (h1 ▸ sVert6_mem 1) (hverts 1)
    · have h3 : sVert6 3 = mod9Vert3 1 ∘ Equiv.swap (0 : Fin 5) (2 : Fin 5) := by
        ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3, Equiv.swap_apply_def]
      have h1 : sVert6 1 = mod9Vert3 1 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change U (sVert6 3) v5R v5B vR12 vB12 ≤ K'
      rw [h3, hperm (Equiv.swap (0 : Fin 5) (2 : Fin 5)) (mod9Vert3 1) (fun i => by fin_cases i <;> decide)]
      exact hfixed_s (mod9Vert3 1) (h1 ▸ sVert6_mem 1) (hverts 1)
    · have h4 : sVert6 4 = mod9Vert3 2 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change U (sVert6 4) v5R v5B vR12 vB12 ≤ K'; rw [h4]
      exact hfixed_s (mod9Vert3 2) (h4 ▸ sVert6_mem 4) (hverts 2)
    · have h5 : sVert6 5 = mod9Vert3 2 ∘ Equiv.swap (3 : Fin 5) (4 : Fin 5) := by
        ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3, Equiv.swap_apply_def]
      have h4 : sVert6 4 = mod9Vert3 2 := by ext i; fin_cases i <;> norm_num [sVert6, mod9Vert3]
      change U (sVert6 5) v5R v5B vR12 vB12 ≤ K'
      rw [h5, hperm (Equiv.swap (3 : Fin 5) (4 : Fin 5)) (mod9Vert3 2) (fun i => by fin_cases i <;> decide)]
      exact hfixed_s (mod9Vert3 2) (h4 ▸ sVert6_mem 4) (hverts 2)

private theorem clause7_v4_livebox_and_rescaling : V4LiveBoxAndRescalingProp := by
  refine ⟨?_, ?_⟩
  · intro ι _ L_v M_br J_hi c E hJ
    exact clause7a_rescaling_identity L_v M_br J_hi c E hJ
  · intro P A B ι _ c t J_hi K_bd hA hB hP0 hP1 hc hJ0 hJ1 hverts s v5R v5B vR12 vB12
      hs hv5R hv5B hv5sum hv12
    have h1mJ : 0 < 1 - J_hi := by linarith
    have hJne : J_hi ≠ 1 := ne_of_lt hJ1
    let c' : ι → ℚ := fun k => c k / (1 - J_hi)
    let J' : ℚ := J_hi / (1 - J_hi)
    let K' : ℚ := (K_bd - J_hi) / (1 - J_hi)
    have hiff : ∀ (s' : Fin 5 → ℚ) (a5 b5 : ℚ) (aR aB : Fin 2 → ℚ),
        v4LBFullObjRescaled P A B c t J_hi s' a5 b5 aR aB
          = (1 - J_hi) * (v4LBLHUnsplit P s' a5 b5 aR aB
              + (∑ k : ι, c' k * v4LBExp P A B s' a5 b5 aR aB (t k))
              - v4LBMbr s' a5 b5 aR aB * J') + J_hi := fun s' a5 b5 aR aB => by
      unfold v4LBFullObjRescaled
      exact clause7a_rescaling_identity _ _ J_hi c (fun k => v4LBExp P A B s' a5 b5 aR aB (t k)) hJne
    have hverts' : ∀ (vk : Fin 3) (k5 k1 k2 : Fin 3),
        let p5 := simplexCorner3 (1 / 3) k5
        let p1 := simplexCorner3 (headBudget (P 0)) k1
        let p2 := simplexCorner3 (headBudget (P 1)) k2
        let vR : Fin 2 → ℚ := fun j => if j = 0 then p1.1 else p2.1
        let vB : Fin 2 → ℚ := fun j => if j = 0 then p1.2 else p2.2
        v4LBLHUnsplit P (mod9Vert3 vk) p5.1 p5.2 vR vB
          + (∑ k : ι, c' k * v4LBExp P A B (mod9Vert3 vk) p5.1 p5.2 vR vB (t k))
          - v4LBMbr (mod9Vert3 vk) p5.1 p5.2 vR vB * J' ≤ K' := by
      intro vk k5 k1 k2
      have hv := hverts vk k5 k1 k2
      dsimp only at hv ⊢
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P 0)) k1
      let p2 := simplexCorner3 (headBudget (P 1)) k2
      let vR : Fin 2 → ℚ := fun j => if j = 0 then p1.1 else p2.1
      let vB : Fin 2 → ℚ := fun j => if j = 0 then p1.2 else p2.2
      change v4LBFullObjRescaled P A B c t J_hi (mod9Vert3 vk) p5.1 p5.2 vR vB ≤ K_bd at hv
      rw [hiff] at hv
      have h1 : (1 - J_hi) * (v4LBLHUnsplit P (mod9Vert3 vk) p5.1 p5.2 vR vB
          + (∑ k : ι, c' k * v4LBExp P A B (mod9Vert3 vk) p5.1 p5.2 vR vB (t k))
          - v4LBMbr (mod9Vert3 vk) p5.1 p5.2 vR vB * J') ≤ K_bd - J_hi := by linarith
      exact (le_div_iff₀' h1mJ).mpr h1
    have hmain := v4LB_unscaled_81_reduction P A B c' t J' K' hA hB hP0 hP1
      (fun k => div_nonneg (hc k) (le_of_lt h1mJ)) hverts' s v5R v5B vR12 vB12
      hs hv5R hv5B hv5sum hv12
    rw [hiff]
    have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt h1mJ)
    have hK' : (1 - J_hi) * K' = K_bd - J_hi := by
      dsimp only [K']; field_simp [ne_of_gt h1mJ]
    linarith

/-- Master theorem of Flight 8 (`F20261205EndToEndCovering`):
    proves all seven clauses of `EndToEndCoveringBridgeProp` from standard axioms only. -/
theorem end_to_end_covering_to_gsh_closure : EndToEndCoveringBridgeProp :=
  ⟨clause1_head_survivor_and_canon_decomp,
   clause2_seq_dist_and_master_covering,
   clause3_no_repeat_decoupled_master,
   clause4_concrete_gsh_equiv_and_edge_forcing,
   clause5_end_to_end_unique_1113_closure,
   clause6_parametric_transversal_35p1,
   clause7_v4_livebox_and_rescaling⟩

end E7
