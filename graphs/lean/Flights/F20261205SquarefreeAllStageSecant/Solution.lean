import Flights.F20261205SquarefreeAllStageSecant.Target

open scoped BigOperators

namespace E7

/-!
# Flight 10 (`F20261205SquarefreeAllStageSecant`) Solution

Proves `E7.squarefree_all_stage_secant : SquarefreeAllStageSecantProp` using strictly
standard Lean foundations (`[propext, Classical.choice, Quot.sound]`), 100% self-contained
with zero cross-flight imports.
-/

-- ============================================================================
-- Section A: Core Hinge, UnitGrid, Distortion Kernel, Alignment, & PrimeSurv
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

private lemma hinge_convex {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : ℚ) :
    hinge ((1 - lam) * x + lam * y) ≤ (1 - lam) * hinge x + lam * hinge y := by
  have h1m : 0 ≤ 1 - lam := by linarith
  calc hinge ((1 - lam) * x + lam * y)
      ≤ hinge ((1 - lam) * x) + hinge (lam * y) := hinge_add_le _ _
    _ = (1 - lam) * hinge x + lam * hinge y := by
        rw [hinge_mul_nonneg h1m, hinge_mul_nonneg h0]

private lemma hinge_supermod {a b c : ℚ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    hinge (a + b) + hinge (a + c) ≤ hinge (a + b + c) + hinge a := by
  unfold hinge
  rcases le_total 0 (a + b) with h1 | h1 <;> rcases le_total 0 (a + c) with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
    rcases le_total 0 a with h0 | h0
    · rw [max_eq_right (by linarith), max_eq_right h0]; linarith
    · rw [max_eq_right (by linarith), max_eq_left h0]; linarith
  · rw [max_eq_right h1, max_eq_left h2, add_zero]
    have h0 : a ≤ 0 := by linarith
    rw [max_eq_right (by linarith), max_eq_left h0]; linarith
  · rw [max_eq_left h1, max_eq_right h2, zero_add]
    have h0 : a ≤ 0 := by linarith
    rw [max_eq_right (by linarith), max_eq_left h0]; linarith
  · rw [max_eq_left h1, max_eq_left h2, add_zero]
    exact add_nonneg (le_max_left 0 _) (le_max_left 0 _)

private lemma hinge_unit_interval_affine (n k : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    hinge ((n : ℚ) - ((k : ℚ) + r)) =
      (1 - r) * hinge ((n : ℚ) - (k : ℚ)) + r * hinge ((n : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
  unfold hinge
  push_cast
  by_cases hle : n ≤ k
  · have hleQ : (n : ℚ) ≤ (k : ℚ) := by exact_mod_cast hle
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have hge : k + 1 ≤ n := by omega
    have hgeQ : (k : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hge
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

private lemma indQ_nonneg (P : Prop) [Decidable P] : 0 ≤ indQ P := by
  unfold indQ; split_ifs <;> norm_num

private lemma indQ_le_one (P : Prop) [Decidable P] : indQ P ≤ 1 := by
  unfold indQ; split_ifs <;> norm_num

private lemma indQ_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    indQ P = indQ Q := by
  unfold indQ; exact if_congr h rfl rfl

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

private lemma finprob_prob_congr {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x) : μ.prob P = μ.prob Q := by
  unfold FinProb.prob
  congr 1; ext x; simp [h x]

private lemma finprob_prob_eq_of_iff {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) (hP : DecidablePred P) (hQ : DecidablePred Q)
    (h : ∀ x, P x ↔ Q x) : @FinProb.prob α _ μ P hP = @FinProb.prob α _ μ Q hQ := by
  have hPQ : P = Q := funext fun x => propext (h x)
  subst hPQ
  have hdec : hP = hQ := funext fun x => Subsingleton.elim (hP x) (hQ x)
  subst hdec
  rfl

private lemma finprob_prob_compl {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] :
    μ.prob (fun x => ¬ P x) = 1 - μ.prob P := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) P μ.pmf
  rw [μ.sum_one] at hsplit
  unfold FinProb.prob
  linarith

private lemma finprob_prob_union_le {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  unfold FinProb.prob
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ, μ.nonneg x]

private lemma finprob_prob_exists_le_sum {α ι : Type*} [Fintype α]
    (μ : FinProb α) (s : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    μ.prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, μ.prob (P i) := by
  unfold FinProb.prob
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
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

private lemma gridProdWeight_nonneg {n : ℕ} (G : Fin n → UnitGrid)
    (u : ∀ i : Fin n, Fin (G i).m) : 0 ≤ gridProdWeight G u :=
  Finset.prod_nonneg (fun i _ => unitGrid_len_nonneg (G i) (u i))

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
    rw [hq, G.b_last] at this; exact this
  have hr0 : 0 ≤ r := by
    have : G.b 0 ≤ G.b q := G.mono (Fin.zero_le q)
    rw [G.b_zero, hq] at this; exact this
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
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [max_eq_right (le_of_lt (Finset.mem_filter.mp hx).2)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ E x), μ.pmf x * max 0 (f x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [max_eq_left (not_lt.mp (Finset.mem_filter.mp hx).2), mul_zero]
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
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [Finset.mul_sum, ← Finset.filter_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold indQ; split_ifs <;> ring
      have htv : ∑ x ∈ Finset.univ.filter E, μ.pmf x * t = t * v := by
        unfold v FinProb.prob; rw [← Finset.sum_mul, mul_comm]
      rw [hsplit, hswap, htv]
    rw [hexpand]
    refine sub_le_sub_right (Finset.sum_le_sum fun j _ => ?_) (t * v)
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    rw [le_min_iff]
    exact ⟨finprob_prob_mono μ (fun x => E x ∧ A j x) E (fun _ h => h.1),
      (finprob_prob_mono μ (fun x => E x ∧ A j x) (A j) (fun _ h => h.2)).trans (hprob j)⟩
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
    refine Finset.sum_le_sum fun k _ => ?_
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
    exact one_div_le_one_div_of_le h1d (by linarith)
  · have ha : 0 < μ.prob B := by linarith
    rw [div_le_div_iff₀ (mul_pos ha h1d) h1d]
    nlinarith
  · exact le_refl _

private lemma distortProb_prob_B {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (distortProb μ B δ hδ0 hδ1).prob B = hinge (μ.prob B - δ) / (1 - δ) := by
  change ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x =
      max 0 (μ.prob B - δ) / (1 - δ)
  by_cases hle : μ.prob B ≤ δ
  · rw [max_eq_left (by linarith), zero_div]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [distortionWeight, hle, (Finset.mem_filter.mp hx).2]
  · have ha : μ.prob B ≠ 0 := by linarith
    have h1d : 1 - δ ≠ 0 := by linarith
    rw [max_eq_right (by linarith)]
    have hrew : ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x =
        ∑ x ∈ Finset.univ.filter B,
          ((μ.prob B - δ) / (μ.prob B * (1 - δ))) * μ.pmf x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [distortionWeight, hle, (Finset.mem_filter.mp hx).2]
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
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (distortionWeight_le_cap μ B δ hδ0 hδ1 x) (μ.nonneg x)

private lemma seqDistProb35_convex_alignment (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) (hq : ∀ k, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace2 H S) :
    ∀ (k : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℚ) (t : ℚ)
      (A : ∀ i : Fin k, ι → Fin (StageMod qAt eAt i.val) → Prop)
      [∀ i c, DecidablePred (A i c)]
      (r : Fin k → ι → ℚ) (G : Fin k → UnitGrid),
      (∀ c, 0 ≤ w c) →
      (∀ i c, (G i).covers (r i c)) →
      (∀ (i : Fin k) (c : ι) (y_pre : ExtPrefix qAt eAt i.val),
        (distortProb (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hq i.val) (eAt i.val)))
          (StageHit35 H qAt eAt m S x i.val y_pre) (δ i.val) (hδ i.val).1 (hδ i.val).2).prob
          (A i c) ≤ r i c) →
      (seqDistProb35 H qAt eAt m S hq δ hδ x k).exp
        (fun y => hinge ((∑ c : ι, w c * ∏ i : Fin k, indQ (A i c (y i))) - t))
        ≤ ∑ u : (∀ i : Fin k, Fin (G i).m),
            gridProdWeight G u *
              hinge ((∑ c : ι, w c * ∏ i : Fin k, indQ ((G i).b (u i).succ ≤ r i c)) - t) := by
  intro k
  induction k with
  | zero =>
    intro ι _ w t A _ r G _ _ _
    unfold FinProb.exp gridProdWeight seqDistProb35 pointProbExtPrefix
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
        (StageHit35 H qAt eAt m S x k y_pre) (δ k) (hδ k).1 (hδ k).2
    let μ_k := seqDistProb35 H qAt eAt m S hq δ hδ x k
    have hsplit :
        (seqDistProb35 H qAt eAt m S hq δ hδ x (k + 1)).exp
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
        refine Finset.sum_congr rfl fun y_pre _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => by ring)
      · intro y
        dsimp only [extPrefixEquiv, extInit, extLast, A']
        refine congrArg (fun s => μ_k.pmf (fun j => y j.castSucc) *
            (cond_k (fun j => y j.castSucc)).pmf (y (Fin.last k)) * hinge (s - t)) ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fin.prod_univ_castSucc, mul_assoc]; rfl
    have hstep1 :
        ∑ y_pre : ExtPrefix qAt eAt k,
          μ_k.pmf y_pre *
            (cond_k y_pre).exp (fun z =>
              hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                indQ (A (Fin.last k) c z)) - t))
        ≤ ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
            μ_k.exp (fun y_pre =>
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
        exact one_coord_hinge_alignment (cond_k y_pre) _ t (A (Fin.last k))
          (r (Fin.last k)) (G (Fin.last k))
          (fun c => mul_nonneg (hw c) (Finset.prod_nonneg (fun i _ => indQ_nonneg _)))
          (fun c => hcap (Fin.last k) c y_pre) (hcov (Fin.last k))
      calc _ ≤ ∑ y_pre : ExtPrefix qAt eAt k, μ_k.pmf y_pre *
              ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
                hinge ((∑ c : ι, (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                  indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) - t) :=
            Finset.sum_le_sum fun y_pre _ => mul_le_mul_of_nonneg_left (h1 y_pre) (μ_k.nonneg y_pre)
        _ = _ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; unfold FinProb.exp
            refine Finset.sum_congr rfl fun u_k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y_pre _ => ?_
            have hcomm : ∀ c : ι,
                (w c * ∏ i : Fin k, indQ (A' i c (y_pre i))) *
                  indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c) =
                (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                  ∏ i : Fin k, indQ (A' i c (y_pre i)) := fun c => by ring
            simp_rw [hcomm]; ring
    have hstep2 :
        ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
          μ_k.exp (fun y_pre =>
            hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
              ∏ i : Fin k, indQ (A' i c (y_pre i))) - t))
        ≤ ∑ u_k : Fin (G (Fin.last k)).m, (G (Fin.last k)).len u_k *
            ∑ u_pre : (∀ i : Fin k, Fin (G' i).m),
              gridProdWeight G' u_pre *
                hinge ((∑ c : ι, (w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) *
                  ∏ i : Fin k, indQ ((G' i).b (u_pre i).succ ≤ r' i c)) - t) := by
      refine Finset.sum_le_sum fun u_k _ => mul_le_mul_of_nonneg_left ?_ (unitGrid_len_nonneg _ u_k)
      exact ih (fun c => w c * indQ ((G (Fin.last k)).b u_k.succ ≤ r (Fin.last k) c)) t A' r' G'
        (fun c => mul_nonneg (hw c) (indQ_nonneg _))
        (fun i c => hcov i.castSucc c) (fun i c y_pre => hcap i.castSucc c y_pre)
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
        unfold gridProdWeight; dsimp only [G', r']; rw [Fin.prod_univ_castSucc]
        have hsum : (∑ c : ι, w c * ∏ i : Fin (k + 1), indQ ((G i).b (u i).succ ≤ r i c)) =
            ∑ c : ι, (w c * indQ ((G (Fin.last k)).b (u (Fin.last k)).succ ≤ r (Fin.last k) c)) *
              ∏ i : Fin k, indQ ((G i.castSucc).b (u i.castSucc).succ ≤ r i.castSucc c) := by
          refine Finset.sum_congr rfl fun c _ => ?_; rw [Fin.prod_univ_castSucc]; ring
        rw [hsum]; ring
    rw [hsplit]
    exact (hstep1.trans hstep2).trans (le_of_eq hrecomb)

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
      exact ⟨fun h0 => Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0,
        fun heq => Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq⟩
    rw [hmod_iff, ← hr_cast]
    have hnat : ((u.val % p ^ e : ℕ) : ℤ) = (u.val : ℤ) % ((p ^ e : ℕ) : ℤ) := by exact_mod_cast rfl
    rw [← hnat]; exact Nat.cast_inj
  have hmul_pow : p ^ (h - e) * p ^ e = p ^ h := by rw [← pow_add, Nat.sub_add_cancel he]
  let f : Fin (p ^ (h - e)) → Fin (p ^ h) := fun q =>
    ⟨r + q.val * p ^ e, by
      have hq : q.val + 1 ≤ p ^ (h - e) := q.isLt
      calc r + q.val * p ^ e < p ^ e + q.val * p ^ e := Nat.add_lt_add_right hr_lt _
        _ = (q.val + 1) * p ^ e := by ring
        _ ≤ p ^ (h - e) * p ^ e := Nat.mul_le_mul_right _ hq
        _ = p ^ h := hmul_pow⟩
  have hfinj : Function.Injective f := by
    intro q1 q2 hq
    have hmul : q1.val * p ^ e = q2.val * p ^ e := Nat.add_left_cancel (congrArg Fin.val hq)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpe_pos hmul)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun u : Fin (p ^ h) => ((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, hiff]
    constructor
    · rintro ⟨q, rfl⟩; dsimp only [f]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    · intro hmod
      have hdiv_lt : u.val / p ^ e < p ^ (h - e) := by
        rw [Nat.div_lt_iff_lt_mul hpe_pos, hmul_pow]; exact u.isLt
      refine ⟨⟨u.val / p ^ e, hdiv_lt⟩, ?_⟩
      apply Fin.ext; dsimp only [f]
      have hdm := Nat.mod_add_div u.val (p ^ e); rw [hmod] at hdm; linarith
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

private lemma unifFinProb_inClass_prime_pow (p h e : ℕ) (hp : 0 < p) (he : e ≤ h) (a : ℤ) :
    (unifFinProb (p ^ h) (pow_pos hp h)).prob
      (fun u : Fin (p ^ h) => ((p ^ e : ℕ) : ℤ) ∣ (u.val : ℤ) - a)
      = 1 / ((p : ℚ) ^ e) := by
  unfold FinProb.prob unifFinProb; dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, card_fin_inClass_prime_pow p h e hp he a]
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpow : ((p ^ h : ℕ) : ℚ) = ((p ^ (h - e) : ℕ) : ℚ) * ((p ^ e : ℕ) : ℚ) := by
    exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel he] : p ^ h = p ^ (h - e) * p ^ e)
  rw [hpow]; push_cast; field_simp [hpQ]

private lemma geom_sum_nat (p h : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (∑ e ∈ Finset.Icc 1 h, p ^ (h - e)) + 1 = p ^ h := by
  induction h with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero]
    have hscale : ∑ e ∈ Finset.Icc 1 n, p ^ (n + 1 - e) =
        p * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hen : e ≤ n := (Finset.mem_Icc.mp he).2
      rw [show n + 1 - e = (n - e) + 1 by omega, pow_succ']
    rw [hscale]
    have hp1 : (p - 1) + 1 = p := by omega
    calc (p - 1) * (1 + p * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + 1
        = p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e)) + ((p - 1) + 1) := by ring
      _ = p * ((p - 1) * ∑ e ∈ Finset.Icc 1 n, p ^ (n - e) + 1) := by rw [hp1]; ring
      _ = p ^ (n + 1) := by rw [ih, pow_succ']

private lemma geom_sum_rat_le (p : ℕ) (hp : 2 ≤ p) (k h : ℕ) (hk : 1 ≤ k) :
    ∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e)
      ≤ 1 / (((p : ℚ) - 1) * (p : ℚ) ^ (k - 1)) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hp_pos : (0 : ℚ) < p := by positivity
  by_cases hkh : h < k
  · rw [Finset.Icc_eq_empty (not_le.mpr hkh), Finset.sum_empty]; positivity
  · have hle : k ≤ h := not_lt.mp hkh
    have htel : ((p : ℚ) - 1) * ∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e) =
        1 / (p : ℚ) ^ (k - 1) - 1 / (p : ℚ) ^ h := by
      induction h, hle using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hk1 : (p : ℚ) ^ k = (p : ℚ) ^ (k - 1) * (p : ℚ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [hk1]; field_simp [ne_of_gt hp_pos]
      | succ n hkn ih =>
        have hsplit : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : n + 1 ∉ Finset.Icc k n := by simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnm, mul_add, ih (not_lt.mpr hkn), pow_succ]
        field_simp [ne_of_gt hp_pos]; ring
    rw [le_div_iff₀ (mul_pos hp1 (pow_pos hp_pos (k - 1)))]
    have h1 : (∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e)) *
        (((p : ℚ) - 1) * (p : ℚ) ^ (k - 1)) =
        (((p : ℚ) - 1) * ∑ e ∈ Finset.Icc k h, (1 : ℚ) / ((p : ℚ) ^ e)) * (p : ℚ) ^ (k - 1) := by ring
    rw [h1, htel]
    have hnonneg : (0 : ℚ) ≤ 1 / (p : ℚ) ^ h := by positivity
    have h2 : (1 / (p : ℚ) ^ (k - 1) - 1 / (p : ℚ) ^ h) * (p : ℚ) ^ (k - 1) ≤
        (1 / (p : ℚ) ^ (k - 1)) * (p : ℚ) ^ (k - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ (1 / (p : ℚ) ^ (k - 1)) * (p : ℚ) ^ (k - 1) := h2
      _ = 1 := by field_simp [ne_of_gt (pow_pos hp_pos (k - 1))]

private lemma prime_odd_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  rcases hodd with ⟨k, rfl⟩; omega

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
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hdvd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, by tauto⟩⟩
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
        by_contra h0; have : e = 0 := by omega
        rw [this, pow_zero] at hceq; omega
      have hfac : φ c = e := by dsimp only [φ]; rw [hceq, hp.factorization_pow, Finsupp.single_eq_same]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hfac, hceq]⟩
    have hinj : Set.InjOn φ S_p := by
      intro c1 hc1 c2 hc2 heq
      by_contra hne
      exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
        (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
    have hterm : ∀ c ∈ S_p,
        (Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ))).card = p ^ (h - φ c) := by
      intro c hc
      have hce := (hmem c hc).2
      have heh : φ c ≤ h := (Finset.mem_Icc.mp (hmem c hc).1).2
      have hfilt_eq : Finset.univ.filter (fun u : Fin (p ^ h) => InClass c (u.val : ℤ)) =
          Finset.univ.filter (fun u : Fin (p ^ h) => ((p ^ (φ c) : ℕ) : ℤ) ∣ (u.val : ℤ) - c.1) := by
        ext u; simp [InClass, hce]
      rw [hfilt_eq]
      exact card_fin_inClass_prime_pow p h (φ c) hp_pos heh c.1
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun e => p ^ (h - e)) (g := φ) hinj]
    exact Finset.sum_le_sum_of_subset fun e he => by
      rcases Finset.mem_image.mp he with ⟨c, hc, rfl⟩; exact (hmem c hc).1
  have hsub_card : (Finset.univ \ PrimeSurv p h S).card = p ^ h - (PrimeSurv p h S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle_univ : (PrimeSurv p h S).card ≤ p ^ h :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hkill : p ^ h - (PrimeSurv p h S).card ≤ ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) := by
    rw [← hsub_card]; exact hkill_le.trans hmap_le
  have hgeom := geom_sum_nat p h (by omega)
  have hmul : (p - 1) * (p ^ h - (PrimeSurv p h S).card) ≤
      (p - 1) * ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) := Nat.mul_le_mul_left _ hkill
  have hdist : (p - 1) * (PrimeSurv p h S).card + (p - 1) * (p ^ h - (PrimeSurv p h S).card) =
      (p - 1) * p ^ h := by rw [← Nat.mul_add, Nat.add_sub_of_le hle_univ]
  have hp_sub : (p - 1) * p ^ h = (p - 2) * p ^ h + p ^ h := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  omega

private lemma primeSurvProb_cylinder_cap_le (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (p h : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hne : (PrimeSurv p h S).Nonempty) (e : ℕ) (he : e ≤ h) (r : ℤ) :
    (primeSurvProb p h S hne).prob (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
      ≤ headCap p / ((p : ℚ) ^ e) := by
  have hp3 : 3 ≤ p := prime_odd_ge_three hp hodd
  have hp_pos : 0 < p := by omega
  have hlow := primeSurv_card_lower_bound S hS p h hp hodd
  have hcard_pos : 0 < (PrimeSurv p h S).card := hne.card_pos
  have hcard_posQ : (0 : ℚ) < (PrimeSurv p h S).card := by exact_mod_cast hcard_pos
  have hfilt_le :
      (Finset.univ.filter (fun u : {u : Fin (p ^ h) // u ∈ PrimeSurv p h S} =>
        ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ p ^ (h - e) := by
    rw [← card_fin_inClass_prime_pow p h e hp_pos he r,
      ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
  unfold FinProb.prob primeSurvProb headCap; dsimp only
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
      ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (p : ℚ) ^ (h - e) := by exact_mod_cast hfilt_le
  have hpow_eq : (p : ℚ) ^ (h - e) * (p : ℚ) ^ e = (p : ℚ) ^ h := by rw [← pow_add, Nat.sub_add_cancel he]
  have hp_sub2 : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    linarith
  have hpe_posQ : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv p h S).card : ℚ))
      ≤ ((p : ℚ) ^ (h - e)) / ((PrimeSurv p h S).card : ℚ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hfiltQ (by positivity)
    _ ≤ (((p : ℚ) - 1) / ((p : ℚ) - 2)) / ((p : ℚ) ^ e) := by
        rw [div_div, div_le_div_iff₀ hcard_posQ (mul_pos hp_sub2 hpe_posQ)]
        have hmul : (p : ℚ) ^ (h - e) * (((p : ℚ) - 2) * (p : ℚ) ^ e) = ((p : ℚ) - 2) * (p : ℚ) ^ h := by
          rw [← hpow_eq]; ring
        rw [hmul]; linarith

private lemma crtFibreMeasure2_prod_prob (H : Fin 2 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (P0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} → Prop) [DecidablePred P0]
    (P1 : {u : Fin ((headTuple2 1) ^ (H 1)) // u ∈ PrimeSurv (headTuple2 1) (H 1) S} → Prop) [DecidablePred P1] :
    (crtFibreMeasure2 H S hne).prob (fun x => P0 (x 0) ∧ P1 (x 1))
      = (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob P0 * (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob P1 := by
  let e2 : HeadSpace2 H S ≃
      {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} ×
      {u : Fin ((headTuple2 1) ^ (H 1)) // u ∈ PrimeSurv (headTuple2 1) (H 1) S} :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  unfold crtFibreMeasure2 FinProb.prob finProbPi
  dsimp only
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [Fintype.sum_equiv e2 _ (fun p =>
    if P0 p.1 ∧ P1 p.2 then (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf p.1 *
      (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).pmf p.2 else 0)]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    by_cases h0 : P0 u0 <;> by_cases h1 : P1 u1 <;> simp [h0, h1]
  · intro x
    refine if_congr Iff.rfl ?_ rfl
    rw [Fin.prod_univ_two]; rfl

-- ============================================================================
-- Section B: Mod-9 Geometry & Clause 1 (`ConcreteHead35ExtractionProp`)
-- ============================================================================

private lemma mod9_basic_bounds (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    (∀ i : Fin 5, (1 / 18 : ℚ) ≤ s i) ∧
    (1 / 2 : ℚ) ≤ mod9M3 s ∧ mod9M3 s ≤ 5 / 9 ∧
    (1 / 27 : ℚ) < max5 s ∧ max5 s ≤ 1 / 9 ∧
    (1 / 6 : ℚ) ≤ mod9SB s ∧ mod9SB s ≤ 2 / 9 ∧
    (5 / 18 : ℚ) ≤ mod9SR s ∧ mod9SR s ≤ 1 / 3 ∧
    mod9SR s + mod9SB s = mod9M3 s := by
  have hs_le := hs.1
  have hdef := hs.2
  have hdef_exp : (1 / 9 - s 0) + (1 / 9 - s 1) + (1 / 9 - s 2) + (1 / 9 - s 3) + (1 / 9 - s 4) ≤ 1 / 18 := by
    rw [Fin.sum_univ_five] at hdef; exact hdef
  have hge18 : ∀ i : Fin 5, (1 / 18 : ℚ) ≤ s i := by
    intro i
    have h0 := hs_le 0; have h1 := hs_le 1; have h2 := hs_le 2; have h3 := hs_le 3; have h4 := hs_le 4
    fin_cases i
    · change (1 / 18 : ℚ) ≤ s 0; linarith
    · change (1 / 18 : ℚ) ≤ s 1; linarith
    · change (1 / 18 : ℚ) ≤ s 2; linarith
    · change (1 / 18 : ℚ) ≤ s 3; linarith
    · change (1 / 18 : ℚ) ≤ s 4; linarith
  have hM3_eq : mod9M3 s = s 0 + s 1 + s 2 + s 3 + s 4 := by
    unfold mod9M3; simp [Fin.sum_univ_five, add_assoc]
  have hSR_eq : mod9SR s = s 0 + s 1 + s 2 := rfl
  have hSB_eq : mod9SB s = s 3 + s 4 := rfl
  have hmax_le : max5 s ≤ 1 / 9 := by
    unfold max5; exact max_le (hs_le 0) (max_le (hs_le 1) (max_le (hs_le 2) (max_le (hs_le 3) (hs_le 4))))
  have hmax_ge : (1 / 18 : ℚ) ≤ max5 s := by
    unfold max5; exact le_trans (hge18 0) (le_max_left _ _)
  have h0 := hs_le 0; have h1 := hs_le 1; have h2 := hs_le 2; have h3 := hs_le 3; have h4 := hs_le 4
  have g0 := hge18 0; have g1 := hge18 1; have g2 := hge18 2; have g3 := hge18 3; have g4 := hge18 4
  refine ⟨hge18, by linarith, by linarith, by linarith, hmax_le,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma mod9_q_bounds (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    mod9QR s + mod9QB s = 1 ∧
    max5 (mod9Q s) = max5 s / mod9M3 s ∧
    (1 / mod9M3 s) / 27 < max5 (mod9Q s) ∧
    max5 (mod9Q s) < mod9QB s ∧
    mod9QB s < mod9SR s / mod9M3 s := by
  have hb := mod9_basic_bounds s hs
  have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
  have hMne : mod9M3 s ≠ 0 := ne_of_gt hMpos
  have hsum1 : mod9QR s + mod9QB s = 1 := by
    unfold mod9QR mod9QB
    rw [← add_div, hb.2.2.2.2.2.2.2.2.2, div_self hMne]
  have hmaxQ : max5 (mod9Q s) = max5 s / mod9M3 s := by
    unfold max5 mod9Q
    have hinv : 0 ≤ (mod9M3 s)⁻¹ := by positivity
    simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ hinv]
  refine ⟨hsum1, hmaxQ, ?_, ?_, ?_⟩
  · rw [hmaxQ, div_div, div_lt_div_iff₀ (by positivity) hMpos]
    have : (1 / 27 : ℚ) < max5 s := hb.2.2.2.1
    nlinarith
  · rw [hmaxQ]; unfold mod9QB
    exact div_lt_div_of_pos_right (by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]) hMpos
  · unfold mod9QB
    exact div_lt_div_of_pos_right (by linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]) hMpos

private lemma max5_convex {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f g : Fin 5 → ℚ) :
    max5 (fun i => (1 - lam) * f i + lam * g i) ≤ (1 - lam) * max5 f + lam * max5 g := by
  have h1m : 0 ≤ 1 - lam := by linarith
  have hle : ∀ i : Fin 5, (1 - lam) * f i + lam * g i ≤ (1 - lam) * max5 f + lam * max5 g := by
    intro i
    have hf : f i ≤ max5 f := by
      unfold max5; fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hg : g i ≤ max5 g := by
      unfold max5; fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact add_le_add (mul_le_mul_of_nonneg_left hf h1m) (mul_le_mul_of_nonneg_left hg h0)
  unfold max5
  exact max_le (hle 0) (max_le (hle 1) (max_le (hle 2) (max_le (hle 3) (hle 4))))

private lemma max5_perm (σ : Equiv.Perm (Fin 5)) (f : Fin 5 → ℚ) :
    max5 (f ∘ σ) = max5 f := by
  have hle_max : ∀ (g : Fin 5 → ℚ) (i : Fin 5), g i ≤ max5 g := by
    intro g i; unfold max5; fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h1 : max5 (f ∘ σ) ≤ max5 f := by
    unfold max5
    exact max_le (hle_max f (σ 0)) (max_le (hle_max f (σ 1)) (max_le (hle_max f (σ 2))
      (max_le (hle_max f (σ 3)) (hle_max f (σ 4)))))
  have h2 : max5 f ≤ max5 (f ∘ σ) := by
    have hpt : ∀ i : Fin 5, f i ≤ max5 (f ∘ σ) := fun i => by
      have := hle_max (f ∘ σ) (σ.symm i)
      simpa [Function.comp] using this
    unfold max5
    exact max_le (hpt 0) (max_le (hpt 1) (max_le (hpt 2) (max_le (hpt 3) (hpt 4))))
  exact le_antisymm h1 h2

private lemma mod9_cell_weights_from_S (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h : ℕ) (hh : 2 ≤ h) (r : Fin 5 → Fin 9) (hr_inj : Function.Injective r)
    (hmiss : ∀ c ∈ S, (c.2 = 3 ∨ c.2 = 9) → ∀ i : Fin 5, ¬ InClass c ((r i).val : ℤ)) :
    Mod9CellWeights (fun i =>
      (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ) / ((3 : ℚ) ^ h)) := by
  have h3pow : 3 ^ (h - 2) * 9 = 3 ^ h := by
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this, ← pow_add, Nat.sub_add_cancel hh]
  have hcell_all : ∀ i : Fin 5,
      (Finset.univ.filter (fun u : Fin (3 ^ h) => u.val % 9 = (r i).val)).card = 3 ^ (h - 2) := by
    intro i
    have hiff : ∀ u : Fin (3 ^ h),
        u.val % 9 = (r i).val ↔ ((3 ^ 2 : ℕ) : ℤ) ∣ (u.val : ℤ) - ((r i).val : ℤ) := by
      intro u; have hr9 : (r i).val < 9 := (r i).isLt
      constructor
      · intro hm; exact_mod_cast (show (9 : ℤ) ∣ (u.val : ℤ) - ((r i).val : ℤ) by omega)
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
    intro i; rw [← hcell_all i]
    exact Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
  constructor
  · intro i
    have hq : (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ) ≤
        ((3 ^ (h - 2) : ℕ) : ℚ) := by exact_mod_cast hle_cell i
    have h3h_pos : (0 : ℚ) < (3 : ℚ) ^ h := by positivity
    rw [div_le_div_iff₀ h3h_pos (by norm_num)]
    have h3powQ : ((3 ^ (h - 2) : ℕ) : ℚ) * 9 = (3 : ℚ) ^ h := by exact_mod_cast h3pow
    linarith
  · let cellAll : Fin 5 → Finset (Fin (3 ^ h)) := fun i => Finset.univ.filter (fun u => u.val % 9 = (r i).val)
    let cellKilled : Fin 5 → Finset (Fin (3 ^ h)) :=
      fun i => cellAll i \ (PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) cellKilled := by
      intro i _ j _ hij
      change Disjoint (cellKilled i) (cellKilled j)
      rw [Finset.disjoint_left]; intro u hui huj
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
      have hnot_surv : u ∉ PrimeSurv 3 h S := fun hs => hu_not (Finset.mem_filter.mpr ⟨hs, hmod9⟩)
      simp only [PrimeSurv, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot_surv
      rcases hnot_surv with ⟨c, hcS, hdvd, hnot_in⟩
      have hin : InClass c (u.val : ℤ) := by tauto
      have hne3 : c.2 ≠ 3 := by
        intro hc3; apply hmiss c hcS (Or.inl hc3) i; unfold InClass at hin ⊢; rw [hc3] at hin ⊢; omega
      have hne9 : c.2 ≠ 9 := by
        intro hc9; apply hmiss c hcS (Or.inr hc9) i; unfold InClass at hin ⊢; rw [hc9] at hin ⊢; omega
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
        dsimp only [φ]; rw [hfac, Nat.sub_add_cancel (by omega : 2 ≤ e), hceq]
      have hinj : Set.InjOn φ S_hi := by
        intro c1 hc1 c2 hc2 heq; by_contra hne
        exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
          (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
      have hterm : ∀ c ∈ S_hi,
          (Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))).card = 3 ^ (h - 2 - φ c) := by
        intro c hc
        have hce := (hmem c hc).2
        have hle' : φ c + 2 ≤ h := by have := (Finset.mem_Icc.mp (hmem c hc).1).2; omega
        have hfilt_eq : Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ)) =
            Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ (φ c + 2) : ℕ) : ℤ) ∣ (u.val : ℤ) - c.1) := by
          ext u; simp [InClass, hce]
        rw [hfilt_eq, card_fin_inClass_prime_pow 3 h (φ c + 2) (by decide) hle' c.1]
        congr 1; omega
      calc (Finset.univ.biUnion cellKilled).card
          ≤ ∑ c ∈ S_hi, 3 ^ (h - 2 - φ c) := by rw [← Finset.sum_congr rfl hterm]; exact h1
        _ = ∑ k ∈ S_hi.image φ, 3 ^ (h - 2 - k) :=
            (Finset.sum_image (f := fun k => 3 ^ (h - 2 - k)) (g := φ) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - k) :=
            Finset.sum_le_sum_of_subset fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩; exact (hmem c hc).1
    have hsum_killed : ∑ i : Fin 5, (3 ^ (h - 2) -
        ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card) ≤
        ∑ e ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - e) := by
      have hcard_eq : ∀ i : Fin 5, (cellKilled i).card = 3 ^ (h - 2) -
          ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card := by
        intro i
        rw [Finset.card_sdiff_of_subset (fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩), hcell_all i]
      simp_rw [← hcard_eq]; rw [← Finset.card_biUnion hdisj]; exact hhi_bound
    have hgeom3 := geom_sum_nat 3 (h - 2) (by decide)
    have h2mul : 2 * ∑ i : Fin 5, (3 ^ (h - 2) -
        ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card) ≤ 3 ^ (h - 2) := by
      have hmul := Nat.mul_le_mul_left 2 hsum_killed; omega
    have h2mulQ : 2 * ∑ i : Fin 5, (((3 ^ (h - 2) : ℕ) : ℚ) -
        (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ)) ≤
        ((3 ^ (h - 2) : ℕ) : ℚ) := by
      have hcast : ((2 * ∑ i : Fin 5, (3 ^ (h - 2) -
          ((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card) : ℕ) : ℚ) ≤
          ((3 ^ (h - 2) : ℕ) : ℚ) := by exact_mod_cast h2mul
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hcast
      simp_rw [Nat.cast_sub (hle_cell _)] at hcast
      exact hcast
    have h3h_pos : (0 : ℚ) < (3 : ℚ) ^ h := by positivity
    have h3powQ : ((3 ^ (h - 2) : ℕ) : ℚ) * 9 = (3 : ℚ) ^ h := by exact_mod_cast h3pow
    have hrew : ∑ i : Fin 5, ((1 / 9 : ℚ) -
        (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ) / (3 : ℚ) ^ h) =
        (∑ i : Fin 5, (((3 ^ (h - 2) : ℕ) : ℚ) -
          (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ))) / (3 : ℚ) ^ h := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h19 : (1 / 9 : ℚ) = ((3 ^ (h - 2) : ℕ) : ℚ) / (3 : ℚ) ^ h := by
        rw [eq_div_iff (ne_of_gt h3h_pos)]; linarith
      rw [h19, sub_div]
    rw [hrew, div_le_iff₀ h3h_pos]; linarith

private lemma primeSurv3_case0_props (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h : ℕ) (hh : 2 ≤ h) (hno3 : ¬ ∃ r : ℤ, (r, 3) ∈ S) :
    ∃ hne : (PrimeSurv 3 h S).Nonempty,
      ∀ a : ℕ, 1 ≤ a → a ≤ h → ∀ r : ℤ,
        (primeSurvProb 3 h S hne).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
          ≤ (6 / 5 : ℚ) / ((3 : ℚ) ^ a) := by
  let S3 : Finset Row := S.filter (fun c => c.2 ∣ 3 ^ h)
  have hcov_kill : Finset.univ \ PrimeSurv 3 h S ⊆
      S3.biUnion (fun c => Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, PrimeSurv, Finset.mem_filter,
      not_forall] at hu
    rcases hu with ⟨c, hcS, hdvd, hnot⟩
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hcS, hdvd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, by tauto⟩⟩
  let φ : Row → ℕ := fun c => c.2.factorization 3 - 1
  have hmem : ∀ c ∈ S3, φ c ∈ Finset.Icc 1 (h - 1) ∧ c.2 = 3 ^ (φ c + 1) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd⟩
    rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd with ⟨e, heh, hceq⟩
    have hgt1 : 1 < c.2 := (hS.1 c hcS).1
    have he2 : 2 ≤ e := by
      by_contra hlt
      have h01 : e = 0 ∨ e = 1 := by omega
      rcases h01 with rfl | rfl
      · simp at hceq; omega
      · simp only [pow_one] at hceq; exact hno3 ⟨c.1, by rwa [← hceq]⟩
    have hfac : c.2.factorization 3 = e := by
      rw [hceq, (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same]
    refine ⟨Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩, ?_⟩
    dsimp only [φ]; rw [hfac, Nat.sub_add_cancel (by omega : 1 ≤ e), hceq]
  have hinj : Set.InjOn φ S3 := by
    intro c1 hc1 c2 hc2 heq; by_contra hne
    exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
      (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
  have hkill : 3 ^ h - (PrimeSurv 3 h S).card ≤ ∑ k ∈ Finset.Icc 1 (h - 1), 3 ^ (h - 1 - k) := by
    have hsub : (Finset.univ \ PrimeSurv 3 h S).card = 3 ^ h - (PrimeSurv 3 h S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hsub]
    calc (Finset.univ \ PrimeSurv 3 h S).card
        ≤ ∑ c ∈ S3, (Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))).card :=
          (Finset.card_le_card hcov_kill).trans Finset.card_biUnion_le
      _ = ∑ c ∈ S3, 3 ^ (h - 1 - φ c) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hce := (hmem c hc).2
          have hle : φ c + 1 ≤ h := by have := (Finset.mem_Icc.mp (hmem c hc).1).2; omega
          have heq : Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ)) =
              Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ (φ c + 1) : ℕ) : ℤ) ∣ (u.val : ℤ) - c.1) := by
            ext u; simp [InClass, hce]
          rw [heq, card_fin_inClass_prime_pow 3 h (φ c + 1) (by decide) hle c.1]
          congr 1; omega
      _ = ∑ k ∈ S3.image φ, 3 ^ (h - 1 - k) :=
          (Finset.sum_image (f := fun k => 3 ^ (h - 1 - k)) (g := φ) hinj).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 (h - 1), 3 ^ (h - 1 - k) :=
          Finset.sum_le_sum_of_subset fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩; exact (hmem c hc).1
  have hgeom := geom_sum_nat 3 (h - 1) (by decide)
  have h3pow : 3 * 3 ^ (h - 1) = 3 ^ h := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hle_univ : (PrimeSurv 3 h S).card ≤ 3 ^ h :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hlow : 5 * 3 ^ h + 3 ≤ 6 * (PrimeSurv 3 h S).card := by
    have h2 := Nat.mul_le_mul_left 2 hkill; omega
  have hcard_pos : 0 < (PrimeSurv 3 h S).card := by
    have : 0 < 3 ^ h := by positivity
    omega
  have hne : (PrimeSurv 3 h S).Nonempty := Finset.card_pos.mp hcard_pos
  refine ⟨hne, fun a ha1 hah r => ?_⟩
  have hfilt_le : (Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ 3 ^ (h - a) := by
    rw [← card_fin_inClass_prime_pow 3 h a (by decide) hah r,
      ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
  unfold FinProb.prob primeSurvProb; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
  have hlowQ : (5 : ℚ) * (3 : ℚ) ^ h + 3 ≤ 6 * ((PrimeSurv 3 h S).card : ℚ) := by exact_mod_cast hlow
  have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (3 : ℚ) ^ (h - a) := by exact_mod_cast hfilt_le
  have hcard_posQ : (0 : ℚ) < ((PrimeSurv 3 h S).card : ℚ) := by exact_mod_cast hcard_pos
  have hpow_eq : (3 : ℚ) ^ (h - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ h := by rw [← pow_add, Nat.sub_add_cancel hah]
  calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv 3 h S).card : ℚ))
      ≤ (3 : ℚ) ^ (h - a) / ((PrimeSurv 3 h S).card : ℚ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hfiltQ (by positivity)
    _ ≤ (6 / 5 : ℚ) / (3 : ℚ) ^ a := by
        rw [div_le_div_iff₀ hcard_posQ (by positivity)]; nlinarith

private lemma primeSurv3_case1_props (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h : ℕ) (hh : 2 ≤ h) (r3 : ℤ) (hr3 : (r3, 3) ∈ S)
    (hred9 : ∀ r9 : ℤ, (r9, 9) ∈ S → (3 : ℤ) ∣ r9 - r3) :
    ∃ hne : (PrimeSurv 3 h S).Nonempty,
      ∀ a : ℕ, 1 ≤ a → a ≤ h → ∀ r : ℤ,
        (primeSurvProb 3 h S hne).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
          ≤ (18 / 11 : ℚ) / ((3 : ℚ) ^ a) := by
  let S_hi : Finset Row := S.filter (fun c => c.2 ∣ 3 ^ h ∧ c.2 ≠ 3 ∧ c.2 ≠ 9)
  have hcov_kill : Finset.univ \ PrimeSurv 3 h S ⊆
      (Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ 1 : ℕ) : ℤ) ∣ (u.val : ℤ) - r3)) ∪
      S_hi.biUnion (fun c => Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, PrimeSurv, Finset.mem_filter,
      not_forall] at hu
    rcases hu with ⟨c, hcS, hdvd, hnot⟩
    have hin : InClass c (u.val : ℤ) := by tauto
    by_cases hc3 : c.2 = 3
    · have hceq : c = (r3, 3) := by by_contra hne; exact hS.2 c hcS (r3, 3) hr3 hne hc3
      subst hceq
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simpa [InClass] using hin⟩)
    · by_cases hc9 : c.2 = 9
      · have hd3 : (3 : ℤ) ∣ c.1 - r3 := hred9 c.1 (by rwa [← hc9])
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩)
        unfold InClass at hin; rw [hc9] at hin
        have h3u : (3 : ℤ) ∣ (u.val : ℤ) - c.1 := dvd_trans (by norm_num) hin
        simpa [sub_add_sub_cancel] using dvd_add h3u hd3
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,
          Finset.mem_filter.mpr ⟨hcS, hdvd, hc3, hc9⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hin⟩⟩)
  let φ : Row → ℕ := fun c => c.2.factorization 3 - 2
  have hmem : ∀ c ∈ S_hi, φ c ∈ Finset.Icc 1 (h - 2) ∧ c.2 = 3 ^ (φ c + 2) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd, hc3, hc9⟩
    rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd with ⟨e, heh, hceq⟩
    have hgt1 : 1 < c.2 := (hS.1 c hcS).1
    have he3 : 3 ≤ e := by
      by_contra hlt
      have h012 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases h012 with rfl | rfl | rfl
      · simp at hceq; omega
      · simp at hceq; exact hc3 hceq
      · norm_num at hceq; exact hc9 hceq
    have hfac : c.2.factorization 3 = e := by
      rw [hceq, (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same]
    refine ⟨Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩, ?_⟩
    dsimp only [φ]; rw [hfac, Nat.sub_add_cancel (by omega : 2 ≤ e), hceq]
  have hinj : Set.InjOn φ S_hi := by
    intro c1 hc1 c2 hc2 heq; by_contra hne
    exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
      (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
  have hkill : 3 ^ h - (PrimeSurv 3 h S).card ≤ 3 ^ (h - 1) + ∑ k ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - k) := by
    have hsub : (Finset.univ \ PrimeSurv 3 h S).card = 3 ^ h - (PrimeSurv 3 h S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    rw [← hsub]
    have hu1 := Finset.card_le_card hcov_kill
    have hu2 := Finset.card_union_le
      (Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ 1 : ℕ) : ℤ) ∣ (u.val : ℤ) - r3))
      (S_hi.biUnion (fun c => Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))))
    have hc1 := card_fin_inClass_prime_pow 3 h 1 (by decide) (by omega) r3
    have hc2 : (S_hi.biUnion (fun c => Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ)))).card
        ≤ ∑ k ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - k) := by
      calc _ ≤ ∑ c ∈ S_hi, (Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ))).card :=
            Finset.card_biUnion_le
        _ = ∑ c ∈ S_hi, 3 ^ (h - 2 - φ c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have hce := (hmem c hc).2
            have hle : φ c + 2 ≤ h := by have := (Finset.mem_Icc.mp (hmem c hc).1).2; omega
            have heq : Finset.univ.filter (fun u : Fin (3 ^ h) => InClass c (u.val : ℤ)) =
                Finset.univ.filter (fun u : Fin (3 ^ h) => ((3 ^ (φ c + 2) : ℕ) : ℤ) ∣ (u.val : ℤ) - c.1) := by
              ext u; simp [InClass, hce]
            rw [heq, card_fin_inClass_prime_pow 3 h (φ c + 2) (by decide) hle c.1]; congr 1; omega
        _ = ∑ k ∈ S_hi.image φ, 3 ^ (h - 2 - k) :=
            (Finset.sum_image (f := fun k => 3 ^ (h - 2 - k)) (g := φ) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - k) :=
            Finset.sum_le_sum_of_subset fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩; exact (hmem c hc).1
    omega
  have hgeom := geom_sum_nat 3 (h - 2) (by decide)
  have h3pow1 : 3 * 3 ^ (h - 1) = 3 ^ h := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h3pow2 : 9 * 3 ^ (h - 2) = 3 ^ h := by
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this, mul_comm, ← pow_add, Nat.sub_add_cancel hh]
  have hle_univ : (PrimeSurv 3 h S).card ≤ 3 ^ h :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hlow : 11 * 3 ^ h + 9 ≤ 18 * (PrimeSurv 3 h S).card := by
    have h2 := Nat.mul_le_mul_left 2 hkill; omega
  have hcard_pos : 0 < (PrimeSurv 3 h S).card := by
    have : 0 < 3 ^ h := by positivity
    omega
  have hne : (PrimeSurv 3 h S).Nonempty := Finset.card_pos.mp hcard_pos
  refine ⟨hne, fun a ha1 hah r => ?_⟩
  have hfilt_le : (Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ 3 ^ (h - a) := by
    rw [← card_fin_inClass_prime_pow 3 h a (by decide) hah r,
      ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
  unfold FinProb.prob primeSurvProb; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
  have hlowQ : (11 : ℚ) * (3 : ℚ) ^ h + 9 ≤ 18 * ((PrimeSurv 3 h S).card : ℚ) := by exact_mod_cast hlow
  have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (3 : ℚ) ^ (h - a) := by exact_mod_cast hfilt_le
  have hcard_posQ : (0 : ℚ) < ((PrimeSurv 3 h S).card : ℚ) := by exact_mod_cast hcard_pos
  have hpow_eq : (3 : ℚ) ^ (h - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ h := by rw [← pow_add, Nat.sub_add_cancel hah]
  calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv 3 h S).card : ℚ))
      ≤ (3 : ℚ) ^ (h - a) / ((PrimeSurv 3 h S).card : ℚ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hfiltQ (by positivity)
    _ ≤ (18 / 11 : ℚ) / (3 : ℚ) ^ a := by
        rw [div_le_div_iff₀ hcard_posQ (by positivity)]; nlinarith

private lemma primeSurv3_case2_cells (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h : ℕ) (hh : 2 ≤ h) (r3 r9 : ℤ) (hr3 : (r3, 3) ∈ S) (hr9 : (r9, 9) ∈ S)
    (hne3 : ¬ ((3 : ℤ) ∣ r9 - r3)) :
    ∃ (rCell : Fin 5 → Fin 9) (rR rB : ℕ),
      Function.Injective rCell ∧ rR < 3 ∧ rB < 3 ∧ rR ≠ rB ∧
      (∀ i : Fin 5, (rCell i).val % 3 = if i.val < 3 then rR else rB) ∧
      (∀ c ∈ S, (c.2 = 3 ∨ c.2 = 9) → ∀ i : Fin 5, ¬ InClass c ((rCell i).val : ℤ)) ∧
      (∀ u ∈ PrimeSurv 3 h S, ∃ i : Fin 5, u.val % 9 = (rCell i).val) := by
  let b3 : ℕ := (r3 % 3).toNat
  let c9 : ℕ := (r9 % 9).toNat
  have hb3_lt : b3 < 3 := by dsimp only [b3]; omega
  have hc9_lt : c9 < 9 := by dsimp only [c9]; omega
  have hb3_eq : (b3 : ℤ) = r3 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg r3 (by decide))
  have hc9_eq : (c9 : ℤ) = r9 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg r9 (by decide))
  let rB : ℕ := c9 % 3
  have hrB_lt : rB < 3 := Nat.mod_lt c9 (by decide)
  have hrB_ne_b3 : rB ≠ b3 := by intro heq; apply hne3; omega
  let rR : ℕ := 3 - b3 - rB
  have hrR_lt : rR < 3 := by omega
  have hrR_ne_b3 : rR ≠ b3 := by omega
  have hrR_ne_rB : rR ≠ rB := by omega
  let rCell : Fin 5 → Fin 9 := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨rR, by omega⟩
    | ⟨1, _⟩ => ⟨(rR + 3) % 9, Nat.mod_lt _ (by decide)⟩
    | ⟨2, _⟩ => ⟨(rR + 6) % 9, Nat.mod_lt _ (by decide)⟩
    | ⟨3, _⟩ => ⟨(c9 + 3) % 9, Nat.mod_lt _ (by decide)⟩
    | ⟨4, _⟩ => ⟨(c9 + 6) % 9, Nat.mod_lt _ (by decide)⟩
  refine ⟨rCell, rR, rB, ?_, hrR_lt, hrB_lt, hrR_ne_rB, ?_, ?_, ?_⟩
  · intro i j hij; have hval := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [rCell] at hval ⊢ <;> omega
  · intro i; fin_cases i <;> simp [rCell] <;> omega
  · intro c hcS hc39 i hin
    unfold InClass at hin
    rcases hc39 with hc3 | hc9
    · have hceq : c = (r3, 3) := by by_contra hne; exact hS.2 c hcS (r3, 3) hr3 hne hc3
      subst hceq; simp only at hin; fin_cases i <;> simp [rCell] at hin <;> omega
    · have hceq : c = (r9, 9) := by by_contra hne; exact hS.2 c hcS (r9, 9) hr9 hne hc9
      subst hceq; simp only at hin; fin_cases i <;> simp [rCell] at hin <;> omega
  · intro u hu
    have hnot3 : ¬ InClass (r3, 3) (u.val : ℤ) :=
      (Finset.mem_filter.mp hu).2 (r3, 3) hr3
        (by rw [show (3 : ℕ) = 3 ^ 1 by norm_num]; exact Nat.pow_dvd_pow 3 (by omega))
    have hnot9 : ¬ InClass (r9, 9) (u.val : ℤ) :=
      (Finset.mem_filter.mp hu).2 (r9, 9) hr9
        (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 3 hh)
    unfold InClass at hnot3 hnot9; simp only at hnot3 hnot9
    by_cases hR : u.val % 3 = rR
    · by_cases h0 : u.val % 9 = rR
      · exact ⟨0, h0⟩
      · by_cases h1 : u.val % 9 = (rR + 3) % 9
        · exact ⟨1, h1⟩
        · exact ⟨2, by simp [rCell]; omega⟩
    · have hB : u.val % 3 = rB := by omega
      have hne_c9 : u.val % 9 ≠ c9 := by intro heq; apply hnot9; omega
      by_cases h3' : u.val % 9 = (c9 + 3) % 9
      · exact ⟨3, h3'⟩
      · exact ⟨4, by simp [rCell]; omega⟩

private lemma branchRemovalEvent5_prob_sum_le (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h5 : ℕ) (hne : (PrimeSurv 5 h5 S).Nonempty)
    (rR rB : ℕ) (hrR : rR < 3) (hrB : rB < 3) (hrne : rR ≠ rB) :
    (primeSurvProb 5 h5 S hne).prob (branchRemovalEvent5 h5 S rR)
      + (primeSurvProb 5 h5 S hne).prob (branchRemovalEvent5 h5 S rB) ≤ 1 / 3 := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hodd5 : Odd 5 := ⟨2, by norm_num⟩
  let S_R := S.filter (fun c => c.2 ∣ 3 * 5 ^ h5 ∧ 3 ∣ c.2 ∧ 5 ∣ c.2 ∧ (3 : ℤ) ∣ (rR : ℤ) - c.1)
  let S_B := S.filter (fun c => c.2 ∣ 3 * 5 ^ h5 ∧ 3 ∣ c.2 ∧ 5 ∣ c.2 ∧ (3 : ℤ) ∣ (rB : ℤ) - c.1)
  have hdisj : Disjoint S_R S_B := by
    rw [Finset.disjoint_left]; intro c hcR hcB
    have h1 := (Finset.mem_filter.mp hcR).2.2.2.2
    have h2 := (Finset.mem_filter.mp hcB).2.2.2.2
    omega
  have hprob_le : ∀ (rBr : ℕ) (S_br : Finset Row),
      S_br = S.filter (fun c => c.2 ∣ 3 * 5 ^ h5 ∧ 3 ∣ c.2 ∧ 5 ∣ c.2 ∧ (3 : ℤ) ∣ (rBr : ℤ) - c.1) →
      (primeSurvProb 5 h5 S hne).prob (branchRemovalEvent5 h5 S rBr)
        ≤ ∑ c ∈ S_br, (4 / 3 : ℚ) / (5 : ℚ) ^ (c.2.factorization 5) := by
    intro rBr S_br hSbr
    have heq : (primeSurvProb 5 h5 S hne).prob (branchRemovalEvent5 h5 S rBr)
        = (primeSurvProb 5 h5 S hne).prob (fun u => ∃ c ∈ S_br,
            (((5 ^ (c.2.factorization 5)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
      refine finprob_prob_congr _ _ _ fun u => ?_
      unfold branchRemovalEvent5; rw [hSbr]; simp only [Finset.mem_filter]; tauto
    rw [heq]
    refine le_trans (finprob_prob_exists_le_sum _ S_br _) (Finset.sum_le_sum fun c hc => ?_)
    rw [hSbr] at hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd, _, _, _⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hfac_le : c.2.factorization 5 ≤ h5 := by
      have hM0 : 3 * 5 ^ h5 ≠ 0 := by positivity
      have hle := (Nat.factorization_le_iff_dvd hc0 hM0).mpr hdvd 5
      rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
        hp5.factorization_pow, Finsupp.single_eq_same, zero_add] at hle
      exact hle
    have hcap := primeSurvProb_cylinder_cap_le S hS 5 h5 hp5 hodd5 hne (c.2.factorization 5) hfac_le c.1
    have h43 : headCap 5 = 4 / 3 := by norm_num [headCap]
    rw [h43] at hcap; exact hcap
  let φ : Row → ℕ := fun c => c.2.factorization 5
  have hmem : ∀ c ∈ S_R ∪ S_B, φ c ∈ Finset.Icc 1 h5 ∧ c.2 = 3 * 5 ^ (φ c) := by
    intro c hc
    have hbase : c ∈ S ∧ c.2 ∣ 3 * 5 ^ h5 ∧ 3 ∣ c.2 ∧ 5 ∣ c.2 := by
      rcases Finset.mem_union.mp hc with hR | hB
      · rcases Finset.mem_filter.mp hR with ⟨a, b, d, e, _⟩; exact ⟨a, b, d, e⟩
      · rcases Finset.mem_filter.mp hB with ⟨a, b, d, e, _⟩; exact ⟨a, b, d, e⟩
    rcases hbase with ⟨hcS, hdvd, hd3, hd5⟩
    rcases hd3 with ⟨k, hck⟩
    have hk_dvd : k ∣ 5 ^ h5 := by rw [hck] at hdvd; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd
    rcases (Nat.dvd_prime_pow hp5).mp hk_dvd with ⟨b, hbh, hkb⟩
    have hcb : c.2 = 3 * 5 ^ b := by rw [hck, hkb]
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, mul_one] at hcb; rw [hcb] at hd5; exact absurd hd5 (by decide)
    have hfac : φ c = b := by
      dsimp only [φ]; rw [hcb, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
        hp5.factorization_pow, Finsupp.single_eq_same, zero_add]
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hfac, hcb]⟩
  have hinj : Set.InjOn φ (↑(S_R ∪ S_B) : Set Row) := by
    intro c1 hc1 c2 hc2 heq; by_contra hne
    have hc1' : c1 ∈ S_R ∪ S_B := Finset.mem_coe.mp hc1
    have hc2' : c2 ∈ S_R ∪ S_B := Finset.mem_coe.mp hc2
    have hs1 : c1 ∈ S := by rcases Finset.mem_union.mp hc1' with h | h <;> exact (Finset.mem_filter.mp h).1
    have hs2 : c2 ∈ S := by rcases Finset.mem_union.mp hc2' with h | h <;> exact (Finset.mem_filter.mp h).1
    exact hS.2 c1 hs1 c2 hs2 hne (by rw [(hmem c1 hc1').2, (hmem c2 hc2').2, heq])
  calc (primeSurvProb 5 h5 S hne).prob (branchRemovalEvent5 h5 S rR)
        + (primeSurvProb 5 h5 S hne).prob (branchRemovalEvent5 h5 S rB)
      ≤ (∑ c ∈ S_R, (4 / 3 : ℚ) / (5 : ℚ) ^ (φ c)) + (∑ c ∈ S_B, (4 / 3 : ℚ) / (5 : ℚ) ^ (φ c)) :=
        add_le_add (hprob_le rR S_R rfl) (hprob_le rB S_B rfl)
    _ = ∑ c ∈ S_R ∪ S_B, (4 / 3 : ℚ) / (5 : ℚ) ^ (φ c) := (Finset.sum_union hdisj).symm
    _ = ∑ b ∈ (S_R ∪ S_B).image φ, (4 / 3 : ℚ) / (5 : ℚ) ^ b :=
        (Finset.sum_image (f := fun b => (4 / 3 : ℚ) / (5 : ℚ) ^ b) (g := φ) hinj).symm
    _ ≤ ∑ b ∈ Finset.Icc 1 h5, (4 / 3 : ℚ) / (5 : ℚ) ^ b :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
          (fun _ _ _ => by positivity)
    _ = (4 / 3 : ℚ) * ∑ b ∈ Finset.Icc 1 h5, (1 : ℚ) / (5 : ℚ) ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ (4 / 3 : ℚ) * (1 / (((5 : ℚ) - 1) * (5 : ℚ) ^ (1 - 1))) :=
        mul_le_mul_of_nonneg_left (geom_sum_rat_le 5 (by decide) 1 h5 le_rfl) (by norm_num)
    _ = 1 / 3 := by norm_num

private lemma hitHeadMixed2_mem_iff (H : Fin 2 → ℕ) (S : Finset Row)
    (hS : DistinctOddModuliGtOne S) (c : Row) (hcS : c ∈ S) :
    (c.2 ∣ headMod2 H ∧ ∀ i : Fin 2, ¬ c.2 ∣ (headTuple2 i) ^ (H i)) ↔
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ H 0 ∧ 1 ≤ b ∧ b ≤ H 1 ∧ c.2 = 3 ^ a * 5 ^ b := by
  have hm : headMod2 H = 3 ^ (H 0) * 5 ^ (H 1) := by
    unfold headMod2 headTuple2; rw [Fin.prod_univ_two]; rfl
  constructor
  · rintro ⟨hdvd, hnot⟩
    rw [hm] at hdvd
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hcop : Nat.Coprime (3 ^ (H 0)) (5 ^ (H 1)) := Nat.Coprime.pow _ _ (by decide)
    have hfac := (Nat.factorization_le_iff_dvd hc0 (by positivity)).mpr hdvd
    set a := c.2.factorization 3
    set b := c.2.factorization 5
    have ha_le : a ≤ H 0 := by
      have := hfac 3
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5),
        add_zero] at this
      exact this
    have hb_le : b ≤ H 1 := by
      have := hfac 5
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same,
        zero_add] at this
      exact this
    have hceq : c.2 = 3 ^ a * 5 ^ b := by
      apply Nat.eq_of_factorization_eq hc0 (by positivity)
      intro p
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, (by norm_num : Nat.Prime 5).factorization_pow]
      by_cases hp3 : p = 3
      · subst hp3; simp [a]
      · by_cases hp5 : p = 5
        · subst hp5; simp [b]
        · have h0 : (3 ^ (H 0) * 5 ^ (H 1)).factorization p = 0 := by
            rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
              (by norm_num : Nat.Prime 3).factorization_pow, (by norm_num : Nat.Prime 5).factorization_pow,
              Finsupp.single_eq_of_ne hp3, Finsupp.single_eq_of_ne hp5, add_zero]
          have hle0 := hfac p; rw [h0] at hle0
          simp [Finsupp.single_eq_of_ne hp3, Finsupp.single_eq_of_ne hp5]; omega
    have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      apply hnot 1; simp only [headTuple2, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hceq, ha0, pow_zero, one_mul]; exact Nat.pow_dvd_pow 5 hb_le
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      apply hnot 0; simp only [headTuple2, Matrix.cons_val_zero]
      rw [hceq, hb0, pow_zero, mul_one]; exact Nat.pow_dvd_pow 3 ha_le
    exact ⟨a, b, ha1, ha_le, hb1, hb_le, hceq⟩
  · rintro ⟨a, b, ha1, ha_le, hb1, hb_le, hceq⟩
    refine ⟨?_, ?_⟩
    · rw [hm, hceq]; exact mul_dvd_mul (Nat.pow_dvd_pow 3 ha_le) (Nat.pow_dvd_pow 5 hb_le)
    · intro i; fin_cases i
      · simp only [headTuple2]; rw [hceq]
        intro hdvd
        have h5dvd : 5 ∣ 3 ^ (H 0) := dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) hdvd
        have : 5 ∣ 3 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5dvd
        exact absurd this (by decide)
      · simp only [headTuple2]; rw [hceq]
        intro hdvd
        have h3dvd : 3 ∣ 5 ^ (H 1) := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) hdvd
        have : 3 ∣ 5 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3dvd
        exact absurd this (by decide)

private lemma case01_hitHeadMixed2_le (S : Finset Row) (H : Fin 2 → ℕ)
    (hS : DistinctOddModuliGtOne S) (_hH : ValidHeadExponents2 H S)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (c3 : ℚ) (hc3_nn : 0 ≤ c3)
    (hcap3 : ∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ c3 / ((3 : ℚ) ^ a)) :
    (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S) ≤ c3 / 6 := by
  let S_mix : Finset Row := S.filter (fun c => c.2 ∣ headMod2 H ∧ ∀ i : Fin 2, ¬ c.2 ∣ (headTuple2 i) ^ (H i))
  have heq : (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S) =
      (crtFibreMeasure2 H S hne).prob (fun x => ∃ c ∈ S_mix, ActiveOnHead2 H S x c) := by
    refine finprob_prob_congr _ _ _ fun x => ?_
    unfold hitHeadMixed2; simp only [S_mix, Finset.mem_filter]; tauto
  rw [heq]
  let φ : Row → ℕ × ℕ := fun c => (c.2.factorization 3, c.2.factorization 5)
  have hmem : ∀ c ∈ S_mix, φ c ∈ Finset.Icc 1 (H 0) ×ˢ Finset.Icc 1 (H 1) ∧ c.2 = 3 ^ (φ c).1 * 5 ^ (φ c).2 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hmix⟩
    rcases (hitHeadMixed2_mem_iff H S hS c hcS).mp hmix with ⟨a, b, ha1, hale, hb1, hble, hceq⟩
    have hf3 : c.2.factorization 3 = a := by
      rw [hceq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero]
    have hf5 : c.2.factorization 5 = b := by
      rw [hceq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same, zero_add]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩⟩, ?_⟩
    dsimp only [φ]; rw [hf3, hf5]; exact hceq
  have hinj : Set.InjOn φ S_mix := by
    intro c1 hc1 c2 hc2 hfeq; by_contra hne'
    have h1 := (hmem c1 hc1).2; have h2 := (hmem c2 hc2).2
    exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne'
      (by rw [h1, h2, hfeq])
  have hterm : ∀ c ∈ S_mix,
      (crtFibreMeasure2 H S hne).prob (fun x => ActiveOnHead2 H S x c)
        ≤ (c3 / (3 : ℚ) ^ (φ c).1) * ((4 / 3 : ℚ) / (5 : ℚ) ^ (φ c).2) := by
    intro c hc
    have hab := Finset.mem_product.mp (hmem c hc).1
    have ha1 := (Finset.mem_Icc.mp hab.1).1; have hale := (Finset.mem_Icc.mp hab.1).2
    have hble := (Finset.mem_Icc.mp hab.2).2
    have hact_iff : ∀ x : HeadSpace2 H S, ActiveOnHead2 H S x c ↔
        ((((3 ^ (φ c).1 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1) ∧
         (((5 ^ (φ c).2 : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - c.1)) := by
      intro x; unfold ActiveOnHead2
      constructor
      · intro h; exact ⟨h 0, h 1⟩
      · rintro ⟨h0, h1⟩ i; fin_cases i; exact h0; exact h1
    rw [finprob_prob_congr _ _ _ hact_iff,
      crtFibreMeasure2_prod_prob H S hne
        (fun u => ((3 ^ (φ c).1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        (fun u => ((5 ^ (φ c).2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)]
    have h5cap := primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) (φ c).2 hble c.1
    have h43 : headCap 5 = 4 / 3 := by norm_num [headCap]
    rw [h43] at h5cap
    exact mul_le_mul (hcap3 (φ c).1 ha1 hale c.1) h5cap (finprob_prob_nonneg _ _) (by positivity)
  calc (crtFibreMeasure2 H S hne).prob (fun x => ∃ c ∈ S_mix, ActiveOnHead2 H S x c)
      ≤ ∑ c ∈ S_mix, (crtFibreMeasure2 H S hne).prob (fun x => ActiveOnHead2 H S x c) :=
        finprob_prob_exists_le_sum _ S_mix _
    _ ≤ ∑ c ∈ S_mix, (c3 / (3 : ℚ) ^ (φ c).1) * ((4 / 3 : ℚ) / (5 : ℚ) ^ (φ c).2) :=
        Finset.sum_le_sum hterm
    _ = ∑ ab ∈ S_mix.image φ, (c3 / (3 : ℚ) ^ ab.1) * ((4 / 3 : ℚ) / (5 : ℚ) ^ ab.2) :=
        (Finset.sum_image (f := fun ab : ℕ × ℕ => (c3 / (3 : ℚ) ^ ab.1) * ((4 / 3 : ℚ) / (5 : ℚ) ^ ab.2))
          (g := φ) hinj).symm
    _ ≤ ∑ ab ∈ Finset.Icc 1 (H 0) ×ˢ Finset.Icc 1 (H 1),
          (c3 / (3 : ℚ) ^ ab.1) * ((4 / 3 : ℚ) / (5 : ℚ) ^ ab.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun ab hab => by rcases Finset.mem_image.mp hab with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
          (fun _ _ _ => by positivity)
    _ = (c3 * ∑ a ∈ Finset.Icc 1 (H 0), (1 : ℚ) / (3 : ℚ) ^ a) *
          ((4 / 3 : ℚ) * ∑ b ∈ Finset.Icc 1 (H 1), (1 : ℚ) / (5 : ℚ) ^ b) := by
        rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ (c3 * (1 / (((3 : ℚ) - 1) * (3 : ℚ) ^ (1 - 1)))) *
          ((4 / 3 : ℚ) * (1 / (((5 : ℚ) - 1) * (5 : ℚ) ^ (1 - 1)))) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left (geom_sum_rat_le 3 (by decide) 1 (H 0) le_rfl) hc3_nn)
          (mul_le_mul_of_nonneg_left (geom_sum_rat_le 5 (by decide) 1 (H 1) le_rfl) (by norm_num))
          (by positivity) (by positivity)
    _ = c3 / 6 := by ring

private lemma case2_surv3_card_eq_M3 {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) :
    ((PrimeSurv 3 (H 0) S).card : ℚ) / ((3 : ℚ) ^ (H 0)) = mod9M3 D.s := by
  have hpart : PrimeSurv 3 (H 0) S =
      Finset.univ.biUnion (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hu; rcases D.rCell_exhaust u hu with ⟨i, hi⟩; exact ⟨i, hu, hi⟩
    · rintro ⟨_, hu, _⟩; exact hu
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)))
      (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro u hui huj
    have hi := (Finset.mem_filter.mp hui).2; have hj := (Finset.mem_filter.mp huj).2
    exact hij (D.rCell_inj (Fin.ext (hi.symm.trans hj)))
  have hcard : (PrimeSurv 3 (H 0) S).card =
      ∑ i : Fin 5, ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_biUnion hdisj
  rw [hcard, Nat.cast_sum, Finset.sum_div]
  unfold mod9M3
  exact Finset.sum_congr rfl fun i _ => (D.s_eq i).symm

private lemma case2_cell_prob3 {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) (i : Fin 5) :
    (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i).val) = mod9Q D.s i := by
  unfold FinProb.prob primeSurvProb mod9Q; dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
      u.1.val % 9 = (D.rCell i).val)).card =
      ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1; ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, hvu⟩ => hvu ▸ ⟨u.2, hu⟩, fun ⟨hv, hm⟩ => ⟨⟨v, hv⟩, hm, rfl⟩⟩
  rw [hcard_eq]
  have hM := case2_surv3_card_eq_M3 D
  have hpos3 : (0 : ℚ) < (3 : ℚ) ^ (H 0) := by positivity
  have hcard_pos : (0 : ℚ) < ((PrimeSurv 3 (H 0) S).card : ℚ) := by exact_mod_cast (hne 0).card_pos
  rw [← hM, D.s_eq i]
  field_simp [ne_of_gt hpos3, ne_of_gt hcard_pos]

private lemma case2_branch_prob3 {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) :
    (primeSurvProb 3 (H 0) S (hne 0)).prob
        (fun u => u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val)
        = mod9QR D.s ∧
    (primeSurvProb 3 (H 0) S (hne 0)).prob
        (fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val)
        = mod9QB D.s := by
  have hne_cell : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  have hadd_disj : ∀ (P Q : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} → Prop)
      [DecidablePred P] [DecidablePred Q], (∀ u, ¬ (P u ∧ Q u)) →
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => P u ∨ Q u) =
        (primeSurvProb 3 (H 0) S (hne 0)).prob P + (primeSurvProb 3 (H 0) S (hne 0)).prob Q := by
    intro P Q _ _ hdisj
    unfold FinProb.prob
    rw [← Finset.sum_union]
    · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    · rw [Finset.disjoint_left]; intro u hP hQ
      exact hdisj u ⟨(Finset.mem_filter.mp hP).2, (Finset.mem_filter.mp hQ).2⟩
  constructor
  · rw [hadd_disj _ _ (fun u ⟨h0, h12⟩ => by
        rcases h12 with h1 | h2
        · exact hne_cell 0 1 (by decide) (h0.symm.trans h1)
        · exact hne_cell 0 2 (by decide) (h0.symm.trans h2)),
      hadd_disj _ _ (fun u ⟨h1, h2⟩ => hne_cell 1 2 (by decide) (h1.symm.trans h2)),
      case2_cell_prob3 D 0, case2_cell_prob3 D 1, case2_cell_prob3 D 2]
    unfold mod9QR mod9SR mod9Q; ring
  · rw [hadd_disj _ _ (fun u ⟨h3, h4⟩ => hne_cell 3 4 (by decide) (h3.symm.trans h4)),
      case2_cell_prob3 D 3, case2_cell_prob3 D 4]
    unfold mod9QB mod9SB mod9Q; ring

private lemma case2_prob_Gbr_eq {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) :
    (crtFibreMeasure2 H S hne).prob D.Gbr = branchMass35 D.s D.v5R D.v5B := by
  have hne_cell : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  let ER : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} → Prop :=
    fun u => u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val
  let EB : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} → Prop :=
    fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val
  let BR5 : {v : Fin ((headTuple2 1) ^ (H 1)) // v ∈ PrimeSurv (headTuple2 1) (H 1) S} → Prop :=
    fun v => ¬ branchRemovalEvent5 (H 1) S D.rR v
  let BB5 : {v : Fin ((headTuple2 1) ^ (H 1)) // v ∈ PrimeSurv (headTuple2 1) (H 1) S} → Prop :=
    fun v => ¬ branchRemovalEvent5 (H 1) S D.rB v
  let : DecidablePred BR5 := fun v => @instDecidableNot _ (instDecidableBranchRemovalEvent5 (H 1) S D.rR v)
  let : DecidablePred BB5 := fun v => @instDecidableNot _ (instDecidableBranchRemovalEvent5 (H 1) S D.rB v)
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : HeadSpace2 H S => ER (x 0) ∧ BR5 (x 1)))
      (Finset.univ.filter (fun x : HeadSpace2 H S => EB (x 0) ∧ BB5 (x 1))) := by
    rw [Finset.disjoint_left]; intro x hxR hxB
    have hR := (Finset.mem_filter.mp hxR).2.1
    have hB := (Finset.mem_filter.mp hxB).2.1
    rcases hR with h0 | h1 | h2 <;> rcases hB with h3 | h4
    · exact hne_cell 0 3 (by decide) (h0.symm.trans h3)
    · exact hne_cell 0 4 (by decide) (h0.symm.trans h4)
    · exact hne_cell 1 3 (by decide) (h1.symm.trans h3)
    · exact hne_cell 1 4 (by decide) (h1.symm.trans h4)
    · exact hne_cell 2 3 (by decide) (h2.symm.trans h3)
    · exact hne_cell 2 4 (by decide) (h2.symm.trans h4)
  have hsplit : (crtFibreMeasure2 H S hne).prob D.Gbr =
      (crtFibreMeasure2 H S hne).prob (fun x => ER (x 0) ∧ BR5 (x 1)) +
      (crtFibreMeasure2 H S hne).prob (fun x => EB (x 0) ∧ BB5 (x 1)) := by
    rw [finprob_prob_congr _ D.Gbr (fun x => (ER (x 0) ∧ BR5 (x 1)) ∨ (EB (x 0) ∧ BB5 (x 1))) (fun _ => Iff.rfl)]
    unfold FinProb.prob
    rw [← Finset.sum_union hdisj]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hER : (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob ER = mod9QR D.s :=
    (case2_branch_prob3 D).1
  have hEB : (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob EB = mod9QB D.s :=
    (case2_branch_prob3 D).2
  have hBR5 : (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob BR5 = 1 - D.v5R := by
    rw [D.v5R_eq]; exact finprob_prob_compl (primeSurvProb 5 (H 1) S (hne 1)) (branchRemovalEvent5 (H 1) S D.rR)
  have hBB5 : (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob BB5 = 1 - D.v5B := by
    rw [D.v5B_eq]; exact finprob_prob_compl (primeSurvProb 5 (H 1) S (hne 1)) (branchRemovalEvent5 (H 1) S D.rB)
  rw [hsplit, crtFibreMeasure2_prod_prob H S hne ER BR5, crtFibreMeasure2_prod_prob H S hne EB BB5,
    hER, hEB, hBR5, hBB5]
  rfl

private lemma case2_cyl3_bounds {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) (_hH0 : 2 ≤ H 0) :
    (∀ r : ℤ, (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
      ≤ max5 (mod9Q D.s)) ∧
    (∀ a : ℕ, 3 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ (1 / mod9M3 D.s) / ((3 : ℚ) ^ a)) := by
  constructor
  · intro r
    by_cases hex : ∃ i : Fin 5, ((9 : ℤ) ∣ ((D.rCell i).val : ℤ) - r)
    · rcases hex with ⟨i0, hi0⟩
      have hsub : ∀ u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S},
          (((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) → u.1.val % 9 = (D.rCell i0).val := by
        intro u hu
        have hu9 : (9 : ℤ) ∣ (u.1.val : ℤ) - r := by exact_mod_cast hu
        have hlt : (D.rCell i0).val < 9 := (D.rCell i0).isLt
        omega
      calc (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
          ≤ (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i0).val) :=
            finprob_prob_mono _ _ _ hsub
        _ = mod9Q D.s i0 := case2_cell_prob3 D i0
        _ ≤ max5 (mod9Q D.s) := by
            unfold max5; fin_cases i0
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · have hz : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) = 0 := by
        unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
        exfalso
        have hu9 : (9 : ℤ) ∣ (u.1.val : ℤ) - r := by exact_mod_cast (Finset.mem_filter.mp hu).2
        rcases D.rCell_exhaust u.1 u.2 with ⟨i, hi⟩
        exact hex ⟨i, by omega⟩
      rw [hz]
      have hq := mod9_q_bounds D.s D.s_valid
      have hM := mod9_basic_bounds D.s D.s_valid
      have hpos : (0 : ℚ) < (1 / mod9M3 D.s) / 27 := by
        have : 0 < mod9M3 D.s := by linarith [hM.2.1]
        positivity
      linarith [hq.2.2.1]
  · intro a ha3 hah r
    have hfilt_le : (Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
        ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ 3 ^ (H 0 - a) := by
      rw [← card_fin_inClass_prime_pow 3 (H 0) a (by decide) hah r,
        ← Finset.card_image_of_injective _ Subtype.val_injective]
      refine Finset.card_le_card fun v hv => ?_
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
    unfold FinProb.prob primeSurvProb; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
    have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
        ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (3 : ℚ) ^ (H 0 - a) := by exact_mod_cast hfilt_le
    have hM := case2_surv3_card_eq_M3 D
    have hpos3 : (0 : ℚ) < (3 : ℚ) ^ (H 0) := by positivity
    have hcard_pos : (0 : ℚ) < ((PrimeSurv 3 (H 0) S).card : ℚ) := by exact_mod_cast (hne 0).card_pos
    have hpow : (3 : ℚ) ^ (H 0 - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ (H 0) := by rw [← pow_add, Nat.sub_add_cancel hah]
    calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv 3 (H 0) S).card : ℚ))
        ≤ (3 : ℚ) ^ (H 0 - a) / ((PrimeSurv 3 (H 0) S).card : ℚ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hfiltQ (by positivity)
      _ = (1 / mod9M3 D.s) / ((3 : ℚ) ^ a) := by
          rw [← hM]
          have h3a : (3 : ℚ) ^ a ≠ 0 := by positivity
          field_simp [ne_of_gt hpos3, ne_of_gt hcard_pos, h3a]
          linarith

private lemma case2_hitHeadMixed2_le (S : Finset Row) (H : Fin 2 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hH : ValidHeadExponents2 H S)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (D : ConcreteCase2Data35 H S hne) :
    (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S) ≤ case2HeadBound35 D.s D.v5R D.v5B := by
  let S_ge2 : Finset Row := S.filter (fun c =>
    c.2 ∣ headMod2 H ∧ (∀ i : Fin 2, ¬ c.2 ∣ (headTuple2 i) ^ (H i)) ∧ 2 ≤ c.2.factorization 3)
  have hsub : ∀ x : HeadSpace2 H S, hitHeadMixed2 H S x →
      ¬ D.Gbr x ∨ (∃ c ∈ S_ge2, ActiveOnHead2 H S x c) := by
    intro x hhit
    by_cases hG : D.Gbr x
    · right
      rcases hhit with ⟨c, hcS, hdvd, hnot, hact⟩
      rcases (hitHeadMixed2_mem_iff H S hS c hcS).mp ⟨hdvd, hnot⟩ with ⟨a, b, ha1, hale, hb1, hble, hceq⟩
      have hf3 : c.2.factorization 3 = a := by
        rw [hceq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
          (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero]
      have hf5 : c.2.factorization 5 = b := by
        rw [hceq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
          (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same, zero_add]
      by_cases ha2 : 2 ≤ a
      · exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hdvd, hnot, by omega⟩, hact⟩
      · exfalso
        have ha_eq1 : a = 1 := by omega
        have hc35 : c.2 ∣ 3 * 5 ^ (H 1) := by
          rw [hceq, ha_eq1, pow_one]; exact Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 5 hble)
        have h3dvd : 3 ∣ c.2 := by rw [hceq, ha_eq1, pow_one]; exact dvd_mul_right 3 _
        have h5dvd : 5 ∣ c.2 := by rw [hceq]; exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
        have hact0 : (3 : ℤ) ∣ ((x 0).1.val : ℤ) - c.1 := by
          have := hact 0; simp only [headTuple2, Matrix.cons_val_zero, hf3, ha_eq1, pow_one] at this; exact this
        have hact1 : (((5 ^ (c.2.factorization 5)) : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - c.1 := hact 1
        unfold ConcreteCase2Data35.Gbr concreteGbr35 at hG
        rcases hG with ⟨hRcells, hnoR⟩ | ⟨hBcells, hnoB⟩
        · apply hnoR
          have hmod3 : (x 0).1.val % 3 = D.rR := by
            rcases hRcells with h0 | h1 | h2
            · have := D.rCell_branch 0; simp only [show (0 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
            · have := D.rCell_branch 1; simp only [show (1 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
            · have := D.rCell_branch 2; simp only [show (2 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
          exact ⟨c, hcS, hc35, h3dvd, h5dvd, by omega, hact1⟩
        · apply hnoB
          have hmod3 : (x 0).1.val % 3 = D.rB := by
            rcases hBcells with h3 | h4
            · have := D.rCell_branch 3; simp only [show ¬ (3 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
            · have := D.rCell_branch 4; simp only [show ¬ (4 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
          exact ⟨c, hcS, hc35, h3dvd, h5dvd, by omega, hact1⟩
    · exact Or.inl hG
  have h1 : (crtFibreMeasure2 H S hne).prob (fun x => ¬ D.Gbr x) =
      mod9QR D.s * D.v5R + mod9QB D.s * D.v5B := by
    rw [finprob_prob_compl, case2_prob_Gbr_eq D]
    have hsum1 := (mod9_q_bounds D.s D.s_valid).1
    unfold branchMass35; linarith
  let φ : Row → ℕ × ℕ := fun c => (c.2.factorization 3, c.2.factorization 5)
  have hmem : ∀ c ∈ S_ge2, φ c ∈ Finset.Icc 2 (H 0) ×ˢ Finset.Icc 1 (H 1) ∧ c.2 = 3 ^ (φ c).1 * 5 ^ (φ c).2 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd, hnot, hge2⟩
    rcases (hitHeadMixed2_mem_iff H S hS c hcS).mp ⟨hdvd, hnot⟩ with ⟨a, b, _, hale, hb1, hble, hceq⟩
    have hf3 : c.2.factorization 3 = a := by
      rw [hceq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero]
    have hf5 : c.2.factorization 5 = b := by
      rw [hceq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same, zero_add]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩⟩, ?_⟩
    dsimp only [φ]; rw [hf3, hf5]; exact hceq
  have hinj : Set.InjOn φ S_ge2 := by
    intro c1 hc1 c2 hc2 hfeq; by_contra hne'
    exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne'
      (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, hfeq])
  let w3 : ℕ → ℚ := fun a => if a = 2 then max5 (mod9Q D.s) else (1 / mod9M3 D.s) / (3 : ℚ) ^ a
  have hw3_nn : ∀ a, 0 ≤ w3 a := by
    intro a; dsimp only [w3]
    have hM := mod9_basic_bounds D.s D.s_valid
    have hMpos : 0 < mod9M3 D.s := by linarith [hM.2.1]
    split_ifs
    · have hq := mod9_q_bounds D.s D.s_valid; linarith [hq.2.2.1, show (0 : ℚ) < (1 / mod9M3 D.s) / 27 by positivity]
    · positivity
  have hterm : ∀ c ∈ S_ge2,
      (crtFibreMeasure2 H S hne).prob (fun x => ActiveOnHead2 H S x c)
        ≤ w3 (φ c).1 * ((4 / 3 : ℚ) / (5 : ℚ) ^ (φ c).2) := by
    intro c hc
    have hab := Finset.mem_product.mp (hmem c hc).1
    have ha2 := (Finset.mem_Icc.mp hab.1).1; have hale := (Finset.mem_Icc.mp hab.1).2
    have hble := (Finset.mem_Icc.mp hab.2).2
    have hact_iff : ∀ x : HeadSpace2 H S, ActiveOnHead2 H S x c ↔
        ((((3 ^ (φ c).1 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1) ∧
         (((5 ^ (φ c).2 : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - c.1)) := by
      intro x; unfold ActiveOnHead2
      exact ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => by fin_cases i; exact h0; exact h1⟩
    rw [finprob_prob_congr _ _ _ hact_iff,
      crtFibreMeasure2_prod_prob H S hne
        (fun u => ((3 ^ (φ c).1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        (fun u => ((5 ^ (φ c).2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)]
    have h5cap : (primeSurvProb 5 (H 1) S (hne 1)).prob (fun u => ((5 ^ (φ c).2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        ≤ (4 / 3 : ℚ) / (5 : ℚ) ^ (φ c).2 := by
      have h := primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) (φ c).2 hble c.1
      have h43 : headCap 5 = 4 / 3 := by norm_num [headCap]
      rw [h43] at h; exact h
    have h3cap : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ (φ c).1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        ≤ w3 (φ c).1 := by
      have hc3 := case2_cyl3_bounds D hH.1
      dsimp only [w3]
      by_cases h2 : (φ c).1 = 2
      · simp only [h2, ↓reduceIte]; exact hc3.1 c.1
      · simp only [h2, ↓reduceIte]; exact hc3.2 (φ c).1 (by omega) hale c.1
    exact mul_le_mul h3cap h5cap (finprob_prob_nonneg _ _) (hw3_nn _)
  have hw3_sum : ∑ a ∈ Finset.Icc 2 (H 0), w3 a ≤ max5 (mod9Q D.s) + mod9A3 D.s := by
    have hsplit : Finset.Icc 2 (H 0) = insert 2 (Finset.Icc 3 (H 0)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hH.1; omega
    have hnm : 2 ∉ Finset.Icc 3 (H 0) := by simp
    rw [hsplit, Finset.sum_insert hnm]
    have h2eq : w3 2 = max5 (mod9Q D.s) := by simp [w3]
    rw [h2eq]
    refine add_le_add le_rfl ?_
    have hge3 : ∑ a ∈ Finset.Icc 3 (H 0), w3 a =
        (1 / mod9M3 D.s) * ∑ a ∈ Finset.Icc 3 (H 0), (1 : ℚ) / (3 : ℚ) ^ a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha3 : 3 ≤ a := (Finset.mem_Icc.mp ha).1
      dsimp only [w3]; simp only [show a ≠ 2 by omega, ↓reduceIte]; ring
    rw [hge3]
    have hMpos : 0 < mod9M3 D.s := by linarith [(mod9_basic_bounds D.s D.s_valid).2.1]
    calc (1 / mod9M3 D.s) * ∑ a ∈ Finset.Icc 3 (H 0), (1 : ℚ) / (3 : ℚ) ^ a
        ≤ (1 / mod9M3 D.s) * (1 / (((3 : ℚ) - 1) * (3 : ℚ) ^ (3 - 1))) :=
          mul_le_mul_of_nonneg_left (geom_sum_rat_le 3 (by decide) 3 (H 0) (by decide)) (by positivity)
      _ = mod9A3 D.s := by unfold mod9A3; ring
  have h2 : (crtFibreMeasure2 H S hne).prob (fun x => ∃ c ∈ S_ge2, ActiveOnHead2 H S x c)
      ≤ (1 / 3 : ℚ) * (max5 (mod9Q D.s) + mod9A3 D.s) := by
    calc _ ≤ ∑ c ∈ S_ge2, (crtFibreMeasure2 H S hne).prob (fun x => ActiveOnHead2 H S x c) :=
            finprob_prob_exists_le_sum _ S_ge2 _
      _ ≤ ∑ c ∈ S_ge2, w3 (φ c).1 * ((4 / 3 : ℚ) / (5 : ℚ) ^ (φ c).2) := Finset.sum_le_sum hterm
      _ = ∑ ab ∈ S_ge2.image φ, w3 ab.1 * ((4 / 3 : ℚ) / (5 : ℚ) ^ ab.2) :=
          (Finset.sum_image (f := fun ab : ℕ × ℕ => w3 ab.1 * ((4 / 3 : ℚ) / (5 : ℚ) ^ ab.2))
            (g := φ) hinj).symm
      _ ≤ ∑ ab ∈ Finset.Icc 2 (H 0) ×ˢ Finset.Icc 1 (H 1), w3 ab.1 * ((4 / 3 : ℚ) / (5 : ℚ) ^ ab.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun ab hab => by rcases Finset.mem_image.mp hab with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
            (fun ab _ _ => mul_nonneg (hw3_nn ab.1) (by positivity))
      _ = (∑ a ∈ Finset.Icc 2 (H 0), w3 a) * ((4 / 3 : ℚ) * ∑ b ∈ Finset.Icc 1 (H 1), (1 : ℚ) / (5 : ℚ) ^ b) := by
          rw [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ (max5 (mod9Q D.s) + mod9A3 D.s) * ((4 / 3 : ℚ) * (1 / (((5 : ℚ) - 1) * (5 : ℚ) ^ (1 - 1)))) := by
          refine mul_le_mul hw3_sum
            (mul_le_mul_of_nonneg_left (geom_sum_rat_le 5 (by decide) 1 (H 1) le_rfl) (by norm_num))
            (by positivity) ?_
          exact le_trans (Finset.sum_nonneg fun a _ => hw3_nn a) hw3_sum
      _ = (1 / 3 : ℚ) * (max5 (mod9Q D.s) + mod9A3 D.s) := by ring
  calc (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
      ≤ (crtFibreMeasure2 H S hne).prob (fun x => ¬ D.Gbr x ∨ (∃ c ∈ S_ge2, ActiveOnHead2 H S x c)) :=
        finprob_prob_mono _ _ _ hsub
    _ ≤ (crtFibreMeasure2 H S hne).prob (fun x => ¬ D.Gbr x) +
          (crtFibreMeasure2 H S hne).prob (fun x => ∃ c ∈ S_ge2, ActiveOnHead2 H S x c) :=
        finprob_prob_union_le _ _ _
    _ ≤ case2HeadBound35 D.s D.v5R D.v5B := by unfold case2HeadBound35; linarith

private theorem clause1_concrete_head35_extraction : ConcreteHead35ExtractionProp := by
  intro S H hS hH
  have hne5 : (PrimeSurv 5 (H 1) S).Nonempty := by
    have hlow := primeSurv_card_lower_bound S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩
    have hpos : 0 < (PrimeSurv 5 (H 1) S).card := by
      have : 0 < 5 ^ (H 1) := by positivity
      omega
    exact Finset.card_pos.mp hpos
  by_cases h3 : ∃ r3 : ℤ, (r3, 3) ∈ S
  · rcases h3 with ⟨r3, hr3⟩
    by_cases h9eff : ∃ r9 : ℤ, (r9, 9) ∈ S ∧ ¬ ((3 : ℤ) ∣ r9 - r3)
    · -- Case 2: effective 3, 9 ∈ S
      rcases h9eff with ⟨r9, hr9, hne3⟩
      rcases primeSurv3_case2_cells S hS (H 0) hH.1 r3 r9 hr3 hr9 hne3 with
        ⟨rCell, rR, rB, hinj, hrR, hrB, hrne, hbr, hmiss, hexh⟩
      let s : Fin 5 → ℚ := fun i =>
        (((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (rCell i).val)).card : ℚ) / ((3 : ℚ) ^ (H 0))
      have hs_valid : Mod9CellWeights s := mod9_cell_weights_from_S S hS (H 0) hH.1 rCell hinj hmiss
      have hne3' : (PrimeSurv 3 (H 0) S).Nonempty := by
        have hM3_pos : (0 : ℚ) < mod9M3 s := by linarith [(mod9_basic_bounds s hs_valid).2.1]
        by_contra hemp
        have h0 : PrimeSurv 3 (H 0) S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hs0 : ∀ i, s i = 0 := fun i => by simp [s, h0]
        have hM0 : mod9M3 s = 0 := by unfold mod9M3; simp [hs0]
        linarith
      let hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty := fun i =>
        match i with | ⟨0, _⟩ => hne3' | ⟨1, _⟩ => hne5
      let v5R := (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent5 (H 1) S rR)
      let v5B := (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent5 (H 1) S rB)
      have hv5_valid : 0 ≤ v5R ∧ 0 ≤ v5B ∧ v5R + v5B ≤ 1 / 3 :=
        ⟨finprob_prob_nonneg _ _, finprob_prob_nonneg _ _,
         branchRemovalEvent5_prob_sum_le S hS (H 1) (hne 1) rR rB hrR hrB hrne⟩
      have hlive_sub : ∀ x : HeadSpace2 H S, liveHeadFibre2 H S x → concreteGbr35 H S rCell rR rB x := by
        intro x hlive
        rcases hexh (x 0).1 (x 0).2 with ⟨i0, hi0⟩
        have hno_br : ∀ rBr : ℕ, (x 0).1.val % 3 = rBr → ¬ branchRemovalEvent5 (H 1) S rBr (x 1) := by
          intro rBr hmod3 ⟨c, hcS, hc35, hd3, hd5, hrBr, h5u⟩
          apply hlive
          refine ⟨c, hcS, ?_, ?_, ?_⟩
          · have hm : headMod2 H = 3 ^ (H 0) * 5 ^ (H 1) := by
              unfold headMod2 headTuple2; rw [Fin.prod_univ_two]; rfl
            rw [hm]
            have h3_le : 3 ∣ 3 ^ (H 0) := by
              rw [show (3 : ℕ) = 3 ^ 1 by norm_num]; exact Nat.pow_dvd_pow 3 (by have := hH.1; omega)
            exact dvd_trans hc35 (Nat.mul_dvd_mul_right h3_le _)
          · intro i; fin_cases i
            · simp only [headTuple2]; intro hd
              have : 5 ∣ 3 := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans hd5 hd)
              exact absurd this (by decide)
            · simp only [headTuple2]; intro hd
              have : 3 ∣ 5 := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans hd3 hd)
              exact absurd this (by decide)
          · intro i; fin_cases i
            · change (((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1)
              have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
              have hfac3 : c.2.factorization 3 = 1 := by
                have hpos : 0 < c.2.factorization 3 := (by norm_num : Nat.Prime 3).factorization_pos_of_dvd hc0 hd3
                have hle : c.2.factorization 3 ≤ 1 := by
                  have hle' := (Nat.factorization_le_iff_dvd hc0 (by positivity)).mpr hc35 3
                  rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
                    (by norm_num : Nat.Prime 3).factorization, Finsupp.single_eq_same,
                    (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5),
                    add_zero] at hle'
                  exact hle'
                omega
              rw [hfac3, pow_one]; omega
            · exact h5u
        unfold concreteGbr35
        fin_cases i0
        · change (x 0).1.val % 9 = (rCell 0).val at hi0
          left; refine ⟨Or.inl hi0, hno_br rR ?_⟩
          have := hbr 0; simp only [show (0 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
        · change (x 0).1.val % 9 = (rCell 1).val at hi0
          left; refine ⟨Or.inr (Or.inl hi0), hno_br rR ?_⟩
          have := hbr 1; simp only [show (1 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
        · change (x 0).1.val % 9 = (rCell 2).val at hi0
          left; refine ⟨Or.inr (Or.inr hi0), hno_br rR ?_⟩
          have := hbr 2; simp only [show (2 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
        · change (x 0).1.val % 9 = (rCell 3).val at hi0
          right; refine ⟨Or.inl hi0, hno_br rB ?_⟩
          have := hbr 3; simp only [show ¬ (3 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
        · change (x 0).1.val % 9 = (rCell 4).val at hi0
          right; refine ⟨Or.inr hi0, hno_br rB ?_⟩
          have := hbr 4; simp only [show ¬ (4 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
      let D : ConcreteCase2Data35 H S hne :=
        { rCell := rCell, rR := rR, rB := rB, rCell_inj := hinj, rR_lt3 := hrR, rB_lt3 := hrB,
          rR_ne_rB := hrne, rCell_branch := hbr, rCell_exhaust := hexh,
          s := s, v5R := v5R, v5B := v5B, s_eq := fun _ => rfl, v5R_eq := rfl, v5B_eq := rfl,
          s_valid := hs_valid, v5_valid := hv5_valid, live_sub_Gbr := hlive_sub }
      exact ⟨hne, Or.inr (Or.inr ⟨⟨r3, r9, hr3, hr9, hne3⟩, D,
        case2_hitHeadMixed2_le S H hS hH hne D, case2_prob_Gbr_eq D⟩)⟩
    · -- Case 1: 3 ∈ S, no effective 9
      push Not at h9eff
      rcases primeSurv3_case1_props S hS (H 0) hH.1 r3 hr3 h9eff with ⟨hne3', hcap3⟩
      let hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty := fun i =>
        match i with | ⟨0, _⟩ => hne3' | ⟨1, _⟩ => hne5
      have hhit := case01_hitHeadMixed2_le S H hS hH hne (18 / 11) (by norm_num) hcap3
      have h311 : (18 / 11 : ℚ) / 6 = 3 / 11 := by norm_num
      rw [h311] at hhit
      exact ⟨hne, Or.inr (Or.inl ⟨⟨r3, hr3, h9eff⟩, hcap3, hhit⟩)⟩
  · -- Case 0: 3 ∉ S
    rcases primeSurv3_case0_props S hS (H 0) hH.1 h3 with ⟨hne3', hcap3⟩
    let hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty := fun i =>
      match i with | ⟨0, _⟩ => hne3' | ⟨1, _⟩ => hne5
    have hhit := case01_hitHeadMixed2_le S H hS hH hne (6 / 5) (by norm_num) hcap3
    have h15 : (6 / 5 : ℚ) / 6 = 1 / 5 := by norm_num
    rw [h15] at hhit
    exact ⟨hne, Or.inl ⟨h3, hcap3, hhit⟩⟩

-- ============================================================================
-- Section C: Clause 3 (`Secant35ConvexityInterpolationAndExactProps`) &
--            Clauses 4a, 4b, 4d
-- ============================================================================

private lemma telescoping_pow_sum (p : ℕ) (cp : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ Finset.Ico 1 n, (cp / (p : ℚ) ^ x - cp / (p : ℚ) ^ (x + 1)) = cp / (p : ℚ) - cp / (p : ℚ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsp : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]; ring

private lemma primeLevelWt5_sum (B5_M : ℕ) (hB : 1 ≤ B5_M) (t5 : ℚ) :
    ∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M t5 lv5 = t5 := by
  have hsplit : Finset.range (B5_M + 1) = insert 0 (Finset.Icc 1 B5_M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : primeLevelWt5 B5_M t5 0 = t5 - headCap 5 / 5 := by simp [primeLevelWt5]
  rw [h0]
  have htail : ∑ lv5 ∈ Finset.Icc 1 B5_M, primeLevelWt5 B5_M t5 lv5 = headCap 5 / 5 := by
    have hsplit2 : Finset.Icc 1 B5_M = insert B5_M (Finset.Ico 1 B5_M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnm : B5_M ∉ Finset.Ico 1 B5_M := by simp
    rw [hsplit2, Finset.sum_insert hnm]
    have hB_wt : primeLevelWt5 B5_M t5 B5_M = headCap 5 / (5 : ℚ) ^ B5_M := by
      unfold primeLevelWt5; simp [show B5_M ≠ 0 by omega]
    rw [hB_wt]
    have hico : ∑ lv5 ∈ Finset.Ico 1 B5_M, primeLevelWt5 B5_M t5 lv5 =
        headCap 5 / 5 - headCap 5 / (5 : ℚ) ^ B5_M := by
      have hterm : ∀ lv5 ∈ Finset.Ico 1 B5_M,
          primeLevelWt5 B5_M t5 lv5 = headCap 5 / (5 : ℚ) ^ lv5 - headCap 5 / (5 : ℚ) ^ (lv5 + 1) := by
        intro lv5 hlv
        have h1 := (Finset.mem_Ico.mp hlv).1; have hlt := (Finset.mem_Ico.mp hlv).2
        unfold primeLevelWt5
        simp only [show lv5 ≠ 0 by omega, h1, hlt, and_self, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hterm]
      exact telescoping_pow_sum 5 (headCap 5) B5_M hB
    linarith
  linarith

private lemma primeLevelWt5_nonneg (B5_M : ℕ) (_hB : 1 ≤ B5_M) {t5 : ℚ} (ht5 : 4 / 15 ≤ t5) (lv5 : ℕ) :
    0 ≤ primeLevelWt5 B5_M t5 lv5 := by
  unfold primeLevelWt5 headCap
  split_ifs with h0 h1 h2
  · norm_num; linarith
  · have hpow : (5 : ℚ) ^ lv5 ≤ (5 : ℚ) ^ (lv5 + 1) := by
      rw [pow_succ]
      have : (0 : ℚ) ≤ (5 : ℚ) ^ lv5 := by positivity
      linarith
    have hsub : 0 ≤ 1 / (5 : ℚ) ^ lv5 - 1 / (5 : ℚ) ^ (lv5 + 1) := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) hpow
    exact mul_nonneg (by norm_num) hsub
  · positivity
  · exact le_refl 0

private lemma prime5HighAtom_sum (B : ℕ) (hB : 1 ≤ B) :
    ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 = 4 / 15 := by
  have hterm : ∀ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 = primeLevelWt5 B (4 / 15) b5 := by
    intro b5 hb5
    have h1 := (Finset.mem_Icc.mp hb5).1
    unfold prime5HighAtom primeLevelWt5 headCap
    simp only [show b5 ≠ 0 by omega, h1, hB, and_true, ↓reduceIte]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl hterm]
  have htot := primeLevelWt5_sum B hB (4 / 15)
  have hsplit : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at htot
  have h0 : primeLevelWt5 B (4 / 15) 0 = 0 := by unfold primeLevelWt5 headCap; norm_num
  linarith

private lemma prime5HighAtom_nonneg (B b5 : ℕ) : 0 ≤ prime5HighAtom B b5 := by
  unfold prime5HighAtom
  split_ifs with h1 h2
  · have hpow : (5 : ℚ) ^ b5 ≤ (5 : ℚ) ^ (b5 + 1) := by
      rw [pow_succ]
      have : (0 : ℚ) ≤ (5 : ℚ) ^ b5 := by positivity
      linarith
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hpow))
  · positivity
  · exact le_refl 0

private lemma secSlope_nonneg {A0 : ℚ} {lv3 : ℕ} (t : ℚ) (hA0 : 0 < A0) (hlv : 1 ≤ lv3) :
    0 ≤ secSlope A0 lv3 t := by
  unfold secSlope
  have hM : 0 < (lv3 : ℚ) * A0 := mul_pos (by exact_mod_cast (by omega : 0 < lv3)) hA0
  exact div_nonneg (sub_nonneg.mpr (hinge_mono (by linarith))) (le_of_lt hM)

private lemma secSlope_one_le_two {A0 : ℚ} (t : ℚ) (hA0 : 0 < A0) :
    secSlope A0 1 t ≤ secSlope A0 2 t := by
  unfold secSlope hinge
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [div_le_div_iff₀ hA0 (by linarith)]
  rcases le_total 0 (A0 - t) with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · rcases le_total 0 (A0 + A0 - t) with h2 | h2
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left h1, max_eq_left h2]
      have h3 : 0 ≤ max 0 (A0 + 2 * A0 - t) := le_max_left 0 _
      nlinarith

private lemma secSlope_le_zero {A0 : ℚ} {lv3 : ℕ} {t : ℚ} (hA0 : 1 ≤ A0) (hlv : 1 ≤ lv3) (ht : t ≤ 0) :
    secSlope A0 lv3 t = 1 := by
  unfold secSlope hinge
  dsimp only
  have hM : 0 < (lv3 : ℚ) * A0 := mul_pos (by exact_mod_cast (by omega : 0 < lv3)) (by linarith)
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  have hnum : A0 + (lv3 : ℚ) * A0 - t - (A0 - t) = (lv3 : ℚ) * A0 := by ring
  rw [hnum, div_self (ne_of_gt hM)]

private lemma secSlope_unit_interval_affine (n lv3 k : ℕ) {r : ℚ}
    (hn : 1 ≤ n) (hlv : 1 ≤ lv3) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    secSlope (n : ℚ) lv3 ((k : ℚ) + r) =
      (1 - r) * secSlope (n : ℚ) lv3 (k : ℚ) + r * secSlope (n : ℚ) lv3 ((k + 1 : ℕ) : ℚ) := by
  unfold secSlope
  dsimp only
  have h1 := hinge_unit_interval_affine (n + lv3 * n) k hr0 hr1
  have h2 := hinge_unit_interval_affine n k hr0 hr1
  have hcast : ((n + lv3 * n : ℕ) : ℚ) = (n : ℚ) + (lv3 : ℚ) * (n : ℚ) := by push_cast; ring
  rw [hcast] at h1
  rw [h1, h2]
  have hM : (lv3 : ℚ) * (n : ℚ) ≠ 0 := by
    have : 0 < (lv3 : ℚ) * (n : ℚ) := mul_pos (by exact_mod_cast (by omega : 0 < lv3)) (by exact_mod_cast (by omega : 0 < n))
    exact ne_of_gt this
  field_simp [hM]; ring

private lemma cellPhiFin_mass (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (hA : 3 ≤ A) (_m : ℚ) :
    let M3 := mod9M3 s
    let q_br := s_br / M3
    let q_max := max5 s / M3
    let c3 := 1 / M3
    (q_br - q_max) + (q_max - c3 / 27) +
      (∑ a ∈ Finset.Ico 3 A, (c3 / (3 : ℚ) ^ a - c3 / (3 : ℚ) ^ (a + 1))) +
      c3 / (3 : ℚ) ^ A = q_br := by
  dsimp only
  have hico : ∑ a ∈ Finset.Ico 3 A, ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1))
      = (1 / mod9M3 s) / 27 - (1 / mod9M3 s) / (3 : ℚ) ^ A := by
    induction A, hA using Nat.le_induction with
    | base => simp; norm_num
    | succ n hn ih =>
      have hsp : Finset.Ico 3 (n + 1) = insert n (Finset.Ico 3 n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ih]; ring
  rw [hico]; ring

private lemma cellPhiFin_ge_mass_hinge (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (hA : 3 ≤ A)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) {m : ℚ} (hm : 0 ≤ m) (t : ℚ) :
    (s_br / mod9M3 s) * hinge (m - t) ≤ cellPhiFin s s_br A m t := by
  have hb := mod9_basic_bounds s hs
  have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
  have h1 : 0 ≤ s_br / mod9M3 s - max5 s / mod9M3 s :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right hbr (le_of_lt hMpos))
  have h2 : 0 ≤ max5 s / mod9M3 s - (1 / mod9M3 s) / 27 := by
    rw [sub_nonneg, div_div, div_le_div_iff₀ (by positivity) hMpos]
    have := hb.2.2.2.1; nlinarith
  have hico_le : (∑ a ∈ Finset.Ico 3 A, ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1))) *
      hinge (m - t) ≤
      ∑ a ∈ Finset.Ico 3 A, ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
        hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (Finset.Ico_subset_Icc_self ha)).1
    have hpow : (3 : ℚ) ^ a ≤ (3 : ℚ) ^ (a + 1) := by
      rw [pow_succ]
      have : (0 : ℚ) ≤ (3 : ℚ) ^ a := by positivity
      linarith
    have hw : 0 ≤ (1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1) :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
    have hmul : m ≤ ((a + 1 : ℕ) : ℚ) * m := by
      have : (1 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ a + 1)
      nlinarith
    exact mul_le_mul_of_nonneg_left (hinge_mono (by linarith)) hw
  have hmass := cellPhiFin_mass s s_br A hA m
  dsimp only at hmass
  unfold cellPhiFin; dsimp only
  conv_lhs => rw [← hmass]
  have h3 : (s_br / mod9M3 s - max5 s / mod9M3 s) * hinge (m - t) ≤
      (s_br / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - t) :=
    mul_le_mul_of_nonneg_left (hinge_mono (by linarith)) h1
  have h4 : (max5 s / mod9M3 s - (1 / mod9M3 s) / 27) * hinge (m - t) ≤
      (max5 s / mod9M3 s - (1 / mod9M3 s) / 27) * hinge (3 * m - t) :=
    mul_le_mul_of_nonneg_left (hinge_mono (by linarith)) h2
  have h5 : ((1 / mod9M3 s) / (3 : ℚ) ^ A) * hinge (m - t) ≤
      ((1 / mod9M3 s) / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by
    have : (1 : ℚ) ≤ ((A + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ A + 1)
    exact mul_le_mul_of_nonneg_left (hinge_mono (by nlinarith)) (by positivity)
  linarith

private lemma cellPhiFin_M3_convex (A : ℕ) (_hA : 3 ≤ A) {m : ℚ} (hm : 0 ≤ m) (t : ℚ)
    (s₁ s₂ : Fin 5 → ℚ) (hs₁ : Mod9CellWeights s₁) (hs₂ : Mod9CellWeights s₂)
    (br : (Fin 5 → ℚ) → ℚ) (hbr_lin : ∀ a b, br (fun i => a * s₁ i + b * s₂ i) = a * br s₁ + b * br s₂)
    {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cellPhiFin sM (br sM) A m t ≤
      (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (br s₁) A m t) +
      lam * (mod9M3 s₂ * cellPhiFin s₂ (br s₂) A m t) := by
  intro sM
  have hsM : Mod9CellWeights sM := by
    constructor
    · intro i; dsimp only [sM]; have := hs₁.1 i; have := hs₂.1 i; nlinarith
    · have : ∑ i : Fin 5, (1 / 9 - sM i) =
          (1 - lam) * (∑ i : Fin 5, (1 / 9 - s₁ i)) + lam * (∑ i : Fin 5, (1 / 9 - s₂ i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [sM]; ring
      rw [this]; nlinarith [hs₁.2, hs₂.2]
  have hM_mul : ∀ (s : Fin 5 → ℚ), Mod9CellWeights s →
      mod9M3 s * cellPhiFin s (br s) A m t =
        br s * hinge (2 * m - t) +
        max5 s * (hinge (3 * m - t) - hinge (2 * m - t)) +
        (-(1 / 27 : ℚ) * hinge (3 * m - t) +
         (∑ a ∈ Finset.Ico 3 A, ((1 : ℚ) / (3 : ℚ) ^ a - (1 : ℚ) / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t)) +
         (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t)) := by
    intro s hs
    have hMne : mod9M3 s ≠ 0 := ne_of_gt (by linarith [(mod9_basic_bounds s hs).2.1])
    unfold cellPhiFin; dsimp only
    have hsum : mod9M3 s * ∑ a ∈ Finset.Ico 3 A,
        ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) =
        ∑ a ∈ Finset.Ico 3 A, ((1 : ℚ) / (3 : ℚ) ^ a - (1 : ℚ) / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by field_simp [hMne]
    rw [mul_add, mul_add, mul_add, hsum]
    field_simp [hMne]; ring
  rw [hM_mul sM hsM, hM_mul s₁ hs₁, hM_mul s₂ hs₂, hbr_lin]
  have hdiff_nn : 0 ≤ hinge (3 * m - t) - hinge (2 * m - t) :=
    sub_nonneg.mpr (hinge_mono (by linarith))
  have hmax := max5_convex h0 h1 s₁ s₂
  have hmax_mul := mul_le_mul_of_nonneg_right hmax hdiff_nn
  linarith

private lemma mod3LevelWt_M3_sum_convex (A_M a : ℕ) (hAM : 3 ≤ A_M) (ha1 : 1 ≤ a)
    {A0 : ℚ} (hA0 : 0 < A0) (t : ℚ)
    (s₁ s₂ : Fin 5 → ℚ) (hs₁ : Mod9CellWeights s₁) (hs₂ : Mod9CellWeights s₂)
    (br : (Fin 5 → ℚ) → ℚ) (hbr_lin : ∀ x y, br (fun i => x * s₁ i + y * s₂ i) = x * br s₁ + y * br s₂)
    {lam : ℚ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * (∑ lv3 ∈ Finset.Icc a A_M, mod3LevelWt sM (br sM) A_M lv3 * secSlope A0 lv3 t) ≤
      (1 - lam) * (mod9M3 s₁ * ∑ lv3 ∈ Finset.Icc a A_M, mod3LevelWt s₁ (br s₁) A_M lv3 * secSlope A0 lv3 t) +
      lam * (mod9M3 s₂ * ∑ lv3 ∈ Finset.Icc a A_M, mod3LevelWt s₂ (br s₂) A_M lv3 * secSlope A0 lv3 t) := by
  intro sM
  have hsM : Mod9CellWeights sM := by
    constructor
    · intro i; dsimp only [sM]; nlinarith [hs₁.1 i, hs₂.1 i]
    · have : ∑ i : Fin 5, (1 / 9 - sM i) =
          (1 - lam) * (∑ i : Fin 5, (1 / 9 - s₁ i)) + lam * (∑ i : Fin 5, (1 / 9 - s₂ i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [sM]; ring
      rw [this]; nlinarith [hs₁.2, hs₂.2]
  have hwt_mul : ∀ (s : Fin 5 → ℚ) (lv3 : ℕ), Mod9CellWeights s →
      mod9M3 s * mod3LevelWt s (br s) A_M lv3 =
        if lv3 = 1 then br s - max5 s
        else if lv3 = 2 then max5 s - 1 / 27
        else if 3 ≤ lv3 ∧ lv3 < A_M then (1 : ℚ) / (3 : ℚ) ^ lv3 - (1 : ℚ) / (3 : ℚ) ^ (lv3 + 1)
        else if lv3 = A_M then (1 : ℚ) / (3 : ℚ) ^ A_M
        else 0 := by
    intro s lv3 hs
    have hMne : mod9M3 s ≠ 0 := ne_of_gt (by linarith [(mod9_basic_bounds s hs).2.1])
    unfold mod3LevelWt; dsimp only
    split_ifs
    · field_simp [hMne]
    · field_simp [hMne]
    · field_simp [hMne]
    · field_simp [hMne]
    · ring
  have hrew : ∀ (s : Fin 5 → ℚ), Mod9CellWeights s →
      mod9M3 s * ∑ lv3 ∈ Finset.Icc a A_M, mod3LevelWt s (br s) A_M lv3 * secSlope A0 lv3 t =
        (if a = 1 then (br s - max5 s) * secSlope A0 1 t + (max5 s - 1 / 27) * secSlope A0 2 t
         else if a = 2 then (max5 s - 1 / 27) * secSlope A0 2 t
         else 0) +
        ∑ lv3 ∈ Finset.Icc (max a 3) A_M,
          (if 3 ≤ lv3 ∧ lv3 < A_M then (1 : ℚ) / (3 : ℚ) ^ lv3 - (1 : ℚ) / (3 : ℚ) ^ (lv3 + 1)
           else if lv3 = A_M then (1 : ℚ) / (3 : ℚ) ^ A_M else 0) * secSlope A0 lv3 t := by
    intro s hs
    rw [Finset.mul_sum]
    have hterm : ∀ lv3 ∈ Finset.Icc a A_M,
        mod9M3 s * (mod3LevelWt s (br s) A_M lv3 * secSlope A0 lv3 t) =
        (if lv3 = 1 then br s - max5 s
         else if lv3 = 2 then max5 s - 1 / 27
         else if 3 ≤ lv3 ∧ lv3 < A_M then (1 : ℚ) / (3 : ℚ) ^ lv3 - (1 : ℚ) / (3 : ℚ) ^ (lv3 + 1)
         else if lv3 = A_M then (1 : ℚ) / (3 : ℚ) ^ A_M else 0) * secSlope A0 lv3 t := by
      intro lv3 _; rw [← mul_assoc, hwt_mul s lv3 hs]
    rw [Finset.sum_congr rfl hterm]
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hsp1 : Finset.Icc 1 A_M = insert 1 (insert 2 (Finset.Icc 3 A_M)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show max 1 3 = 3 by decide]
      have htail : ∑ lv3 ∈ Finset.Icc 3 A_M,
          (if lv3 = 1 then br s - max5 s
           else if lv3 = 2 then max5 s - 1 / 27
           else if 3 ≤ lv3 ∧ lv3 < A_M then (1 : ℚ) / (3 : ℚ) ^ lv3 - (1 : ℚ) / (3 : ℚ) ^ (lv3 + 1)
           else if lv3 = A_M then (1 : ℚ) / (3 : ℚ) ^ A_M else 0) * secSlope A0 lv3 t =
          ∑ lv3 ∈ Finset.Icc 3 A_M,
            (if 3 ≤ lv3 ∧ lv3 < A_M then (1 : ℚ) / (3 : ℚ) ^ lv3 - (1 : ℚ) / (3 : ℚ) ^ (lv3 + 1)
             else if lv3 = A_M then (1 : ℚ) / (3 : ℚ) ^ A_M else 0) * secSlope A0 lv3 t := by
        refine Finset.sum_congr rfl fun lv3 hlv => ?_
        have h3 := (Finset.mem_Icc.mp hlv).1
        simp only [show lv3 ≠ 1 by omega, show lv3 ≠ 2 by omega, ↓reduceIte]
      rw [htail]; ring
    · by_cases ha_eq2 : a = 2
      · subst ha_eq2
        have hsp2 : Finset.Icc 2 A_M = insert 2 (Finset.Icc 3 A_M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp2, Finset.sum_insert (by simp)]
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, show max 2 3 = 3 by decide]
        congr 1
        refine Finset.sum_congr rfl fun lv3 hlv => ?_
        have h3 := (Finset.mem_Icc.mp hlv).1
        simp only [show lv3 ≠ 1 by omega, show lv3 ≠ 2 by omega, ↓reduceIte]
      · have ha3 : 3 ≤ a := by omega
        simp only [ha_eq1, ha_eq2, ↓reduceIte, zero_add, max_eq_left ha3]
        refine Finset.sum_congr rfl fun lv3 hlv => ?_
        have h3 : 3 ≤ lv3 := le_trans ha3 (Finset.mem_Icc.mp hlv).1
        simp only [show lv3 ≠ 1 by omega, show lv3 ≠ 2 by omega, ↓reduceIte]
  rw [hrew sM hsM, hrew s₁ hs₁, hrew s₂ hs₂]
  have hmax := max5_convex h0 h1 s₁ s₂
  have hs12 := secSlope_one_le_two t hA0
  have hs2_nn := secSlope_nonneg (lv3 := 2) t hA0 (by decide)
  have hbrM : br sM = (1 - lam) * br s₁ + lam * br s₂ := hbr_lin (1 - lam) lam
  have hmaxM : max5 sM ≤ (1 - lam) * max5 s₁ + lam * max5 s₂ := hmax
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    simp only [↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_right hmaxM (sub_nonneg.mpr hs12)
    rw [hbrM]; linarith
  · by_cases ha_eq2 : a = 2
    · subst ha_eq2
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have hmul := mul_le_mul_of_nonneg_right hmaxM hs2_nn
      linarith
    · simp only [ha_eq1, ha_eq2, ↓reduceIte, zero_add]; linarith

private theorem clause3_secant35_convexity_interp : Secant35ConvexityInterpolationAndExactProps := by
  intro A B A_M B5_M hA hB hAM hBM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (3a) Joint convexity in `(v5R, v5B)` on all of `ℚ × ℚ`
    intro s t p₁ p₂ lam hs h0 h1
    have h1m : 0 ≤ 1 - lam := by linarith
    constructor
    · -- `secant35` is affine + sum of `max` of two affines!
      have hprime_aff : ∀ (lv5 : ℕ) (x y : ℚ),
          primeLevelWt5 B5_M (1 - ((1 - lam) * x + lam * y)) lv5 =
            (1 - lam) * primeLevelWt5 B5_M (1 - x) lv5 + lam * primeLevelWt5 B5_M (1 - y) lv5 := by
        intro lv5 x y; unfold primeLevelWt5; split_ifs <;> ring
      have hbase_aff : ∀ (q_br x y : ℚ),
          secant35BaseBox B5_M q_br (1 - ((1 - lam) * x + lam * y)) t =
            (1 - lam) * secant35BaseBox B5_M q_br (1 - x) t +
            lam * secant35BaseBox B5_M q_br (1 - y) t := by
        intro q_br x y; unfold secant35BaseBox
        have ht : ∀ lv5, primeLevelWt5 B5_M (1 - ((1 - lam) * x + lam * y)) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t) =
            (1 - lam) * (primeLevelWt5 B5_M (1 - x) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t)) +
            lam * (primeLevelWt5 B5_M (1 - y) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t)) := by
          intro lv5; rw [hprime_aff]; ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hw_aff : ∀ (s_br x y : ℚ) (a b5 : ℕ),
          secant35WBox A_M B5_M s s_br (1 - ((1 - lam) * x + lam * y)) t a b5 =
            (1 - lam) * secant35WBox A_M B5_M s s_br (1 - x) t a b5 +
            lam * secant35WBox A_M B5_M s s_br (1 - y) t a b5 := by
        intro s_br x y a b5; unfold secant35WBox
        have hinner : ∀ lv3 lv5,
            mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M (1 - ((1 - lam) * x + lam * y)) lv5 *
              secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t =
            (1 - lam) * (mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M (1 - x) lv5 *
              secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t) +
            lam * (mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M (1 - y) lv5 *
              secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t) := by
          intro lv3 lv5; rw [hprime_aff]; ring
        simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold secant35
      rw [hbase_aff (mod9QR s) p₁.1 p₂.1, hbase_aff (mod9QB s) p₁.2 p₂.2]
      have hmax_sum :
          ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            max (secant35WBox A_M B5_M s (mod9SR s) (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) t a b5)
                (secant35WBox A_M B5_M s (mod9SB s) (1 - ((1 - lam) * p₁.2 + lam * p₂.2)) t a b5) ≤
          (1 - lam) * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            max (secant35WBox A_M B5_M s (mod9SR s) (1 - p₁.1) t a b5)
                (secant35WBox A_M B5_M s (mod9SB s) (1 - p₁.2) t a b5)) +
          lam * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            max (secant35WBox A_M B5_M s (mod9SR s) (1 - p₂.1) t a b5)
                (secant35WBox A_M B5_M s (mod9SB s) (1 - p₂.2) t a b5)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b5 _ => ?_
        rw [hw_aff (mod9SR s) p₁.1 p₂.1 a b5, hw_aff (mod9SB s) p₁.2 p₂.2 a b5]
        exact max_le
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1m) (mul_le_mul_of_nonneg_left (le_max_left _ _) h0))
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1m) (mul_le_mul_of_nonneg_left (le_max_right _ _) h0))
      linarith
    · -- `branchExp35` = affine + `(phiR + phiB - pairRB) * max v5R v5B` with coeff ≥ 0!
      have hb := mod9_basic_bounds s hs
      have hrew : ∀ x y : ℚ, branchExp35 A B s x y t =
          (1 - 4 / 15 : ℚ) * cellPairFin s (mod9SR s) (mod9SB s) A 1 t
            - x * cellPhiFin s (mod9SR s) A 1 t
            - y * cellPhiFin s (mod9SB s) A 1 t
            + (cellPhiFin s (mod9SR s) A 1 t + cellPhiFin s (mod9SB s) A 1 t
                - cellPairFin s (mod9SR s) (mod9SB s) A 1 t) * max x y
            + ∑ b5 ∈ Finset.Icc 1 B,
                prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) t := by
        intro x y; unfold branchExp35; dsimp only
        rcases le_total x y with hxy | hyx
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), max_eq_right hxy]; ring
        · rw [min_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left hyx]; ring
      have hcoeff_nn : 0 ≤ cellPhiFin s (mod9SR s) A 1 t + cellPhiFin s (mod9SB s) A 1 t
          - cellPairFin s (mod9SR s) (mod9SB s) A 1 t := by
        have hlt : mod9SB s ≤ mod9SR s := by linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
        unfold cellPairFin
        rw [max_eq_left hlt, min_eq_right hlt]
        have hge := cellPhiFin_ge_mass_hinge s (mod9SB s) A hA hs
          (by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]) zero_le_one t
        linarith
      have hmax_conv : max ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) ≤
          (1 - lam) * max p₁.1 p₁.2 + lam * max p₂.1 p₂.2 :=
        max_le
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1m) (mul_le_mul_of_nonneg_left (le_max_left _ _) h0))
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1m) (mul_le_mul_of_nonneg_left (le_max_right _ _) h0))
      rw [hrew, hrew, hrew]
      have hmul := mul_le_mul_of_nonneg_left hmax_conv hcoeff_nn
      linarith
  · -- (3b) `M_3`-scaled convexity in `s` for both `secant35` and `branchExp35`
    intro v5R v5B t s₁ s₂ lam hvR hvB hvSum hs₁ hs₂ h0 h1 sM
    have h1m : 0 ≤ 1 - lam := by linarith
    have hsM : Mod9CellWeights sM := by
      constructor
      · intro i; dsimp only [sM]; nlinarith [hs₁.1 i, hs₂.1 i]
      · have : ∑ i : Fin 5, (1 / 9 - sM i) =
            (1 - lam) * (∑ i : Fin 5, (1 / 9 - s₁ i)) + lam * (∑ i : Fin 5, (1 / 9 - s₂ i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [sM]; ring
        rw [this]; nlinarith [hs₁.2, hs₂.2]
    have hM3_lin : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
      unfold mod9M3; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hSR_lin : ∀ a b, mod9SR (fun i => a * s₁ i + b * s₂ i) = a * mod9SR s₁ + b * mod9SR s₂ := by
      intro a b; unfold mod9SR; ring
    have hSB_lin : ∀ a b, mod9SB (fun i => a * s₁ i + b * s₂ i) = a * mod9SB s₁ + b * mod9SB s₂ := by
      intro a b; unfold mod9SB; ring
    constructor
    · -- `mod9M3 s * secant35`
      have hbase_M : ∀ (s : Fin 5 → ℚ) (s_br t5 : ℚ), Mod9CellWeights s →
          mod9M3 s * secant35BaseBox B5_M (s_br / mod9M3 s) t5 t =
            s_br * ∑ lv5 ∈ Finset.range (B5_M + 1),
              primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t) := by
        intro s s_br t5 hs
        have hMne : mod9M3 s ≠ 0 := ne_of_gt (by linarith [(mod9_basic_bounds s hs).2.1])
        unfold secant35BaseBox; field_simp [hMne]
      have hw_conv : ∀ (a b5 : ℕ), 1 ≤ a →
          mod9M3 sM * max (secant35WBox A_M B5_M sM (mod9SR sM) (1 - v5R) t a b5)
                          (secant35WBox A_M B5_M sM (mod9SB sM) (1 - v5B) t a b5) ≤
          (1 - lam) * (mod9M3 s₁ * max (secant35WBox A_M B5_M s₁ (mod9SR s₁) (1 - v5R) t a b5)
                                       (secant35WBox A_M B5_M s₁ (mod9SB s₁) (1 - v5B) t a b5)) +
          lam * (mod9M3 s₂ * max (secant35WBox A_M B5_M s₂ (mod9SR s₂) (1 - v5R) t a b5)
                                 (secant35WBox A_M B5_M s₂ (mod9SB s₂) (1 - v5B) t a b5)) := by
        intro a b5 ha1
        have hM_nn : ∀ (s : Fin 5 → ℚ), Mod9CellWeights s → 0 ≤ mod9M3 s :=
          fun s hs => by linarith [(mod9_basic_bounds s hs).2.1]
        rw [mul_max_of_nonneg _ _ (hM_nn sM hsM),
          mul_max_of_nonneg _ _ (hM_nn s₁ hs₁), mul_max_of_nonneg _ _ (hM_nn s₂ hs₂)]
        have hW_one : ∀ (br : (Fin 5 → ℚ) → ℚ)
            (hbr_lin : ∀ x y, br (fun i => x * s₁ i + y * s₂ i) = x * br s₁ + y * br s₂)
            (t5 : ℚ) (ht5 : 4 / 15 ≤ t5),
            mod9M3 sM * secant35WBox A_M B5_M sM (br sM) t5 t a b5 ≤
              (1 - lam) * (mod9M3 s₁ * secant35WBox A_M B5_M s₁ (br s₁) t5 t a b5) +
              lam * (mod9M3 s₂ * secant35WBox A_M B5_M s₂ (br s₂) t5 t a b5) := by
          intro br hbr_lin t5 ht5
          have hswap : ∀ s : Fin 5 → ℚ,
              mod9M3 s * secant35WBox A_M B5_M s (br s) t5 t a b5 =
                ∑ lv5 ∈ Finset.Icc b5 B5_M, primeLevelWt5 B5_M t5 lv5 *
                  (mod9M3 s * ∑ lv3 ∈ Finset.Icc a A_M,
                    mod3LevelWt s (br s) A_M lv3 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t) := by
            intro s; unfold secant35WBox
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun lv5 _ => ?_
            rw [Finset.mul_sum]
            conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun lv3 _ => by ring
          rw [hswap sM, hswap s₁, hswap s₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun lv5 _ => ?_
          have hA0 : (0 : ℚ) < ((1 + lv5 : ℕ) : ℚ) := by positivity
          have hc := mod3LevelWt_M3_sum_convex A_M a hAM ha1 hA0 t s₁ s₂ hs₁ hs₂ br hbr_lin h0 h1
          have hwt := primeLevelWt5_nonneg B5_M hBM ht5 lv5
          have := mul_le_mul_of_nonneg_left hc hwt
          linarith
        have hR := hW_one mod9SR hSR_lin (1 - v5R) (by linarith)
        have hB' := hW_one mod9SB hSB_lin (1 - v5B) (by linarith)
        exact max_le
          (hR.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1m)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)))
          (hB'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1m)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)))
      unfold secant35 mod9QR mod9QB
      simp only [mul_add]
      rw [hbase_M sM (mod9SR sM) (1 - v5R) hsM, hbase_M sM (mod9SB sM) (1 - v5B) hsM,
        hbase_M s₁ (mod9SR s₁) (1 - v5R) hs₁, hbase_M s₁ (mod9SB s₁) (1 - v5B) hs₁,
        hbase_M s₂ (mod9SR s₂) (1 - v5R) hs₂, hbase_M s₂ (mod9SB s₂) (1 - v5B) hs₂]
      have hsum_le :
          mod9M3 sM * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            max (secant35WBox A_M B5_M sM (mod9SR sM) (1 - v5R) t a b5)
                (secant35WBox A_M B5_M sM (mod9SB sM) (1 - v5B) t a b5)) ≤
          (1 - lam) * (mod9M3 s₁ * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            max (secant35WBox A_M B5_M s₁ (mod9SR s₁) (1 - v5R) t a b5)
                (secant35WBox A_M B5_M s₁ (mod9SB s₁) (1 - v5B) t a b5))) +
          lam * (mod9M3 s₂ * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            max (secant35WBox A_M B5_M s₂ (mod9SR s₂) (1 - v5R) t a b5)
                (secant35WBox A_M B5_M s₂ (mod9SB s₂) (1 - v5B) t a b5))) := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b5 _ => ?_
        have := hw_conv a b5 (Finset.mem_Icc.mp ha).1
        linarith
      have hR_eq : mod9SR sM * (∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M (1 - v5R) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t)) =
          (1 - lam) * (mod9SR s₁ * (∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M (1 - v5R) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t))) +
          lam * (mod9SR s₂ * (∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M (1 - v5R) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t))) := by
        have := hSR_lin (1 - lam) lam; change mod9SR sM = _ at this; rw [this]; ring
      have hB_eq : mod9SB sM * (∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M (1 - v5B) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t)) =
          (1 - lam) * (mod9SB s₁ * (∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M (1 - v5B) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t))) +
          lam * (mod9SB s₂ * (∑ lv5 ∈ Finset.range (B5_M + 1), primeLevelWt5 B5_M (1 - v5B) lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t))) := by
        have := hSB_lin (1 - lam) lam; change mod9SB sM = _ at this; rw [this]; ring
      have htail_eq : mod9M3 sM * secantTailUnif35 A_M B5_M =
          (1 - lam) * (mod9M3 s₁ * secantTailUnif35 A_M B5_M) +
          lam * (mod9M3 s₂ * secantTailUnif35 A_M B5_M) := by rw [hM3_lin]; ring
      linarith
    · -- `mod9M3 s * branchExp35`
      have hpair_conv : ∀ (m : ℚ), 0 ≤ m →
          mod9M3 sM * cellPairFin sM (mod9SR sM) (mod9SB sM) A m t ≤
            (1 - lam) * (mod9M3 s₁ * cellPairFin s₁ (mod9SR s₁) (mod9SB s₁) A m t) +
            lam * (mod9M3 s₂ * cellPairFin s₂ (mod9SR s₂) (mod9SB s₂) A m t) := by
        intro m hm
        have hord : ∀ s : Fin 5 → ℚ, Mod9CellWeights s →
            mod9M3 s * cellPairFin s (mod9SR s) (mod9SB s) A m t =
              mod9M3 s * cellPhiFin s (mod9SR s) A m t + mod9SB s * hinge (m - t) := by
          intro s hs
          have hb := mod9_basic_bounds s hs
          have hMne : mod9M3 s ≠ 0 := ne_of_gt (by linarith [hb.2.1])
          have hlt : mod9SB s ≤ mod9SR s := by linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
          unfold cellPairFin; rw [max_eq_left hlt, min_eq_right hlt, mul_add]
          congr 1; field_simp [hMne]
        rw [hord sM hsM, hord s₁ hs₁, hord s₂ hs₂, hSB_lin (1 - lam) lam]
        have hc := cellPhiFin_M3_convex A hA hm t s₁ s₂ hs₁ hs₂ mod9SR hSR_lin h0 h1
        linarith
      have hphiR := cellPhiFin_M3_convex A hA zero_le_one t s₁ s₂ hs₁ hs₂ mod9SR hSR_lin h0 h1
      have hphiB := cellPhiFin_M3_convex A hA zero_le_one t s₁ s₂ hs₁ hs₂ mod9SB hSB_lin h0 h1
      have hlA_nn : 0 ≤ min (1 - v5R) (1 - v5B) - 4 / 15 := by
        rw [sub_nonneg, le_min_iff]; constructor <;> linarith
      have hlC_nn : 0 ≤ max 0 (v5B - v5R) := le_max_left 0 _
      have hlE_nn : 0 ≤ max 0 (v5R - v5B) := le_max_left 0 _
      have hhi_le :
          mod9M3 sM * ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPairFin sM (mod9SR sM) (mod9SB sM) A ((b5 + 1 : ℕ) : ℚ) t ≤
          (1 - lam) * (mod9M3 s₁ * ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPairFin s₁ (mod9SR s₁) (mod9SB s₁) A ((b5 + 1 : ℕ) : ℚ) t) +
          lam * (mod9M3 s₂ * ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPairFin s₂ (mod9SR s₂) (mod9SB s₂) A ((b5 + 1 : ℕ) : ℚ) t) := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b5 _ => ?_
        have hc := hpair_conv ((b5 + 1 : ℕ) : ℚ) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hc (prime5HighAtom_nonneg B b5)
        linarith
      unfold branchExp35; dsimp only
      have h1' := mul_le_mul_of_nonneg_left (hpair_conv 1 zero_le_one) hlA_nn
      have h2' := mul_le_mul_of_nonneg_left hphiR hlC_nn
      have h3' := mul_le_mul_of_nonneg_left hphiB hlE_nn
      linarith
  · -- (3c) Branch-preserving permutation invariance
    intro σ s v5R v5B t hσ
    have hM3 : mod9M3 (s ∘ σ) = mod9M3 s := by
      unfold mod9M3; exact Fintype.sum_equiv σ (fun i => s (σ i)) s (fun _ => rfl)
    have hSR : mod9SR (s ∘ σ) = mod9SR s := by
      have heq : ∀ f : Fin 5 → ℚ, mod9SR f = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), f i := by
        intro f; unfold mod9SR
        have hfilt : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
        rw [hfilt]; simp [add_assoc]
      rw [heq, heq]
      refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hσ i).mpr hi
      · intro a _ b _ h; exact σ.injective h
      · intro j hj; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have := hσ (σ.symm j); rw [σ.apply_symm_apply] at this; exact this.mp hj
      · intro _ _; rfl
    have hSB : mod9SB (s ∘ σ) = mod9SB s := by
      have htot : ∀ f : Fin 5 → ℚ, mod9SR f + mod9SB f = mod9M3 f := by
        intro f; unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five, add_assoc]
      linarith [htot (s ∘ σ), htot s]
    have hmax : max5 (s ∘ σ) = max5 s := max5_perm σ s
    have hmaxQ : max5 (mod9Q (s ∘ σ)) = max5 (mod9Q s) := by
      have hcomp : mod9Q (s ∘ σ) = (mod9Q s) ∘ σ := by
        funext i; unfold mod9Q; simp [Function.comp, hM3]
      rw [hcomp]; exact max5_perm σ (mod9Q s)
    have hQR : mod9QR (s ∘ σ) = mod9QR s := by unfold mod9QR; rw [hSR, hM3]
    have hQB : mod9QB (s ∘ σ) = mod9QB s := by unfold mod9QB; rw [hSB, hM3]
    have hA3 : mod9A3 (s ∘ σ) = mod9A3 s := by unfold mod9A3; rw [hM3]
    have hphi : ∀ (s_br : ℚ) (m : ℚ), cellPhiFin (s ∘ σ) s_br A m t = cellPhiFin s s_br A m t := by
      intro s_br m; unfold cellPhiFin; simp only [hM3, hmax]
    have hpair : ∀ (m : ℚ), cellPairFin (s ∘ σ) (mod9SR (s ∘ σ)) (mod9SB (s ∘ σ)) A m t =
        cellPairFin s (mod9SR s) (mod9SB s) A m t := by
      intro m; unfold cellPairFin; rw [hSR, hSB, hM3, hphi]
    have hmlw : ∀ (s_br : ℚ) (lv3 : ℕ), mod3LevelWt (s ∘ σ) s_br A_M lv3 = mod3LevelWt s s_br A_M lv3 := by
      intro s_br lv3; unfold mod3LevelWt; simp only [hM3, hmax]
    have hwb : ∀ (s_br t5 : ℚ) (a b5 : ℕ),
        secant35WBox A_M B5_M (s ∘ σ) s_br t5 t a b5 = secant35WBox A_M B5_M s s_br t5 t a b5 := by
      intro s_br t5 a b5; unfold secant35WBox; simp_rw [hmlw]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold secant35; rw [hQR, hQB, hSR, hSB]; simp_rw [hwb]
    · unfold branchExp35; dsimp only
      simp_rw [hpair]
      rw [hphi (mod9SR (s ∘ σ)) 1, hphi (mod9SB (s ∘ σ)) 1, hSR, hSB]
    · unfold case2HeadBound35; rw [hQR, hQB, hmaxQ, hA3]
    · unfold branchMass35; rw [hQR, hQB]
  · -- (3d-1) Unit-interval `[k, k+1]` interpolation & negative-`t` affine laws for `secant35` & `branchExp35`
    intro s v5R v5B hs hvR hvB hvSum
    have hb := mod9_basic_bounds s hs
    have hq := mod9_q_bounds s hs
    constructor
    · intro k r hr0 hr1
      constructor
      · -- `secant35` convex on `[k, k+1]`
        have hbase_aff : ∀ q_br t5 : ℚ,
            secant35BaseBox B5_M q_br t5 ((k : ℚ) + r) =
              (1 - r) * secant35BaseBox B5_M q_br t5 (k : ℚ) +
              r * secant35BaseBox B5_M q_br t5 ((k + 1 : ℕ) : ℚ) := by
          intro q_br t5; unfold secant35BaseBox
          have hterm : ∀ lv5, primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - ((k : ℚ) + r)) =
              (1 - r) * (primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - (k : ℚ))) +
              r * (primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - ((k + 1 : ℕ) : ℚ))) := by
            intro lv5; rw [hinge_unit_interval_affine (1 + lv5) k hr0 hr1]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        have hwb_aff : ∀ (s_br t5 : ℚ) (a b5 : ℕ), 1 ≤ a →
            secant35WBox A_M B5_M s s_br t5 ((k : ℚ) + r) a b5 =
              (1 - r) * secant35WBox A_M B5_M s s_br t5 (k : ℚ) a b5 +
              r * secant35WBox A_M B5_M s s_br t5 ((k + 1 : ℕ) : ℚ) a b5 := by
          intro s_br t5 a b5 ha1; unfold secant35WBox
          have hterm : ∀ lv3 ∈ Finset.Icc a A_M, ∀ lv5 ∈ Finset.Icc b5 B5_M,
              mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 ((k : ℚ) + r) =
              (1 - r) * (mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 (k : ℚ)) +
              r * (mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 ((k + 1 : ℕ) : ℚ)) := by
            intro lv3 hlv3 lv5 _
            have hlv3_1 : 1 ≤ lv3 := le_trans ha1 (Finset.mem_Icc.mp hlv3).1
            rw [secSlope_unit_interval_affine (1 + lv5) lv3 k (by omega) hlv3_1 hr0 hr1]; ring
          have hsum : ∀ lv3 ∈ Finset.Icc a A_M,
              ∑ lv5 ∈ Finset.Icc b5 B5_M,
                mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 ((k : ℚ) + r) =
              (1 - r) * ∑ lv5 ∈ Finset.Icc b5 B5_M,
                mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 (k : ℚ) +
              r * ∑ lv5 ∈ Finset.Icc b5 B5_M,
                mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 ((k + 1 : ℕ) : ℚ) := by
            intro lv3 hlv3
            rw [Finset.sum_congr rfl (hterm lv3 hlv3), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        unfold secant35
        rw [hbase_aff (mod9QR s) (1 - v5R), hbase_aff (mod9QB s) (1 - v5B)]
        have h1r : 0 ≤ 1 - r := by linarith
        have hmax_le :
            ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
              max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) ((k : ℚ) + r) a b5)
                  (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) ((k : ℚ) + r) a b5) ≤
            (1 - r) * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
              max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) (k : ℚ) a b5)
                  (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) (k : ℚ) a b5)) +
            r * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
              max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) ((k + 1 : ℕ) : ℚ) a b5)
                  (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) ((k + 1 : ℕ) : ℚ) a b5)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun a ha => ?_
          have ha1 := (Finset.mem_Icc.mp ha).1
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun b5 _ => ?_
          rw [hwb_aff (mod9SR s) (1 - v5R) a b5 ha1, hwb_aff (mod9SB s) (1 - v5B) a b5 ha1]
          exact max_le
            (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1r) (mul_le_mul_of_nonneg_left (le_max_left _ _) hr0))
            (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1r) (mul_le_mul_of_nonneg_left (le_max_right _ _) hr0))
        linarith
      · -- `branchExp35` affine on `[k, k+1]`
        have hphi_aff : ∀ (s_br : ℚ) (m : ℕ),
            cellPhiFin s s_br A (m : ℚ) ((k : ℚ) + r) =
              (1 - r) * cellPhiFin s s_br A (m : ℚ) (k : ℚ) +
              r * cellPhiFin s s_br A (m : ℚ) ((k + 1 : ℕ) : ℚ) := by
          intro s_br m; unfold cellPhiFin; dsimp only
          have h2 : hinge (2 * (m : ℚ) - ((k : ℚ) + r)) =
              (1 - r) * hinge (2 * (m : ℚ) - (k : ℚ)) + r * hinge (2 * (m : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hinge_unit_interval_affine (2 * m) k hr0 hr1
          have h3 : hinge (3 * (m : ℚ) - ((k : ℚ) + r)) =
              (1 - r) * hinge (3 * (m : ℚ) - (k : ℚ)) + r * hinge (3 * (m : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
            simpa [Nat.cast_mul, Nat.cast_ofNat] using hinge_unit_interval_affine (3 * m) k hr0 hr1
          have hA' : hinge (((A + 1 : ℕ) : ℚ) * (m : ℚ) - ((k : ℚ) + r)) =
              (1 - r) * hinge (((A + 1 : ℕ) : ℚ) * (m : ℚ) - (k : ℚ)) +
              r * hinge (((A + 1 : ℕ) : ℚ) * (m : ℚ) - ((k + 1 : ℕ) : ℚ)) := by
            simpa [Nat.cast_mul] using hinge_unit_interval_affine ((A + 1) * m) k hr0 hr1
          have hico : ∀ a,
              ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
                hinge (((a + 1 : ℕ) : ℚ) * (m : ℚ) - ((k : ℚ) + r)) =
              (1 - r) * (((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
                hinge (((a + 1 : ℕ) : ℚ) * (m : ℚ) - (k : ℚ))) +
              r * (((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
                hinge (((a + 1 : ℕ) : ℚ) * (m : ℚ) - ((k + 1 : ℕ) : ℚ))) := by
            intro a
            have ha := hinge_unit_interval_affine ((a + 1) * m) k hr0 hr1
            simp only [Nat.cast_mul] at ha
            rw [ha]; ring
          simp_rw [hico, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [h2, h3, hA']; ring
        have hpair_aff : ∀ m : ℕ,
            cellPairFin s (mod9SR s) (mod9SB s) A (m : ℚ) ((k : ℚ) + r) =
              (1 - r) * cellPairFin s (mod9SR s) (mod9SB s) A (m : ℚ) (k : ℚ) +
              r * cellPairFin s (mod9SR s) (mod9SB s) A (m : ℚ) ((k + 1 : ℕ) : ℚ) := by
          intro m; unfold cellPairFin
          rw [hphi_aff (max (mod9SR s) (mod9SB s)) m, hinge_unit_interval_affine m k hr0 hr1]; ring
        unfold branchExp35; dsimp only
        have h1' : (1 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
        rw [h1', hphi_aff (mod9SR s) 1, hphi_aff (mod9SB s) 1, hpair_aff 1]
        have hsum : ∑ b5 ∈ Finset.Icc 1 B,
            prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) ((k : ℚ) + r) =
            (1 - r) * ∑ b5 ∈ Finset.Icc 1 B,
              prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) (k : ℚ) +
            r * ∑ b5 ∈ Finset.Icc 1 B,
              prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) ((k + 1 : ℕ) : ℚ) := by
          have ht : ∀ b5, prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) ((k : ℚ) + r) =
              (1 - r) * (prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) (k : ℚ)) +
              r * (prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) ((k + 1 : ℕ) : ℚ)) := by
            intro b5; rw [hpair_aff (b5 + 1)]; ring
          simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum]; ring
    · -- Exact negative-`t` affine laws (`t ≤ 0`)
      intro t ht
      constructor
      · -- `secant35` at `t ≤ 0`
        have hbase_neg : ∀ q_br t5 : ℚ,
            secant35BaseBox B5_M q_br t5 t = secant35BaseBox B5_M q_br t5 0 + q_br * t5 * (-t) := by
          intro q_br t5; unfold secant35BaseBox
          have hterm : ∀ lv5, primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t) =
              primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - 0) + primeLevelWt5 B5_M t5 lv5 * (-t) := by
            intro lv5; unfold hinge
            have h1 : (1 : ℚ) ≤ ((1 + lv5 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ 1 + lv5)
            rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, primeLevelWt5_sum B5_M hBM t5]; ring
        have hwb_neg : ∀ (s_br t5 : ℚ) (a b5 : ℕ), 1 ≤ a →
            secant35WBox A_M B5_M s s_br t5 t a b5 = secant35WBox A_M B5_M s s_br t5 0 a b5 := by
          intro s_br t5 a b5 ha1; unfold secant35WBox
          refine Finset.sum_congr rfl fun lv3 hlv3 => Finset.sum_congr rfl fun lv5 _ => ?_
          have hlv3_1 : 1 ≤ lv3 := le_trans ha1 (Finset.mem_Icc.mp hlv3).1
          have hA0 : (1 : ℚ) ≤ ((1 + lv5 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ 1 + lv5)
          rw [secSlope_le_zero hA0 hlv3_1 ht, secSlope_le_zero hA0 hlv3_1 le_rfl]
        unfold secant35 branchMass35
        rw [hbase_neg (mod9QR s) (1 - v5R), hbase_neg (mod9QB s) (1 - v5B)]
        have hsum_eq :
            ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
              max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5)
                  (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) t a b5) =
            ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
              max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) 0 a b5)
                  (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) 0 a b5) := by
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b5 _ => ?_
          rw [hwb_neg (mod9SR s) (1 - v5R) a b5 (Finset.mem_Icc.mp ha).1,
            hwb_neg (mod9SB s) (1 - v5B) a b5 (Finset.mem_Icc.mp ha).1]
        rw [hsum_eq]; ring
      · -- `branchExp35` at `t ≤ 0`
        have hphi_neg : ∀ (s_br m : ℚ), 0 ≤ m →
            cellPhiFin s s_br A m t = cellPhiFin s s_br A m 0 + (s_br / mod9M3 s) * (-t) := by
          intro s_br m hm
          have hmass := cellPhiFin_mass s s_br A hA m; dsimp only at hmass
          unfold cellPhiFin; dsimp only
          have hng : ∀ x : ℚ, 0 ≤ x → hinge (x - t) = hinge (x - 0) + (-t) := by
            intro x hx; unfold hinge; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
          rw [hng (2 * m) (by linarith), hng (3 * m) (by linarith), hng (((A + 1 : ℕ) : ℚ) * m) (by positivity)]
          have hico : ∀ a,
              ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
                hinge (((a + 1 : ℕ) : ℚ) * m - t) =
              ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
                hinge (((a + 1 : ℕ) : ℚ) * m - 0) +
              ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) * (-t) := by
            intro a; rw [hng (((a + 1 : ℕ) : ℚ) * m) (by positivity)]; ring
          simp_rw [hico, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hmt := congrArg (· * (-t)) hmass
          linarith
        have hpair_neg : ∀ m : ℚ, 0 ≤ m →
            cellPairFin s (mod9SR s) (mod9SB s) A m t = cellPairFin s (mod9SR s) (mod9SB s) A m 0 + (-t) := by
          intro m hm; unfold cellPairFin
          rw [hphi_neg (max (mod9SR s) (mod9SB s)) m hm]
          have hhinge : hinge (m - t) = hinge (m - 0) + (-t) := by
            unfold hinge; rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
          rw [hhinge]
          have hsum : max (mod9SR s) (mod9SB s) / mod9M3 s + min (mod9SR s) (mod9SB s) / mod9M3 s = 1 := by
            have hlt : mod9SB s ≤ mod9SR s := by linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
            rw [max_eq_left hlt, min_eq_right hlt]; exact hq.1
          calc _ = cellPhiFin s (max (mod9SR s) (mod9SB s)) A m 0 +
                    (min (mod9SR s) (mod9SB s) / mod9M3 s) * hinge (m - 0) +
                    (max (mod9SR s) (mod9SB s) / mod9M3 s + min (mod9SR s) (mod9SB s) / mod9M3 s) * (-t) := by ring
            _ = cellPhiFin s (max (mod9SR s) (mod9SB s)) A m 0 +
                    (min (mod9SR s) (mod9SB s) / mod9M3 s) * hinge (m - 0) + (-t) := by rw [hsum, one_mul]
        unfold branchExp35 branchMass35; dsimp only
        rw [hphi_neg (mod9SR s) 1 zero_le_one, hphi_neg (mod9SB s) 1 zero_le_one, hpair_neg 1 zero_le_one]
        have hhi : ∑ b5 ∈ Finset.Icc 1 B,
            prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) t =
            (∑ b5 ∈ Finset.Icc 1 B,
              prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) 0) +
            (4 / 15 : ℚ) * (-t) := by
          have ht' : ∀ b5, prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) t =
              prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) 0 +
              prime5HighAtom B b5 * (-t) := by
            intro b5; rw [hpair_neg ((b5 + 1 : ℕ) : ℚ) (by positivity)]; ring
          simp_rw [ht', Finset.sum_add_distrib, ← Finset.sum_mul, prime5HighAtom_sum B hB]
        rw [hhi]
        have hzone : min (1 - v5R) (1 - v5B) + max 0 (v5B - v5R) * (mod9SR s / mod9M3 s) +
            max 0 (v5R - v5B) * (mod9SB s / mod9M3 s) = mod9QR s * (1 - v5R) + mod9QB s * (1 - v5B) := by
          have hsum1 := hq.1; unfold mod9QR mod9QB at hsum1 ⊢
          rcases le_total v5R v5B with hRB | hBR
          · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
          · rw [min_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
        calc _ = (min (1 - v5R) (1 - v5B) - 4 / 15) * cellPairFin s (mod9SR s) (mod9SB s) A 1 0 +
                  max 0 (v5B - v5R) * cellPhiFin s (mod9SR s) A 1 0 +
                  max 0 (v5R - v5B) * cellPhiFin s (mod9SB s) A 1 0 +
                  (∑ b5 ∈ Finset.Icc 1 B,
                    prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) 0) +
                  (min (1 - v5R) (1 - v5B) + max 0 (v5B - v5R) * (mod9SR s / mod9M3 s) +
                    max 0 (v5R - v5B) * (mod9SB s / mod9M3 s)) * (-t) := by ring
          _ = _ := by rw [hzone]
  · -- (3d-2) `unshrunkHeadExp35` unit-interval exact affinity & negative-`t` affine law
    intro c3 _ _
    have hatom_sum : ∀ (p : ℕ) (cp : ℚ) (D : ℕ), 1 ≤ D →
        ∑ b ∈ Finset.range (D + 1), primeUnshrunkAtom p cp D b = 1 := by
      intro p cp D hD
      have hsp : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have h0 : primeUnshrunkAtom p cp D 0 = 1 - cp / (p : ℚ) := by simp [primeUnshrunkAtom]
      rw [h0]
      have hsp2 : Finset.Icc 1 D = insert D (Finset.Ico 1 D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp2, Finset.sum_insert (by simp)]
      have hD' : primeUnshrunkAtom p cp D D = cp / (p : ℚ) ^ D := by
        unfold primeUnshrunkAtom; simp [show D ≠ 0 by omega]
      rw [hD']
      have hico : ∑ b ∈ Finset.Ico 1 D, primeUnshrunkAtom p cp D b = cp / (p : ℚ) - cp / (p : ℚ) ^ D := by
        have ht : ∀ b ∈ Finset.Ico 1 D, primeUnshrunkAtom p cp D b = cp / (p : ℚ) ^ b - cp / (p : ℚ) ^ (b + 1) := by
          intro b hb
          have h1 := (Finset.mem_Ico.mp hb).1; have hlt := (Finset.mem_Ico.mp hb).2
          unfold primeUnshrunkAtom; simp only [show b ≠ 0 by omega, hlt, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl ht]
        exact telescoping_pow_sum p cp D hD
      linarith
    constructor
    · intro k r hr0 hr1
      unfold unshrunkHeadExp35
      have ht : ∀ a b5,
          primeUnshrunkAtom 3 c3 A a * primeUnshrunkAtom 5 (headCap 5) B b5 *
            hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)) - ((k : ℚ) + r)) =
          (1 - r) * (primeUnshrunkAtom 3 c3 A a * primeUnshrunkAtom 5 (headCap 5) B b5 *
            hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)) - (k : ℚ))) +
          r * (primeUnshrunkAtom 3 c3 A a * primeUnshrunkAtom 5 (headCap 5) B b5 *
            hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)) - ((k + 1 : ℕ) : ℚ))) := by
        intro a b5
        have h := hinge_unit_interval_affine ((a + 1) * (b5 + 1)) k hr0 hr1
        simp only [Nat.cast_mul] at h; rw [h]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    · intro t ht
      unfold unshrunkHeadExp35
      have hterm : ∀ a b5,
          primeUnshrunkAtom 3 c3 A a * primeUnshrunkAtom 5 (headCap 5) B b5 *
            hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)) - t) =
          primeUnshrunkAtom 3 c3 A a * primeUnshrunkAtom 5 (headCap 5) B b5 *
            hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)) - 0) +
          (primeUnshrunkAtom 3 c3 A a * primeUnshrunkAtom 5 (headCap 5) B b5) * (-t) := by
        intro a b5; unfold hinge
        have hpos : (0 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ) := by positivity
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hatom_sum 5 (headCap 5) B hB, mul_one, hatom_sum 3 c3 A (by omega), one_mul]

private lemma simplex2_convex_le {S : ℚ} (hS : 0 < S) (f : ℚ → ℚ → ℚ) (K : ℚ)
    (hconv : ∀ (p₁ p₂ : ℚ × ℚ) (lam : ℚ), 0 ≤ lam → lam ≤ 1 →
      f ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2)
        ≤ (1 - lam) * f p₁.1 p₁.2 + lam * f p₂.1 p₂.2)
    (hc : ∀ k : Fin 3, let p := simplexCorner3 S k; f p.1 p.2 ≤ K)
    {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y ≤ S) :
    f x y ≤ K := by
  have h00 : f 0 0 ≤ K := hc 0
  have hS0 : f S 0 ≤ K := hc 1
  have h0S : f 0 S ≤ K := hc 2
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0]; exact h00
  · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
    let lam1 : ℚ := y / (x + y)
    have hlam1_0 : 0 ≤ lam1 := div_nonneg hy (le_of_lt hpos)
    have hlam1_1 : lam1 ≤ 1 := (div_le_one hpos).mpr (by linarith)
    let lam2 : ℚ := (x + y) / S
    have hlam2_0 : 0 ≤ lam2 := div_nonneg (le_of_lt hpos) (le_of_lt hS)
    have hlam2_1 : lam2 ≤ 1 := (div_le_one hS).mpr hsum
    have hmid : f ((1 - lam1) * S + lam1 * 0) ((1 - lam1) * 0 + lam1 * S) ≤ K := by
      have hc1 := hconv (S, 0) (0, S) lam1 hlam1_0 hlam1_1
      nlinarith
    have hpt1 : (1 - lam2) * 0 + lam2 * ((1 - lam1) * S + lam1 * 0) = x := by
      dsimp only [lam1, lam2]; field_simp [ne_of_gt hpos, ne_of_gt hS]; ring
    have hpt2 : (1 - lam2) * 0 + lam2 * ((1 - lam1) * 0 + lam1 * S) = y := by
      dsimp only [lam1, lam2]; field_simp [ne_of_gt hpos, ne_of_gt hS]; ring
    have hc2 := hconv (0, 0) ((1 - lam1) * S + lam1 * 0, (1 - lam1) * 0 + lam1 * S) lam2 hlam2_0 hlam2_1
    rw [hpt1, hpt2] at hc2
    nlinarith

private lemma mod9_convex_le_of_verts6 (g : (Fin 5 → ℚ) → ℚ) (K : ℚ)
    (hconv : ∀ (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ),
      Mod9CellWeights s₁ → Mod9CellWeights s₂ → 0 ≤ lam → lam ≤ 1 →
      g (fun i => (1 - lam) * s₁ i + lam * s₂ i) ≤ (1 - lam) * g s₁ + lam * g s₂)
    (hv : ∀ k : Fin 6, g (sVert6 k) ≤ K)
    (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    g s ≤ K := by
  -- Every `s` in `Mod9CellWeights` is a convex combination of the 6 vertices `sVert6 0..5`
  -- with weights `w_i = 18 * (1/9 - s i)` for `i : Fin 5` (`sVert6 (i+1)`) and `w_0 = 1 - ∑ w_i`.
  have hsV : ∀ k : Fin 6, Mod9CellWeights (sVert6 k) := by
    intro k; fin_cases k <;>
      exact ⟨fun i => by fin_cases i <;> norm_num [sVert6],
        by norm_num [sVert6, Fin.sum_univ_five]⟩
  have hcomb_aux : ∀ (n : ℕ) (w : Fin (n + 1) → ℚ) (v : Fin (n + 1) → Fin 5 → ℚ),
      (∀ k, 0 ≤ w k) → (∑ k, w k = 1) → (∀ k, Mod9CellWeights (v k)) →
      (∀ k, g (v k) ≤ K) →
      Mod9CellWeights (fun i => ∑ k, w k * v k i) ∧ g (fun i => ∑ k, w k * v k i) ≤ K := by
    intro n
    induction n with
    | zero =>
      intro w v _ hsum hmv hgv
      have hw0 : w 0 = 1 := by simpa [Fin.sum_univ_one] using hsum
      have heq : (fun i => ∑ k : Fin 1, w k * v k i) = v 0 := by
        funext i; simp [hw0]
      rw [heq]; exact ⟨hmv 0, hgv 0⟩
    | succ n ih =>
      intro w v hw hsum hmv hgv
      by_cases hlast : w (Fin.last (n + 1)) = 1
      · have hrest0 : ∀ k : Fin (n + 1), w k.castSucc = 0 := by
          intro k
          have hsp : ∑ j : Fin (n + 1), w j.castSucc = 0 := by
            rw [Fin.sum_univ_castSucc] at hsum; linarith
          exact le_antisymm (by
            have hle := Finset.single_le_sum (f := fun j : Fin (n + 1) => w j.castSucc)
              (fun j _ => hw j.castSucc) (Finset.mem_univ k)
            linarith) (hw k.castSucc)
        have heq : (fun i => ∑ k : Fin (n + 2), w k * v k i) = v (Fin.last (n + 1)) := by
          funext i; rw [Fin.sum_univ_castSucc]
          have hz : ∑ k : Fin (n + 1), w k.castSucc * v k.castSucc i = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hrest0 k, zero_mul]
          rw [hz, zero_add, hlast, one_mul]
        rw [heq]; exact ⟨hmv _, hgv _⟩
      · let lam : ℚ := w (Fin.last (n + 1))
        have hlam0 : 0 ≤ lam := hw _
        have hlam_lt : lam < 1 := lt_of_le_of_ne (by
          rw [← hsum]; exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ _)) hlast
        have h1m : 0 < 1 - lam := by linarith
        let w' : Fin (n + 1) → ℚ := fun k => w k.castSucc / (1 - lam)
        have hw' : ∀ k, 0 ≤ w' k := fun k => div_nonneg (hw k.castSucc) (le_of_lt h1m)
        have hsum' : ∑ k : Fin (n + 1), w' k = 1 := by
          unfold w'; rw [← Finset.sum_div]
          have hsp : ∑ k : Fin (n + 1), w k.castSucc = 1 - lam := by
            rw [Fin.sum_univ_castSucc] at hsum; linarith
          rw [hsp, div_self (ne_of_gt h1m)]
        have hrec := ih w' (fun k => v k.castSucc) hw' hsum' (fun k => hmv k.castSucc) (fun k => hgv k.castSucc)
        let s₁ : Fin 5 → ℚ := fun i => ∑ k : Fin (n + 1), w' k * v k.castSucc i
        have heq : (fun i => ∑ k : Fin (n + 2), w k * v k i) =
            (fun i => (1 - lam) * s₁ i + lam * v (Fin.last (n + 1)) i) := by
          funext i; rw [Fin.sum_univ_castSucc]; dsimp only [s₁, w', lam]
          rw [Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun k _ => by field_simp [ne_of_gt h1m]
        rw [heq]
        have hsM : Mod9CellWeights (fun i => (1 - lam) * s₁ i + lam * v (Fin.last (n + 1)) i) := by
          constructor
          · intro i; nlinarith [hrec.1.1 i, (hmv (Fin.last (n + 1))).1 i]
          · have : ∑ i : Fin 5, (1 / 9 - ((1 - lam) * s₁ i + lam * v (Fin.last (n + 1)) i)) =
                (1 - lam) * (∑ i : Fin 5, (1 / 9 - s₁ i)) + lam * (∑ i : Fin 5, (1 / 9 - v (Fin.last (n + 1)) i)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [this]; nlinarith [hrec.1.2, (hmv (Fin.last (n + 1))).2]
        refine ⟨hsM, ?_⟩
        have hc := hconv s₁ (v (Fin.last (n + 1))) lam hrec.1 (hmv _) hlam0 (le_of_lt hlam_lt)
        nlinarith [hrec.2, hgv (Fin.last (n + 1))]
  let w : Fin 6 → ℚ := fun k =>
    if h0 : k.val = 0 then 1 - 18 * ∑ i : Fin 5, (1 / 9 - s i)
    else 18 * (1 / 9 - s ⟨k.val - 1, by omega⟩)
  have hw_nn : ∀ k : Fin 6, 0 ≤ w k := by
    intro k; dsimp only [w]
    split_ifs with h0
    · linarith [hs.2]
    · have := hs.1 ⟨k.val - 1, by omega⟩; linarith
  have hw_sum : ∑ k : Fin 6, w k = 1 := by
    simp only [Fin.sum_univ_six, w, Fin.sum_univ_five]; norm_num; ring
  have hs_eq : (fun i => ∑ k : Fin 6, w k * sVert6 k i) = s := by
    funext i; fin_cases i <;> simp [Fin.sum_univ_six, w, sVert6, Fin.sum_univ_five] <;> ring
  rw [← hs_eq]
  exact (hcomb_aux 5 w sVert6 hw_nn hw_sum hsV hv).2

private lemma clause4a_rescaling :
    ∀ {ι : Type} [Fintype ι] (L_v M_br J_base : ℚ) (c E : ι → ℚ),
      J_base ≠ 1 →
      L_v + (1 - L_v) * J_base + (∑ k : ι, c k * E k) - M_br * J_base
        = (1 - J_base) * (L_v + (∑ k : ι, (c k / (1 - J_base)) * E k)
            - M_br * (J_base / (1 - J_base))) + J_base := by
  intro ι _ L_v M_br J_base c E hJ
  have h1J : 1 - J_base ≠ 0 := sub_ne_zero.mpr (Ne.symm hJ)
  have hsum : (1 - J_base) * ∑ k : ι, (c k / (1 - J_base)) * E k = ∑ k : ι, c k * E k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by field_simp [h1J]
  symm
  calc (1 - J_base) * (L_v + (∑ k : ι, (c k / (1 - J_base)) * E k) - M_br * (J_base / (1 - J_base))) + J_base
      = (1 - J_base) * L_v + ((1 - J_base) * ∑ k : ι, (c k / (1 - J_base)) * E k)
          - M_br * ((1 - J_base) * (J_base / (1 - J_base))) + J_base := by ring
    _ = (1 - J_base) * L_v + (∑ k : ι, c k * E k) - M_br * J_base + J_base := by
          rw [hsum]; field_simp [h1J]
    _ = L_v + (1 - L_v) * J_base + (∑ k : ι, c k * E k) - M_br * J_base := by ring

private lemma clause4b_case2_9endpoint_reduction :
    ∀ (A B A_M B5_M : ℕ) {ι : Type} [Fintype ι]
      (c t : ι → ℚ) (useSec : ι → Bool) (J_base K_bd : ℚ),
      3 ≤ A → 1 ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
      (∀ k, 0 ≤ c k) → 0 ≤ J_base → J_base < 1 →
      (∀ (sk : Fin 3) (k5 : Fin 3),
        let p5 := simplexCorner3 (1 / 3) k5
        thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert3 sk) p5.1 p5.2 ≤ K_bd) →
      ∀ (s : Fin 5 → ℚ) (v5R v5B : ℚ),
        Mod9CellWeights s → 0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
        thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s v5R v5B ≤ K_bd := by
  intro A B A_M B5_M ι _ c t useSec J_base K_bd hA hB hAM hBM hc hJ0 hJ1 h9 s v5R v5B hs hvR hvB hvSum
  have hc3 := clause3_secant35_convexity_interp A B A_M B5_M hA hB hAM hBM
  -- Step 1: reduce `(v5R, v5B)` to the 3 simplex corners `simplexCorner3 (1/3) k5` at fixed `s`
  refine simplex2_convex_le (S := 1 / 3) (by norm_num)
    (fun x y => thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s x y) K_bd ?_ ?_ hvR hvB hvSum
  · intro p₁ p₂ lam h0 h1
    unfold thm15Case2ObjRescaled
    have hLH_aff : case2HeadBound35 s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) =
        (1 - lam) * case2HeadBound35 s p₁.1 p₁.2 + lam * case2HeadBound35 s p₂.1 p₂.2 := by
      unfold case2HeadBound35; ring
    have hM_aff : branchMass35 s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) =
        (1 - lam) * branchMass35 s p₁.1 p₁.2 + lam * branchMass35 s p₂.1 p₂.2 := by
      unfold branchMass35; ring
    have hsum_conv :
        ∑ k : ι, c k * (if useSec k then secant35 A_M B5_M s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) (t k)
                        else branchExp35 A B s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) (t k)) ≤
        (1 - lam) * (∑ k : ι, c k * (if useSec k then secant35 A_M B5_M s p₁.1 p₁.2 (t k)
                                     else branchExp35 A B s p₁.1 p₁.2 (t k))) +
        lam * (∑ k : ι, c k * (if useSec k then secant35 A_M B5_M s p₂.1 p₂.2 (t k)
                               else branchExp35 A B s p₂.1 p₂.2 (t k))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hconv_k := hc3.1 s (t k) p₁ p₂ lam hs h0 h1
      cases huse : useSec k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := mul_le_mul_of_nonneg_left hconv_k.2 (hc k); linarith
      · simp only [↓reduceIte]
        have := mul_le_mul_of_nonneg_left hconv_k.1 (hc k); linarith
    dsimp only; rw [hLH_aff, hM_aff]; linarith
  · -- Step 2: for each fixed corner `p5 = simplexCorner3 (1/3) k5`, reduce `s` to `sVert6` -> `sVert3`
    intro k5
    set p5 := simplexCorner3 (1 / 3) k5
    have hp5_valid : 0 ≤ p5.1 ∧ 0 ≤ p5.2 ∧ p5.1 + p5.2 ≤ 1 / 3 := by
      fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hMpos : 0 < mod9M3 s := by linarith [(mod9_basic_bounds s hs).2.1]
    suffices hscaled : mod9M3 s * (thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s p5.1 p5.2 - K_bd) ≤ 0 by
      have hsub : thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s p5.1 p5.2 - K_bd ≤ 0 :=
        nonpos_of_mul_nonpos_right hscaled hMpos
      linarith
    refine mod9_convex_le_of_verts6
      (fun s' => mod9M3 s' * (thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s' p5.1 p5.2 - K_bd))
      0 ?_ ?_ s hs
    · intro s₁ s₂ lam hs₁ hs₂ h0 h1
      let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
      have hsM : Mod9CellWeights sM := by
        constructor
        · intro i; dsimp only [sM]; nlinarith [hs₁.1 i, hs₂.1 i]
        · have : ∑ i : Fin 5, (1 / 9 - sM i) =
              (1 - lam) * (∑ i : Fin 5, (1 / 9 - s₁ i)) + lam * (∑ i : Fin 5, (1 / 9 - s₂ i)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by dsimp only [sM]; ring
          rw [this]; nlinarith [hs₁.2, hs₂.2]
      have hM_eq : ∀ s' : Fin 5 → ℚ, Mod9CellWeights s' →
          mod9M3 s' * (thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s' p5.1 p5.2 - K_bd) =
            (1 - J_base) * (mod9SR s' * p5.1 + mod9SB s' * p5.2 + (1 / 3 : ℚ) * (max5 s' + 1 / 18))
            + (J_base - K_bd) * mod9M3 s'
            - J_base * (mod9SR s' * (1 - p5.1) + mod9SB s' * (1 - p5.2))
            + ∑ k : ι, c k * (mod9M3 s' * (if useSec k then secant35 A_M B5_M s' p5.1 p5.2 (t k)
                                           else branchExp35 A B s' p5.1 p5.2 (t k))) := by
        intro s' hs'
        have hMne : mod9M3 s' ≠ 0 := ne_of_gt (by linarith [(mod9_basic_bounds s' hs').2.1])
        have hmaxQ := (mod9_q_bounds s' hs').2.1
        unfold thm15Case2ObjRescaled case2HeadBound35 branchMass35 mod9QR mod9QB mod9A3
        dsimp only; rw [hmaxQ]
        have hsum_mul : mod9M3 s' * ∑ k : ι, c k *
            (if useSec k then secant35 A_M B5_M s' p5.1 p5.2 (t k) else branchExp35 A B s' p5.1 p5.2 (t k)) =
            ∑ k : ι, c k * (mod9M3 s' *
              (if useSec k then secant35 A_M B5_M s' p5.1 p5.2 (t k) else branchExp35 A B s' p5.1 p5.2 (t k))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have hlin1 : mod9M3 s' * (mod9SR s' / mod9M3 s' * p5.1 + mod9SB s' / mod9M3 s' * p5.2 +
            (1 / 3 : ℚ) * (max5 s' / mod9M3 s' + 1 / 18 / mod9M3 s')) =
            mod9SR s' * p5.1 + mod9SB s' * p5.2 + (1 / 3 : ℚ) * (max5 s' + 1 / 18) := by
          field_simp [hMne]
        have hlin2 : mod9M3 s' * (mod9SR s' / mod9M3 s' * (1 - p5.1) + mod9SB s' / mod9M3 s' * (1 - p5.2)) =
            mod9SR s' * (1 - p5.1) + mod9SB s' * (1 - p5.2) := by
          field_simp [hMne]
        calc mod9M3 s' * ((mod9SR s' / mod9M3 s' * p5.1 + mod9SB s' / mod9M3 s' * p5.2 +
                (1 / 3 : ℚ) * (max5 s' / mod9M3 s' + 1 / 18 / mod9M3 s')) +
                (1 - (mod9SR s' / mod9M3 s' * p5.1 + mod9SB s' / mod9M3 s' * p5.2 +
                  (1 / 3 : ℚ) * (max5 s' / mod9M3 s' + 1 / 18 / mod9M3 s'))) * J_base +
                (∑ k : ι, c k * (if useSec k then secant35 A_M B5_M s' p5.1 p5.2 (t k)
                                 else branchExp35 A B s' p5.1 p5.2 (t k))) -
                (mod9SR s' / mod9M3 s' * (1 - p5.1) + mod9SB s' / mod9M3 s' * (1 - p5.2)) * J_base - K_bd)
            = (1 - J_base) * (mod9M3 s' * (mod9SR s' / mod9M3 s' * p5.1 + mod9SB s' / mod9M3 s' * p5.2 +
                (1 / 3 : ℚ) * (max5 s' / mod9M3 s' + 1 / 18 / mod9M3 s'))) +
              (J_base - K_bd) * mod9M3 s' -
              J_base * (mod9M3 s' * (mod9SR s' / mod9M3 s' * (1 - p5.1) + mod9SB s' / mod9M3 s' * (1 - p5.2))) +
              mod9M3 s' * (∑ k : ι, c k * (if useSec k then secant35 A_M B5_M s' p5.1 p5.2 (t k)
                                           else branchExp35 A B s' p5.1 p5.2 (t k))) := by ring
          _ = _ := by rw [hlin1, hlin2, hsum_mul]
      rw [hM_eq sM hsM, hM_eq s₁ hs₁, hM_eq s₂ hs₂]
      have hM3_l : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
        unfold mod9M3; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hSR_l : mod9SR sM = (1 - lam) * mod9SR s₁ + lam * mod9SR s₂ := by unfold mod9SR; dsimp [sM]; ring
      have hSB_l : mod9SB sM = (1 - lam) * mod9SB s₁ + lam * mod9SB s₂ := by unfold mod9SB; dsimp [sM]; ring
      have hmax_c : (1 - J_base) * ((1 / 3 : ℚ) * max5 sM) ≤
          (1 - lam) * ((1 - J_base) * ((1 / 3 : ℚ) * max5 s₁)) +
          lam * ((1 - J_base) * ((1 / 3 : ℚ) * max5 s₂)) := by
        have h1 := max5_convex h0 h1 s₁ s₂
        have hpos : 0 ≤ (1 - J_base) * (1 / 3 : ℚ) := by linarith
        have := mul_le_mul_of_nonneg_left h1 hpos; linarith
      have hsum_c :
          ∑ k : ι, c k * (mod9M3 sM * (if useSec k then secant35 A_M B5_M sM p5.1 p5.2 (t k)
                                       else branchExp35 A B sM p5.1 p5.2 (t k))) ≤
          (1 - lam) * ∑ k : ι, c k * (mod9M3 s₁ * (if useSec k then secant35 A_M B5_M s₁ p5.1 p5.2 (t k)
                                                   else branchExp35 A B s₁ p5.1 p5.2 (t k))) +
          lam * ∑ k : ι, c k * (mod9M3 s₂ * (if useSec k then secant35 A_M B5_M s₂ p5.1 p5.2 (t k)
                                             else branchExp35 A B s₂ p5.1 p5.2 (t k))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk := hc3.2.1 p5.1 p5.2 (t k) s₁ s₂ lam hp5_valid.1 hp5_valid.2.1 hp5_valid.2.2 hs₁ hs₂ h0 h1
        cases huse : useSec k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := mul_le_mul_of_nonneg_left hk.2 (hc k); linarith
        · simp only [↓reduceIte]
          have := mul_le_mul_of_nonneg_left hk.1 (hc k); linarith
      have hlin_comb :
          (1 - J_base) * (mod9SR sM * p5.1 + mod9SB sM * p5.2 + (1 / 3 : ℚ) * (1 / 18))
            + (J_base - K_bd) * mod9M3 sM
            - J_base * (mod9SR sM * (1 - p5.1) + mod9SB sM * (1 - p5.2)) =
          (1 - lam) * ((1 - J_base) * (mod9SR s₁ * p5.1 + mod9SB s₁ * p5.2 + (1 / 3 : ℚ) * (1 / 18))
            + (J_base - K_bd) * mod9M3 s₁
            - J_base * (mod9SR s₁ * (1 - p5.1) + mod9SB s₁ * (1 - p5.2))) +
          lam * ((1 - J_base) * (mod9SR s₂ * p5.1 + mod9SB s₂ * p5.2 + (1 / 3 : ℚ) * (1 / 18))
            + (J_base - K_bd) * mod9M3 s₂
            - J_base * (mod9SR s₂ * (1 - p5.1) + mod9SB s₂ * (1 - p5.2))) := by
        rw [hM3_l, hSR_l, hSB_l]; ring
      linarith
    · -- Evaluate on all 6 vertices `sVert6 k` via branch-preserving permutations to `sVert3`!
      intro k6
      have hperm_obj : ∀ (σ : Equiv.Perm (Fin 5)) (s' : Fin 5 → ℚ),
          (∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) →
          thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (s' ∘ σ) p5.1 p5.2 =
          thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s' p5.1 p5.2 := by
        intro σ s' hσ
        unfold thm15Case2ObjRescaled
        have hp0 := hc3.2.2.1 σ s' p5.1 p5.2 0 hσ
        dsimp only; rw [hp0.2.2.1, hp0.2.2.2]
        congr 2; refine Finset.sum_congr rfl fun k _ => ?_
        have hpk := hc3.2.2.1 σ s' p5.1 p5.2 (t k) hσ
        cases useSec k <;> simp [hpk.1, hpk.2.1]
      have hM_nn : ∀ k : Fin 6, 0 ≤ mod9M3 (sVert6 k) := by
        intro k; fin_cases k <;> norm_num [mod9M3, sVert6, Fin.sum_univ_five]
      have hobj_le : thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert6 k6) p5.1 p5.2 ≤ K_bd := by
        fin_cases k6
        · exact h9 0 k5
        · exact h9 1 k5
        · change thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert6 2) p5.1 p5.2 ≤ K_bd
          have heq : sVert6 2 = sVert6 1 ∘ Equiv.swap (0 : Fin 5) 1 := by
            funext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
          rw [heq, hperm_obj (Equiv.swap 0 1) (sVert6 1) (fun i => by fin_cases i <;> decide)]
          exact h9 1 k5
        · change thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert6 3) p5.1 p5.2 ≤ K_bd
          have heq : sVert6 3 = sVert6 1 ∘ Equiv.swap (0 : Fin 5) 2 := by
            funext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
          rw [heq, hperm_obj (Equiv.swap 0 2) (sVert6 1) (fun i => by fin_cases i <;> decide)]
          exact h9 1 k5
        · exact h9 2 k5
        · change thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert6 5) p5.1 p5.2 ≤ K_bd
          have heq : sVert6 5 = sVert6 4 ∘ Equiv.swap (3 : Fin 5) 4 := by
            funext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
          rw [heq, hperm_obj (Equiv.swap 3 4) (sVert6 4) (fun i => by fin_cases i <;> decide)]
          exact h9 2 k5
      exact mul_nonpos_of_nonneg_of_nonpos (hM_nn k6) (sub_nonpos.mpr hobj_le)

private lemma clause4d_exact_constants :
    ((∀ (sk : Fin 3) (k5 : Fin 3),
        let p5 := simplexCorner3 (1 / 3) k5
        case2HeadBound35 (sVert3 sk) p5.1 p5.2 ≤ 1 / 3 ∧
        branchMass35 (sVert3 sk) p5.1 p5.2 ≤ 1 ∧
        1 / 10 ≤ branchMass35 (sVert3 sk) p5.1 p5.2 - (1 - case2HeadBound35 (sVert3 sk) p5.1 p5.2)) ∧
     secantTailUnif35 10 6 < 11 / 100000 ∧
     secantTailUnif35 16 10 < 2 / 10000000 ∧
     secantTailUnif35 18 12 < 2 / 100000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sk k5
    fin_cases sk <;> fin_cases k5 <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [case2HeadBound35, branchMass35, mod9QR, mod9QB, mod9Q, mod9SR, mod9SB,
        mod9M3, mod9A3, max5, sVert3, sVert6, simplexCorner3, Fin.sum_univ_five]
  · unfold secantTailUnif35 headCap headBudget; norm_num

  · unfold secantTailUnif35 headCap headBudget; norm_num
  · unfold secantTailUnif35 headCap headBudget; norm_num

-- ============================================================================
-- Section D.1: Factorization Helpers, Clause 2a, & Clause 2b
-- ============================================================================

private lemma headMod2_eq (H : Fin 2 → ℕ) : headMod2 H = 3 ^ (H 0) * 5 ^ (H 1) := by
  unfold headMod2 headTuple2; rw [Fin.prod_univ_two]; rfl

private lemma headMod2_pos (H : Fin 2 → ℕ) : 0 < headMod2 H := by
  rw [headMod2_eq]; positivity

private lemma factorization_headMod2 (H : Fin 2 → ℕ) :
    (headMod2 H).factorization 3 = H 0 ∧
    (headMod2 H).factorization 5 = H 1 ∧
    ∀ p : ℕ, p ≠ 3 → p ≠ 5 → (headMod2 H).factorization p = 0 := by
  rw [headMod2_eq, Nat.factorization_mul (by positivity) (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
      (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero]
  · simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
      (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3), zero_add]
  · intro p hp3 hp5
    simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
      (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne hp3,
      Finsupp.single_eq_of_ne hp5, add_zero]

private lemma extMod_pos (qAt eAt : ℕ → ℕ) (hq : ∀ k, 0 < qAt k) (k : ℕ) :
    0 < extMod qAt eAt k :=
  Finset.prod_pos fun j _ => pow_pos (hq j.val) (eAt j.val)

private lemma factorization_extMod (qAt eAt : ℕ → ℕ) (k : ℕ)
    (hq : ∀ j : Fin k, (qAt j.val).Prime)
    (hmono : ∀ i j : Fin k, i < j → qAt i.val < qAt j.val) (j : Fin k) :
    (extMod qAt eAt k).factorization (qAt j.val) = eAt j.val := by
  unfold extMod StageMod
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hq i).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single j]
  · rw [(hq j).factorization_pow, Finsupp.single_eq_same]
  · intro i _ hij
    rw [(hq i).factorization_pow]
    have hqne : qAt j.val ≠ qAt i.val := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ne_of_gt (hmono i j hlt)
      · exact ne_of_lt (hmono j i hgt)
    exact Finsupp.single_eq_of_ne hqne
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma factorization_extMod_eq_zero (qAt eAt : ℕ → ℕ) (k : ℕ)
    (hq : ∀ j : Fin k, (qAt j.val).Prime) (p : ℕ) (hp : ∀ j : Fin k, p ≠ qAt j.val) :
    (extMod qAt eAt k).factorization p = 0 := by
  unfold extMod StageMod
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hq i).ne_zero), Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [(hq i).factorization_pow, Finsupp.single_eq_of_ne (hp i)]

private def extTrunc {qAt eAt : ℕ → ℕ} {m : ℕ} (k : ℕ) (hkm : k ≤ m)
    (y : ExtPrefix qAt eAt m) : ExtPrefix qAt eAt k :=
  fun j => y ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩

private lemma seqDistProb35_marginal (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) (hq : ∀ k, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace2 H S)
    {k r : ℕ} (hkr : k ≤ r) (f : ExtPrefix qAt eAt k → ℚ) :
    (seqDistProb35 H qAt eAt m S hq δ hδ x r).exp (fun y => f (extTrunc k hkr y))
      = (seqDistProb35 H qAt eAt m S hq δ hδ x k).exp f := by
  induction r, hkr using Nat.le_induction with
  | base =>
    unfold FinProb.exp
    exact Finset.sum_congr rfl fun _ _ => rfl
  | succ r hkr ih =>
    let μ_r := seqDistProb35 H qAt eAt m S hq δ hδ x r
    let cond_r := fun y_pre => distortProb
      (unifFinProb (StageMod qAt eAt r) (pow_pos (hq r) (eAt r)))
      (StageHit35 H qAt eAt m S x r y_pre) (δ r) (hδ r).1 (hδ r).2
    have hstep : (extendExtPrefixProb μ_r cond_r).exp
        (fun y => f (extTrunc k (Nat.le_succ_of_le hkr) y)) =
        μ_r.exp (fun y_pre => f (extTrunc k hkr y_pre)) := by
      unfold FinProb.exp extendExtPrefixProb; dsimp only
      rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt r) _
        (fun p => μ_r.pmf p.1 * (cond_r p.1).pmf p.2 * f (extTrunc k hkr p.1))]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y_pre _ => ?_
        have hrew : ∀ z : Fin (StageMod qAt eAt r),
            μ_r.pmf y_pre * (cond_r y_pre).pmf z * f (extTrunc k hkr y_pre) =
            (μ_r.pmf y_pre * f (extTrunc k hkr y_pre)) * (cond_r y_pre).pmf z := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, (cond_r y_pre).sum_one, mul_one]
      · intro _; rfl
    exact hstep.trans ih

private lemma clause2a_extMatchesDiv_le :
    ∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (hvd : ValidStageDecomp35 H qAt eAt m S)
      (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
      (x : HeadSpace2 H S) (k : ℕ) (_hk : k ≤ m) (d : ℕ) (_hd0 : 0 < d)
      (_hdd : d ∣ extMod qAt eAt k) (a : ℤ),
    (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x k).prob (ExtMatchesDiv qAt eAt d a)
      ≤ ∏ i : Fin k, stageCap qAt δ i.val (d.factorization (qAt i.val)) := by
  intro S H qAt eAt m hvd δ hδ x k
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
      have hem_ne : extMod qAt eAt (k + 1) ≠ 0 := ne_of_gt (extMod_pos qAt eAt hvd.2.1 (k + 1))
      have hfac_le := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hd0) hem_ne).mpr hdd (qAt k)
      have hfac_em : (extMod qAt eAt (k + 1)).factorization (qAt k) = eAt k :=
        factorization_extMod qAt eAt (k + 1)
          (fun j => (hvd.2.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩).1)
          (fun i j hij => hvd.2.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
            ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ hij) (Fin.last k)
      rw [hfac_em] at hfac_le; exact hfac_le
    let e_k := d.factorization (qAt k)
    let d_pre := d / (qAt k) ^ e_k
    have hpow_dvd : (qAt k) ^ e_k ∣ d := Nat.ordProj_dvd d (qAt k)
    have hd_eq : d_pre * (qAt k) ^ e_k = d := Nat.div_mul_cancel hpow_dvd
    have hd_pre_pos : 0 < d_pre := by
      by_contra h0
      have hd_pre_0 : d_pre = 0 := Nat.eq_zero_of_not_pos h0
      rw [hd_pre_0, zero_mul] at hd_eq; exact (Nat.ne_of_gt hd0) hd_eq.symm
    have hd_pre_dvd : d_pre ∣ extMod qAt eAt k := by
      have hem_split : extMod qAt eAt (k + 1) = extMod qAt eAt k * (qAt k) ^ (eAt k) := by
        unfold extMod StageMod; rw [Fin.prod_univ_castSucc]; rfl
      rw [hem_split, ← hd_eq] at hdd
      have hcop_dpre : Nat.Coprime d_pre ((qAt k) ^ (eAt k)) := by
        refine Nat.Coprime.pow_right _ ?_
        rw [Nat.coprime_comm, hq_prime_k.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hq_prime_k (Nat.ne_of_gt hd0)
      exact hcop_dpre.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right d_pre _) hdd)
    have hfac_pre : ∀ i : Fin k, d_pre.factorization (qAt i.val) = d.factorization (qAt i.val) := by
      intro i
      have hqi_ne : qAt i.val ≠ qAt k :=
        ne_of_lt (hvd.2.2.2.1 ⟨i.val, lt_trans i.isLt hk_lt⟩ ⟨k, hk_lt⟩ i.isLt)
      rw [← hd_eq, Nat.factorization_mul (Nat.ne_of_gt hd_pre_pos) (pow_ne_zero _ hq_pos_k.ne'),
        Finsupp.add_apply, hq_prime_k.factorization_pow, Finsupp.single_eq_of_ne hqi_ne, add_zero]
    let μ_k := seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x k
    let cond_k := fun y_pre => distortProb
      (unifFinProb (StageMod qAt eAt k) (pow_pos hq_pos_k (eAt k)))
      (StageHit35 H qAt eAt m S x k y_pre) (δ k) (hδ k).1 (hδ k).2
    have hprob_split :
        (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x (k + 1)).prob (ExtMatchesDiv qAt eAt d a) =
        ∑ y_pre ∈ Finset.univ.filter (ExtMatchesDiv qAt eAt d_pre a),
          μ_k.pmf y_pre *
            (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a) := by
      change (extendExtPrefixProb μ_k cond_k).prob (ExtMatchesDiv qAt eAt d a) = _
      unfold FinProb.prob extendExtPrefixProb; dsimp only
      rw [Finset.sum_filter, Finset.sum_filter]
      rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt k) _
        (fun p => if ExtMatchesDiv qAt eAt d_pre a p.1 ∧
            (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (p.2.val : ℤ) - a
          then μ_k.pmf p.1 * (cond_k p.1).pmf p.2 else 0)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y_pre _ => ?_
        by_cases hy : ExtMatchesDiv qAt eAt d_pre a y_pre
        · simp only [hy, true_and, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
        · simp [hy]
      · intro y
        refine if_congr ?_ rfl rfl
        dsimp only [extPrefixEquiv, extInit, extLast, ExtMatchesDiv]
        constructor
        · intro hall
          refine ⟨fun i => ?_, hall (Fin.last k)⟩
          rw [hfac_pre i]; exact hall i.castSucc
        · rintro ⟨hpre, hlast⟩ i
          refine Fin.lastCases hlast (fun j => ?_) i
          dsimp only [Fin.val_castSucc]; rw [← hfac_pre j]; exact hpre j
    have hcond_cap : ∀ y_pre : ExtPrefix qAt eAt k,
        (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a)
          ≤ stageCap qAt δ k e_k := by
      intro y_pre; unfold stageCap
      by_cases he0 : e_k = 0
      · simp only [he0, ↓reduceIte]; exact finprob_prob_le_one _ _
      · simp only [he0, ↓reduceIte]
        have hcap := distortProb_prob_le_cap
          (unifFinProb (StageMod qAt eAt k) (pow_pos hq_pos_k (eAt k)))
          (StageHit35 H qAt eAt m S x k y_pre)
          (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a)
          (δ k) (hδ k).1 (hδ k).2
        have hunif := unifFinProb_inClass_prime_pow (qAt k) (eAt k) e_k hq_pos_k he_le a
        unfold StageMod at hcap; rw [hunif] at hcap
        have heq : (1 / (1 - δ k)) * (1 / (qAt k : ℚ) ^ e_k) = (1 / (1 - δ k)) / (qAt k : ℚ) ^ e_k := by ring
        rw [heq] at hcap; exact hcap
    have hcap_nonneg : 0 ≤ stageCap qAt δ k e_k := by
      unfold stageCap; split_ifs
      · norm_num
      · refine le_min zero_le_one ?_
        have h1d : 0 < 1 - δ k := by linarith [(hδ k).2]
        positivity
    rw [hprob_split, Fin.prod_univ_castSucc]
    calc ∑ y_pre ∈ Finset.univ.filter (ExtMatchesDiv qAt eAt d_pre a),
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x k).pmf y_pre *
              (cond_k y_pre).prob (fun z => (((qAt k) ^ e_k : ℕ) : ℤ) ∣ (z.val : ℤ) - a)
        ≤ ∑ y_pre ∈ Finset.univ.filter (ExtMatchesDiv qAt eAt d_pre a),
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x k).pmf y_pre * stageCap qAt δ k e_k :=
          Finset.sum_le_sum fun y_pre _ =>
            mul_le_mul_of_nonneg_left (hcond_cap y_pre) ((seqDistProb35 _ _ _ _ _ _ _ _ _ _).nonneg y_pre)
      _ = (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x k).prob (ExtMatchesDiv qAt eAt d_pre a) *
            stageCap qAt δ k e_k := by rw [← Finset.sum_mul]; rfl
      _ ≤ (∏ i : Fin k, stageCap qAt δ i.val (d_pre.factorization (qAt i.val))) * stageCap qAt δ k e_k :=
          mul_le_mul_of_nonneg_right (ih hk_le d_pre hd_pre_pos hd_pre_dvd a) hcap_nonneg
      _ = (∏ i : Fin k, stageCap qAt δ i.val (d.factorization (qAt i.val))) * stageCap qAt δ k e_k := by
          congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hfac_pre i]

private lemma coprime_prod_snd (a : ℕ) :
    ∀ (l : List (ℤ × ℕ)), (∀ b ∈ l, Nat.Coprime a b.2) → Nat.Coprime a (l.map Prod.snd).prod
  | [], _ => Nat.coprime_one_right a
  | b :: bs, h => by
    rw [List.map_cons, List.prod_cons]
    exact Nat.Coprime.mul_right (h b (List.mem_cons_self ..))
      (coprime_prod_snd a bs (fun x hx => h x (List.mem_cons_of_mem _ hx)))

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
      have hg := Nat.gcd_eq_gcd_ab hd.2 M; rw [hcop_M.gcd_eq_one] at hg; push_cast at hg; linarith
    let z : ℤ := hd.1 + (hd.2 : ℤ) * Nat.gcdA hd.2 M * (z_tl - hd.1)
    refine ⟨z, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with hp_eq | hptl
    · rw [hp_eq]; exact ⟨Nat.gcdA hd.2 M * (z_tl - hd.1), by dsimp only [z]; ring⟩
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
      rw [hsum]; exact dvd_add hp_diff hp_tl

private lemma exists_crt_lift_head_ext_35 (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp35 H qAt eAt m S)
    (x : HeadSpace2 H S) (y : ExtPrefix qAt eAt m) :
    ∃ z : ℤ,
      (∀ i : Fin 2, (((headTuple2 i) ^ (H i) : ℕ) : ℤ) ∣ z - ((x i).1.val : ℤ)) ∧
      (∀ j : Fin m, (((qAt j.val) ^ (eAt j.val) : ℕ) : ℤ) ∣ z - ((y j).val : ℤ)) := by
  let L_H : List (ℤ × ℕ) := (List.finRange 2).map (fun i => (((x i).1.val : ℤ), (headTuple2 i) ^ (H i)))
  let L_E : List (ℤ × ℕ) := (List.finRange m).map (fun j => (((y j).val : ℤ), (qAt j.val) ^ (eAt j.val)))
  have hpw_H : L_H.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange 2).imp_of_mem ?_
    intro i j _ _ hne; refine Nat.Coprime.pow (H i) (H j) ?_
    fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | decide
  have hpw_E : L_E.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp_of_mem ?_
    intro i j _ _ hne; refine Nat.Coprime.pow (eAt i.val) (eAt j.val) ?_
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
    have hq7 : 7 ≤ qAt j.val := (hvd.2.2.1 j).2.1
    fin_cases i
    · exact (Nat.coprime_primes (by norm_num [headTuple2]) (hvd.2.2.1 j).1).mpr (by dsimp [headTuple2]; omega)
    · exact (Nat.coprime_primes (by norm_num [headTuple2]) (hvd.2.2.1 j).1).mpr (by dsimp [headTuple2]; omega)
  rcases exists_crt_list (L_H ++ L_E) (List.pairwise_append.mpr ⟨hpw_H, hpw_E, hpw_cross⟩) with ⟨z, hz⟩
  refine ⟨z, fun i => ?_, fun j => ?_⟩
  · exact hz (((x i).1.val : ℤ), (headTuple2 i) ^ (H i))
      (List.mem_append_left L_E (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  · exact hz (((y j).val : ℤ), (qAt j.val) ^ (eAt j.val))
      (List.mem_append_right L_H (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

private lemma active_head_and_ext_of_inClass_crt_35 (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp35 H qAt eAt m S)
    (x : HeadSpace2 H S) (y : ExtPrefix qAt eAt m) (z : ℤ)
    (hzH : ∀ i : Fin 2, (((headTuple2 i) ^ (H i) : ℕ) : ℤ) ∣ z - ((x i).1.val : ℤ))
    (hzE : ∀ j : Fin m, (((qAt j.val) ^ (eAt j.val) : ℕ) : ℤ) ∣ z - ((y j).val : ℤ))
    (c : Row) (hcS : c ∈ S) (hc_pos : 0 < c.2) (hin : InClass c z) :
    ActiveOnHead2 H S x c ∧
    ∀ j : Fin m, (((qAt j.val) ^ (c.2.factorization (qAt j.val)) : ℕ) : ℤ) ∣ ((y j).val : ℤ) - c.1 := by
  have hdvd_tot := hvd.2.2.2.2 c hcS
  have hhm_ne : headMod2 H ≠ 0 := ne_of_gt (headMod2_pos H)
  have hem_ne : extMod qAt eAt m ≠ 0 := ne_of_gt (extMod_pos qAt eAt hvd.2.1 m)
  have hfac_le := (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hc_pos) (mul_ne_zero hhm_ne hem_ne)).mpr hdvd_tot
  constructor
  · intro i
    have hle_i : c.2.factorization (headTuple2 i) ≤ H i := by
      have := hvd.1.2.2 c hcS
      fin_cases i
      · exact this.1
      · exact this.2
    have hd1 : (((headTuple2 i) ^ (c.2.factorization (headTuple2 i)) : ℕ) : ℤ) ∣ z - c.1 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.ordProj_dvd c.2 (headTuple2 i))) hin
    have hd2 : (((headTuple2 i) ^ (c.2.factorization (headTuple2 i)) : ℕ) : ℤ) ∣ z - ((x i).1.val : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow (headTuple2 i) hle_i)) (hzH i)
    have hsub : ((x i).1.val : ℤ) - c.1 = (z - c.1) - (z - ((x i).1.val : ℤ)) := by ring
    rw [hsub]; exact dvd_sub hd1 hd2
  · intro j
    have hle_j : c.2.factorization (qAt j.val) ≤ eAt j.val := by
      have h1 := hfac_le (qAt j.val)
      have hq7 := (hvd.2.2.1 j).2.1
      rw [Nat.factorization_mul hhm_ne hem_ne, Finsupp.add_apply,
        (factorization_headMod2 H).2.2 (qAt j.val) (by omega) (by omega), zero_add,
        factorization_extMod qAt eAt m (fun k => (hvd.2.2.1 k).1) hvd.2.2.2.1 j] at h1
      exact h1
    have hd1 : (((qAt j.val) ^ (c.2.factorization (qAt j.val)) : ℕ) : ℤ) ∣ z - c.1 :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.ordProj_dvd c.2 (qAt j.val))) hin
    have hd2 : (((qAt j.val) ^ (c.2.factorization (qAt j.val)) : ℕ) : ℤ) ∣ z - ((y j).val : ℤ) :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow (qAt j.val) hle_j)) (hzE j)
    have hsub : ((y j).val : ℤ) - c.1 = (z - c.1) - (z - ((y j).val : ℤ)) := by ring
    rw [hsub]; exact dvd_sub hd1 hd2

private lemma live_fibre_stage_union_covers_35 (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hvd : ValidStageDecomp35 H qAt eAt m S) (hcov : CoversAllInt S)
    (x : HeadSpace2 H S) (hlive : liveHeadFibre2 H S x) (y : ExtPrefix qAt eAt m) :
    ∃ j : Fin m, StageHit35 H qAt eAt m S x j.val
      (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j) := by
  rcases exists_crt_lift_head_ext_35 H qAt eAt m S hvd x y with ⟨z, hzH, hzE⟩
  rcases hcov z with ⟨c, hcS, hin⟩
  have hc_pos : 0 < c.2 :=
    Nat.pos_of_dvd_of_pos (hvd.2.2.2.2 c hcS) (mul_pos (headMod2_pos H) (extMod_pos qAt eAt hvd.2.1 m))
  rcases active_head_and_ext_of_inClass_crt_35 H qAt eAt m S hvd x y z hzH hzE c hcS hc_pos hin with
    ⟨hact, hext⟩
  have hnot_head : ¬ (c.2 ∣ headMod2 H) := by
    intro hdvd_H
    by_cases hpure : ∃ i : Fin 2, c.2 ∣ (headTuple2 i) ^ (H i)
    · rcases hpure with ⟨i, hpi⟩
      have hsurv := (Finset.mem_filter.mp (x i).2).2 c hcS hpi
      have hp_prime : (headTuple2 i).Prime := by fin_cases i <;> norm_num [headTuple2]
      have hd_in : InClass c ((x i).1.val : ℤ) := by
        have hce : c.2 = (headTuple2 i) ^ (c.2.factorization (headTuple2 i)) := by
          rcases (Nat.dvd_prime_pow hp_prime).mp hpi with ⟨e, _, hceq⟩
          rw [hceq, hp_prime.factorization_pow, Finsupp.single_eq_same]
        unfold InClass; rw [hce]; exact hact i
      exact hsurv hd_in
    · push Not at hpure; exact hlive ⟨c, hcS, hdvd_H, hpure, hact⟩
  let activeStages : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => qAt j.val ∣ c.2)
  have hne_st : activeStages.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcop_E : Nat.Coprime c.2 (extMod qAt eAt m) := by
      unfold extMod StageMod
      refine Nat.Coprime.prod_right fun j _ => Nat.Coprime.pow_right _ ?_
      rw [Nat.coprime_comm, (hvd.2.2.1 j).1.coprime_iff_not_dvd]
      intro hd
      have hmem : j ∈ activeStages := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩
      rw [hemp] at hmem; exact Finset.notMem_empty j hmem
    exact hnot_head (hcop_E.dvd_of_dvd_mul_right (hvd.2.2.2.2 c hcS))
  let jmax : Fin m := activeStages.max' hne_st
  have hjmax_dvd : qAt jmax.val ∣ c.2 := (Finset.mem_filter.mp (Finset.max'_mem activeStages hne_st)).2
  have hjmax_max : ∀ j : Fin m, jmax.val < j.val → ¬ (qAt j.val ∣ c.2) := by
    intro j hlt hd
    have hle : j ≤ jmax := Finset.le_max' activeStages j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩)
    exact absurd hlt (not_lt.mpr hle)
  refine ⟨jmax, c, hcS, hact, ⟨jmax.isLt, hjmax_dvd, hjmax_max⟩, ?_, hext jmax⟩
  intro i; exact hext ⟨i.val, lt_trans i.isLt jmax.isLt⟩

private lemma seqDistProb35_prob_fullHit (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) (hq : ∀ k, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k, 0 ≤ δ k ∧ δ k < 1) (x : HeadSpace2 H S) (j : Fin m) :
    (seqDistProb35 H qAt eAt m S hq δ hδ x m).prob
        (fun y => StageHit35 H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j))
      = (seqDistProb35 H qAt eAt m S hq δ hδ x j.val).exp
          (fun y_pre =>
            hinge (stageCovFrac35 H qAt eAt m S hq x j.val y_pre - δ j.val) / (1 - δ j.val)) := by
  have hj1 : j.val + 1 ≤ m := j.isLt
  let μ_m := seqDistProb35 H qAt eAt m S hq δ hδ x m
  let μ_j := seqDistProb35 H qAt eAt m S hq δ hδ x j.val
  let cond_j := fun y_pre => distortProb
    (unifFinProb (StageMod qAt eAt j.val) (pow_pos (hq j.val) (eAt j.val)))
    (StageHit35 H qAt eAt m S x j.val y_pre) (δ j.val) (hδ j.val).1 (hδ j.val).2
  let g : ExtPrefix qAt eAt (j.val + 1) → ℚ := fun y1 =>
    indQ (StageHit35 H qAt eAt m S x j.val (extInit y1) (extLast y1))
  have hprob_exp : μ_m.prob
      (fun y => StageHit35 H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j)) =
      μ_m.exp (fun y => g (extTrunc (j.val + 1) hj1 y)) := by
    unfold FinProb.prob FinProb.exp g indQ; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : StageHit35 H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j)
    · have h' : StageHit35 H qAt eAt m S x j.val (extInit (extTrunc (j.val + 1) hj1 y))
          (extLast (extTrunc (j.val + 1) hj1 y)) := h
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬ StageHit35 H qAt eAt m S x j.val (extInit (extTrunc (j.val + 1) hj1 y))
          (extLast (extTrunc (j.val + 1) hj1 y)) := h
      simp only [h, h', ↓reduceIte]; ring
  have hmarg := seqDistProb35_marginal H qAt eAt m S hq δ hδ x hj1 g
  have hstep : (extendExtPrefixProb μ_j cond_j).exp g =
      μ_j.exp (fun y_pre =>
        hinge (stageCovFrac35 H qAt eAt m S hq x j.val y_pre - δ j.val) / (1 - δ j.val)) := by
    unfold FinProb.exp extendExtPrefixProb g; dsimp only
    rw [Fintype.sum_equiv (extPrefixEquiv qAt eAt j.val) _
      (fun p => μ_j.pmf p.1 * (cond_j p.1).pmf p.2 * indQ (StageHit35 H qAt eAt m S x j.val p.1 p.2))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y_pre _ => ?_
      have hinner : ∑ z : Fin (StageMod qAt eAt j.val),
          μ_j.pmf y_pre * (cond_j y_pre).pmf z * indQ (StageHit35 H qAt eAt m S x j.val y_pre z) =
          μ_j.pmf y_pre * (cond_j y_pre).prob (StageHit35 H qAt eAt m S x j.val y_pre) := by
        unfold FinProb.prob indQ; rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      rw [hinner, distortProb_prob_B]; rfl
    · intro _; rfl
  exact hprob_exp.trans (hmarg.trans hstep)

private lemma clause2b_master_covering_ineq :
    ∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
      (hvd : ValidStageDecomp35 H qAt eAt m S)
      (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1),
    CoversAllInt S →
    1 ≤ (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
        + ∑ j : Fin m,
            ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
              ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S),
                (crtFibreMeasure2 H S hne).pmf x *
                  (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                    (fun y_pre =>
                      hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                        - ((qAt j.val : ℚ) - 1) * δ j.val)) := by
  intro S H qAt eAt m hne hvd δ hδ hcov
  have hlive_bound : ∀ x : HeadSpace2 H S, liveHeadFibre2 H S x →
      1 ≤ ∑ j : Fin m,
        (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
          (fun y_pre =>
            hinge (stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val) / (1 - δ j.val)) := by
    intro x hlive
    let μ_m := seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x m
    let FullHit : Fin m → ExtPrefix qAt eAt m → Prop := fun j y =>
      StageHit35 H qAt eAt m S x j.val (extTrunc j.val (Nat.le_of_lt j.isLt) y) (y j)
    have h1 : (1 : ℚ) ≤ ∑ j : Fin m, μ_m.prob (FullHit j) := by
      rw [← μ_m.sum_one]
      unfold FinProb.prob; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      rcases live_fibre_stage_union_covers_35 H qAt eAt m S hvd hcov x hlive y with ⟨j0, hj0⟩
      calc μ_m.pmf y = (if FullHit j0 y then μ_m.pmf y else 0) := by simp [FullHit, hj0]
        _ ≤ ∑ j : Fin m, if FullHit j y then μ_m.pmf y else 0 :=
            Finset.single_le_sum (f := fun j : Fin m => if FullHit j y then μ_m.pmf y else 0)
              (fun j _ => by split_ifs <;> [exact μ_m.nonneg y; exact le_refl 0]) (Finset.mem_univ j0)
    simp_rw [← seqDistProb35_prob_fullHit H qAt eAt m S hvd.2.1 δ hδ x]
    exact h1
  let μ_H := crtFibreMeasure2 H S hne
  have hpart : μ_H.prob (hitHeadMixed2 H S) + μ_H.prob (liveHeadFibre2 H S) = 1 := by
    unfold FinProb.prob liveHeadFibre2
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (hitHeadMixed2 H S) μ_H.pmf]
    exact μ_H.sum_one
  have hscale : ∀ (j : Fin m) (x : HeadSpace2 H S),
      (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
        (fun y_pre => hinge (stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val) / (1 - δ j.val)) =
      ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
        (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
          (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
            - ((qAt j.val : ℚ) - 1) * δ j.val)) := by
    intro j x
    have hq1 : (0 : ℚ) < (qAt j.val : ℚ) - 1 := by
      have : (7 : ℚ) ≤ (qAt j.val : ℚ) := by exact_mod_cast (hvd.2.2.1 j).2.1
      linarith
    have h1d : 0 < 1 - δ j.val := by linarith [(hδ j.val).2]
    unfold FinProb.exp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y_pre _ => ?_
    dsimp only
    have hmul : ((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
        - ((qAt j.val : ℚ) - 1) * δ j.val =
        ((qAt j.val : ℚ) - 1) * (stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val) := by ring
    rw [hmul, hinge_mul_nonneg (le_of_lt hq1)]
    field_simp [ne_of_gt hq1, ne_of_gt h1d]
  have hlive_sum : μ_H.prob (liveHeadFibre2 H S) ≤
      ∑ j : Fin m, ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
        ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S),
          μ_H.pmf x * (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
            (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
              - ((qAt j.val : ℚ) - 1) * δ j.val)) := by
    calc μ_H.prob (liveHeadFibre2 H S)
        = ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x * 1 := by
          unfold FinProb.prob; simp
      _ ≤ ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x *
            ∑ j : Fin m, (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre => hinge (stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val) / (1 - δ j.val)) :=
          Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (hlive_bound x (Finset.mem_filter.mp hx).2) (μ_H.nonneg x)
      _ = ∑ j : Fin m, ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x *
            (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
              (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                  - ((qAt j.val : ℚ) - 1) * δ j.val))) := by
          simp_rw [hscale, Finset.mul_sum]; rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  linarith

-- ============================================================================
-- Section D.2a: Stage-`j` Divisor Identities & Exterior Alignment
-- ============================================================================

private def extInd (qAt : ℕ → ℕ) (δ : ℕ → ℚ) {j : ℕ} (G_j : Fin j → UnitGrid)
    (d' : ℕ) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  ∏ i : Fin j, indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val (d'.factorization (qAt i.val)))

private lemma extInd_nonneg (qAt : ℕ → ℕ) (δ : ℕ → ℚ) {j : ℕ} (G_j : Fin j → UnitGrid)
    (d' : ℕ) (u : ∀ i : Fin j, Fin (G_j i).m) :
    0 ≤ extInd qAt δ G_j d' u :=
  Finset.prod_nonneg fun _ _ => indQ_nonneg _

private lemma unitGrid_b_le_one (G : UnitGrid) (k : Fin (G.m + 1)) : G.b k ≤ 1 := by
  calc G.b k ≤ G.b (Fin.last G.m) := G.mono (Fin.le_last k)
    _ = 1 := G.b_last

private lemma extInd_one (qAt : ℕ → ℕ) (δ : ℕ → ℚ) {j : ℕ} (G_j : Fin j → UnitGrid)
    (u : ∀ i : Fin j, Fin (G_j i).m) :
    extInd qAt δ G_j 1 u = 1 := by
  unfold extInd
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, stageCap, ↓reduceIte]
  unfold indQ; simp [unitGrid_b_le_one]

private lemma divisors_extMod_sums (qAt eAt : ℕ → ℕ) (m : ℕ)
    (hq : ∀ j : Fin m, (qAt j.val).Prime ∧ 7 ≤ qAt j.val ∧ 1 ≤ eAt j.val)
    (hmono : ∀ i j : Fin m, i < j → qAt i.val < qAt j.val)
    (δ : ℕ → ℚ) (j : Fin m) (G_j : Fin j.val → UnitGrid)
    (u : ∀ i : Fin j.val, Fin (G_j i).m) :
    (∑ d' ∈ (extMod qAt eAt j.val).divisors, extInd qAt δ G_j d' u =
        alignedExtTot qAt eAt δ j.val G_j u) ∧
    (∑ d' ∈ (extMod qAt eAt j.val).divisors.filter Squarefree, extInd qAt δ G_j d' u =
        alignedExtSqf qAt δ j.val G_j u) ∧
    (∑ d' ∈ (extMod qAt eAt j.val).divisors.filter (fun d' => 1 < d' ∧ Squarefree d'),
        (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ)) * extInd qAt δ G_j d' u =
        sfShiftA qAt δ j.val G_j u) ∧
    (∑ p ∈ ((extMod qAt eAt j.val).divisors ×ˢ Finset.Icc 1 (eAt j.val)).filter
        (fun p => p.1 = 1 ∨ ¬ Squarefree p.1 ∨ 2 ≤ p.2),
        (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u
      ≤ sfWeightW qAt eAt δ j.val G_j u) ∧
    (1 ≤ sfWeightW qAt eAt δ j.val G_j u) := by
  have hqp : ∀ i : Fin j.val, (qAt i.val).Prime := fun i => (hq ⟨i.val, lt_trans i.isLt j.isLt⟩).1
  have hmo : ∀ i₁ i₂ : Fin j.val, i₁ < i₂ → qAt i₁.val < qAt i₂.val := fun i₁ i₂ hlt =>
    hmono ⟨i₁.val, lt_trans i₁.isLt j.isLt⟩ ⟨i₂.val, lt_trans i₂.isLt j.isLt⟩ hlt
  have hem_pos : 0 < extMod qAt eAt j.val := Finset.prod_pos fun i _ => pow_pos (hqp i).pos _
  have hem_ne : extMod qAt eAt j.val ≠ 0 := ne_of_gt hem_pos
  -- Bijection between exponent tuples `e : ∀ i : Fin j.val, Fin (eAt i.val + 1)` and `(extMod ...).divisors`:
  let prodOf : (∀ i : Fin j.val, Fin (eAt i.val + 1)) → ℕ :=
    fun v => ∏ i : Fin j.val, (qAt i.val) ^ (v i).val
  have hprod_pos : ∀ v, 0 < prodOf v := fun v => Finset.prod_pos fun i _ => pow_pos (hqp i).pos _
  have hprod_fac : ∀ v (i : Fin j.val), (prodOf v).factorization (qAt i.val) = (v i).val := by
    intro v i
    unfold prodOf
    rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ (hqp k).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · rw [(hqp i).factorization_pow, Finsupp.single_eq_same]
    · intro k _ hki
      rw [(hqp k).factorization_pow]
      have hqne : qAt i.val ≠ qAt k.val := by
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · exact ne_of_gt (hmo k i hlt)
        · exact ne_of_lt (hmo i k hgt)
      exact Finsupp.single_eq_of_ne hqne
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hprod_fac_other : ∀ v (p : ℕ), (∀ i : Fin j.val, p ≠ qAt i.val) → (prodOf v).factorization p = 0 := by
    intro v p hp
    unfold prodOf
    rw [Nat.factorization_prod (fun k _ => pow_ne_zero _ (hqp k).ne_zero), Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [(hqp k).factorization_pow, Finsupp.single_eq_of_ne (hp k)]
  have hprod_dvd : ∀ v, prodOf v ∈ (extMod qAt eAt j.val).divisors := by
    intro v
    rw [Nat.mem_divisors]
    refine ⟨?_, hem_ne⟩
    unfold prodOf extMod StageMod
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.pow_dvd_pow (qAt i.val) (Nat.lt_succ_iff.mp (v i).isLt)
  have hprod_inj : Function.Injective prodOf := by
    intro v₁ v₂ heq
    funext i; apply Fin.ext
    rw [← hprod_fac v₁ i, ← hprod_fac v₂ i, heq]
  have hprod_surj : ∀ d' ∈ (extMod qAt eAt j.val).divisors, ∃ v, prodOf v = d' := by
    intro d' hd'
    rcases Nat.mem_divisors.mp hd' with ⟨hdd, _⟩
    have hd0 : d' ≠ 0 := ne_zero_of_dvd_ne_zero hem_ne hdd
    have hfle := (Nat.factorization_le_iff_dvd hd0 hem_ne).mpr hdd
    let v : ∀ i : Fin j.val, Fin (eAt i.val + 1) := fun i =>
      ⟨d'.factorization (qAt i.val), Nat.lt_succ_of_le (by
        have := hfle (qAt i.val)
        rwa [factorization_extMod qAt eAt j.val hqp hmo i] at this)⟩
    refine ⟨v, Nat.eq_of_factorization_eq (ne_of_gt (hprod_pos v)) hd0 fun p => ?_⟩
    by_cases hp : ∃ i : Fin j.val, p = qAt i.val
    · rcases hp with ⟨i, rfl⟩; exact hprod_fac v i
    · push Not at hp
      rw [hprod_fac_other v p hp]
      have h0 := hfle p
      rw [factorization_extMod_eq_zero qAt eAt j.val hqp p hp] at h0
      exact (Nat.eq_zero_of_le_zero h0).symm
  have htot : ∑ d' ∈ (extMod qAt eAt j.val).divisors, extInd qAt δ G_j d' u =
      alignedExtTot qAt eAt δ j.val G_j u := by
    have himg : (extMod qAt eAt j.val).divisors = Finset.univ.image prodOf := by
      ext d'; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hprod_surj d', fun ⟨v, hv⟩ => hv ▸ hprod_dvd v⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => hprod_inj h)]
    unfold alignedExtTot
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold extInd
    exact Finset.prod_congr rfl fun i _ => by rw [hprod_fac v i]
  -- Squarefree bijection using `v : Fin j.val → Fin 2` (`1 ≤ eAt i.val` from `hq`):
  let prodSqf : (Fin j.val → Fin 2) → ℕ :=
    fun v => ∏ i : Fin j.val, (qAt i.val) ^ (v i).val
  have hsqf_embed : ∀ v : Fin j.val → Fin 2,
      prodSqf v = prodOf (fun i => ⟨(v i).val, by
        have h1 : 1 ≤ eAt i.val := (hq ⟨i.val, lt_trans i.isLt j.isLt⟩).2.2
        have h2 := (v i).isLt; omega⟩) := fun _ => rfl
  have hsqf_mem : ∀ v : Fin j.val → Fin 2,
      prodSqf v ∈ (extMod qAt eAt j.val).divisors.filter Squarefree := by
    intro v
    rw [Finset.mem_filter]
    refine ⟨hsqf_embed v ▸ hprod_dvd _, ?_⟩
    rw [Nat.squarefree_iff_factorization_le_one (ne_of_gt (hsqf_embed v ▸ hprod_pos _))]
    intro p
    by_cases hp : ∃ i : Fin j.val, p = qAt i.val
    · rcases hp with ⟨i, rfl⟩
      rw [hsqf_embed v, hprod_fac]; exact Nat.le_of_lt_succ (v i).isLt
    · push Not at hp
      rw [hsqf_embed v, hprod_fac_other _ p hp]; decide
  have hsqf_inj : Function.Injective prodSqf := by
    intro v₁ v₂ heq
    let w₁ : (i : Fin j.val) → Fin (eAt i.val + 1) := fun i => ⟨(v₁ i).val, by
      have h1 : 1 ≤ eAt i.val := (hq ⟨i.val, lt_trans i.isLt j.isLt⟩).2.2
      have h2 := (v₁ i).isLt; omega⟩
    let w₂ : (i : Fin j.val) → Fin (eAt i.val + 1) := fun i => ⟨(v₂ i).val, by
      have h1 : 1 ≤ eAt i.val := (hq ⟨i.val, lt_trans i.isLt j.isLt⟩).2.2
      have h2 := (v₂ i).isLt; omega⟩
    have h1 : w₁ = w₂ := hprod_inj (by change prodSqf v₁ = prodSqf v₂; exact heq)
    funext i; apply Fin.ext
    exact congrArg (Fin.val : Fin (eAt i.val + 1) → ℕ) (congrFun h1 i)
  have hsqf_surj : ∀ d' ∈ (extMod qAt eAt j.val).divisors.filter Squarefree, ∃ v : Fin j.val → Fin 2, prodSqf v = d' := by
    intro d' hd'
    rcases Finset.mem_filter.mp hd' with ⟨hdv, hsq⟩
    rcases hprod_surj d' hdv with ⟨v, rfl⟩
    have hle1 := (Nat.squarefree_iff_factorization_le_one (ne_of_gt (hprod_pos v))).mp hsq
    let w : Fin j.val → Fin 2 := fun i => ⟨(v i).val, by
      have := hle1 (qAt i.val); rw [hprod_fac v i] at this; omega⟩
    refine ⟨w, ?_⟩
    unfold prodSqf prodOf; rfl
  have hsqf : ∑ d' ∈ (extMod qAt eAt j.val).divisors.filter Squarefree, extInd qAt δ G_j d' u =
      alignedExtSqf qAt δ j.val G_j u := by
    have himg : (extMod qAt eAt j.val).divisors.filter Squarefree = Finset.univ.image prodSqf := by
      ext d'; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hsqf_surj d', fun ⟨v, hv⟩ => hv ▸ hsqf_mem v⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => hsqf_inj h)]
    unfold alignedExtSqf
    have h2 : ∀ i : Fin j.val,
        1 + indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val 1) =
        ∑ a : Fin 2, indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val a.val) := by
      intro i; rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, stageCap, ↓reduceIte]
      have : indQ ((G_j i).b (u i).succ ≤ 1) = 1 := by unfold indQ; simp [unitGrid_b_le_one]
      rw [this]
      rfl
    simp_rw [h2]; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold extInd
    exact Finset.prod_congr rfl fun i _ => by rw [hsqf_embed v, hprod_fac]
  have h1_mem_div : 1 ∈ (extMod qAt eAt j.val).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hem_ne⟩
  have h1_mem_sqf : 1 ∈ (extMod qAt eAt j.val).divisors.filter Squarefree :=
    Finset.mem_filter.mpr ⟨h1_mem_div, squarefree_one⟩
  have hsqf_split : (extMod qAt eAt j.val).divisors.filter Squarefree =
      insert 1 ((extMod qAt eAt j.val).divisors.filter (fun d' => 1 < d' ∧ Squarefree d')) := by
    ext d'; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hdv, hsq⟩
      have hd0 : 0 < d' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdv).1 hem_pos
      by_cases h1 : d' = 1
      · exact Or.inl h1
      · exact Or.inr ⟨hdv, by omega, hsq⟩
    · rintro (rfl | ⟨hdv, _, hsq⟩)
      · exact ⟨h1_mem_div, squarefree_one⟩
      · exact ⟨hdv, hsq⟩
  have hsqf_gt1 : ∑ d' ∈ (extMod qAt eAt j.val).divisors.filter (fun d' => 1 < d' ∧ Squarefree d'),
      extInd qAt δ G_j d' u = alignedExtSqf qAt δ j.val G_j u - 1 := by
    have h1 := hsqf
    rw [hsqf_split, Finset.sum_insert (by simp), extInd_one] at h1
    linarith
  have hshift : ∑ d' ∈ (extMod qAt eAt j.val).divisors.filter (fun d' => 1 < d' ∧ Squarefree d'),
      (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ)) * extInd qAt δ G_j d' u =
      sfShiftA qAt δ j.val G_j u := by
    rw [← Finset.mul_sum, hsqf_gt1]; rfl
  -- Now prove `alignedExtSqf ≥ 1`, `alignedExtTot ≥ alignedExtSqf`, `sfWeightW ≥ 1`, and `allowedPairs ≤ sfWeightW`:
  have hsqf_ge1 : 1 ≤ alignedExtSqf qAt δ j.val G_j u := by
    unfold alignedExtSqf
    have haux : ∀ s : Finset (Fin j.val),
        1 ≤ ∏ i ∈ s, (1 + indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val 1)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ 1 + indQ ((G_j a).b (u a).succ ≤ stageCap qAt δ a.val 1) := by
          linarith [indQ_nonneg ((G_j a).b (u a).succ ≤ stageCap qAt δ a.val 1)]
        nlinarith
    exact haux Finset.univ
  have htot_ge_sqf : alignedExtSqf qAt δ j.val G_j u ≤ alignedExtTot qAt eAt δ j.val G_j u := by
    rw [← hsqf, ← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d' _ _ => extInd_nonneg _ _ _ _ _)
  have hq7 : 7 ≤ qAt j.val := (hq j).2.1
  have hqQ : (7 : ℚ) ≤ (qAt j.val : ℚ) := by exact_mod_cast hq7
  have hW_ge1 : 1 ≤ sfWeightW qAt eAt δ j.val G_j u := by
    unfold sfWeightW
    have h1 : 0 ≤ (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ)) *
        (alignedExtTot qAt eAt δ j.val G_j u - alignedExtSqf qAt δ j.val G_j u) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 : 0 ≤ (1 / (qAt j.val : ℚ)) * (alignedExtTot qAt eAt δ j.val G_j u - 1) :=
      mul_nonneg (div_nonneg zero_le_one (by linarith)) (by linarith)
    linarith
  have hallow : ∑ p ∈ ((extMod qAt eAt j.val).divisors ×ˢ Finset.Icc 1 (eAt j.val)).filter
      (fun p => p.1 = 1 ∨ ¬ Squarefree p.1 ∨ 2 ≤ p.2),
      (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u
      ≤ sfWeightW qAt eAt δ j.val G_j u := by
    let D_all := (extMod qAt eAt j.val).divisors
    let D_nsq := D_all.filter (fun d' => ¬ Squarefree d')
    let D_gt1 := D_all.filter (fun d' => d' ≠ 1)
    have hsum_nsq : ∑ d' ∈ D_nsq, extInd qAt δ G_j d' u =
        alignedExtTot qAt eAt δ j.val G_j u - alignedExtSqf qAt δ j.val G_j u := by
      have hsp := Finset.sum_filter_add_sum_filter_not D_all Squarefree (fun d' => extInd qAt δ G_j d' u)
      rw [hsqf, htot] at hsp; linarith
    have hsum_gt1 : ∑ d' ∈ D_gt1, extInd qAt δ G_j d' u = alignedExtTot qAt eAt δ j.val G_j u - 1 := by
      have hsp : D_all = insert 1 D_gt1 := by
        ext d'; simp only [D_gt1, Finset.mem_insert, Finset.mem_filter]
        exact ⟨fun h => by by_cases h1 : d' = 1; exact Or.inl h1; exact Or.inr ⟨h, h1⟩,
          fun h => by rcases h with rfl | ⟨h, _⟩; exact h1_mem_div; exact h⟩
      have h1 : ∑ d' ∈ D_all, extInd qAt δ G_j d' u = alignedExtTot qAt eAt δ j.val G_j u := htot
      rw [hsp, Finset.sum_insert (by simp [D_gt1]), extInd_one] at h1; linarith
    -- Split `allowedPairs` into `(d'=1, e ∈ 1..E)`, `(d' ∈ D_nsq, e=1)`, and `(d' ∈ D_gt1, e ∈ 2..E)`:
    let S1 := ({1} : Finset ℕ) ×ˢ Finset.Icc 1 (eAt j.val)
    let S2 := D_nsq ×ˢ ({1} : Finset ℕ)
    let S3 := D_gt1 ×ˢ Finset.Icc 2 (eAt j.val)
    have hsub : ((D_all ×ˢ Finset.Icc 1 (eAt j.val)).filter (fun p => p.1 = 1 ∨ ¬ Squarefree p.1 ∨ 2 ≤ p.2))
        ⊆ S1 ∪ (S2 ∪ S3) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hcond⟩
      rcases Finset.mem_product.mp hprod with ⟨hdv, he⟩
      rcases Finset.mem_Icc.mp he with ⟨he1, heE⟩
      by_cases h1 : p.1 = 1
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h1, he⟩)
      · refine Finset.mem_union_right _ ?_
        by_cases he2 : 2 ≤ p.2
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hdv, h1⟩,
            Finset.mem_Icc.mpr ⟨he2, heE⟩⟩)
        · have he_eq1 : p.2 = 1 := by omega
          have hnsq : ¬ Squarefree p.1 := by tauto
          exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hdv, hnsq⟩,
            Finset.mem_singleton.mpr he_eq1⟩)
    have hsum_le : ∑ p ∈ ((D_all ×ˢ Finset.Icc 1 (eAt j.val)).filter (fun p => p.1 = 1 ∨ ¬ Squarefree p.1 ∨ 2 ≤ p.2)),
          (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u
        ≤ (∑ p ∈ S1, (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u) +
          (∑ p ∈ S2, (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u) +
          (∑ p ∈ S3, (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u) := by
      let f : ℕ × ℕ → ℚ := fun p => (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u
      have hnn : ∀ p : ℕ × ℕ, 0 ≤ f p :=
        fun p => mul_nonneg (div_nonneg (by linarith) (by positivity)) (extInd_nonneg _ _ _ _ _)
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p)
      have h2 : ∑ p ∈ S1 ∪ (S2 ∪ S3), f p ≤ (∑ p ∈ S1, f p) + ∑ p ∈ S2 ∪ S3, f p := by
        have hu := Finset.sum_union_inter (s₁ := S1) (s₂ := S2 ∪ S3) (f := f)
        have hi : 0 ≤ ∑ p ∈ S1 ∩ (S2 ∪ S3), f p := Finset.sum_nonneg fun p _ => hnn p
        linarith
      have h3 : ∑ p ∈ S2 ∪ S3, f p ≤ (∑ p ∈ S2, f p) + ∑ p ∈ S3, f p := by
        have hu := Finset.sum_union_inter (s₁ := S2) (s₂ := S3) (f := f)
        have hi : 0 ≤ ∑ p ∈ S2 ∩ S3, f p := Finset.sum_nonneg fun p _ => hnn p
        linarith
      change ∑ p ∈ _, f p ≤ (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) + ∑ p ∈ S3, f p
      linarith
    have hb1 : ∑ p ∈ S1, (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u ≤ 1 := by
      unfold S1; rw [Finset.sum_product, Finset.sum_singleton]
      simp_rw [extInd_one, mul_one]
      have hrew : ∑ e ∈ Finset.Icc 1 (eAt j.val), (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ e) =
          ((qAt j.val : ℚ) - 1) * ∑ e ∈ Finset.Icc 1 (eAt j.val), (1 : ℚ) / (qAt j.val : ℚ) ^ e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
      rw [hrew]
      have hg := geom_sum_rat_le (qAt j.val) (by omega) 1 (eAt j.val) le_rfl
      calc ((qAt j.val : ℚ) - 1) * ∑ e ∈ Finset.Icc 1 (eAt j.val), (1 : ℚ) / (qAt j.val : ℚ) ^ e
          ≤ ((qAt j.val : ℚ) - 1) * (1 / (((qAt j.val : ℚ) - 1) * (qAt j.val : ℚ) ^ (1 - 1))) :=
            mul_le_mul_of_nonneg_left hg (by linarith)
        _ = 1 := by
            have hne1 : (qAt j.val : ℚ) - 1 ≠ 0 := by linarith
            simp [hne1]
    have hb2 : ∑ p ∈ S2, (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u =
        (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ)) * (alignedExtTot qAt eAt δ j.val G_j u - alignedExtSqf qAt δ j.val G_j u) := by
      unfold S2; rw [Finset.sum_product]
      simp_rw [Finset.sum_singleton, pow_one, ← Finset.mul_sum, hsum_nsq]
    have hb3 : ∑ p ∈ S3, (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u ≤
        (1 / (qAt j.val : ℚ)) * (alignedExtTot qAt eAt δ j.val G_j u - 1) := by
      unfold S3; rw [Finset.sum_product]
      have hfac : ∑ d' ∈ D_gt1, ∑ e ∈ Finset.Icc 2 (eAt j.val),
            (((qAt j.val : ℚ) - 1) / (qAt j.val : ℚ) ^ e) * extInd qAt δ G_j d' u =
          (((qAt j.val : ℚ) - 1) * ∑ e ∈ Finset.Icc 2 (eAt j.val), (1 : ℚ) / (qAt j.val : ℚ) ^ e) *
            ∑ d' ∈ D_gt1, extInd qAt δ G_j d' u := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => by ring
      rw [hfac, hsum_gt1]
      have hg := geom_sum_rat_le (qAt j.val) (by omega) 2 (eAt j.val) (by decide)
      have hcoef : ((qAt j.val : ℚ) - 1) * ∑ e ∈ Finset.Icc 2 (eAt j.val), (1 : ℚ) / (qAt j.val : ℚ) ^ e
          ≤ 1 / (qAt j.val : ℚ) := by
        calc _ ≤ ((qAt j.val : ℚ) - 1) * (1 / (((qAt j.val : ℚ) - 1) * (qAt j.val : ℚ) ^ (2 - 1))) :=
              mul_le_mul_of_nonneg_left hg (by linarith)
          _ = 1 / (qAt j.val : ℚ) := by
              have h1 : (qAt j.val : ℚ) - 1 ≠ 0 := by linarith
              have h2 : (qAt j.val : ℚ) ≠ 0 := by linarith
              simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one]
              field_simp [h1, h2]
      exact mul_le_mul_of_nonneg_right hcoef (by linarith)
    unfold sfWeightW; linarith
  exact ⟨htot, hsqf, hshift, hallow, hW_ge1⟩

private lemma stage_row_decomp_35 (S : Finset Row) (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ) (hvd : ValidStageDecomp35 H qAt eAt m S)
    (j : Fin m) (c : Row) (hcS : c ∈ S) (hstage : IsStageRow qAt m c j.val) :
    let a := c.2.factorization 3
    let b := c.2.factorization 5
    let e := c.2.factorization (qAt j.val)
    let d' := extPart2 H c.2 / (qAt j.val) ^ e
    a ≤ H 0 ∧ b ≤ H 1 ∧ 1 ≤ e ∧ e ≤ eAt j.val ∧
    headPart2 H c.2 = 3 ^ a * 5 ^ b ∧
    extPart2 H c.2 = d' * (qAt j.val) ^ e ∧
    c.2 = 3 ^ a * 5 ^ b * d' * (qAt j.val) ^ e ∧
    d' ∈ (extMod qAt eAt j.val).divisors ∧
    (∀ i : Fin j.val, d'.factorization (qAt i.val) = c.2.factorization (qAt i.val)) ∧
    (∀ y_pre : ExtPrefix qAt eAt j.val, MatchesExtPrefix qAt eAt c y_pre ↔ ExtMatchesDiv qAt eAt d' c.1 y_pre) ∧
    (1 < d' → Squarefree d' → e = 1 →
      1 < d' * qAt j.val ∧ Nat.Coprime 15 (d' * qAt j.val) ∧ Squarefree (d' * qAt j.val) ∧
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ d' * qAt j.val ∧ q₂ ∣ d' * qAt j.val)) := by
  intro a b e d'
  have hhm_pos : 0 < headMod2 H := headMod2_pos H
  have hem_pos : 0 < extMod qAt eAt m := extMod_pos qAt eAt hvd.2.1 m
  have hc_pos : 0 < c.2 := Nat.pos_of_dvd_of_pos (hvd.2.2.2.2 c hcS) (mul_pos hhm_pos hem_pos)
  have hc0 : c.2 ≠ 0 := ne_of_gt hc_pos
  have hqp_all : ∀ k : Fin m, (qAt k.val).Prime := fun k => (hvd.2.2.1 k).1
  have hq_prime : (qAt j.val).Prime := (hvd.2.2.1 j).1
  have hq7 : 7 ≤ qAt j.val := (hvd.2.2.1 j).2.1
  have ha_le : a ≤ H 0 := (hvd.1.2.2 c hcS).1
  have hb_le : b ≤ H 1 := (hvd.1.2.2 c hcS).2
  have he1 : 1 ≤ e := hq_prime.factorization_pos_of_dvd hc0 hstage.2.1
  have hfac_tot := (Nat.factorization_le_iff_dvd hc0 (mul_ne_zero (ne_of_gt hhm_pos) (ne_of_gt hem_pos))).mpr
    (hvd.2.2.2.2 c hcS)
  have he_le : e ≤ eAt j.val := by
    have h1 := hfac_tot (qAt j.val)
    rw [Nat.factorization_mul (ne_of_gt hhm_pos) (ne_of_gt hem_pos), Finsupp.add_apply,
      (factorization_headMod2 H).2.2 (qAt j.val) (by omega) (by omega), zero_add,
      factorization_extMod qAt eAt m hqp_all hvd.2.2.2.1 j] at h1
    exact h1
  have hhead_eq : headPart2 H c.2 = 3 ^ a * 5 ^ b := by
    unfold headPart2
    have hgcd_pos : 0 < Nat.gcd c.2 (headMod2 H) := Nat.gcd_pos_of_pos_left _ hc_pos
    apply Nat.eq_of_factorization_eq (ne_of_gt hgcd_pos) (by positivity)
    intro p
    rw [Nat.factorization_gcd hc0 (ne_of_gt hhm_pos), Finsupp.inf_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      (by norm_num : Nat.Prime 3).factorization_pow, (by norm_num : Nat.Prime 5).factorization_pow]
    by_cases hp3 : p = 3
    · subst hp3; rw [(factorization_headMod2 H).1, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero]; exact inf_eq_left.mpr ha_le
    · by_cases hp5 : p = 5
      · subst hp5; rw [(factorization_headMod2 H).2.1, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3), zero_add]; exact inf_eq_left.mpr hb_le
      · rw [(factorization_headMod2 H).2.2 p hp3 hp5, Finsupp.single_eq_of_ne hp3,
          Finsupp.single_eq_of_ne hp5, add_zero, inf_eq_right]; exact Nat.zero_le _
  have hc_split : headPart2 H c.2 * extPart2 H c.2 = c.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left c.2 (headMod2 H))
  have hext_pos : 0 < extPart2 H c.2 := by
    by_contra h0; have he0 : extPart2 H c.2 = 0 := Nat.eq_zero_of_not_pos h0
    rw [he0, mul_zero] at hc_split; exact hc0 hc_split.symm
  have hext_fac : ∀ p : ℕ, (extPart2 H c.2).factorization p =
      if p = 3 ∨ p = 5 then 0 else c.2.factorization p := by
    intro p
    have hmul : c.2.factorization p = (headPart2 H c.2).factorization p + (extPart2 H c.2).factorization p := by
      conv_lhs => rw [← hc_split]
      rw [Nat.factorization_mul (by rw [hhead_eq]; positivity) (ne_of_gt hext_pos), Finsupp.add_apply]
    rw [hhead_eq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      (by norm_num : Nat.Prime 3).factorization_pow, (by norm_num : Nat.Prime 5).factorization_pow] at hmul
    by_cases hp3 : p = 3
    · subst hp3; simp only [true_or, ↓reduceIte, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero] at hmul ⊢; omega
    · by_cases hp5 : p = 5
      · subst hp5; simp only [or_true, ↓reduceIte, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3), zero_add] at hmul ⊢; omega
      · simp only [hp3, hp5, or_self, ↓reduceIte, Finsupp.single_eq_of_ne hp3,
          Finsupp.single_eq_of_ne hp5, add_zero, zero_add] at hmul ⊢; omega
  have hqe_dvd : (qAt j.val) ^ e ∣ extPart2 H c.2 := by
    have he_eq : (extPart2 H c.2).factorization (qAt j.val) = e := by
      rw [hext_fac]; simp [show qAt j.val ≠ 3 by omega, show qAt j.val ≠ 5 by omega, e]
    rw [← he_eq]; exact Nat.ordProj_dvd _ _
  have hext_eq : extPart2 H c.2 = d' * (qAt j.val) ^ e := (Nat.div_mul_cancel hqe_dvd).symm
  have hd'_pos : 0 < d' := by
    by_contra h0; have hd0 : d' = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, zero_mul] at hext_eq; exact (ne_of_gt hext_pos) hext_eq
  have hc_eq : c.2 = 3 ^ a * 5 ^ b * d' * (qAt j.val) ^ e := by
    rw [← hc_split, hhead_eq, hext_eq]; ring
  have hd'_fac : ∀ p : ℕ, d'.factorization p =
      if p = 3 ∨ p = 5 ∨ p = qAt j.val then 0 else c.2.factorization p := by
    intro p
    have hmul : (extPart2 H c.2).factorization p = d'.factorization p + ((qAt j.val) ^ e).factorization p := by
      conv_lhs => rw [hext_eq]
      rw [Nat.factorization_mul (ne_of_gt hd'_pos) (pow_ne_zero _ hq_prime.ne_zero), Finsupp.add_apply]
    rw [hext_fac p, hq_prime.factorization_pow] at hmul
    by_cases h35 : p = 3 ∨ p = 5
    · have hneq : p ≠ qAt j.val := by rcases h35 with rfl | rfl <;> omega
      simp only [h35, ↓reduceIte, Finsupp.single_eq_of_ne hneq, add_zero] at hmul ⊢
      rcases h35 with rfl | rfl <;> simp at hmul ⊢ <;> omega
    · by_cases hqj : p = qAt j.val
      · subst hqj; simp only [h35, or_true, ↓reduceIte, Finsupp.single_eq_same] at hmul ⊢; omega
      · have hno : ¬ (p = 3 ∨ p = 5 ∨ p = qAt j.val) := by tauto
        simp only [h35, hno, ↓reduceIte, Finsupp.single_eq_of_ne hqj, add_zero] at hmul ⊢; omega
  have hd'_dvd : d' ∈ (extMod qAt eAt j.val).divisors := by
    have hemj_ne : extMod qAt eAt j.val ≠ 0 := ne_of_gt (extMod_pos qAt eAt hvd.2.1 j.val)
    rw [Nat.mem_divisors]
    refine ⟨(Nat.factorization_le_iff_dvd (ne_of_gt hd'_pos) hemj_ne).mp fun p => ?_, hemj_ne⟩
    rw [hd'_fac p]
    split_ifs with h35q
    · exact Nat.zero_le _
    · by_cases hp_lt : ∃ i : Fin j.val, p = qAt i.val
      · rcases hp_lt with ⟨i, rfl⟩
        have hi_m : i.val < m := lt_trans i.isLt j.isLt
        have h1 := hfac_tot (qAt i.val)
        have hqi7 := (hvd.2.2.1 ⟨i.val, hi_m⟩).2.1
        rw [Nat.factorization_mul (ne_of_gt hhm_pos) (ne_of_gt hem_pos), Finsupp.add_apply,
          (factorization_headMod2 H).2.2 (qAt i.val) (by omega) (by omega), zero_add,
          factorization_extMod qAt eAt m hqp_all hvd.2.2.2.1 ⟨i.val, hi_m⟩] at h1
        rw [factorization_extMod qAt eAt j.val (fun k => (hvd.2.2.1 ⟨k.val, lt_trans k.isLt j.isLt⟩).1)
          (fun k1 k2 hk => hvd.2.2.2.1 ⟨k1.val, lt_trans k1.isLt j.isLt⟩ ⟨k2.val, lt_trans k2.isLt j.isLt⟩ hk) i]
        exact h1
      · push Not at hp_lt
        have h0 : c.2.factorization p = 0 := by
          by_cases hp_m : ∃ k : Fin m, p = qAt k.val
          · rcases hp_m with ⟨k, rfl⟩
            have hgt : j.val < k.val := by
              by_contra hle
              rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
              · exact hp_lt ⟨k.val, hlt⟩ rfl
              · exact h35q (Or.inr (Or.inr (congrArg qAt heq)))
            exact Nat.factorization_eq_zero_of_not_dvd (hstage.2.2 k hgt)
          · push Not at hp_m
            have h1 := hfac_tot p
            have hp3 : p ≠ 3 := fun h => h35q (Or.inl h)
            have hp5 : p ≠ 5 := fun h => h35q (Or.inr (Or.inl h))
            rw [Nat.factorization_mul (ne_of_gt hhm_pos) (ne_of_gt hem_pos), Finsupp.add_apply,
              (factorization_headMod2 H).2.2 p hp3 hp5,
              factorization_extMod_eq_zero qAt eAt m hqp_all p hp_m, add_zero] at h1
            exact Nat.eq_zero_of_le_zero h1
        rw [h0]; exact Nat.zero_le _
  have hd'_fac_i : ∀ i : Fin j.val, d'.factorization (qAt i.val) = c.2.factorization (qAt i.val) := by
    intro i
    have hqi7 : 7 ≤ qAt i.val := (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).2.1
    have hne : qAt i.val ≠ qAt j.val := ne_of_lt (hvd.2.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩ j i.isLt)
    rw [hd'_fac]; simp [show qAt i.val ≠ 3 by omega, show qAt i.val ≠ 5 by omega, hne]
  have hmatch_iff : ∀ y_pre : ExtPrefix qAt eAt j.val,
      MatchesExtPrefix qAt eAt c y_pre ↔ ExtMatchesDiv qAt eAt d' c.1 y_pre := by
    intro y_pre; unfold MatchesExtPrefix ExtMatchesDiv
    exact forall_congr' fun i => by rw [hd'_fac_i i]
  refine ⟨ha_le, hb_le, he1, he_le, hhead_eq, hext_eq, hc_eq, hd'_dvd, hd'_fac_i, hmatch_iff, ?_⟩
  intro hd1 hsqf_d' _
  have hcop_d'q : Nat.Coprime d' (qAt j.val) := by
    rw [Nat.coprime_comm, hq_prime.coprime_iff_not_dvd]
    intro hdvd
    have hpos := hq_prime.factorization_pos_of_dvd (ne_of_gt hd'_pos) hdvd
    rw [hd'_fac] at hpos; simp at hpos
  have hcop15_d' : Nat.Coprime 15 d' := by
    have h3 : Nat.Coprime 3 d' := (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr fun hd => by
      have hp := (by norm_num : Nat.Prime 3).factorization_pos_of_dvd (ne_of_gt hd'_pos) hd
      rw [hd'_fac] at hp; simp at hp
    have h5 : Nat.Coprime 5 d' := (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
      have hp := (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (ne_of_gt hd'_pos) hd
      rw [hd'_fac] at hp; simp at hp
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15]; exact h3.mul_left h5
  have hcop15_q : Nat.Coprime 15 (qAt j.val) := by
    have h3 : Nat.Coprime 3 (qAt j.val) := (Nat.coprime_primes (by norm_num) hq_prime).mpr (by omega)
    have h5 : Nat.Coprime 5 (qAt j.val) := (Nat.coprime_primes (by norm_num) hq_prime).mpr (by omega)
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15]; exact h3.mul_left h5
  rcases Nat.exists_prime_and_dvd (by omega : d' ≠ 1) with ⟨q1, hq1p, hq1d'⟩
  have hq1_ne : q1 ≠ qAt j.val := by
    rintro rfl
    exact (hq_prime.coprime_iff_not_dvd.mp hcop_d'q.symm) hq1d'
  refine ⟨by nlinarith, hcop15_d'.mul_right hcop15_q,
    (Nat.squarefree_mul hcop_d'q).mpr ⟨hsqf_d', hq_prime.squarefree⟩,
    ⟨q1, qAt j.val, hq1p, hq_prime, hq1_ne, dvd_mul_of_dvd_left hq1d' _, dvd_mul_left _ _⟩⟩

private lemma stage_j_ext_alignment_35 (S : Finset Row) (H : Fin 2 → ℕ)
    (qAt eAt : ℕ → ℕ) (m : ℕ)
    (hvd : ValidStageDecomp35 H qAt eAt m S)
    (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
    (j : Fin m) (G_j : Fin j.val → UnitGrid)
    (hS : DistinctOddModuliGtOne S)
    (hGcov : ∀ (i : Fin j.val) (a : Fin (eAt i.val + 1)), (G_j i).covers (stageCap qAt δ i.val a.val))
    (hnoSqf : ¬ HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S)
    (x : HeadSpace2 H S) (hlive : liveHeadFibre2 H S x) :
    let q := qAt j.val
    let K := ((q : ℚ) - 1) * δ j.val
    let allowedPairs := ((extMod qAt eAt j.val).divisors ×ˢ Finset.Icc 1 (eAt j.val)).filter
      (fun p => p.1 = 1 ∨ ¬ Squarefree p.1 ∨ 2 ≤ p.2)
    (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
      (fun y_pre =>
        hinge (((q : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - K))
      ≤ ∑ u : (∀ i : Fin j.val, Fin (G_j i).m),
          gridProdWeight G_j u *
            hinge (sfShiftA qAt δ j.val G_j u
              + (∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
                  ∑ p ∈ allowedPairs,
                    (((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ G_j p.1 u *
                      indQ (∃ c ∈ S, c.2 = 3 ^ ab.1 * 5 ^ ab.2 * p.1 * q ^ p.2 ∧ ActiveOnHead2 H S x c))
              - K) := by
  classical
  intro q K allowedPairs
  have hq_prime : q.Prime := (hvd.2.2.1 j).1
  have hq7 : 7 ≤ q := (hvd.2.2.1 j).2.1
  have hq_pos : 0 < q := hvd.2.1 j.val
  have hqQ : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
  have hq1_nn : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
  let sqfD : Finset ℕ := (extMod qAt eAt j.val).divisors.filter (fun d' => 1 < d' ∧ Squarefree d')
  let headPairs := Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)
  -- Group 1 canonical residue for each `d' ∈ sqfD`:
  let S_sqf : ℕ → Finset Row := fun d' =>
    S.filter (fun c => ActiveOnHead2 H S x c ∧ IsStageRow qAt m c j.val ∧
      c.2.factorization q = 1 ∧ extPart2 H c.2 = d' * q)
  let rSqf : ℕ → ℤ := fun d' =>
    if h : (S_sqf d').Nonempty then (Classical.choose h).1 else 0
  -- Group 2 canonical residue for each `(a, b, d', e)`:
  let rowWithMod : ℕ → ℕ → ℕ → ℕ → Prop := fun a b d' e =>
    ∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b * d' * q ^ e
  let resRow : ℕ → ℕ → ℕ → ℕ → ℤ := fun a b d' e =>
    if h : rowWithMod a b d' e then (Classical.choose h).1 else 0
  let actHeadRow : ℕ → ℕ → ℕ → ℕ → Prop := fun a b d' e =>
    ∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b * d' * q ^ e ∧ ActiveOnHead2 H S x c
  -- Step 1: Pointwise stage-`j` bound at any `y_pre`:
  have hpt : ∀ y_pre : ExtPrefix qAt eAt j.val,
      ((q : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
        ≤ (∑ d' ∈ sqfD, (((q : ℚ) - 1) / (q : ℚ)) * indQ (ExtMatchesDiv qAt eAt d' (rSqf d') y_pre))
          + (∑ ap ∈ headPairs ×ˢ allowedPairs,
              ((((q : ℚ) - 1) / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2)) *
                indQ (ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre)) := by
    intro y_pre
    let μ_z := unifFinProb (StageMod qAt eAt j.val) (pow_pos hq_pos (eAt j.val))
    have hcov_sub : ∀ z : Fin (StageMod qAt eAt j.val),
        StageHit35 H qAt eAt m S x j.val y_pre z →
        (∃ d' ∈ sqfD, ExtMatchesDiv qAt eAt d' (rSqf d') y_pre ∧ ((q : ℤ) ∣ (z.val : ℤ) - rSqf d')) ∨
        (∃ ap ∈ headPairs ×ˢ allowedPairs,
          actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2 ∧
          ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre ∧
          (((q ^ ap.2.2 : ℕ) : ℤ) ∣ (z.val : ℤ) - resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2)) := by
      rintro z ⟨c, hcS, hact, hst, hmatch, hz⟩
      have hd := stage_row_decomp_35 S H qAt eAt m hvd j c hcS hst
      set a := c.2.factorization 3
      set b := c.2.factorization 5
      set e := c.2.factorization q
      set d' := extPart2 H c.2 / q ^ e
      rcases hd with ⟨ha_le, hb_le, he1, he_le, _, hext_eq, hc_eq, hd'_div, _, hmatch_iff, hsqf_props⟩
      have hmd : ExtMatchesDiv qAt eAt d' c.1 y_pre := (hmatch_iff y_pre).mp hmatch
      by_cases hgrp1 : 1 < d' ∧ Squarefree d' ∧ e = 1
      · left
        rcases hgrp1 with ⟨hd1, hsqd, he_eq1⟩
        have hd'_mem : d' ∈ sqfD := Finset.mem_filter.mpr ⟨hd'_div, hd1, hsqd⟩
        have hext1 : extPart2 H c.2 = d' * q := by
          have h0 : extPart2 H c.2 = d' * q ^ e := hext_eq
          rw [he_eq1, pow_one] at h0; exact h0
        have hc_mem : c ∈ S_sqf d' := Finset.mem_filter.mpr ⟨hcS, hact, hst, he_eq1, hext1⟩
        have hne_sqf : (S_sqf d').Nonempty := ⟨c, hc_mem⟩
        let c0 := Classical.choose hne_sqf
        have hc0_mem : c0 ∈ S_sqf d' := Classical.choose_spec hne_sqf
        have hr_eq : rSqf d' = c0.1 := by dsimp only [rSqf, c0]; simp only [hne_sqf, ↓reduceDIte]
        rcases Finset.mem_filter.mp hc0_mem with ⟨hc0S, hact0, _, _, hext0⟩
        have hdvd_diff : (((d' * q : ℕ) : ℤ)) ∣ c.1 - c0.1 := by
          by_contra hndvd
          apply hnoSqf
          have hsp := hsqf_props hd1 hsqd he_eq1
          refine ⟨x, hlive, d' * q, hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2,
            c, hcS, c0, hc0S, hact, hact0, hext1, hext0, hndvd⟩
        have hd'_diff : (d' : ℤ) ∣ c.1 - c0.1 := dvd_trans (by exact_mod_cast dvd_mul_right d' q) hdvd_diff
        have hq_diff : (q : ℤ) ∣ c.1 - c0.1 := dvd_trans (by exact_mod_cast dvd_mul_left q d') hdvd_diff
        refine ⟨d', hd'_mem, ?_, ?_⟩
        · rw [hr_eq]; intro i
          have hd1' : (((qAt i.val) ^ (d'.factorization (qAt i.val)) : ℕ) : ℤ) ∣ c.1 - c0.1 :=
            dvd_trans (Int.ofNat_dvd.mpr (Nat.ordProj_dvd d' (qAt i.val))) hd'_diff
          have hsub : ((y_pre i).val : ℤ) - c0.1 = (((y_pre i).val : ℤ) - c.1) + (c.1 - c0.1) := by ring
          rw [hsub]; exact dvd_add (hmd i) hd1'
        · rw [hr_eq]
          have hzq : (q : ℤ) ∣ (z.val : ℤ) - c.1 := by simpa [e, he_eq1, pow_one] using hz
          have hsub : (z.val : ℤ) - c0.1 = ((z.val : ℤ) - c.1) + (c.1 - c0.1) := by ring
          rw [hsub]; exact dvd_add hzq hq_diff
      · right
        have hcond : d' = 1 ∨ ¬ Squarefree d' ∨ 2 ≤ e := by
          have hd'_pos : 0 < d' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd'_div).1
            (extMod_pos qAt eAt hvd.2.1 j.val)
          by_contra hnot; push Not at hnot
          exact hgrp1 ⟨by omega, hnot.2.1, by omega⟩
        have hmem_ap : ((a, b), (d', e)) ∈ headPairs ×ˢ allowedPairs :=
          Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show a < H 0 + 1 by omega),
              Finset.mem_range.mpr (show b < H 1 + 1 by omega)⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd'_div, Finset.mem_Icc.mpr ⟨he1, he_le⟩⟩, hcond⟩⟩
        have hrow : rowWithMod a b d' e := ⟨c, hcS, hc_eq⟩
        have hc_eq_choose : Classical.choose hrow = c := by
          have hsp := Classical.choose_spec hrow
          by_contra hne
          exact hS.2 _ hsp.1 c hcS hne (hsp.2.trans hc_eq.symm)
        have hres_eq : resRow a b d' e = c.1 := by
          dsimp only [resRow]; simp only [hrow, ↓reduceDIte, hc_eq_choose]
        refine ⟨((a, b), (d', e)), hmem_ap, ⟨c, hcS, hc_eq, hact⟩, ?_, ?_⟩
        · rw [hres_eq]; exact hmd
        · rw [hres_eq]; exact hz
    have hprob1 : μ_z.prob (fun z => ∃ d' ∈ sqfD, ExtMatchesDiv qAt eAt d' (rSqf d') y_pre ∧ ((q : ℤ) ∣ (z.val : ℤ) - rSqf d'))
        ≤ ∑ d' ∈ sqfD, (1 / (q : ℚ)) * indQ (ExtMatchesDiv qAt eAt d' (rSqf d') y_pre) := by
      refine le_trans (finprob_prob_exists_le_sum μ_z sqfD _) (Finset.sum_le_sum fun d' _ => ?_)
      by_cases hm : ExtMatchesDiv qAt eAt d' (rSqf d') y_pre
      · simp only [hm, true_and, indQ, ↓reduceIte, mul_one]
        have hu := unifFinProb_inClass_prime_pow q (eAt j.val) 1 hq_pos (hvd.2.2.1 j).2.2 (rSqf d')
        simp only [pow_one] at hu
        exact le_of_eq hu
      · simp only [hm, false_and, indQ, ↓reduceIte, mul_zero]
        unfold FinProb.prob; simp
    have hprob2 : μ_z.prob (fun z => ∃ ap ∈ headPairs ×ˢ allowedPairs,
          actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2 ∧
          ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre ∧
          (((q ^ ap.2.2 : ℕ) : ℤ) ∣ (z.val : ℤ) - resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2))
        ≤ ∑ ap ∈ headPairs ×ˢ allowedPairs,
            (1 / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) *
              indQ (ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre) := by
      refine le_trans (finprob_prob_exists_le_sum μ_z (headPairs ×ˢ allowedPairs) _) (Finset.sum_le_sum fun ap hap => ?_)
      have he_le : ap.2.2 ≤ eAt j.val :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hap).2).1).2).2
      by_cases h1 : actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2
      · by_cases h2 : ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre
        · simp only [h1, h2, true_and, indQ, ↓reduceIte, mul_one]
          exact le_of_eq (unifFinProb_inClass_prime_pow q (eAt j.val) ap.2.2 hq_pos he_le _)
        · simp only [h1, h2, false_and, and_false, indQ, ↓reduceIte, mul_zero]; unfold FinProb.prob; simp
      · simp only [h1, false_and, indQ, ↓reduceIte, mul_zero, zero_mul]; unfold FinProb.prob; simp
    have hcov_le : stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre ≤
        (∑ d' ∈ sqfD, (1 / (q : ℚ)) * indQ (ExtMatchesDiv qAt eAt d' (rSqf d') y_pre)) +
        (∑ ap ∈ headPairs ×ˢ allowedPairs,
          (1 / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) *
            indQ (ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre)) :=
      le_trans (finprob_prob_mono μ_z _ _ hcov_sub) (le_trans (finprob_prob_union_le μ_z _ _) (add_le_add hprob1 hprob2))
    calc ((q : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
        ≤ ((q : ℚ) - 1) * ((∑ d' ∈ sqfD, (1 / (q : ℚ)) * indQ (ExtMatchesDiv qAt eAt d' (rSqf d') y_pre)) +
            (∑ ap ∈ headPairs ×ˢ allowedPairs,
              (1 / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) *
                indQ (ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre))) :=
          mul_le_mul_of_nonneg_left hcov_le hq1_nn
      _ = _ := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun d' _ => by ring
          · refine Finset.sum_congr rfl fun ap _ => by ring
  -- Step 2: Apply `seqDistProb35_convex_alignment` on the disjoint sum `ι := sqfD ⊕ (headPairs ×ˢ allowedPairs)`!
  let ι := {d' : ℕ // d' ∈ sqfD} ⊕ {ap : (ℕ × ℕ) × (ℕ × ℕ) // ap ∈ headPairs ×ˢ allowedPairs}
  let w : ι → ℚ := fun c => match c with
    | Sum.inl _ => ((q : ℚ) - 1) / (q : ℚ)
    | Sum.inr ap => (((q : ℚ) - 1) / (q : ℚ) ^ ap.1.2.2) * indQ (actHeadRow ap.1.1.1 ap.1.1.2 ap.1.2.1 ap.1.2.2)
  let dOf : ι → ℕ := fun c => match c with | Sum.inl d' => d'.1 | Sum.inr ap => ap.1.2.1
  let rOf : ι → ℤ := fun c => match c with
    | Sum.inl d' => rSqf d'.1
    | Sum.inr ap => resRow ap.1.1.1 ap.1.1.2 ap.1.2.1 ap.1.2.2
  let A_ev : ∀ i : Fin j.val, ι → Fin (StageMod qAt eAt i.val) → Prop := fun i c z =>
    (((qAt i.val) ^ ((dOf c).factorization (qAt i.val)) : ℕ) : ℤ) ∣ (z.val : ℤ) - rOf c
  let capOf : Fin j.val → ι → ℚ := fun i c =>
    stageCap qAt δ i.val ((dOf c).factorization (qAt i.val))
  have hdOf_div : ∀ c : ι, dOf c ∈ (extMod qAt eAt j.val).divisors := by
    intro c; cases c with
    | inl d' => exact (Finset.mem_filter.mp d'.2).1
    | inr ap => exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp ap.2).2).1).1
  have hdOf_fac_le : ∀ (i : Fin j.val) (c : ι), (dOf c).factorization (qAt i.val) ≤ eAt i.val := by
    intro i c
    rcases Nat.mem_divisors.mp (hdOf_div c) with ⟨hdd, hem_ne⟩
    have hd0 : dOf c ≠ 0 := ne_zero_of_dvd_ne_zero hem_ne hdd
    have hfle := (Nat.factorization_le_iff_dvd hd0 hem_ne).mpr hdd (qAt i.val)
    rw [factorization_extMod qAt eAt j.val (fun k => (hvd.2.2.1 ⟨k.val, lt_trans k.isLt j.isLt⟩).1)
      (fun k1 k2 hk => hvd.2.2.2.1 ⟨k1.val, lt_trans k1.isLt j.isLt⟩ ⟨k2.val, lt_trans k2.isLt j.isLt⟩ hk) i] at hfle
    exact hfle
  have hprod_indQ : ∀ (d' : ℕ) (r : ℤ) (y_pre : ExtPrefix qAt eAt j.val),
      indQ (ExtMatchesDiv qAt eAt d' r y_pre) =
        ∏ i : Fin j.val, indQ ((((qAt i.val) ^ (d'.factorization (qAt i.val)) : ℕ) : ℤ) ∣ ((y_pre i).val : ℤ) - r) := by
    intro d' r y_pre
    by_cases h : ExtMatchesDiv qAt eAt d' r y_pre
    · simp only [h, indQ, ↓reduceIte]
      symm; exact Finset.prod_eq_one fun i _ => by simp only [h i, ↓reduceIte]
    · simp only [h, indQ, ↓reduceIte]
      unfold ExtMatchesDiv at h; push Not at h
      rcases h with ⟨i0, hi0⟩
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [hi0, ↓reduceIte])
  have hmono_exp :
      (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
        (fun y_pre => hinge (((q : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - K))
      ≤ (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
        (fun y_pre => hinge ((∑ c : ι, w c * ∏ i : Fin j.val, indQ (A_ev i c (y_pre i))) - K)) := by
    unfold FinProb.exp
    refine Finset.sum_le_sum fun y_pre _ => mul_le_mul_of_nonneg_left (hinge_mono ?_) ((seqDistProb35 _ _ _ _ _ _ _ _ _ _).nonneg y_pre)
    have hsum_eq : ∑ c : ι, w c * ∏ i : Fin j.val, indQ (A_ev i c (y_pre i)) =
        (∑ d' ∈ sqfD, (((q : ℚ) - 1) / (q : ℚ)) * indQ (ExtMatchesDiv qAt eAt d' (rSqf d') y_pre)) +
        (∑ ap ∈ headPairs ×ˢ allowedPairs,
          ((((q : ℚ) - 1) / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2)) *
            indQ (ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre)) := by
      rw [Fintype.sum_sum_type]
      congr 1
      · rw [Finset.univ_eq_attach]
        simpa [w, A_ev, dOf, rOf, hprod_indQ] using
          (Finset.sum_attach sqfD (fun d' => (((q : ℚ) - 1) / (q : ℚ)) * indQ (ExtMatchesDiv qAt eAt d' (rSqf d') y_pre)))
      · rw [Finset.univ_eq_attach]
        simpa [w, A_ev, dOf, rOf, hprod_indQ] using
          (Finset.sum_attach (headPairs ×ˢ allowedPairs) (fun ap =>
            ((((q : ℚ) - 1) / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2)) *
              indQ (ExtMatchesDiv qAt eAt ap.2.1 (resRow ap.1.1 ap.1.2 ap.2.1 ap.2.2) y_pre)))
    linarith [hpt y_pre]
  have halign := seqDistProb35_convex_alignment H qAt eAt m S hvd.2.1 δ hδ x j.val w K A_ev capOf G_j
    (fun c => by cases c <;> [exact div_nonneg hq1_nn (by positivity); exact mul_nonneg (div_nonneg hq1_nn (by positivity)) (indQ_nonneg _)])
    (fun i c => hGcov i ⟨(dOf c).factorization (qAt i.val), Nat.lt_succ_of_le (hdOf_fac_le i c)⟩)
    (fun i c y_pre => by
      dsimp only [capOf, A_ev]; unfold stageCap
      split_ifs with h0
      · exact finprob_prob_le_one _ _
      · have hc := distortProb_prob_le_cap
          (unifFinProb (StageMod qAt eAt i.val) (pow_pos (hvd.2.1 i.val) (eAt i.val)))
          (StageHit35 H qAt eAt m S x i.val y_pre)
          (fun z => (((qAt i.val) ^ ((dOf c).factorization (qAt i.val)) : ℕ) : ℤ) ∣ (z.val : ℤ) - rOf c)
          (δ i.val) (hδ i.val).1 (hδ i.val).2
        have hu := unifFinProb_inClass_prime_pow (qAt i.val) (eAt i.val) ((dOf c).factorization (qAt i.val))
          (hvd.2.1 i.val) (hdOf_fac_le i c) (rOf c)
        unfold StageMod at hc; rw [hu] at hc
        have heq : (1 / (1 - δ i.val)) * (1 / (qAt i.val : ℚ) ^ ((dOf c).factorization (qAt i.val))) =
            (1 / (1 - δ i.val)) / (qAt i.val : ℚ) ^ ((dOf c).factorization (qAt i.val)) := by ring
        rw [heq] at hc; exact hc)
  refine le_trans hmono_exp (le_trans halign (le_of_eq ?_))
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1; congr 1; congr 1
  have hsums := divisors_extMod_sums qAt eAt m hvd.2.2.1 hvd.2.2.2.1 δ j G_j u
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [← hsums.2.2.1, Finset.univ_eq_attach]
    exact Finset.sum_attach sqfD (fun d' => (((q : ℚ) - 1) / (q : ℚ)) * extInd qAt δ G_j d' u)
  · rw [Finset.univ_eq_attach]
    have h1 := Finset.sum_attach (headPairs ×ˢ allowedPairs) (fun ap =>
      ((((q : ℚ) - 1) / (q : ℚ) ^ ap.2.2) * indQ (actHeadRow ap.1.1 ap.1.2 ap.2.1 ap.2.2)) *
        extInd qAt δ G_j ap.2.1 u)
    change ∑ ap ∈ (headPairs ×ˢ allowedPairs).attach,
        ((((q : ℚ) - 1) / (q : ℚ) ^ ap.1.2.2) * indQ (actHeadRow ap.1.1.1 ap.1.1.2 ap.1.2.1 ap.1.2.2)) *
          extInd qAt δ G_j ap.1.2.1 u = _
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun p _ => by ring

-- ============================================================================
-- Section D.2b: Head Grids, Unshrunk & Case-2 Alignment, & Clause 2c
-- ============================================================================

private lemma crtFibreMeasure2_exp_eq (H : Fin 2 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (f : HeadSpace2 H S → ℚ) :
    (crtFibreMeasure2 H S hne).exp f =
      ∑ u0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S},
        (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf u0 *
          (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).exp
            (fun u1 => f (fun i => match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1)) := by
  let e2 : HeadSpace2 H S ≃
      {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} ×
      {u : Fin ((headTuple2 1) ^ (H 1)) // u ∈ PrimeSurv (headTuple2 1) (H 1) S} :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  unfold crtFibreMeasure2 FinProb.exp finProbPi; dsimp only
  rw [Fintype.sum_equiv e2 _ (fun p =>
    (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf p.1 *
      (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).pmf p.2 *
      f (fun i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => by ring
  · intro x
    have hx : (fun i : Fin 2 => match i with | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1) = x := by
      funext i; fin_cases i <;> rfl
    change (∏ i, (primeSurvProb (headTuple2 i) (H i) S (hne i)).pmf (x i)) * f x =
      (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf (x 0) *
        (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).pmf (x 1) *
        f (fun i => match i with | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1)
    rw [hx, Fin.prod_univ_two]

private def unshrunkGrid (p : ℕ) (cp : ℚ) (D : ℕ)
    (hp : 2 ≤ p) (hcp0 : 0 ≤ cp) (hcp1 : cp ≤ (p : ℚ)) (hD : 1 ≤ D) : UnitGrid where
  m := D + 1
  b k := if k.val = 0 then 0 else if k.val ≤ D then cp / (p : ℚ) ^ (D + 1 - k.val) else 1
  b_zero := by simp
  b_last := by simp [show ¬ D + 1 ≤ D by omega]
  mono := by
    intro i j hij
    have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hdiv1 : ∀ n : ℕ, 1 ≤ n → cp / (p : ℚ) ^ n ≤ 1 := by
      intro n hn
      rw [div_le_one (pow_pos hp_pos n)]
      have hpn : (p : ℚ) ≤ (p : ℚ) ^ n := by
        simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ (p : ℚ)) hn
      linarith
    dsimp only
    split_ifs with hi0 hj0 hjD hiD hj0' hjD'
    · exact le_rfl
    · exact div_nonneg hcp0 (by positivity)
    · exact zero_le_one
    · omega
    · refine div_le_div_of_nonneg_left hcp0 (pow_pos hp_pos _) ?_
      exact pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ (p : ℚ)) (by omega)
    · exact hdiv1 (D + 1 - i.val) (by omega)
    · omega
    · omega
    · exact le_rfl

private lemma unshrunkGrid_props (p : ℕ) (cp : ℚ) (D : ℕ)
    (hp : 2 ≤ p) (hcp0 : 0 ≤ cp) (hcp1 : cp ≤ (p : ℚ)) (hD : 1 ≤ D) :
    let G := unshrunkGrid p cp D hp hcp0 hcp1 hD
    (∀ a : ℕ, a ≤ D → G.covers (if a = 0 then 1 else cp / (p : ℚ) ^ a)) ∧
    (∀ k : Fin (D + 1), G.len k = primeUnshrunkAtom p cp D (D - k.val)) ∧
    (∀ (k : Fin (D + 1)) (a : ℕ), a ≤ D → G.len k ≠ 0 →
      ((G.b k.succ ≤ (if a = 0 then 1 else cp / (p : ℚ) ^ a)) ↔ a ≤ D - k.val)) := by
  intro G
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte]; exact ⟨Fin.last (D + 1), G.b_last⟩
    · simp only [ha0, ↓reduceIte]
      refine ⟨⟨D + 1 - a, by change D + 1 - a < D + 1 + 1; omega⟩, ?_⟩
      dsimp only [G, unshrunkGrid]
      simp only [show D + 1 - a ≠ 0 by omega, show D + 1 - a ≤ D by omega, ↓reduceIte,
        show D + 1 - (D + 1 - a) = a by omega]
  · intro k
    unfold UnitGrid.len primeUnshrunkAtom
    dsimp only [G, unshrunkGrid]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hkD : k.val = D
    · simp only [hkD, show ¬ D + 1 = 0 by omega, show ¬ D + 1 ≤ D by omega,
        show D ≠ 0 by omega, le_refl, Nat.sub_self, ↓reduceIte,
        show D + 1 - D = 1 by omega, pow_one]
    · by_cases hk0 : k.val = 0
      · simp only [hk0, zero_add, show ¬ (1 : ℕ) = 0 by decide, hD, Nat.sub_zero,
          show D ≠ 0 by omega, lt_irrefl, ↓reduceIte, sub_zero, show D + 1 - 1 = D by omega]
      · simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ D by omega, hk0,
          show k.val ≤ D by omega, show D - k.val ≠ 0 by omega, show D - k.val < D by omega, ↓reduceIte,
          show D + 1 - (k.val + 1) = D - k.val by omega, show D + 1 - k.val = D - k.val + 1 by omega]
        rw [pow_succ]; field_simp [ne_of_gt hp_pos]
  · intro k a ha hlen_ne
    have hsucc : G.b k.succ = if k.val = D then 1 else cp / (p : ℚ) ^ (D - k.val) := by
      dsimp only [G, unshrunkGrid]; simp only [Fin.val_succ]
      by_cases hkD : k.val = D
      · simp only [hkD, show ¬ D + 1 = 0 by omega, show ¬ D + 1 ≤ D by omega, ↓reduceIte]
      · simp only [hkD, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ D by omega,
          show D + 1 - (k.val + 1) = D - k.val by omega, ↓reduceIte]
    rw [hsucc]
    by_cases hkD : k.val = D
    · simp only [hkD, Nat.sub_self, ↓reduceIte]
      have hcp_lt : cp / (p : ℚ) < 1 := by
        have hlen_eq : G.len k = 1 - cp / (p : ℚ) := by
          unfold UnitGrid.len; dsimp only [G, unshrunkGrid]
          simp [hkD, show ¬ D + 1 ≤ D by omega,
            show D ≠ 0 by omega, show D + 1 - D = 1 by omega]
        have hle : cp / (p : ℚ) ≤ 1 := (div_le_one hp_pos).mpr hcp1
        rw [hlen_eq] at hlen_ne
        exact lt_of_le_of_ne hle (fun h => hlen_ne (by linarith))
      by_cases ha0 : a = 0
      · simp [ha0]
      · simp only [ha0, ↓reduceIte, Nat.le_zero, iff_false, not_le]
        have hpn : (p : ℚ) ≤ (p : ℚ) ^ a := by
          simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ (p : ℚ)) (by omega : 1 ≤ a)
        calc cp / (p : ℚ) ^ a ≤ cp / (p : ℚ) := div_le_div_of_nonneg_left hcp0 hp_pos hpn
          _ < 1 := hcp_lt
    · simp only [hkD, ↓reduceIte]
      have hcp_pos : 0 < cp := by
        by_contra h0
        have hcp_eq0 : cp = 0 := le_antisymm (not_lt.mp h0) hcp0
        apply hlen_ne
        unfold UnitGrid.len; dsimp only [G, unshrunkGrid]; simp only [Fin.val_succ, Fin.val_castSucc]
        simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ D by omega,
          show k.val ≤ D by omega, ↓reduceIte, hcp_eq0, zero_div]
        split_ifs <;> norm_num
      by_cases ha0 : a = 0
      · simp only [ha0, ↓reduceIte, Nat.zero_le, iff_true]
        rw [div_le_one (pow_pos hp_pos _)]
        have hpn : (p : ℚ) ≤ (p : ℚ) ^ (D - k.val) := by
          simpa [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℚ) ≤ (p : ℚ)) (by omega : 1 ≤ D - k.val)
        linarith
      · simp only [ha0, ↓reduceIte]
        rw [div_le_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _), mul_le_mul_iff_right₀ hcp_pos]
        exact pow_le_pow_iff_right₀ (by linarith : (1 : ℚ) < (p : ℚ))

private lemma head_unshrunk_align_35 (S : Finset Row) (H : Fin 2 → ℕ)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (hS : DistinctOddModuliGtOne S) (hH : ValidHeadExponents2 H S)
    (c3 : ℚ) (A B : ℕ) (hc3_0 : 0 ≤ c3) (hc3_3 : c3 ≤ 3) (hHA : H 0 ≤ A) (hHB : H 1 ≤ B)
    (hcap3 : ∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ c3 / ((3 : ℚ) ^ a))
    (K_idx : Finset (ℕ × ℕ)) (w : ℕ → ℕ → (ℕ × ℕ) → ℚ) (res : ℕ → ℕ → (ℕ × ℕ) → ℤ)
    (act : HeadSpace2 H S → ℕ → ℕ → (ℕ × ℕ) → Prop) [∀ x a b k, Decidable (act x a b k)]
    (hw_nn : ∀ a b k, 0 ≤ w a b k) (hw_sum : ∀ a b, ∑ k ∈ K_idx, w a b k ≤ 1)
    (hact_imp : ∀ x a b k, act x a b k →
      (((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - res a b k) ∧
      (((5 ^ b : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - res a b k)) (t : ℚ) :
    (crtFibreMeasure2 H S hne).exp (fun x =>
      hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
        ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t))
      ≤ unshrunkHeadExp35 c3 A B t := by
  classical
  have hA1 : 1 ≤ A := by have := hH.1; omega
  have hB1 : 1 ≤ B := by have := hH.2.1; omega
  have hc5_0 : (0 : ℚ) ≤ headCap 5 := by norm_num [headCap]
  have hc5_5 : headCap 5 ≤ (5 : ℚ) := by norm_num [headCap]
  let G3 := unshrunkGrid 3 c3 A (by decide) hc3_0 hc3_3 hA1
  let G5 := unshrunkGrid 5 (headCap 5) B (by decide) hc5_0 hc5_5 hB1
  have hG3 := unshrunkGrid_props 3 c3 A (by decide) hc3_0 hc3_3 hA1
  have hG5 := unshrunkGrid_props 5 (headCap 5) B (by decide) hc5_0 hc5_5 hB1
  let ι := {p : (ℕ × ℕ) × (ℕ × ℕ) // p ∈ (Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)) ×ˢ K_idx}
  let cap3 : ℕ → ℚ := fun a => if a = 0 then 1 else c3 / (3 : ℚ) ^ a
  let cap5 : ℕ → ℚ := fun b => if b = 0 then 1 else headCap 5 / (5 : ℚ) ^ b
  have hstep0 : (crtFibreMeasure2 H S hne).exp (fun x =>
        hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
          ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t))
      ≤ ∑ u0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S},
          (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf u0 *
            (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).exp (fun u1 =>
              hinge ((∑ p : ι,
                (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
                indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)) := by
    rw [crtFibreMeasure2_exp_eq]
    refine Finset.sum_le_sum fun u0 _ => mul_le_mul_of_nonneg_left ?_ ((primeSurvProb _ _ _ _).nonneg u0)
    unfold FinProb.exp
    refine Finset.sum_le_sum fun u1 _ => mul_le_mul_of_nonneg_left (hinge_mono ?_) ((primeSurvProb _ _ _ _).nonneg u1)
    refine sub_le_sub_right ?_ t
    let x : HeadSpace2 H S := fun i => match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1
    have hsum_eq : ∑ p : ι,
          (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
          indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) =
        ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1), ∑ k ∈ K_idx,
          (w ab.1 ab.2 k * indQ (((3 ^ ab.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res ab.1 ab.2 k)) *
          indQ (((5 ^ ab.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res ab.1 ab.2 k) := by
      rw [Finset.univ_eq_attach]
      have h1 := Finset.sum_attach ((Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)) ×ˢ K_idx)
        (fun p => (w p.1.1 p.1.2 p.2 * indQ (((3 ^ p.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1 p.1.2 p.2)) *
          indQ (((5 ^ p.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1 p.1.2 p.2))
      change ∑ p ∈ ((Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)) ×ˢ K_idx).attach, _ = _
      rw [h1, Finset.sum_product]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun ab _ => Finset.sum_le_sum fun k _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn ab.1 ab.2 k)
    change indQ (act x ab.1 ab.2 k) ≤
      indQ (((3 ^ ab.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res ab.1 ab.2 k) *
      indQ (((5 ^ ab.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res ab.1 ab.2 k)
    by_cases ha : act x ab.1 ab.2 k
    · have himp := hact_imp x ab.1 ab.2 k ha
      dsimp only [x] at himp
      simp only [indQ, ha, himp.1, himp.2, ↓reduceIte, mul_one]; exact le_rfl
    · simp only [indQ, ha, ↓reduceIte]; exact mul_nonneg (indQ_nonneg _) (indQ_nonneg _)
  -- Step 1: Align `u1` (`p = 5`) on `G5`:
  have hstep1 : (∑ u0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S},
        (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf u0 *
          (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).exp (fun u1 =>
            hinge ((∑ p : ι,
              (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
              indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)))
      ≤ ∑ k5 : Fin (B + 1), G5.len k5 *
          (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).exp (fun u0 =>
            hinge ((∑ p : ι,
              (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
              indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)) := by
    have hinner : ∀ u0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S},
          (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).exp (fun u1 =>
          hinge ((∑ p : ι,
            (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t))
        ≤ ∑ k5 : Fin (B + 1), G5.len k5 *
            hinge ((∑ p : ι,
              (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
              indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) - t) := by
      intro u0
      refine one_coord_hinge_alignment (primeSurvProb (headTuple2 1) (H 1) S (hne 1))
        (fun p : ι => w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2))
        t (fun p u1 => ((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)
        (fun p => cap5 p.1.1.2) G5
        (fun p => mul_nonneg (hw_nn _ _ _) (indQ_nonneg _)) ?_ ?_
      · intro p
        have hb_le : p.1.1.2 ≤ H 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).2)
        dsimp only [cap5]
        split_ifs with hb0
        · exact finprob_prob_le_one _ _
        · exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) p.1.1.2 hb_le _
      · intro p
        have hb_le : p.1.1.2 ≤ B := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).2)) hHB
        exact hG5.1 p.1.1.2 hb_le
    calc _ ≤ ∑ u0, (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf u0 *
            ∑ k5 : Fin (B + 1), G5.len k5 *
              hinge ((∑ p : ι,
                (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
                indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) - t) :=
          Finset.sum_le_sum fun u0 _ => mul_le_mul_of_nonneg_left (hinner u0) ((primeSurvProb _ _ _ _).nonneg u0)
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; unfold FinProb.exp
          refine Finset.sum_congr rfl fun k5 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u0 _ => ?_
          have hc : ∀ p : ι, (w p.1.1.1 p.1.1.2 p.1.2 * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
              indQ (G5.b k5.succ ≤ cap5 p.1.1.2) =
              (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
              indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) := fun _ => by ring
          simp_rw [hc]; ring
  -- Step 2: Align `u0` (`p = 3`) on `G3`:
  have hstep2 : (∑ k5 : Fin (B + 1), G5.len k5 *
        (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).exp (fun u0 =>
          hinge ((∑ p : ι,
            (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
            indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)))
      ≤ ∑ k3 : Fin (A + 1), ∑ k5 : Fin (B + 1),
          G3.len k3 * G5.len k5 *
            hinge ((∑ p : ι,
              (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
              indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t) := by
    calc _ ≤ ∑ k5 : Fin (B + 1), G5.len k5 *
            ∑ k3 : Fin (A + 1), G3.len k3 *
              hinge ((∑ p : ι,
                (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
                indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t) := by
          refine Finset.sum_le_sum fun k5 _ => mul_le_mul_of_nonneg_left ?_ (unitGrid_len_nonneg G5 k5)
          refine one_coord_hinge_alignment (primeSurvProb (headTuple2 0) (H 0) S (hne 0))
            (fun p : ι => w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2))
            t (fun p u0 => ((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)
            (fun p => cap3 p.1.1.1) G3
            (fun p => mul_nonneg (hw_nn _ _ _) (indQ_nonneg _)) ?_ ?_
          · intro p
            have ha_le : p.1.1.1 ≤ H 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).1)
            dsimp only [cap3]
            split_ifs with ha0
            · exact finprob_prob_le_one _ _
            · exact hcap3 p.1.1.1 (by omega) ha_le _
          · intro p
            have ha_le : p.1.1.1 ≤ A := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).1)) hHA
            exact hG3.1 p.1.1.1 ha_le
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k5 _ => by ring
  -- Step 3: Bound each cell `(k3, k5)` and reindex `(k3, k5) ↦ (A - k3, B - k5)` into `unshrunkHeadExp35`:
  refine le_trans hstep0 (le_trans hstep1 (le_trans hstep2 ?_))
  have hcell : ∀ (k3 : Fin (A + 1)) (k5 : Fin (B + 1)),
      G3.len k3 * G5.len k5 *
        hinge ((∑ p : ι,
          (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
          indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t)
      ≤ primeUnshrunkAtom 3 c3 A (A - k3.val) * primeUnshrunkAtom 5 (headCap 5) B (B - k5.val) *
          hinge ((((A - k3.val + 1 : ℕ) : ℚ) * ((B - k5.val + 1 : ℕ) : ℚ)) - t) := by
    intro k3 k5
    rw [← hG3.2.1 k3, ← hG5.2.1 k5]
    by_cases h0 : G3.len k3 = 0 ∨ G5.len k5 = 0
    · rcases h0 with h | h <;> (change G3.len k3 * G5.len k5 * _ ≤ G3.len k3 * G5.len k5 * _; simp [h])
    · push Not at h0
      refine mul_le_mul_of_nonneg_left (hinge_mono (sub_le_sub_right ?_ t))
        (mul_nonneg (unitGrid_len_nonneg G3 k3) (unitGrid_len_nonneg G5 k5))
      have hrew : ∑ p : ι, (w p.1.1.1 p.1.1.2 p.1.2 * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
            indQ (G3.b k3.succ ≤ cap3 p.1.1.1) =
          ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
            (∑ k ∈ K_idx, w ab.1 ab.2 k) * indQ (ab.1 ≤ A - k3.val) * indQ (ab.2 ≤ B - k5.val) := by
        rw [Finset.univ_eq_attach]
        have h1 := Finset.sum_attach ((Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)) ×ˢ K_idx)
          (fun p => (w p.1.1 p.1.2 p.2 * indQ (G5.b k5.succ ≤ cap5 p.1.2)) * indQ (G3.b k3.succ ≤ cap3 p.1.1))
        change ∑ p ∈ ((Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)) ×ˢ K_idx).attach, _ = _
        rw [h1, Finset.sum_product]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have ha_le : ab.1 ≤ A := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).1)) hHA
        have hb_le : ab.2 ≤ B := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).2)) hHB
        have hi3 : indQ (G3.b k3.succ ≤ cap3 ab.1) = indQ (ab.1 ≤ A - k3.val) :=
          indQ_congr (hG3.2.2 k3 ab.1 ha_le h0.1)
        have hi5 : indQ (G5.b k5.succ ≤ cap5 ab.2) = indQ (ab.2 ≤ B - k5.val) :=
          indQ_congr (hG5.2.2 k5 ab.2 hb_le h0.2)
        dsimp only
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc w ab.1 ab.2 k * indQ (G5.b k5.succ ≤ cap5 ab.2) * indQ (G3.b k3.succ ≤ cap3 ab.1)
            = w ab.1 ab.2 k * indQ (ab.2 ≤ B - k5.val) * indQ (ab.1 ≤ A - k3.val) :=
                congrArg₂ (· * ·) (congrArg (w ab.1 ab.2 k * ·) hi5) hi3
          _ = w ab.1 ab.2 k * indQ (ab.1 ≤ A - k3.val) * indQ (ab.2 ≤ B - k5.val) := by ring
      rw [hrew]
      calc ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
              (∑ k ∈ K_idx, w ab.1 ab.2 k) * indQ (ab.1 ≤ A - k3.val) * indQ (ab.2 ≤ B - k5.val)
          ≤ ∑ ab ∈ Finset.range (A + 1) ×ˢ Finset.range (B + 1),
              1 * indQ (ab.1 ≤ A - k3.val) * indQ (ab.2 ≤ B - k5.val) := by
            refine le_trans (Finset.sum_le_sum fun ab _ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw_sum ab.1 ab.2) (indQ_nonneg _)) (indQ_nonneg _)) ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun ab hab => ?_)
              (fun _ _ _ => mul_nonneg (mul_nonneg zero_le_one (indQ_nonneg _)) (indQ_nonneg _))
            simp only [Finset.mem_product, Finset.mem_range] at hab ⊢; omega
        _ = ((A - k3.val + 1 : ℕ) : ℚ) * ((B - k5.val + 1 : ℕ) : ℚ) := by
            rw [Finset.sum_product]; dsimp only
            have h1D : ∀ (M m : ℕ), m ≤ M →
                ∑ x ∈ Finset.range (M + 1), indQ (x ≤ m) = ((m + 1 : ℕ) : ℚ) := by
              intro M m hm
              unfold indQ; rw [← Finset.sum_filter]
              have hf : (Finset.range (M + 1)).filter (fun x => x ≤ m) = Finset.range (m + 1) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            calc ∑ x ∈ Finset.range (A + 1), ∑ y ∈ Finset.range (B + 1),
                    (1 : ℚ) * indQ (x ≤ A - k3.val) * indQ (y ≤ B - k5.val)
                = ∑ x ∈ Finset.range (A + 1), indQ (x ≤ A - k3.val) *
                    ∑ y ∈ Finset.range (B + 1), indQ (y ≤ B - k5.val) := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
              _ = (∑ x ∈ Finset.range (A + 1), indQ (x ≤ A - k3.val)) * ((B - k5.val + 1 : ℕ) : ℚ) := by
                    rw [h1D B (B - k5.val) (Nat.sub_le _ _), Finset.sum_mul]
              _ = ((A - k3.val + 1 : ℕ) : ℚ) * ((B - k5.val + 1 : ℕ) : ℚ) := by
                    rw [h1D A (A - k3.val) (Nat.sub_le _ _)]
  refine le_trans (Finset.sum_le_sum fun k3 _ => Finset.sum_le_sum fun k5 _ => hcell k3 k5) (le_of_eq ?_)
  unfold unshrunkHeadExp35
  refine Finset.sum_bij (fun k3 _ => A - k3.val) (fun k3 _ => Finset.mem_range.mpr (by omega))
    (fun k1 _ k2 _ h => Fin.ext (by omega))
    (fun a ha => ⟨⟨A - a, by have := Finset.mem_range.mp ha; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_range.mp ha; omega⟩) ?_
  intro k3 _
  refine Finset.sum_bij (fun k5 _ => B - k5.val) (fun k5 _ => Finset.mem_range.mpr (by omega))
    (fun k1 _ k2 _ h => Fin.ext (by omega))
    (fun b hb => ⟨⟨B - b, by have := Finset.mem_range.mp hb; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_range.mp hb; omega⟩) ?_
  intro k5 _; rfl

-- Conditional probability on the same type `α` (zero subtypes):
private def condProb {α : Type*} [Fintype α] (μ : FinProb α) (E : α → Prop) [DecidablePred E]
    (hpos : 0 < μ.prob E) : FinProb α where
  pmf x := if E x then μ.pmf x / μ.prob E else 0
  nonneg x := by split_ifs <;> [exact div_nonneg (μ.nonneg x) (le_of_lt hpos); exact le_rfl]
  sum_one := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    exact div_self (ne_of_gt hpos)

private lemma condProb_exp {α : Type*} [Fintype α] (μ : FinProb α) (E : α → Prop) [DecidablePred E]
    (hpos : 0 < μ.prob E) (f : α → ℚ) :
    μ.prob E * (condProb μ E hpos).exp f = ∑ x ∈ Finset.univ.filter E, μ.pmf x * f x := by
  unfold FinProb.exp condProb; dsimp only
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · field_simp [ne_of_gt hpos]
  · ring

private lemma condProb_prob_le {α : Type*} [Fintype α] (μ : FinProb α) (E A : α → Prop)
    [DecidablePred E] [DecidablePred A] (hpos : 0 < μ.prob E) :
    (condProb μ E hpos).prob A ≤ μ.prob A / μ.prob E := by
  unfold FinProb.prob condProb; dsimp only
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (μ.nonneg x) (le_of_lt hpos)

private lemma condProb_prob_zero_of_disj {α : Type*} [Fintype α] (μ : FinProb α) (E A : α → Prop)
    [DecidablePred E] [DecidablePred A] (hpos : 0 < μ.prob E) (hdisj : ∀ x, E x → ¬ A x) :
    (condProb μ E hpos).prob A = 0 := by
  unfold FinProb.prob condProb; dsimp only
  refine Finset.sum_eq_zero fun x hx => ?_
  have hA : A x := (Finset.mem_filter.mp hx).2
  have hNE : ¬ E x := fun hE => hdisj x hE hA
  simp [hNE]

private def mod3BranchGrid (s : Fin 5 → ℚ) (s_br : ℚ) (M : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s < s_br) (hM : 3 ≤ M) : UnitGrid where
  m := M
  b k :=
    let q_br := s_br / mod9M3 s
    let q_max := max5 s / mod9M3 s
    let c3 := 1 / mod9M3 s
    if k.val = 0 then 0
    else if k.val ≤ M - 2 then (c3 / (3 : ℚ) ^ (M + 1 - k.val)) / q_br
    else if k.val = M - 1 then q_max / q_br
    else 1
  b_zero := by simp
  b_last := by simp [show M ≠ 0 by omega, show ¬ M ≤ M - 2 by omega, show M ≠ M - 1 by omega]
  mono := by
    intro i j hij
    have hb := mod9_basic_bounds s hs
    have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
    have hq_br_pos : 0 < s_br / mod9M3 s := div_pos (by linarith [hb.2.2.2.1, hbr]) hMpos
    have h27 : (1 / mod9M3 s) / 27 < max5 s / mod9M3 s := by
      have := (mod9_q_bounds s hs).2.2.1; rw [(mod9_q_bounds s hs).2.1] at this; exact this
    have hqmax_lt : max5 s / mod9M3 s < s_br / mod9M3 s := div_lt_div_of_pos_right hbr hMpos
    have hc3_le_qmax : ∀ n : ℕ, 3 ≤ n → (1 / mod9M3 s) / (3 : ℚ) ^ n ≤ max5 s / mod9M3 s := by
      intro n hn
      have h3n : (27 : ℚ) ≤ (3 : ℚ) ^ n := by
        simpa [show (27 : ℚ) = (3 : ℚ) ^ 3 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hn
      exact le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) h3n) (le_of_lt h27)
    dsimp only
    split_ifs
    · exact le_rfl
    · positivity
    · exact div_nonneg (div_nonneg (by linarith [hb.2.2.2.1]) (le_of_lt hMpos)) (le_of_lt hq_br_pos)
    · exact zero_le_one
    · omega
    · refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (le_of_lt hq_br_pos)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega)
    · exact div_le_div_of_nonneg_right (hc3_le_qmax _ (by omega)) (le_of_lt hq_br_pos)
    · exact (div_le_one hq_br_pos).mpr (le_trans (hc3_le_qmax _ (by omega)) (le_of_lt hqmax_lt))
    · omega
    · omega
    · exact le_rfl
    · exact (div_le_one hq_br_pos).mpr (le_of_lt hqmax_lt)
    · omega
    · omega
    · omega
    · exact le_rfl

private lemma mod3BranchGrid_props (s : Fin 5 → ℚ) (s_br : ℚ) (M : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s < s_br) (hM : 3 ≤ M) :
    let G := mod3BranchGrid s s_br M hs hbr hM
    let q_br := s_br / mod9M3 s
    let cap3 : ℕ → ℚ := fun a =>
      if a ≤ 1 then 1
      else if a = 2 then (max5 s / mod9M3 s) / q_br
      else ((1 / mod9M3 s) / (3 : ℚ) ^ a) / q_br
    (∀ a : ℕ, a ≤ M → G.covers (cap3 a)) ∧
    (∀ k : Fin M, q_br * G.len k = mod3LevelWt s s_br M (M - k.val)) ∧
    (∀ (k : Fin M) (a : ℕ), a ≤ M → ((G.b k.succ ≤ cap3 a) ↔ a ≤ M - k.val)) := by
  intro G q_br cap3
  have hb := mod9_basic_bounds s hs
  have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
  have hq_br_pos : 0 < q_br := div_pos (by linarith [hb.2.2.2.1, hbr]) hMpos
  have hq_br_ne : q_br ≠ 0 := ne_of_gt hq_br_pos
  have h27 : (1 / mod9M3 s) / 27 < max5 s / mod9M3 s := by
    have := (mod9_q_bounds s hs).2.2.1; rw [(mod9_q_bounds s hs).2.1] at this; exact this
  have hqmax_lt : max5 s / mod9M3 s < q_br := div_lt_div_of_pos_right hbr hMpos
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    dsimp only [cap3]
    split_ifs with h1 h2
    · exact ⟨Fin.last M, G.b_last⟩
    · refine ⟨⟨M - 1, by change M - 1 < M + 1; omega⟩, ?_⟩
      dsimp only [G, mod3BranchGrid]
      simp [show M - 1 ≠ 0 by omega, show ¬ M - 1 ≤ M - 2 by omega]; rfl
    · refine ⟨⟨M + 1 - a, by change M + 1 - a < M + 1; omega⟩, ?_⟩
      dsimp only [G, mod3BranchGrid]
      simp [show M + 1 - a ≠ 0 by omega, show M + 1 - a ≤ M - 2 by omega,
        show M + 1 - (M + 1 - a) = a by omega]; rfl
  · intro k
    unfold UnitGrid.len mod3LevelWt
    dsimp only [G, mod3BranchGrid, q_br]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : k.val = M - 1
    · simp only [h1, show M - 1 + 1 = M by omega, show M ≠ 0 by omega, show ¬ M ≤ M - 2 by omega,
        show M ≠ M - 1 by omega, show M - 1 ≠ 0 by omega, show ¬ M - 1 ≤ M - 2 by omega,
        show M - (M - 1) = 1 by omega, ↓reduceIte]
      change q_br * (1 - (max5 s / mod9M3 s) / q_br) = q_br - max5 s / mod9M3 s
      field_simp [hq_br_ne]
    · by_cases h2 : k.val = M - 2
      · simp only [h2, show M - 2 + 1 = M - 1 by omega, show M - 1 ≠ 0 by omega,
          show ¬ M - 1 ≤ M - 2 by omega, show M - 2 ≠ 0 by omega, le_refl,
          show M - (M - 2) = 2 by omega, show (2 : ℕ) ≠ 1 by decide,
          show M + 1 - (M - 2) = 3 by omega, show (3 : ℚ) ^ 3 = 27 by norm_num, ↓reduceIte]
        change q_br * ((max5 s / mod9M3 s) / q_br - (1 / mod9M3 s) / 27 / q_br) = max5 s / mod9M3 s - (1 / mod9M3 s) / 27
        field_simp [hq_br_ne]
      · by_cases h0 : k.val = 0
        · simp only [h0, zero_add, show (1 : ℕ) ≠ 0 by decide, show 1 ≤ M - 2 by omega,
            Nat.sub_zero, show M ≠ 1 by omega, show M ≠ 2 by omega, show ¬ (3 ≤ M ∧ M < M) by omega,
            ↓reduceIte, sub_zero, show M + 1 - 1 = M by omega]
          change q_br * ((1 / mod9M3 s) / (3 : ℚ) ^ M / q_br) = (1 / mod9M3 s) / (3 : ℚ) ^ M
          field_simp [hq_br_ne]
        · simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ M - 2 by omega, h0,
            show k.val ≤ M - 2 by omega, show M - k.val ≠ 1 by omega, show M - k.val ≠ 2 by omega,
            show 3 ≤ M - k.val ∧ M - k.val < M by omega, and_self, ↓reduceIte,
            show M + 1 - (k.val + 1) = M - k.val by omega, show M + 1 - k.val = M - k.val + 1 by omega]
          change q_br * ((1 / mod9M3 s) / (3 : ℚ) ^ (M - k.val) / q_br - (1 / mod9M3 s) / (3 : ℚ) ^ (M - k.val + 1) / q_br) =
            (1 / mod9M3 s) / (3 : ℚ) ^ (M - k.val) - (1 / mod9M3 s) / (3 : ℚ) ^ (M - k.val + 1)
          field_simp [hq_br_ne]
  · intro k a ha
    have hsucc : G.b k.succ = cap3 (M - k.val) := by
      dsimp only [G, mod3BranchGrid, cap3]; simp only [Fin.val_succ]
      by_cases h1 : k.val = M - 1
      · simp only [h1, show M - 1 + 1 = M by omega, show M ≠ 0 by omega, show ¬ M ≤ M - 2 by omega,
          show M ≠ M - 1 by omega, show M - (M - 1) = 1 by omega, le_refl, ↓reduceIte]
      · by_cases h2 : k.val = M - 2
        · simp only [h2, show M - 2 + 1 = M - 1 by omega, show M - 1 ≠ 0 by omega,
            show ¬ M - 1 ≤ M - 2 by omega, show M - (M - 2) = 2 by omega, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte]; rfl
        · simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ M - 2 by omega,
            show ¬ M - k.val ≤ 1 by omega, show M - k.val ≠ 2 by omega,
            show M + 1 - (k.val + 1) = M - k.val by omega, ↓reduceIte]; rfl
    rw [hsucc]
    have hlv1 : 1 ≤ M - k.val := by omega
    have hstrict : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → (cap3 x ≤ cap3 y ↔ y ≤ x) := by
      intro x y hx hy
      have hcap_lt : ∀ u v : ℕ, 1 ≤ u → u < v → cap3 v < cap3 u := by
        intro u v hu huv
        dsimp only [cap3]
        by_cases hu1 : u = 1
        · subst hu1; simp only [le_refl, ↓reduceIte, show ¬ v ≤ 1 by omega]
          split_ifs with hv2
          · exact (div_lt_one hq_br_pos).mpr hqmax_lt
          · rw [div_lt_one hq_br_pos]
            have h3v : (27 : ℚ) ≤ (3 : ℚ) ^ v := by
              simpa [show (27 : ℚ) = (3 : ℚ) ^ 3 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega : 3 ≤ v)
            exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by norm_num) h3v) (lt_trans h27 hqmax_lt)
        · by_cases hu2 : u = 2
          · subst hu2; simp only [show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, show ¬ v ≤ 1 by omega, show v ≠ 2 by omega]
            refine div_lt_div_of_pos_right ?_ hq_br_pos
            have h3v : (27 : ℚ) ≤ (3 : ℚ) ^ v := by
              simpa [show (27 : ℚ) = (3 : ℚ) ^ 3 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) (by omega : 3 ≤ v)
            exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) (by norm_num) h3v) h27
          · simp only [show ¬ u ≤ 1 by omega, hu2, show ¬ v ≤ 1 by omega, show v ≠ 2 by omega, ↓reduceIte]
            refine div_lt_div_of_pos_right ?_ hq_br_pos
            rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_lt_mul_iff_right₀ (by positivity : (0 : ℚ) < 1 / mod9M3 s)]
            exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 3) huv
      constructor
      · intro hle; by_contra hlt; exact not_lt.mpr hle (hcap_lt x y hx (not_le.mp hlt))
      · intro hle
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact le_of_lt (hcap_lt y x hy hlt)
        · exact le_rfl
    by_cases ha0 : a = 0
    · subst ha0
      have h1 : cap3 0 = 1 := by simp [cap3]
      rw [h1, ← hsucc]; exact ⟨fun _ => Nat.zero_le _, fun _ => unitGrid_b_le_one G k.succ⟩
    · exact hstrict (M - k.val) a hlv1 (by omega)

private def prime5BranchGrid (M5 : ℕ) (t5 : ℚ) (hM5 : 1 ≤ M5) (ht5 : 4 / 15 < t5) : UnitGrid where
  m := M5 + 1
  b k := if k.val = 0 then 0 else if k.val ≤ M5 then (headCap 5 / (5 : ℚ) ^ (M5 + 1 - k.val)) / t5 else 1
  b_zero := by simp
  b_last := by simp [show ¬ M5 + 1 ≤ M5 by omega]
  mono := by
    intro i j hij
    have ht5_pos : 0 < t5 := by linarith
    have hc5_eq : headCap 5 = 4 / 3 := by norm_num [headCap]
    have hle1 : ∀ n : ℕ, 1 ≤ n → (headCap 5 / (5 : ℚ) ^ n) / t5 ≤ 1 := by
      intro n hn
      rw [div_le_one ht5_pos, hc5_eq]
      have h5n : (5 : ℚ) ≤ (5 : ℚ) ^ n := by
        simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) hn
      have : (4 / 3 : ℚ) / (5 : ℚ) ^ n ≤ 4 / 15 := by
        calc (4 / 3 : ℚ) / (5 : ℚ) ^ n ≤ (4 / 3 : ℚ) / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5n
          _ = 4 / 15 := by norm_num
      linarith
    dsimp only
    split_ifs
    · exact le_rfl
    · rw [hc5_eq]; positivity
    · exact zero_le_one
    · omega
    · refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by rw [hc5_eq]; norm_num) (by positivity) ?_) (le_of_lt ht5_pos)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) (by omega)
    · exact hle1 _ (by omega)
    · omega
    · omega
    · exact le_rfl

private lemma prime5BranchGrid_props (M5 : ℕ) (t5 : ℚ) (hM5 : 1 ≤ M5) (ht5 : 4 / 15 < t5) :
    let G := prime5BranchGrid M5 t5 hM5 ht5
    let cap5 : ℕ → ℚ := fun b => if b = 0 then 1 else (headCap 5 / (5 : ℚ) ^ b) / t5
    (∀ b : ℕ, b ≤ M5 → G.covers (cap5 b)) ∧
    (∀ k : Fin (M5 + 1), t5 * G.len k = primeLevelWt5 M5 t5 (M5 - k.val)) ∧
    (∀ (k : Fin (M5 + 1)) (b : ℕ), b ≤ M5 → ((G.b k.succ ≤ cap5 b) ↔ b ≤ M5 - k.val)) := by
  intro G cap5
  have ht5_pos : 0 < t5 := by linarith
  have ht5_ne : t5 ≠ 0 := ne_of_gt ht5_pos
  have hc5_eq : headCap 5 = 4 / 3 := by norm_num [headCap]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    dsimp only [cap5]; split_ifs with hb0
    · exact ⟨Fin.last (M5 + 1), G.b_last⟩
    · refine ⟨⟨M5 + 1 - b, by change M5 + 1 - b < M5 + 1 + 1; omega⟩, ?_⟩
      dsimp only [G, prime5BranchGrid]
      simp [show M5 + 1 - b ≠ 0 by omega, show M5 + 1 - b ≤ M5 by omega,
        show M5 + 1 - (M5 + 1 - b) = b by omega]
  · intro k
    unfold UnitGrid.len primeLevelWt5
    dsimp only [G, prime5BranchGrid]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases hkM : k.val = M5
    · simp only [hkM, show M5 + 1 ≠ 0 by omega, show ¬ M5 + 1 ≤ M5 by omega,
        show M5 ≠ 0 by omega, le_refl, Nat.sub_self, ↓reduceIte, show M5 + 1 - M5 = 1 by omega, pow_one]
      field_simp [ht5_ne]
    · by_cases hk0 : k.val = 0
      · simp only [hk0, zero_add, show (1 : ℕ) ≠ 0 by decide, hM5, Nat.sub_zero,
          show M5 ≠ 0 by omega, lt_irrefl M5, and_false, ↓reduceIte, sub_zero,
          show M5 + 1 - 1 = M5 by omega]
        field_simp [ht5_ne]
      · simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ M5 by omega, hk0,
          show k.val ≤ M5 by omega, show M5 - k.val ≠ 0 by omega,
          show 1 ≤ M5 - k.val ∧ M5 - k.val < M5 by omega, and_self, ↓reduceIte,
          show M5 + 1 - (k.val + 1) = M5 - k.val by omega, show M5 + 1 - k.val = M5 - k.val + 1 by omega]
        field_simp [ht5_ne]
  · intro k b hb
    have hsucc : G.b k.succ = cap5 (M5 - k.val) := by
      dsimp only [G, prime5BranchGrid, cap5]; simp only [Fin.val_succ]
      by_cases hkM : k.val = M5
      · simp only [hkM, show M5 + 1 ≠ 0 by omega, show ¬ M5 + 1 ≤ M5 by omega, Nat.sub_self, ↓reduceIte]
      · simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ M5 by omega,
          show M5 - k.val ≠ 0 by omega, show M5 + 1 - (k.val + 1) = M5 - k.val by omega, ↓reduceIte]
    rw [hsucc]
    have hcap_lt : ∀ u v : ℕ, u < v → cap5 v < cap5 u := by
      intro u v huv; dsimp only [cap5]
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceIte, show v ≠ 0 by omega]
        rw [div_lt_one ht5_pos, hc5_eq]
        have h5v : (5 : ℚ) ≤ (5 : ℚ) ^ v := by
          simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 5) (by omega : 1 ≤ v)
        have : (4 / 3 : ℚ) / (5 : ℚ) ^ v ≤ 4 / 15 := by
          calc (4 / 3 : ℚ) / (5 : ℚ) ^ v ≤ (4 / 3 : ℚ) / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5v
            _ = 4 / 15 := by norm_num
        linarith
      · simp only [hu0, show v ≠ 0 by omega, ↓reduceIte]
        refine div_lt_div_of_pos_right ?_ ht5_pos
        rw [hc5_eq, div_lt_div_iff₀ (by positivity) (by positivity), mul_lt_mul_iff_right₀ (by norm_num : (0 : ℚ) < 4 / 3)]
        exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 5) huv
    constructor
    · intro hle; by_contra hlt; exact not_lt.mpr hle (hcap_lt (M5 - k.val) b (not_le.mp hlt))
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (hcap_lt b (M5 - k.val) hlt)
      · exact le_rfl

private lemma case2_one_branch_align (S : Finset Row) (H : Fin 2 → ℕ)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (hS : DistinctOddModuliGtOne S) (hH : ValidHeadExponents2 H S)
    (D : ConcreteCase2Data35 H S hne)
    (E3 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} → Prop) [DecidablePred E3]
    (E5 : {u : Fin ((headTuple2 1) ^ (H 1)) // u ∈ PrimeSurv (headTuple2 1) (H 1) S} → Prop) [DecidablePred E5]
    (s_br t5 : ℚ) (rBr : ℕ) (M3 M5 : ℕ) (hM3 : 3 ≤ M3) (hM5 : 1 ≤ M5)
    (hs_br : max5 D.s < s_br) (ht5 : 4 / 15 < t5)
    (hE3_prob : (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob E3 = s_br / mod9M3 D.s)
    (hE5_prob : (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob E5 = t5)
    (hE3_mod3 : ∀ u, E3 u → u.1.val % 3 = rBr)
    (K_idx : Finset (ℕ × ℕ)) (w : ℕ → ℕ → (ℕ × ℕ) → ℚ) (res : ℕ → ℕ → (ℕ × ℕ) → ℤ)
    (act : HeadSpace2 H S → ℕ → ℕ → (ℕ × ℕ) → Prop) [∀ x a b k, Decidable (act x a b k)]
    (hw_nn : ∀ a b k, 0 ≤ w a b k) (hw_sum : ∀ a b, ∑ k ∈ K_idx, w a b k ≤ 1)
    (hact_imp : ∀ x a b k, act x a b k →
      (((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - res a b k) ∧
      (((5 ^ b : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - res a b k)) (t : ℚ) :
    let wBr : ℕ → ℕ → ℚ := fun a b =>
      if a ≤ H 0 ∧ b ≤ H 1 then ∑ k ∈ K_idx, if (3 : ℤ) ∣ (rBr : ℤ) - res a b k then w a b k else 0 else 0
    ∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => E3 (x 0) ∧ E5 (x 1)),
      (crtFibreMeasure2 H S hne).pmf x *
        hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
          ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)
      ≤ ∑ lv3 ∈ Finset.Icc 1 M3, ∑ lv5 ∈ Finset.range (M5 + 1),
          mod3LevelWt D.s s_br M3 lv3 * primeLevelWt5 M5 t5 lv5 *
            hinge ((((1 + lv5 : ℕ) : ℚ) +
              ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wBr a b) - t) := by
  classical
  intro wBr
  have hb := mod9_basic_bounds D.s D.s_valid
  have hMpos : 0 < mod9M3 D.s := by linarith [hb.2.1]
  have hq_br_pos : 0 < s_br / mod9M3 D.s := div_pos (by linarith [hb.2.2.2.1, hs_br]) hMpos
  have ht5_pos : 0 < t5 := by linarith
  have hE3_pos : 0 < (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob E3 := by rw [hE3_prob]; exact hq_br_pos
  have hE5_pos : 0 < (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob E5 := by rw [hE5_prob]; exact ht5_pos
  let μ3 := condProb (primeSurvProb (headTuple2 0) (H 0) S (hne 0)) E3 hE3_pos
  let μ5 := condProb (primeSurvProb (headTuple2 1) (H 1) S (hne 1)) E5 hE5_pos
  let G3 := mod3BranchGrid D.s s_br M3 D.s_valid hs_br hM3
  let G5 := prime5BranchGrid M5 t5 hM5 ht5
  have hG3 := mod3BranchGrid_props D.s s_br M3 D.s_valid hs_br hM3
  have hG5 := prime5BranchGrid_props M5 t5 hM5 ht5
  let q_br := s_br / mod9M3 D.s
  let cap3 : ℕ → ℚ := fun a =>
    if a ≤ 1 then 1 else if a = 2 then (max5 D.s / mod9M3 D.s) / q_br else ((1 / mod9M3 D.s) / (3 : ℚ) ^ a) / q_br
  let cap5 : ℕ → ℚ := fun b => if b = 0 then 1 else (headCap 5 / (5 : ℚ) ^ b) / t5
  let idxSet := (Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1)) ×ˢ K_idx
  let ι := {p : (ℕ × ℕ) × (ℕ × ℕ) // p ∈ idxSet}
  -- Branch-filtered weight `wEff`: drops `a ≥ 1` terms whose residue mod `3` disagrees with `rBr`!
  let wEff : ι → ℚ := fun p =>
    if p.1.1.1 = 0 ∨ (3 : ℤ) ∣ (rBr : ℤ) - res p.1.1.1 p.1.1.2 p.1.2 then w p.1.1.1 p.1.1.2 p.1.2 else 0
  have hwEff_nn : ∀ p : ι, 0 ≤ wEff p := fun p => by dsimp only [wEff]; split_ifs <;> [exact hw_nn _ _ _; exact le_rfl]
  -- Step 0: Rewrite LHS as `q_br * t5 * E_{u0 ~ μ3}[E_{u1 ~ μ5}[hinge ...]]` and upper bound `act`:
  have hstep0 :
      (∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => E3 (x 0) ∧ E5 (x 1)),
        (crtFibreMeasure2 H S hne).pmf x *
          hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
            ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t))
      ≤ q_br * t5 * μ3.exp (fun u0 => μ5.exp (fun u1 =>
          hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t))) := by
    have hlhs_eq :
        (∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => E3 (x 0) ∧ E5 (x 1)),
          (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
              ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)) =
        ∑ u0 ∈ Finset.univ.filter E3, (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf u0 *
          ∑ u1 ∈ Finset.univ.filter E5, (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).pmf u1 *
            hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
              ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act (fun i => match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1) ab.1 ab.2 k)) - t) := by
      have h1 := crtFibreMeasure2_exp_eq H S hne (fun x =>
        if E3 (x 0) ∧ E5 (x 1) then
          hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
            ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)
        else 0)
      unfold FinProb.exp at h1
      rw [Finset.sum_filter]
      have h2 : ∑ x : HeadSpace2 H S, (if E3 (x 0) ∧ E5 (x 1) then (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
              ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t) else 0) =
          ∑ x : HeadSpace2 H S, (crtFibreMeasure2 H S hne).pmf x *
            (if E3 (x 0) ∧ E5 (x 1) then hinge ((∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1),
              ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t) else 0) :=
        Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [h2, h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u0 _ => ?_
      by_cases h3 : E3 u0
      · simp only [h3, true_and, ↓reduceIte, Finset.sum_filter]
        congr 1; refine Finset.sum_congr rfl fun u1 _ => by split_ifs <;> ring
      · simp only [h3, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hrhs_eq : q_br * t5 * μ3.exp (fun u0 => μ5.exp (fun u1 =>
          hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t))) =
        ∑ u0 ∈ Finset.univ.filter E3, (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).pmf u0 *
          ∑ u1 ∈ Finset.univ.filter E5, (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).pmf u1 *
            hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
              indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t) := by
      have h3 := condProb_exp (primeSurvProb (headTuple2 0) (H 0) S (hne 0)) E3 hE3_pos
        (fun u0 => t5 * μ5.exp (fun u1 => hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
          indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)))
      have h5 : ∀ u0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S},
            t5 * μ5.exp (fun u1 => hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)) =
          ∑ u1 ∈ Finset.univ.filter E5, (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).pmf u1 *
            hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
              indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t) := fun u0 => by
        rw [← hE5_prob]; exact condProb_exp _ E5 hE5_pos _
      simp_rw [← h5, ← h3, hE3_prob]
      unfold FinProb.exp; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u0 _ => by ring
    rw [hlhs_eq, hrhs_eq]
    refine Finset.sum_le_sum fun u0 hu0 => mul_le_mul_of_nonneg_left ?_ ((primeSurvProb _ _ _ _).nonneg u0)
    have hmod3 : u0.1.val % 3 = rBr := hE3_mod3 u0 (Finset.mem_filter.mp hu0).2
    refine Finset.sum_le_sum fun u1 _ => mul_le_mul_of_nonneg_left (hinge_mono (sub_le_sub_right ?_ t)) ((primeSurvProb _ _ _ _).nonneg u1)
    let x : HeadSpace2 H S := fun i => match i with | ⟨0, _⟩ => u0 | ⟨1, _⟩ => u1
    have hsum_eq : ∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
          indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) =
        ∑ ab ∈ Finset.range (min (H 0) M3 + 1) ×ˢ Finset.range (min (H 1) M5 + 1), ∑ k ∈ K_idx,
          ((if ab.1 = 0 ∨ (3 : ℤ) ∣ (rBr : ℤ) - res ab.1 ab.2 k then w ab.1 ab.2 k else 0) *
            indQ (((3 ^ ab.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res ab.1 ab.2 k)) *
            indQ (((5 ^ ab.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res ab.1 ab.2 k) := by
      rw [Finset.univ_eq_attach]
      have h1 := Finset.sum_attach idxSet (fun p =>
        ((if p.1.1 = 0 ∨ (3 : ℤ) ∣ (rBr : ℤ) - res p.1.1 p.1.2 p.2 then w p.1.1 p.1.2 p.2 else 0) *
          indQ (((3 ^ p.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1 p.1.2 p.2)) *
          indQ (((5 ^ p.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1 p.1.2 p.2))
      change ∑ p ∈ idxSet.attach, _ = _
      rw [h1, Finset.sum_product]
    rw [hsum_eq]
    refine Finset.sum_le_sum fun ab _ => Finset.sum_le_sum fun k _ => ?_
    change w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k) ≤
      ((if ab.1 = 0 ∨ (3 : ℤ) ∣ (rBr : ℤ) - res ab.1 ab.2 k then w ab.1 ab.2 k else 0) *
        indQ (((3 ^ ab.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res ab.1 ab.2 k)) *
        indQ (((5 ^ ab.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res ab.1 ab.2 k)
    by_cases ha : act x ab.1 ab.2 k
    · have himp := hact_imp x ab.1 ab.2 k ha
      dsimp only [x] at himp
      have hbranch : ab.1 = 0 ∨ (3 : ℤ) ∣ (rBr : ℤ) - res ab.1 ab.2 k := by
        by_cases ha0 : ab.1 = 0
        · exact Or.inl ha0
        · right
          have h3dvd : (3 : ℤ) ∣ (u0.1.val : ℤ) - res ab.1 ab.2 k :=
            dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self 3 ha0)) himp.1
          omega
      simp only [indQ, ha, himp.1, himp.2, hbranch, ↓reduceIte, mul_one]; exact le_rfl
    · simp only [indQ, ha, ↓reduceIte, mul_zero]
      exact mul_nonneg (mul_nonneg (by split_ifs <;> [exact hw_nn _ _ _; exact le_rfl]) (indQ_nonneg _)) (indQ_nonneg _)
  -- Step 1: Align `u1 ~ μ5` on `G5`, then `u0 ~ μ3` on `G3`:
  have hstep12 : q_br * t5 * μ3.exp (fun u0 => μ5.exp (fun u1 =>
          hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)))
      ≤ ∑ k3 : Fin M3, ∑ k5 : Fin (M5 + 1),
          (q_br * G3.len k3) * (t5 * G5.len k5) *
            hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
              indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t) := by
    have h5_al : ∀ u0 : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S},
          μ5.exp (fun u1 =>
          hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t))
        ≤ ∑ k5 : Fin (M5 + 1), G5.len k5 *
            hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
              indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) - t) := by
      intro u0
      refine one_coord_hinge_alignment μ5
        (fun p : ι => wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2))
        t (fun p u1 => ((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)
        (fun p => cap5 p.1.1.2) G5 (fun p => mul_nonneg (hwEff_nn p) (indQ_nonneg _)) ?_ ?_
      · intro p
        have hb_le : p.1.1.2 ≤ H 1 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).2)) (min_le_left _ _)
        dsimp only [cap5]; split_ifs with hb0
        · exact finprob_prob_le_one _ _
        · have hc := condProb_prob_le (primeSurvProb (headTuple2 1) (H 1) S (hne 1)) E5
            (fun u1 => ((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) hE5_pos
          rw [hE5_prob] at hc
          exact le_trans hc (div_le_div_of_nonneg_right
            (primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) p.1.1.2 hb_le _) (le_of_lt ht5_pos))
      · intro p
        have hb_le : p.1.1.2 ≤ M5 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).2)) (min_le_right _ _)
        exact hG5.1 p.1.1.2 hb_le
    have h3_al : ∀ k5 : Fin (M5 + 1), μ3.exp (fun u0 =>
          hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
            indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t))
        ≤ ∑ k3 : Fin M3, G3.len k3 *
            hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
              indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t) := by
      intro k5
      refine one_coord_hinge_alignment μ3
        (fun p : ι => wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2))
        t (fun p u0 => ((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)
        (fun p => cap3 p.1.1.1) G3 (fun p => mul_nonneg (hwEff_nn p) (indQ_nonneg _)) ?_ ?_
      · intro p
        have ha_le : p.1.1.1 ≤ H 0 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).1)) (min_le_left _ _)
        dsimp only [cap3]; split_ifs with ha1 ha2
        · exact finprob_prob_le_one _ _
        · have hc := condProb_prob_le (primeSurvProb (headTuple2 0) (H 0) S (hne 0)) E3
            (fun u0 => ((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) hE3_pos
          rw [hE3_prob] at hc
          have hcyl := (case2_cyl3_bounds D hH.1).1 (res p.1.1.1 p.1.1.2 p.1.2)
          rw [(mod9_q_bounds D.s D.s_valid).2.1] at hcyl
          rw [ha2] at hc hcyl ⊢
          exact le_trans hc (div_le_div_of_nonneg_right hcyl (le_of_lt hq_br_pos))
        · have hc := condProb_prob_le (primeSurvProb (headTuple2 0) (H 0) S (hne 0)) E3
            (fun u0 => ((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) hE3_pos
          rw [hE3_prob] at hc
          exact le_trans hc (div_le_div_of_nonneg_right ((case2_cyl3_bounds D hH.1).2 p.1.1.1 (by omega) ha_le _) (le_of_lt hq_br_pos))
      · intro p
        have ha_le : p.1.1.1 ≤ M3 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp p.2).1).1)) (min_le_right _ _)
        exact hG3.1 p.1.1.1 ha_le
    have hcomb : μ3.exp (fun u0 => μ5.exp (fun u1 =>
          hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
            indQ (((5 ^ p.1.1.2 : ℕ) : ℤ) ∣ (u1.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)))
        ≤ ∑ k3 : Fin M3, ∑ k5 : Fin (M5 + 1), G3.len k3 * G5.len k5 *
            hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
              indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t) := by
      calc _ ≤ ∑ u0, μ3.pmf u0 * ∑ k5 : Fin (M5 + 1), G5.len k5 *
              hinge ((∑ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
                indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) - t) :=
            Finset.sum_le_sum fun u0 _ => mul_le_mul_of_nonneg_left (h5_al u0) (μ3.nonneg u0)
        _ = ∑ k5 : Fin (M5 + 1), G5.len k5 * μ3.exp (fun u0 =>
              hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
                indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) - t)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; unfold FinProb.exp
            refine Finset.sum_congr rfl fun k5 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u0 _ => ?_
            have hc : ∀ p : ι, (wEff p * indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2)) *
                indQ (G5.b k5.succ ≤ cap5 p.1.1.2) =
                (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
                indQ (((3 ^ p.1.1.1 : ℕ) : ℤ) ∣ (u0.1.val : ℤ) - res p.1.1.1 p.1.1.2 p.1.2) := fun _ => by ring
            simp_rw [hc]; ring
        _ ≤ ∑ k5 : Fin (M5 + 1), G5.len k5 * ∑ k3 : Fin M3, G3.len k3 *
              hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
                indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t) :=
            Finset.sum_le_sum fun k5 _ => mul_le_mul_of_nonneg_left (h3_al k5) (unitGrid_len_nonneg G5 k5)
        _ = _ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k5 _ => by ring
    refine le_trans (mul_le_mul_of_nonneg_left hcomb (mul_nonneg (le_of_lt hq_br_pos) (le_of_lt ht5_pos))) (le_of_eq ?_)
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k3 _ => Finset.sum_congr rfl fun k5 _ => by ring
  -- Step 2: Evaluate each `(k3, k5)` cell and reindex `(k3, k5) ↦ (M3 - k3, M5 - k5)`:
  refine le_trans hstep0 (le_trans hstep12 ?_)
  have hcell : ∀ (k3 : Fin M3) (k5 : Fin (M5 + 1)),
      (q_br * G3.len k3) * (t5 * G5.len k5) *
        hinge ((∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) *
          indQ (G3.b k3.succ ≤ cap3 p.1.1.1)) - t)
      ≤ mod3LevelWt D.s s_br M3 (M3 - k3.val) * primeLevelWt5 M5 t5 (M5 - k5.val) *
          hinge ((((1 + (M5 - k5.val) : ℕ) : ℚ) +
            ∑ a ∈ Finset.Icc 1 (M3 - k3.val), ∑ b ∈ Finset.range (M5 - k5.val + 1), wBr a b) - t) := by
    intro k3 k5
    rw [hG3.2.1 k3, hG5.2.1 k5]
    have hwt_nn : 0 ≤ mod3LevelWt D.s s_br M3 (M3 - k3.val) * primeLevelWt5 M5 t5 (M5 - k5.val) := by
      rw [← hG3.2.1 k3, ← hG5.2.1 k5]
      exact mul_nonneg (mul_nonneg (le_of_lt hq_br_pos) (unitGrid_len_nonneg G3 k3))
        (mul_nonneg (le_of_lt ht5_pos) (unitGrid_len_nonneg G5 k5))
    refine mul_le_mul_of_nonneg_left (hinge_mono (sub_le_sub_right ?_ t)) hwt_nn
    have hrew : ∑ p : ι, (wEff p * indQ (G5.b k5.succ ≤ cap5 p.1.1.2)) * indQ (G3.b k3.succ ≤ cap3 p.1.1.1) =
        (∑ b ∈ Finset.range (min (H 1) M5 + 1), (∑ k ∈ K_idx, w 0 b k) * indQ (b ≤ M5 - k5.val)) +
        (∑ a ∈ Finset.Icc 1 (min (H 0) M3), ∑ b ∈ Finset.range (min (H 1) M5 + 1),
          wBr a b * indQ (a ≤ M3 - k3.val) * indQ (b ≤ M5 - k5.val)) := by
      rw [Finset.univ_eq_attach]
      have h1 := Finset.sum_attach idxSet (fun p =>
        ((if p.1.1 = 0 ∨ (3 : ℤ) ∣ (rBr : ℤ) - res p.1.1 p.1.2 p.2 then w p.1.1 p.1.2 p.2 else 0) *
          indQ (G5.b k5.succ ≤ cap5 p.1.2)) * indQ (G3.b k3.succ ≤ cap3 p.1.1))
      change ∑ p ∈ idxSet.attach, _ = _
      rw [h1, Finset.sum_product, Finset.sum_product]
      have hsp0 : Finset.range (min (H 0) M3 + 1) = insert 0 (Finset.Icc 1 (min (H 0) M3)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp0, Finset.sum_insert (by simp)]
      congr 1
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hb_le : b ≤ M5 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (min_le_right _ _)
        have hi3 : indQ (G3.b k3.succ ≤ cap3 0) = 1 := by
          unfold indQ; split_ifs with h
          · rfl
          · exact absurd ((hG3.2.2 k3 0 (Nat.zero_le _)).mpr (Nat.zero_le _)) h
        have hi5 : indQ (G5.b k5.succ ≤ cap5 b) = indQ (b ≤ M5 - k5.val) :=
          indQ_congr (hG5.2.2 k5 b hb_le)
        dsimp only
        simp only [true_or, ↓reduceIte, hi3, hi5, mul_one, ← Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha_H : a ≤ H 0 := le_trans (Finset.mem_Icc.mp ha).2 (min_le_left _ _)
        have ha_M : a ≤ M3 := le_trans (Finset.mem_Icc.mp ha).2 (min_le_right _ _)
        have hb_H : b ≤ H 1 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (min_le_left _ _)
        have hb_M : b ≤ M5 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) (min_le_right _ _)
        have hi3 : indQ (G3.b k3.succ ≤ cap3 a) = indQ (a ≤ M3 - k3.val) :=
          indQ_congr (hG3.2.2 k3 a ha_M)
        have hi5 : indQ (G5.b k5.succ ≤ cap5 b) = indQ (b ≤ M5 - k5.val) :=
          indQ_congr (hG5.2.2 k5 b hb_M)
        dsimp only [wBr]
        simp only [show a ≠ 0 by omega, false_or, ha_H, hb_H, and_self, ↓reduceIte, hi3, hi5]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    have h0_le : ∑ b ∈ Finset.range (min (H 1) M5 + 1), (∑ k ∈ K_idx, w 0 b k) * indQ (b ≤ M5 - k5.val)
        ≤ ((1 + (M5 - k5.val) : ℕ) : ℚ) := by
      calc _ ≤ ∑ b ∈ Finset.range (M5 + 1), (1 : ℚ) * indQ (b ≤ M5 - k5.val) := by
            refine le_trans (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hw_sum 0 b) (indQ_nonneg _)) ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
              (fun _ _ _ => mul_nonneg zero_le_one (indQ_nonneg _))
        _ = ((1 + (M5 - k5.val) : ℕ) : ℚ) := by
            simp_rw [one_mul]; unfold indQ; rw [← Finset.sum_filter]
            have hf : (Finset.range (M5 + 1)).filter (fun b => b ≤ M5 - k5.val) = Finset.range (M5 - k5.val + 1) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; congr 1; omega
    have h1_le : ∑ a ∈ Finset.Icc 1 (min (H 0) M3), ∑ b ∈ Finset.range (min (H 1) M5 + 1),
          wBr a b * indQ (a ≤ M3 - k3.val) * indQ (b ≤ M5 - k5.val)
        ≤ ∑ a ∈ Finset.Icc 1 (M3 - k3.val), ∑ b ∈ Finset.range (M5 - k5.val + 1), wBr a b := by
      have hwBr_nn : ∀ a b, 0 ≤ wBr a b := fun a b => by
        dsimp only [wBr]; split_ifs
        · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hw_nn _ _ _; exact le_rfl]
        · exact le_rfl
      calc _ ≤ ∑ a ∈ Finset.Icc 1 M3, ∑ b ∈ Finset.range (M5 + 1),
              wBr a b * indQ (a ≤ M3 - k3.val) * indQ (b ≤ M5 - k5.val) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun a ha => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, le_trans (Finset.mem_Icc.mp ha).2 (min_le_right _ _)⟩)
              (fun a _ _ => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hwBr_nn a b) (indQ_nonneg _)) (indQ_nonneg _)) |>.trans ?_
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
              (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
              (fun b _ _ => mul_nonneg (mul_nonneg (hwBr_nn a b) (indQ_nonneg _)) (indQ_nonneg _))
        _ = ∑ a ∈ Finset.Icc 1 (M3 - k3.val), ∑ b ∈ Finset.range (M5 - k5.val + 1), wBr a b := by
            have hfa : (Finset.Icc 1 M3).filter (fun a => a ≤ M3 - k3.val) = Finset.Icc 1 (M3 - k3.val) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            have hfb : (Finset.range (M5 + 1)).filter (fun b => b ≤ M5 - k5.val) = Finset.range (M5 - k5.val + 1) := by
              ext b; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [← hfa, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha' : a ≤ M3 - k3.val
            · simp only [ha', indQ, ↓reduceIte, mul_one]
              rw [← hfb, Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
            · simp only [ha', indQ, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]
    linarith
  refine le_trans (Finset.sum_le_sum fun k3 _ => Finset.sum_le_sum fun k5 _ => hcell k3 k5) (le_of_eq ?_)
  refine Finset.sum_bij (fun k3 _ => M3 - k3.val) (fun k3 _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k1 _ k2 _ h => Fin.ext (by omega))
    (fun lv3 hlv3 => ⟨⟨M3 - lv3, by have := Finset.mem_Icc.mp hlv3; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_Icc.mp hlv3; omega⟩) ?_
  intro k3 _
  refine Finset.sum_bij (fun k5 _ => M5 - k5.val) (fun k5 _ => Finset.mem_range.mpr (by omega))
    (fun k1 _ k2 _ h => Fin.ext (by omega))
    (fun lv5 hlv5 => ⟨⟨M5 - lv5, by have := Finset.mem_range.mp hlv5; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_range.mp hlv5; omega⟩) ?_
  intro k5 _; rfl

private lemma secant_pointwise_bound {A0 : ℚ} {lv3 : ℕ} {Z : ℚ} (t : ℚ)
    (hA0 : 0 < A0) (hlv3 : 1 ≤ lv3) (hZ0 : 0 ≤ Z) (hZM : Z ≤ (lv3 : ℚ) * A0) :
    hinge (A0 + Z - t) ≤ hinge (A0 - t) + secSlope A0 lv3 t * Z := by
  let M : ℚ := (lv3 : ℚ) * A0
  have hM : 0 < M := mul_pos (by exact_mod_cast (by omega : 0 < lv3)) hA0
  let lam : ℚ := Z / M
  have hlam0 : 0 ≤ lam := div_nonneg hZ0 (le_of_lt hM)
  have hlam1 : lam ≤ 1 := (div_le_one hM).mpr hZM
  have heq : A0 + Z - t = (1 - lam) * (A0 - t) + lam * (A0 + M - t) := by
    dsimp only [lam]; field_simp [ne_of_gt hM]; ring
  rw [heq]
  have hc := hinge_convex hlam0 hlam1 (A0 - t) (A0 + M - t)
  unfold secSlope; dsimp only
  have hrew : (1 - lam) * hinge (A0 - t) + lam * hinge (A0 + M - t) =
      hinge (A0 - t) + ((hinge (A0 + M - t) - hinge (A0 - t)) / M) * Z := by
    dsimp only [lam]; field_simp [ne_of_gt hM]; ring
  linarith

private lemma sum2_secant_swap (A_M B5_M : ℕ) (W : ℕ → ℕ → ℚ) (z : ℕ → ℕ → ℚ) :
    (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
        W lv3 lv5 * (∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1), z a b5))
    = ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
        (∑ lv3 ∈ Finset.Icc a A_M, ∑ lv5 ∈ Finset.Icc b5 B5_M, W lv3 lv5) * z a b5 := by
  have h1 : ∀ (M : ℕ) (f : ℕ → ℕ → ℚ),
      ∑ lv ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 lv, f lv k =
      ∑ k ∈ Finset.Icc 1 M, ∑ lv ∈ Finset.Icc k M, f lv k := by
    intro M f
    have hL : ∑ lv ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 lv, f lv k =
        ∑ lv ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, if k ≤ lv then f lv k else 0 := by
      refine Finset.sum_congr rfl fun lv hlv => ?_
      rw [← Finset.sum_filter]
      have hf : (Finset.Icc 1 M).filter (fun k => k ≤ lv) = Finset.Icc 1 lv := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; have := (Finset.mem_Icc.mp hlv).2; omega
      rw [hf]
    have hR : ∑ k ∈ Finset.Icc 1 M, ∑ lv ∈ Finset.Icc k M, f lv k =
        ∑ k ∈ Finset.Icc 1 M, ∑ lv ∈ Finset.Icc 1 M, if k ≤ lv then f lv k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      have hf : (Finset.Icc 1 M).filter (fun lv => k ≤ lv) = Finset.Icc k M := by
        ext lv; simp only [Finset.mem_filter, Finset.mem_Icc]; have := (Finset.mem_Icc.mp hk).1; omega
      rw [hf]
    rw [hL, hR, Finset.sum_comm]
  have h2 : ∀ (M : ℕ) (f : ℕ → ℕ → ℚ),
      ∑ lv ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (lv + 1), f lv k =
      ∑ k ∈ Finset.range (M + 1), ∑ lv ∈ Finset.Icc k M, f lv k := by
    intro M f
    have hL : ∑ lv ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (lv + 1), f lv k =
        ∑ lv ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1), if k ≤ lv then f lv k else 0 := by
      refine Finset.sum_congr rfl fun lv hlv => ?_
      rw [← Finset.sum_filter]
      have hf : (Finset.range (M + 1)).filter (fun k => k ≤ lv) = Finset.range (lv + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp hlv; omega
      rw [hf]
    have hR : ∑ k ∈ Finset.range (M + 1), ∑ lv ∈ Finset.Icc k M, f lv k =
        ∑ k ∈ Finset.range (M + 1), ∑ lv ∈ Finset.range (M + 1), if k ≤ lv then f lv k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter]
      have hf : (Finset.range (M + 1)).filter (fun lv => k ≤ lv) = Finset.Icc k M := by
        ext lv; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hf]
    rw [hL, hR, Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hstep1 : ∀ lv3 : ℕ,
      (∑ lv5 ∈ Finset.range (B5_M + 1), ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1), W lv3 lv5 * z a b5) =
      ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (B5_M + 1), ∑ lv5 ∈ Finset.Icc b5 B5_M, W lv3 lv5 * z a b5 := by
    intro lv3; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => h2 B5_M (fun lv5 b5 => W lv3 lv5 * z a b5)
  simp_rw [hstep1]
  rw [h1 A_M (fun lv3 a => ∑ b5 ∈ Finset.range (B5_M + 1), ∑ lv5 ∈ Finset.Icc b5 B5_M, W lv3 lv5 * z a b5)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b5 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun lv3 _ => by rw [Finset.sum_mul]

private lemma mod3LevelWt_sum_eq (s : Fin 5 → ℚ) (s_br : ℚ) (M : ℕ) (hM : 3 ≤ M) :
    ∑ lv3 ∈ Finset.Icc 1 M, mod3LevelWt s s_br M lv3 = s_br / mod9M3 s := by
  have hsp : Finset.Icc 1 M = insert 1 (insert 2 (insert M (Finset.Ico 3 M))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have h1 : mod3LevelWt s s_br M 1 = s_br / mod9M3 s - max5 s / mod9M3 s := by simp [mod3LevelWt]
  have h2 : mod3LevelWt s s_br M 2 = max5 s / mod9M3 s - (1 / mod9M3 s) / 27 := by simp [mod3LevelWt]
  have hM' : mod3LevelWt s s_br M M = (1 / mod9M3 s) / (3 : ℚ) ^ M := by
    unfold mod3LevelWt; dsimp only; simp [show M ≠ 1 by omega, show M ≠ 2 by omega]
  have hico : ∑ lv3 ∈ Finset.Ico 3 M, mod3LevelWt s s_br M lv3 =
      (1 / mod9M3 s) / 27 - (1 / mod9M3 s) / (3 : ℚ) ^ M := by
    have ht : ∀ lv3 ∈ Finset.Ico 3 M, mod3LevelWt s s_br M lv3 =
        (1 / mod9M3 s) / (3 : ℚ) ^ lv3 - (1 / mod9M3 s) / (3 : ℚ) ^ (lv3 + 1) := by
      intro lv3 hlv3
      have h3 := (Finset.mem_Ico.mp hlv3).1; have hlt := (Finset.mem_Ico.mp hlv3).2
      unfold mod3LevelWt; dsimp only; simp [show lv3 ≠ 1 by omega, show lv3 ≠ 2 by omega, h3, hlt]
    rw [Finset.sum_congr rfl ht]
    have hcm := cellPhiFin_mass s s_br M hM 0
    dsimp only at hcm; linarith
  rw [h1, h2, hM', hico]; ring

private lemma mod3LevelWt_nonneg (s : Fin 5 → ℚ) (s_br : ℚ) (M : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (_hM : 3 ≤ M) (lv3 : ℕ) :
    0 ≤ mod3LevelWt s s_br M lv3 := by
  have hb := mod9_basic_bounds s hs
  have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
  have h27 : (1 / mod9M3 s) / 27 < max5 s / mod9M3 s := by
    have := (mod9_q_bounds s hs).2.2.1; rw [(mod9_q_bounds s hs).2.1] at this; exact this
  unfold mod3LevelWt; dsimp only
  split_ifs with h1 h2 h3 h4
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hbr (le_of_lt hMpos))
  · linarith
  · refine sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    rw [pow_succ]; have : (0 : ℚ) ≤ (3 : ℚ) ^ lv3 := by positivity
    linarith
  · positivity
  · exact le_rfl

private lemma case2_branchExp_combine (s : Fin 5 → ℚ) (v5R v5B : ℚ) (A B : ℕ)
    (hs : Mod9CellWeights s) (hv5R0 : 0 ≤ v5R) (hv5B0 : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hA3 : 3 ≤ A) (hB1 : 1 ≤ B)
    (wR wB : ℕ → ℕ → ℚ) (hwR_nn : ∀ a b, 0 ≤ wR a b) (hwB_nn : ∀ a b, 0 ≤ wB a b)
    (hwRB_sum : ∀ a b, wR a b + wB a b ≤ 1) (t : ℚ) :
    (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1),
      mod3LevelWt s (mod9SR s) A lv3 * primeLevelWt5 B (1 - v5R) lv5 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t)) +
    (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1),
      mod3LevelWt s (mod9SB s) A lv3 * primeLevelWt5 B (1 - v5B) lv5 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t))
      ≤ branchExp35 A B s v5R v5B t := by
  have hb := mod9_basic_bounds s hs
  have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
  have hsR_gt : max5 s < mod9SR s := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
  have hsB_gt : max5 s < mod9SB s := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have hsingle_phi : ∀ (s_br : ℚ) (hbr_le : max5 s ≤ s_br) (wX : ℕ → ℕ → ℚ)
      (hwX_le : ∀ a b, wX a b ≤ 1) (lv5 : ℕ),
      ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b) - t)
      ≤ cellPhiFin s s_br A ((lv5 + 1 : ℕ) : ℚ) t := by
    intro s_br hbr_le wX hwX_le lv5
    have hterm : ∀ lv3 ∈ Finset.Icc 1 A,
        mod3LevelWt s s_br A lv3 *
          hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b) - t)
        ≤ mod3LevelWt s s_br A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * ((lv5 + 1 : ℕ) : ℚ) - t) := by
      intro lv3 hlv3
      refine mul_le_mul_of_nonneg_left (hinge_mono (sub_le_sub_right ?_ t))
        (mod3LevelWt_nonneg s s_br A hs hbr_le hA3 lv3)
      have hsum_le : ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b ≤
          (lv3 : ℚ) * ((lv5 + 1 : ℕ) : ℚ) := by
        calc _ ≤ ∑ _a ∈ Finset.Icc 1 lv3, ∑ _b ∈ Finset.range (lv5 + 1), (1 : ℚ) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hwX_le a b
          _ = (lv3 : ℚ) * ((lv5 + 1 : ℕ) : ℚ) := by
              simp only [Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul, mul_one]
              have h1 := (Finset.mem_Icc.mp hlv3).1; rw [show lv3 + 1 - 1 = lv3 by omega]
      push_cast at hsum_le ⊢; linarith
    refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
    have hsp : Finset.Icc 1 A = insert 1 (insert 2 (insert A (Finset.Ico 3 A))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    unfold cellPhiFin; dsimp only
    have h1 : mod3LevelWt s s_br A 1 = s_br / mod9M3 s - max5 s / mod9M3 s := by simp [mod3LevelWt]
    have h2 : mod3LevelWt s s_br A 2 = max5 s / mod9M3 s - (1 / mod9M3 s) / 27 := by simp [mod3LevelWt]
    have hA' : mod3LevelWt s s_br A A = (1 / mod9M3 s) / (3 : ℚ) ^ A := by
      unfold mod3LevelWt; dsimp only; simp [show A ≠ 1 by omega, show A ≠ 2 by omega]
    have hico : ∑ lv3 ∈ Finset.Ico 3 A, mod3LevelWt s s_br A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * ((lv5 + 1 : ℕ) : ℚ) - t) =
        ∑ a ∈ Finset.Ico 3 A, ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
          hinge (((a + 1 : ℕ) : ℚ) * ((lv5 + 1 : ℕ) : ℚ) - t) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have h3 := (Finset.mem_Ico.mp ha).1; have hlt := (Finset.mem_Ico.mp ha).2
      unfold mod3LevelWt; dsimp only; simp [show a ≠ 1 by omega, show a ≠ 2 by omega, h3, hlt]
    rw [h1, h2, hA', hico]
    simp only [show ((1 + 1 : ℕ) : ℚ) = 2 by norm_num, show ((2 + 1 : ℕ) : ℚ) = 3 by norm_num]
    ring
  have hpair_RB : ∀ lv5 : ℕ,
      (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SR s) A lv3 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t)) +
      (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SB s) A lv3 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t))
      ≤ cellPairFin s (mod9SR s) (mod9SB s) A ((lv5 + 1 : ℕ) : ℚ) t := by
    intro lv5
    set m : ℚ := ((lv5 + 1 : ℕ) : ℚ)
    have hm_eq : ((1 + lv5 : ℕ) : ℚ) = m := by dsimp only [m]; push_cast; ring
    have hwt_eq : ∀ lv3 : ℕ, 2 ≤ lv3 → mod3LevelWt s (mod9SR s) A lv3 = mod3LevelWt s (mod9SB s) A lv3 := by
      intro lv3 h2; unfold mod3LevelWt; dsimp only; simp [show lv3 ≠ 1 by omega]
    have hwt1_diff : mod3LevelWt s (mod9SR s) A 1 =
        mod3LevelWt s (mod9SB s) A 1 + (mod9SR s / mod9M3 s - mod9SB s / mod9M3 s) := by
      unfold mod3LevelWt; dsimp only; simp
    have hsp1 : Finset.Icc 1 A = insert 1 (Finset.Icc 2 A) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsup : ∀ lv3 ∈ Finset.Icc 1 A,
        hinge ((m + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) +
        hinge ((m + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t)
        ≤ hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) + hinge (m - t) := by
      intro lv3 hlv3
      set XR := ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b
      set XB := ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b
      have hXR0 : 0 ≤ XR := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hwR_nn a b
      have hXB0 : 0 ≤ XB := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hwB_nn a b
      have hsum_le : XR + XB ≤ (lv3 : ℚ) * m := by
        dsimp only [XR, XB, m]
        simp_rw [← Finset.sum_add_distrib]
        calc ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), (wR a b + wB a b)
            ≤ ∑ _a ∈ Finset.Icc 1 lv3, ∑ _b ∈ Finset.range (lv5 + 1), (1 : ℚ) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hwRB_sum a b
          _ = (lv3 : ℚ) * ((lv5 + 1 : ℕ) : ℚ) := by
              simp only [Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul, mul_one]
              have h1 := (Finset.mem_Icc.mp hlv3).1; rw [show lv3 + 1 - 1 = lv3 by omega]
      have h3 : m - t + XR + XB ≤ ((lv3 + 1 : ℕ) : ℚ) * m - t := by push_cast; linarith
      have hmono := hinge_mono h3
      have hs' := hinge_supermod (a := m - t) hXR0 hXB0
      have heq1 : m - t + XR = m + XR - t := by ring
      have heq2 : m - t + XB = m + XB - t := by ring
      have hstep : hinge (m - t + XR) + hinge (m - t + XB) ≤
          hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) + hinge (m - t) := by linarith
      rw [heq1, heq2] at hstep
      exact hstep
    have h1_rem : hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t)
        ≤ hinge (((1 + 1 : ℕ) : ℚ) * m - t) := by
      refine hinge_mono ?_
      have hsum : ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wR a b ≤ m := by
        simp only [Finset.Icc_self, Finset.sum_singleton]
        calc _ ≤ ∑ _b ∈ Finset.range (lv5 + 1), (1 : ℚ) :=
              Finset.sum_le_sum fun b _ => by linarith [hwRB_sum 1 b, hwB_nn 1 b]
          _ = m := by simp [m]
      push_cast; linarith
    have hRB_le : mod9SB s ≤ mod9SR s := by linarith [hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
    have hdiff_nn : 0 ≤ mod9SR s / mod9M3 s - mod9SB s / mod9M3 s :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right hRB_le (le_of_lt hMpos))
    have hwtB_nn : ∀ lv3, 0 ≤ mod3LevelWt s (mod9SB s) A lv3 :=
      mod3LevelWt_nonneg s (mod9SB s) A hs (le_of_lt hsB_gt) hA3
    simp_rw [hm_eq]
    rw [hsp1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hwt1_diff]
    have h2_sum : (∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 *
          hinge ((m + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t)) +
        (∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 *
          hinge ((m + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t))
        ≤ (∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t)) +
          (∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 * hinge (m - t)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun lv3 hlv3 => ?_
      have h2 := (Finset.mem_Icc.mp hlv3).1
      rw [hwt_eq lv3 h2, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hsup lv3 (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hlv3).2⟩)) (hwtB_nn lv3)
    have h1_comb : (mod3LevelWt s (mod9SB s) A 1 + (mod9SR s / mod9M3 s - mod9SB s / mod9M3 s)) *
          hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) +
        mod3LevelWt s (mod9SB s) A 1 *
          hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t)
        ≤ mod3LevelWt s (mod9SR s) A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t) +
          mod3LevelWt s (mod9SB s) A 1 * hinge (m - t) := by
      rw [hwt1_diff]
      have hs1 := mul_le_mul_of_nonneg_left (hsup 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) (hwtB_nn 1)
      have hs2 := mul_le_mul_of_nonneg_left h1_rem hdiff_nn
      rw [mul_add, mul_add] at hs1
      rw [add_mul, add_mul]
      calc _ = (mod3LevelWt s (mod9SB s) A 1 * hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) +
                  mod3LevelWt s (mod9SB s) A 1 * hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t)) +
                (mod9SR s / mod9M3 s - mod9SB s / mod9M3 s) *
                  hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) := by ring
        _ ≤ (mod3LevelWt s (mod9SB s) A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t) +
                mod3LevelWt s (mod9SB s) A 1 * hinge (m - t)) +
              (mod9SR s / mod9M3 s - mod9SB s / mod9M3 s) * hinge (((1 + 1 : ℕ) : ℚ) * m - t) := add_le_add hs1 hs2
        _ = _ := by ring
    have hphiR_eq : mod3LevelWt s (mod9SR s) A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t) +
        ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) =
        cellPhiFin s (mod9SR s) A m t := by
      have hins : ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) =
          mod3LevelWt s (mod9SR s) A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t) +
          ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) := by
        rw [hsp1, Finset.sum_insert (by simp)]
      rw [← hins]
      have hsp : Finset.Icc 1 A = insert 1 (insert 2 (insert A (Finset.Ico 3 A))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      unfold cellPhiFin; dsimp only
      have h1' : mod3LevelWt s (mod9SR s) A 1 = mod9SR s / mod9M3 s - max5 s / mod9M3 s := by simp [mod3LevelWt]
      have h2' : mod3LevelWt s (mod9SR s) A 2 = max5 s / mod9M3 s - (1 / mod9M3 s) / 27 := by simp [mod3LevelWt]
      have hA' : mod3LevelWt s (mod9SR s) A A = (1 / mod9M3 s) / (3 : ℚ) ^ A := by
        unfold mod3LevelWt; dsimp only; simp [show A ≠ 1 by omega, show A ≠ 2 by omega]
      have hico : ∑ lv3 ∈ Finset.Ico 3 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) =
          ∑ a ∈ Finset.Ico 3 A, ((1 / mod9M3 s) / (3 : ℚ) ^ a - (1 / mod9M3 s) / (3 : ℚ) ^ (a + 1)) *
            hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have h3 := (Finset.mem_Ico.mp ha).1; have hlt := (Finset.mem_Ico.mp ha).2
        unfold mod3LevelWt; dsimp only; simp [show a ≠ 1 by omega, show a ≠ 2 by omega, h3, hlt]
      rw [h1', h2', hA', hico]
      simp only [show ((1 + 1 : ℕ) : ℚ) = 2 by norm_num, show ((2 + 1 : ℕ) : ℚ) = 3 by norm_num]; ring
    have hmassB : mod3LevelWt s (mod9SB s) A 1 * hinge (m - t) +
        ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 * hinge (m - t) =
        (mod9SB s / mod9M3 s) * hinge (m - t) := by
      have hins : ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SB s) A lv3 * hinge (m - t) =
          mod3LevelWt s (mod9SB s) A 1 * hinge (m - t) +
          ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 * hinge (m - t) := by
        rw [hsp1, Finset.sum_insert (by simp)]
      rw [← hins, ← Finset.sum_mul, mod3LevelWt_sum_eq s (mod9SB s) A hA3]
    unfold cellPairFin; rw [max_eq_left hRB_le, min_eq_right hRB_le]
    calc _ = ((mod3LevelWt s (mod9SB s) A 1 + (mod9SR s / mod9M3 s - mod9SB s / mod9M3 s)) *
                hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) +
              mod3LevelWt s (mod9SB s) A 1 *
                hinge ((m + ∑ a ∈ Finset.Icc 1 1, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t)) +
              ((∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 *
                hinge ((m + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t)) +
              (∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 *
                hinge ((m + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t))) := by ring
      _ ≤ (mod3LevelWt s (mod9SR s) A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t) +
              mod3LevelWt s (mod9SB s) A 1 * hinge (m - t)) +
            ((∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t)) +
              (∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 * hinge (m - t))) :=
            add_le_add h1_comb h2_sum
      _ = (mod3LevelWt s (mod9SR s) A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t) +
              ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SR s) A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t)) +
            (mod3LevelWt s (mod9SB s) A 1 * hinge (m - t) +
              ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s (mod9SB s) A lv3 * hinge (m - t)) := by ring
      _ = cellPhiFin s (mod9SR s) A m t + (mod9SB s / mod9M3 s) * hinge (m - t) := by rw [hphiR_eq, hmassB]
  have hswap : ∀ (s_br v5 : ℚ) (wX : ℕ → ℕ → ℚ),
      (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1),
        mod3LevelWt s s_br A lv3 * primeLevelWt5 B (1 - v5) lv5 *
          hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b) - t)) =
      (1 - v5 - 4 / 15) * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 *
          hinge ((((1 + 0 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (0 + 1), wX a b) - t)) +
      ∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 *
          hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b) - t)) := by
    intro s_br v5 wX
    rw [Finset.sum_comm]
    have hsp0 : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp0, Finset.sum_insert (by simp)]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lv3 _ => ?_
      have h0 : primeLevelWt5 B (1 - v5) 0 = 1 - v5 - 4 / 15 := by norm_num [primeLevelWt5, headCap]
      rw [h0]; ring
    · refine Finset.sum_congr rfl fun lv5 hlv5 => ?_
      have h1 := (Finset.mem_Icc.mp hlv5).1
      have hhi : primeLevelWt5 B (1 - v5) lv5 = prime5HighAtom B lv5 := by
        unfold primeLevelWt5 prime5HighAtom headCap
        simp only [show lv5 ≠ 0 by omega, h1, hB1, and_true, ↓reduceIte]; split_ifs <;> norm_num
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lv3 _ => by rw [hhi]; ring
  rw [hswap (mod9SR s) v5R wR, hswap (mod9SB s) v5B wB]
  have hhi_le : (∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SR s) A lv3 *
          hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t))) +
      (∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SB s) A lv3 *
          hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t)))
      ≤ ∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * cellPairFin s (mod9SR s) (mod9SB s) A ((lv5 + 1 : ℕ) : ℚ) t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun lv5 _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hpair_RB lv5) (prime5HighAtom_nonneg B lv5)
  have hzone_R : 1 - v5R - 4 / 15 = (min (1 - v5R) (1 - v5B) - 4 / 15) + max 0 (v5B - v5R) := by
    rcases le_total v5R v5B with h | h
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  have hzone_B : 1 - v5B - 4 / 15 = (min (1 - v5R) (1 - v5B) - 4 / 15) + max 0 (v5R - v5B) := by
    rcases le_total v5R v5B with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hlA_nn : 0 ≤ min (1 - v5R) (1 - v5B) - 4 / 15 := by
    rw [sub_nonneg, le_min_iff]; constructor <;> linarith
  have hp0 := hpair_RB 0
  have hphiR0 := hsingle_phi (mod9SR s) (le_of_lt hsR_gt) wR (fun a b => by linarith [hwRB_sum a b, hwB_nn a b]) 0
  have hphiB0 := hsingle_phi (mod9SB s) (le_of_lt hsB_gt) wB (fun a b => by linarith [hwRB_sum a b, hwR_nn a b]) 0
  simp only [Nat.zero_add, Nat.cast_one] at hp0 hphiR0 hphiB0
  have hmA := mul_le_mul_of_nonneg_left hp0 hlA_nn
  have hmC := mul_le_mul_of_nonneg_left hphiR0 (le_max_left 0 (v5B - v5R))
  have hmE := mul_le_mul_of_nonneg_left hphiB0 (le_max_left 0 (v5R - v5B))
  rw [mul_add] at hmA
  unfold branchExp35; dsimp only
  rw [hzone_R, hzone_B, add_mul, add_mul]
  simp only [Nat.zero_add]
  have hcomb := add_le_add (add_le_add (add_le_add hmA hmC) hmE) hhi_le
  calc _ = ((min (1 - v5R) (1 - v5B) - 4 / 15) * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SR s) A lv3 *
              hinge ((((1 + 0 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range 1, wR a b) - t)) +
            (min (1 - v5R) (1 - v5B) - 4 / 15) * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SB s) A lv3 *
              hinge ((((1 + 0 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range 1, wB a b) - t)) +
            max 0 (v5B - v5R) * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SR s) A lv3 *
              hinge ((((1 + 0 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range 1, wR a b) - t)) +
            max 0 (v5R - v5B) * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SB s) A lv3 *
              hinge ((((1 + 0 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range 1, wB a b) - t))) +
            ((∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SR s) A lv3 *
              hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t))) +
            (∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s (mod9SB s) A lv3 *
              hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t)))) := by ring
    _ ≤ _ := hcomb

private lemma case2_secant_tail_sum (s : Fin 5 → ℚ) (H0 H1 A_M B5_M : ℕ)
    (hs : Mod9CellWeights s) (hH0 : 2 ≤ H0) (hAM : 3 ≤ A_M) (hBM : 1 ≤ B5_M) :
    let fullBox := Finset.range (H0 + 1) ×ˢ Finset.range (H1 + 1)
    let truncBox := Finset.range (min H0 A_M + 1) ×ˢ Finset.range (min H1 B5_M + 1)
    let f3 : ℕ → ℚ := fun a => if a = 0 then 1 else if a = 1 then 1 else if a = 2 then max5 (mod9Q s)
      else (1 / mod9M3 s) / (3 : ℚ) ^ a
    let f5 : ℕ → ℚ := fun b => if b = 0 then 1 else headCap 5 / (5 : ℚ) ^ b
    ∑ ab ∈ fullBox \ truncBox, f3 ab.1 * f5 ab.2 ≤ secantTailUnif35 A_M B5_M := by
  intro fullBox truncBox f3 f5
  have hb := mod9_basic_bounds s hs
  have hq := mod9_q_bounds s hs
  have hMpos : 0 < mod9M3 s := by linarith [hb.2.1]
  have hf3_nn : ∀ a, 0 ≤ f3 a := fun a => by
    dsimp only [f3]; split_ifs
    · norm_num
    · norm_num
    · have h0 : (0 : ℚ) < (1 / mod9M3 s) / 27 := by positivity
      linarith [hq.2.2.1]
    · positivity
  have hf5_nn : ∀ b, 0 ≤ f5 b := fun b => by
    dsimp only [f5]; split_ifs
    · norm_num
    · have : (0 : ℚ) ≤ headCap 5 := by norm_num [headCap]
      positivity
  let T1 := Finset.Icc (A_M + 1) H0 ×ˢ Finset.range (H1 + 1)
  let T2 := Finset.range (H0 + 1) ×ˢ Finset.Icc (B5_M + 1) H1
  have hsub_T : fullBox \ truncBox ⊆ T1 ∪ T2 := by
    intro ab hab
    rcases Finset.mem_sdiff.mp hab with ⟨hfull, hnot⟩
    simp only [fullBox, truncBox, Finset.mem_product, Finset.mem_range] at hfull hnot
    by_cases ha : A_M + 1 ≤ ab.1
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩, Finset.mem_range.mpr hfull.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hfull.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hsum_T : ∑ ab ∈ fullBox \ truncBox, f3 ab.1 * f5 ab.2 ≤ (∑ ab ∈ T1, f3 ab.1 * f5 ab.2) + (∑ ab ∈ T2, f3 ab.1 * f5 ab.2) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun ab _ _ => mul_nonneg (hf3_nn ab.1) (hf5_nn ab.2))
    have hu := Finset.sum_union_inter (s₁ := T1) (s₂ := T2) (f := fun ab : ℕ × ℕ => f3 ab.1 * f5 ab.2)
    have hi : 0 ≤ ∑ ab ∈ T1 ∩ T2, f3 ab.1 * f5 ab.2 := Finset.sum_nonneg fun ab _ => mul_nonneg (hf3_nn ab.1) (hf5_nn ab.2)
    linarith
  have hT1 : ∑ ab ∈ T1, f3 ab.1 * f5 ab.2 ≤ (2 / (3 : ℚ) ^ A_M) * headCap 5 := by
    dsimp only [T1]; rw [Finset.sum_product]; dsimp only
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hf3_tail : ∑ a ∈ Finset.Icc (A_M + 1) H0, f3 a ≤ 1 / (3 : ℚ) ^ A_M := by
      have heq : ∑ a ∈ Finset.Icc (A_M + 1) H0, f3 a =
          (1 / mod9M3 s) * ∑ a ∈ Finset.Icc (A_M + 1) H0, (1 : ℚ) / (3 : ℚ) ^ a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
        have hge := (Finset.mem_Icc.mp ha).1
        dsimp only [f3]; simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, ↓reduceIte]; ring
      rw [heq]
      have hg := geom_sum_rat_le 3 (by decide) (A_M + 1) H0 (by omega)
      have hinv : 1 / mod9M3 s ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith [hb.2.1]
      calc (1 / mod9M3 s) * ∑ a ∈ Finset.Icc (A_M + 1) H0, (1 : ℚ) / (3 : ℚ) ^ a
          ≤ 2 * (1 / (((3 : ℚ) - 1) * (3 : ℚ) ^ (A_M + 1 - 1))) :=
            mul_le_mul hinv hg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        _ = 1 / (3 : ℚ) ^ A_M := by simp only [Nat.add_sub_cancel]; ring
    have hf5_all : ∑ b ∈ Finset.range (H1 + 1), f5 b ≤ headCap 5 := by
      have hsp : Finset.range (H1 + 1) = insert 0 (Finset.Icc 1 H1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have h0 : f5 0 = 1 := by simp [f5]
      have hhi : ∑ b ∈ Finset.Icc 1 H1, f5 b = headCap 5 * ∑ b ∈ Finset.Icc 1 H1, (1 : ℚ) / (5 : ℚ) ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
        have := (Finset.mem_Icc.mp hb).1; dsimp only [f5]; simp only [show b ≠ 0 by omega, ↓reduceIte]; ring
      rw [h0, hhi]
      have hg := geom_sum_rat_le 5 (by decide) 1 H1 le_rfl
      simp only [Nat.cast_ofNat] at hg
      have hc5_eq : headCap 5 = 4 / 3 := by norm_num [headCap]
      rw [hc5_eq]
      have h14 : (1 : ℚ) / (((5 : ℚ) - 1) * (5 : ℚ) ^ (1 - 1)) = 1 / 4 := by norm_num
      rw [h14] at hg
      linarith
    have h1le2 : (1 : ℚ) / (3 : ℚ) ^ A_M ≤ 2 / (3 : ℚ) ^ A_M := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact mul_le_mul (le_trans hf3_tail h1le2) hf5_all (Finset.sum_nonneg fun _ _ => hf5_nn _) (by positivity)
  have hT2 : ∑ ab ∈ T2, f3 ab.1 * f5 ab.2 ≤ (8 / 3 : ℚ) * (headBudget 5 / (5 : ℚ) ^ B5_M) := by
    dsimp only [T2]; rw [Finset.sum_product]; dsimp only
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hf3_all : ∑ a ∈ Finset.range (H0 + 1), f3 a ≤ 8 / 3 := by
      have hsp : Finset.range (H0 + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 H0))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : f3 0 = 1 := by simp [f3]
      have h1 : f3 1 = 1 := by simp [f3]
      have h2 : f3 2 = max5 (mod9Q s) := by simp [f3]
      have hmax_le : max5 (mod9Q s) ≤ 2 / 9 := by
        rw [hq.2.1, div_le_iff₀ hMpos]; linarith [hb.2.1, hb.2.2.2.2.1]
      have hge3 : ∑ a ∈ Finset.Icc 3 H0, f3 a ≤ 1 / 9 := by
        have heq : ∑ a ∈ Finset.Icc 3 H0, f3 a =
            (1 / mod9M3 s) * ∑ a ∈ Finset.Icc 3 H0, (1 : ℚ) / (3 : ℚ) ^ a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
          have := (Finset.mem_Icc.mp ha).1; dsimp only [f3]
          simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, ↓reduceIte]; ring
        rw [heq]
        have hg := geom_sum_rat_le 3 (by decide) 3 H0 (by decide)
        have hinv : 1 / mod9M3 s ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith [hb.2.1]
        calc (1 / mod9M3 s) * ∑ a ∈ Finset.Icc 3 H0, (1 : ℚ) / (3 : ℚ) ^ a
            ≤ 2 * (1 / (((3 : ℚ) - 1) * (3 : ℚ) ^ (3 - 1))) :=
              mul_le_mul hinv hg (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
          _ = 1 / 9 := by norm_num
      linarith
    have hf5_tail : ∑ b ∈ Finset.Icc (B5_M + 1) H1, f5 b ≤ headBudget 5 / (5 : ℚ) ^ B5_M := by
      have heq : ∑ b ∈ Finset.Icc (B5_M + 1) H1, f5 b =
          headCap 5 * ∑ b ∈ Finset.Icc (B5_M + 1) H1, (1 : ℚ) / (5 : ℚ) ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
        have := (Finset.mem_Icc.mp hb).1; dsimp only [f5]; simp only [show b ≠ 0 by omega, ↓reduceIte]; ring
      rw [heq]
      have hg := geom_sum_rat_le 5 (by decide) (B5_M + 1) H1 (by omega)
      calc headCap 5 * ∑ b ∈ Finset.Icc (B5_M + 1) H1, (1 : ℚ) / (5 : ℚ) ^ b
          ≤ headCap 5 * (1 / (((5 : ℚ) - 1) * (5 : ℚ) ^ (B5_M + 1 - 1))) :=
            mul_le_mul_of_nonneg_left hg (by norm_num [headCap])
        _ = headBudget 5 / (5 : ℚ) ^ B5_M := by
            simp only [Nat.add_sub_cancel]; unfold headCap headBudget; ring
    exact mul_le_mul hf3_all hf5_tail (Finset.sum_nonneg fun _ _ => hf5_nn _) (by norm_num)
  unfold secantTailUnif35
  linarith

private lemma case2_secant_tail_bound (S : Finset Row) (H : Fin 2 → ℕ)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (hS : DistinctOddModuliGtOne S) (hH : ValidHeadExponents2 H S)
    (D : ConcreteCase2Data35 H S hne) (A_M B5_M : ℕ) (hAM : 3 ≤ A_M) (hBM : 1 ≤ B5_M)
    (K_idx : Finset (ℕ × ℕ)) (w : ℕ → ℕ → (ℕ × ℕ) → ℚ) (res : ℕ → ℕ → (ℕ × ℕ) → ℤ)
    (act : HeadSpace2 H S → ℕ → ℕ → (ℕ × ℕ) → Prop) [∀ x a b k, Decidable (act x a b k)]
    (hw_nn : ∀ a b k, 0 ≤ w a b k) (hw_sum : ∀ a b, ∑ k ∈ K_idx, w a b k ≤ 1)
    (hact_imp : ∀ x a b k, act x a b k →
      (((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - res a b k) ∧
      (((5 ^ b : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - res a b k)) :
    let fullBox := Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)
    let truncBox := Finset.range (min (H 0) A_M + 1) ×ˢ Finset.range (min (H 1) B5_M + 1)
    ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
      (∑ ab ∈ fullBox \ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k))
      ≤ secantTailUnif35 A_M B5_M := by
  classical
  intro fullBox truncBox
  have hb := mod9_basic_bounds D.s D.s_valid
  have hq := mod9_q_bounds D.s D.s_valid
  have hMpos : 0 < mod9M3 D.s := by linarith [hb.2.1]
  let tailBox := fullBox \ truncBox
  let f3 : ℕ → ℚ := fun a => if a = 0 then 1 else if a = 1 then 1 else if a = 2 then max5 (mod9Q D.s)
    else (1 / mod9M3 D.s) / (3 : ℚ) ^ a
  let f5 : ℕ → ℚ := fun b => if b = 0 then 1 else headCap 5 / (5 : ℚ) ^ b
  have hf3_nn : ∀ a, 0 ≤ f3 a := fun a => by
    dsimp only [f3]; split_ifs
    · norm_num
    · norm_num
    · have h0 : (0 : ℚ) < (1 / mod9M3 D.s) / 27 := by positivity
      linarith [hq.2.2.1]
    · positivity
  have hf5_nn : ∀ b, 0 ≤ f5 b := fun b => by
    dsimp only [f5]; split_ifs
    · norm_num
    · have : (0 : ℚ) ≤ headCap 5 := by norm_num [headCap]
      positivity
  have hterm_prob : ∀ ab ∈ fullBox,
      ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
        (∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) ≤ f3 ab.1 * f5 ab.2 := by
    intro ab hab
    have ha_le : ab.1 ≤ H 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).1)
    have hb_le : ab.2 ≤ H 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).2)
    have hswap : ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
          (∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) =
        ∑ k ∈ K_idx, w ab.1 ab.2 k *
          ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x * indQ (act x ab.1 ab.2 k) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    have hk_bound : ∀ k ∈ K_idx,
        ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x * indQ (act x ab.1 ab.2 k)
        ≤ f3 ab.1 * f5 ab.2 := by
      intro k _
      have hle_univ : ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x * indQ (act x ab.1 ab.2 k)
          ≤ (crtFibreMeasure2 H S hne).prob (fun x =>
              (((3 ^ ab.1 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - res ab.1 ab.2 k) ∧
              (((5 ^ ab.2 : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - res ab.1 ab.2 k)) := by
        unfold FinProb.prob; rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hG : D.Gbr x
        · simp only [hG, ↓reduceIte]
          by_cases ha : act x ab.1 ab.2 k
          · have himp := hact_imp x ab.1 ab.2 k ha
            simp only [indQ, ha, himp.1, himp.2, and_self, ↓reduceIte, mul_one]; exact le_rfl
          · simp only [indQ, ha, ↓reduceIte, mul_zero]
            split_ifs <;> [exact (crtFibreMeasure2 H S hne).nonneg x; exact le_rfl]
        · simp only [hG, ↓reduceIte]
          split_ifs <;> [exact (crtFibreMeasure2 H S hne).nonneg x; exact le_rfl]
      refine le_trans hle_univ ?_
      have hprod := crtFibreMeasure2_prod_prob H S hne
        (fun u => ((3 ^ ab.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - res ab.1 ab.2 k)
        (fun u => ((5 ^ ab.2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - res ab.1 ab.2 k)
      refine le_trans (le_of_eq (finprob_prob_congr _ _ _ (fun _ => Iff.rfl))) ?_
      rw [hprod]
      have h3 : (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob
            (fun u => ((3 ^ ab.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - res ab.1 ab.2 k) ≤ f3 ab.1 := by
        dsimp only [f3]; split_ifs with h0 h1 h2
        · exact finprob_prob_le_one _ _
        · exact finprob_prob_le_one _ _
        · rw [h2]
          exact le_trans (le_of_eq (finprob_prob_congr _ _ _ (fun _ => Iff.rfl))) ((case2_cyl3_bounds D hH.1).1 _)
        · exact le_trans (le_of_eq (finprob_prob_congr _ _ _ (fun _ => Iff.rfl))) ((case2_cyl3_bounds D hH.1).2 ab.1 (by omega) ha_le _)
      have h5 : (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob
            (fun u => ((5 ^ ab.2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - res ab.1 ab.2 k) ≤ f5 ab.2 := by
        dsimp only [f5]; split_ifs with h0
        · exact finprob_prob_le_one _ _
        · exact le_trans (le_of_eq (finprob_prob_congr _ _ _ (fun _ => Iff.rfl)))
            (primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) ab.2 hb_le _)
      exact mul_le_mul h3 h5 (finprob_prob_nonneg _ _) (hf3_nn ab.1)
    calc _ ≤ ∑ k ∈ K_idx, w ab.1 ab.2 k * (f3 ab.1 * f5 ab.2) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hk_bound k hk) (hw_nn _ _ _)
      _ = (∑ k ∈ K_idx, w ab.1 ab.2 k) * (f3 ab.1 * f5 ab.2) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (f3 ab.1 * f5 ab.2) := mul_le_mul_of_nonneg_right (hw_sum ab.1 ab.2) (mul_nonneg (hf3_nn _) (hf5_nn _))
      _ = f3 ab.1 * f5 ab.2 := one_mul _
  have hswap_tail : (∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
        (∑ ab ∈ tailBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k))) =
      ∑ ab ∈ tailBox, ∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
        (∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  change (∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
      (∑ ab ∈ tailBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k))) ≤ _
  rw [hswap_tail]
  exact le_trans (Finset.sum_le_sum fun ab hab => hterm_prob ab (Finset.sdiff_subset hab))
    (case2_secant_tail_sum D.s (H 0) (H 1) A_M B5_M D.s_valid hH.1 hAM hBM)

private lemma case2_secant_box_combine (s : Fin 5 → ℚ) (v5R v5B : ℚ) (A_M B5_M : ℕ)
    (hs : Mod9CellWeights s) (hv5R0 : 0 ≤ v5R) (hv5B0 : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hAM : 3 ≤ A_M) (hBM : 1 ≤ B5_M)
    (wR wB : ℕ → ℕ → ℚ) (hwR_nn : ∀ a b, 0 ≤ wR a b) (hwB_nn : ∀ a b, 0 ≤ wB a b)
    (hwRB_sum : ∀ a b, wR a b + wB a b ≤ 1) (t : ℚ) :
    (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
      mod3LevelWt s (mod9SR s) A_M lv3 * primeLevelWt5 B5_M (1 - v5R) lv5 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t)) +
    (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
      mod3LevelWt s (mod9SB s) A_M lv3 * primeLevelWt5 B5_M (1 - v5B) lv5 *
        hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t))
      ≤ secant35BaseBox B5_M (mod9QR s) (1 - v5R) t +
        secant35BaseBox B5_M (mod9QB s) (1 - v5B) t +
        ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5)
              (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) t a b5) := by
  have hb := mod9_basic_bounds s hs
  have hsR_gt : max5 s < mod9SR s := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
  have hsB_gt : max5 s < mod9SB s := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have ht5R : 4 / 15 < 1 - v5R := by linarith
  have ht5B : 4 / 15 < 1 - v5B := by linarith
  have hbox_sec : ∀ (s_br t5 : ℚ) (hbr : max5 s < s_br) (ht5' : 4 / 15 < t5)
      (wX : ℕ → ℕ → ℚ) (hwX_nn : ∀ a b, 0 ≤ wX a b) (hwX_le : ∀ a b, wX a b ≤ 1),
      (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
        mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 *
          hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b) - t))
      ≤ secant35BaseBox B5_M (s_br / mod9M3 s) t5 t +
        ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          secant35WBox A_M B5_M s s_br t5 t a b5 * wX a b5 := by
    intro s_br t5 hbr ht5' wX hwX_nn hwX_le
    have hstep :
        (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
          mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 *
            hinge ((((1 + lv5 : ℕ) : ℚ) + ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b) - t))
        ≤ ∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
            (mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t) +
             (mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t) *
               (∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b)) := by
      refine Finset.sum_le_sum fun lv3 hlv3 => Finset.sum_le_sum fun lv5 _ => ?_
      have hwt_nn : 0 ≤ mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 :=
        mul_nonneg (mod3LevelWt_nonneg s s_br A_M hs (le_of_lt hbr) hAM lv3)
          (primeLevelWt5_nonneg B5_M hBM (le_of_lt ht5') lv5)
      have hlv3_1 : 1 ≤ lv3 := (Finset.mem_Icc.mp hlv3).1
      have hZ0 : 0 ≤ ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hwX_nn a b
      have hZM : ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wX a b ≤ (lv3 : ℚ) * ((1 + lv5 : ℕ) : ℚ) := by
        calc _ ≤ ∑ _a ∈ Finset.Icc 1 lv3, ∑ _b ∈ Finset.range (lv5 + 1), (1 : ℚ) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hwX_le a b
          _ = (lv3 : ℚ) * ((1 + lv5 : ℕ) : ℚ) := by
              simp only [Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul, mul_one]
              rw [show lv3 + 1 - 1 = lv3 by omega, show lv5 + 1 = 1 + lv5 by omega]
      have hpt := secant_pointwise_bound t (by positivity : (0 : ℚ) < ((1 + lv5 : ℕ) : ℚ)) hlv3_1 hZ0 hZM
      have hm := mul_le_mul_of_nonneg_left hpt hwt_nn
      linarith
    refine le_trans hstep (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · unfold secant35BaseBox
      rw [← mod3LevelWt_sum_eq s s_br A_M hAM, Finset.sum_mul]
      refine Finset.sum_congr rfl fun lv3 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lv5 _ => by ring
    · rw [sum2_secant_swap A_M B5_M
        (fun lv3 lv5 => mod3LevelWt s s_br A_M lv3 * primeLevelWt5 B5_M t5 lv5 * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t)
        wX]
      rfl
  have hR_sec := hbox_sec (mod9SR s) (1 - v5R) hsR_gt ht5R wR hwR_nn (fun a b => by linarith [hwRB_sum a b, hwB_nn a b])
  have hB_sec := hbox_sec (mod9SB s) (1 - v5B) hsB_gt ht5B wB hwB_nn (fun a b => by linarith [hwRB_sum a b, hwR_nn a b])
  have hW_comb :
      (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
        secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5 * wR a b5) +
      (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
        secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) t a b5 * wB a b5)
      ≤ ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5)
              (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) t a b5) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b5 _ => ?_
    have hWR_nn : 0 ≤ secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5 :=
      Finset.sum_nonneg fun lv3 hlv3 => Finset.sum_nonneg fun lv5 _ =>
        mul_nonneg (mul_nonneg (mod3LevelWt_nonneg s (mod9SR s) A_M hs (le_of_lt hsR_gt) hAM lv3)
          (primeLevelWt5_nonneg B5_M hBM (le_of_lt ht5R) lv5))
          (secSlope_nonneg t (by positivity) (le_trans (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hlv3).1))
    set WR := secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5
    set WB := secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) t a b5
    have hM_nn : 0 ≤ max WR WB := le_trans hWR_nn (le_max_left WR WB)
    calc WR * wR a b5 + WB * wB a b5
        ≤ max WR WB * wR a b5 + max WR WB * wB a b5 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left WR WB) (hwR_nn a b5))
            (mul_le_mul_of_nonneg_right (le_max_right WR WB) (hwB_nn a b5))
      _ = max WR WB * (wR a b5 + wB a b5) := by ring
      _ ≤ max WR WB * 1 := mul_le_mul_of_nonneg_left (hwRB_sum a b5) hM_nn
      _ = max WR WB := mul_one _
  unfold mod9QR mod9QB
  linarith

private lemma head_case2_align_35 (S : Finset Row) (H : Fin 2 → ℕ)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
    (hS : DistinctOddModuliGtOne S) (hH : ValidHeadExponents2 H S)
    (D : ConcreteCase2Data35 H S hne) (A B A_M B5_M : ℕ)
    (hA : max 3 (H 0) ≤ A) (hB : max 1 (H 1) ≤ B) (hAM : 3 ≤ A_M) (hBM : 1 ≤ B5_M)
    (K_idx : Finset (ℕ × ℕ)) (w : ℕ → ℕ → (ℕ × ℕ) → ℚ) (res : ℕ → ℕ → (ℕ × ℕ) → ℤ)
    (act : HeadSpace2 H S → ℕ → ℕ → (ℕ × ℕ) → Prop) [∀ x a b k, Decidable (act x a b k)]
    (hw_nn : ∀ a b k, 0 ≤ w a b k) (hw_sum : ∀ a b, ∑ k ∈ K_idx, w a b k ≤ 1)
    (hact_imp : ∀ x a b k, act x a b k →
      (((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - res a b k) ∧
      (((5 ^ b : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - res a b k))
    (useSec : Bool) (t : ℚ) :
    (∑ x ∈ Finset.univ.filter D.Gbr,
      (crtFibreMeasure2 H S hne).pmf x *
        hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
          ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t))
      ≤ if useSec then secant35 A_M B5_M D.s D.v5R D.v5B t
        else branchExp35 A B D.s D.v5R D.v5B t := by
  classical
  have hb := mod9_basic_bounds D.s D.s_valid
  have hsR_gt : max5 D.s < mod9SR D.s := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.2.2.1]
  have hsB_gt : max5 D.s < mod9SB D.s := by linarith [hb.2.2.2.2.1, hb.2.2.2.2.2.1]
  have ht5R : 4 / 15 < 1 - D.v5R := by linarith [D.v5_valid.1, D.v5_valid.2.1, D.v5_valid.2.2]
  have ht5B : 4 / 15 < 1 - D.v5B := by linarith [D.v5_valid.1, D.v5_valid.2.1, D.v5_valid.2.2]
  let ER : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} → Prop :=
    fun u => u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val
  let EB : {u : Fin ((headTuple2 0) ^ (H 0)) // u ∈ PrimeSurv (headTuple2 0) (H 0) S} → Prop :=
    fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val
  let BR5 : {v : Fin ((headTuple2 1) ^ (H 1)) // v ∈ PrimeSurv (headTuple2 1) (H 1) S} → Prop :=
    fun v => ¬ branchRemovalEvent5 (H 1) S D.rR v
  let BB5 : {v : Fin ((headTuple2 1) ^ (H 1)) // v ∈ PrimeSurv (headTuple2 1) (H 1) S} → Prop :=
    fun v => ¬ branchRemovalEvent5 (H 1) S D.rB v
  have hER_prob : (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob ER = mod9SR D.s / mod9M3 D.s :=
    (case2_branch_prob3 D).1
  have hEB_prob : (primeSurvProb (headTuple2 0) (H 0) S (hne 0)).prob EB = mod9SB D.s / mod9M3 D.s :=
    (case2_branch_prob3 D).2
  have hBR5_prob : (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob BR5 = 1 - D.v5R := by
    have hc := finprob_prob_compl (primeSurvProb 5 (H 1) S (hne 1)) (branchRemovalEvent5 (H 1) S D.rR)
    rw [← D.v5R_eq] at hc
    refine Eq.trans ?_ hc
    exact finprob_prob_eq_of_iff _ _ _ _ _ (fun _ => Iff.rfl)
  have hBB5_prob : (primeSurvProb (headTuple2 1) (H 1) S (hne 1)).prob BB5 = 1 - D.v5B := by
    have hc := finprob_prob_compl (primeSurvProb 5 (H 1) S (hne 1)) (branchRemovalEvent5 (H 1) S D.rB)
    rw [← D.v5B_eq] at hc
    refine Eq.trans ?_ hc
    exact finprob_prob_eq_of_iff _ _ _ _ _ (fun _ => Iff.rfl)
  have hER_mod3 : ∀ u, ER u → u.1.val % 3 = D.rR := by
    intro u hu; rcases hu with h0 | h1 | h2
    · have := D.rCell_branch 0; simp only [show (0 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
    · have := D.rCell_branch 1; simp only [show (1 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
    · have := D.rCell_branch 2; simp only [show (2 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
  have hEB_mod3 : ∀ u, EB u → u.1.val % 3 = D.rB := by
    intro u hu; rcases hu with h3 | h4
    · have := D.rCell_branch 3; simp only [show ¬ (3 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
    · have := D.rCell_branch 4; simp only [show ¬ (4 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
  have hGbr_split : ∀ g : HeadSpace2 H S → ℚ,
      ∑ x ∈ Finset.univ.filter D.Gbr, g x =
        (∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => ER (x 0) ∧ BR5 (x 1)), g x) +
        (∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => EB (x 0) ∧ BB5 (x 1)), g x) := by
    intro g
    have hdisj : Disjoint (Finset.univ.filter (fun x : HeadSpace2 H S => ER (x 0) ∧ BR5 (x 1)))
        (Finset.univ.filter (fun x : HeadSpace2 H S => EB (x 0) ∧ BB5 (x 1))) := by
      rw [Finset.disjoint_left]; intro x hxR hxB
      have hR := hER_mod3 (x 0) (Finset.mem_filter.mp hxR).2.1
      have hB' := hEB_mod3 (x 0) (Finset.mem_filter.mp hxB).2.1
      exact D.rR_ne_rB (hR.symm.trans hB')
    rw [← Finset.sum_union hdisj]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact Iff.rfl
  let wR : ℕ → ℕ → ℚ := fun a b =>
    if a ≤ H 0 ∧ b ≤ H 1 then ∑ k ∈ K_idx, if (3 : ℤ) ∣ (D.rR : ℤ) - res a b k then w a b k else 0 else 0
  let wB : ℕ → ℕ → ℚ := fun a b =>
    if a ≤ H 0 ∧ b ≤ H 1 then ∑ k ∈ K_idx, if (3 : ℤ) ∣ (D.rB : ℤ) - res a b k then w a b k else 0 else 0
  have hwR_nn : ∀ a b, 0 ≤ wR a b := fun a b => by
    dsimp only [wR]; split_ifs
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hw_nn _ _ _; exact le_rfl]
    · exact le_rfl
  have hwB_nn : ∀ a b, 0 ≤ wB a b := fun a b => by
    dsimp only [wB]; split_ifs
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hw_nn _ _ _; exact le_rfl]
    · exact le_rfl
  have hwRB_sum : ∀ a b, wR a b + wB a b ≤ 1 := by
    intro a b; dsimp only [wR, wB]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hw_sum a b)
      have hdisj : ¬ ((3 : ℤ) ∣ (D.rR : ℤ) - res a b k ∧ (3 : ℤ) ∣ (D.rB : ℤ) - res a b k) := by
        rintro ⟨h1, h2⟩
        have hd : (3 : ℤ) ∣ (D.rR : ℤ) - (D.rB : ℤ) := by
          have : (D.rR : ℤ) - (D.rB : ℤ) = ((D.rR : ℤ) - res a b k) - ((D.rB : ℤ) - res a b k) := by ring
          rw [this]; exact dvd_sub h1 h2
        have := D.rR_lt3; have := D.rB_lt3; have := D.rR_ne_rB; omega
      by_cases h1 : (3 : ℤ) ∣ (D.rR : ℤ) - res a b k <;> by_cases h2 : (3 : ℤ) ∣ (D.rB : ℤ) - res a b k
      · exact (hdisj ⟨h1, h2⟩).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2, hw_nn a b k]
    · norm_num
  cases useSec
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hA3 : 3 ≤ A := le_trans (le_max_left _ _) hA
    have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
    have hHA : min (H 0) A = H 0 := min_eq_left (le_trans (le_max_right _ _) hA)
    have hHB : min (H 1) B = H 1 := min_eq_left (le_trans (le_max_right _ _) hB)
    have hR : ∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => ER (x 0) ∧ BR5 (x 1)),
          (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
              ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)
        ≤ ∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1),
            mod3LevelWt D.s (mod9SR D.s) A lv3 * primeLevelWt5 B (1 - D.v5R) lv5 *
              hinge ((((1 + lv5 : ℕ) : ℚ) +
                ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) := by
      have h0 := case2_one_branch_align S H hne hS hH D ER BR5 (mod9SR D.s) (1 - D.v5R) D.rR A B hA3 hB1
        hsR_gt ht5R hER_prob hBR5_prob hER_mod3 K_idx w res act hw_nn hw_sum hact_imp t
      rw [hHA, hHB] at h0
      refine le_trans (le_of_eq ?_) (le_trans h0 (le_of_eq ?_))
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · refine Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv5 _ => by congr 3
    have hB' : ∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => EB (x 0) ∧ BB5 (x 1)),
          (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
              ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)
        ≤ ∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1),
            mod3LevelWt D.s (mod9SB D.s) A lv3 * primeLevelWt5 B (1 - D.v5B) lv5 *
              hinge ((((1 + lv5 : ℕ) : ℚ) +
                ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t) := by
      have h0 := case2_one_branch_align S H hne hS hH D EB BB5 (mod9SB D.s) (1 - D.v5B) D.rB A B hA3 hB1
        hsB_gt ht5B hEB_prob hBB5_prob hEB_mod3 K_idx w res act hw_nn hw_sum hact_imp t
      rw [hHA, hHB] at h0
      refine le_trans (le_of_eq ?_) (le_trans h0 (le_of_eq ?_))
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · refine Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv5 _ => by congr 3
    rw [hGbr_split]
    exact le_trans (add_le_add hR hB') (case2_branchExp_combine D.s D.v5R D.v5B A B
      D.s_valid D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 hA3 hB1 wR wB hwR_nn hwB_nn hwRB_sum t)
  · simp only [↓reduceIte]
    let fullBox := Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1)
    let truncBox := Finset.range (min (H 0) A_M + 1) ×ˢ Finset.range (min (H 1) B5_M + 1)
    have htrunc_sub : truncBox ⊆ fullBox := fun ab hab => by
      simp only [truncBox, fullBox, Finset.mem_product, Finset.mem_range] at hab ⊢; omega
    have hsplit_hinge :
        (∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
          hinge ((∑ ab ∈ fullBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t))
        ≤ (∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)) +
          (∑ x ∈ Finset.univ.filter D.Gbr, (crtFibreMeasure2 H S hne).pmf x *
            (∑ ab ∈ fullBox \ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ ((crtFibreMeasure2 H S hne).nonneg x)
      have hadd := (Finset.sum_sdiff htrunc_sub (f := fun ab => ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k))).symm
      rw [hadd]
      have htail_nn : 0 ≤ ∑ ab ∈ fullBox \ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k) :=
        Finset.sum_nonneg fun ab _ => Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn _ _ _) (indQ_nonneg _)
      unfold hinge
      exact max_le (add_nonneg (le_max_left 0 _) htail_nn)
        (by linarith [le_max_right (0 : ℚ) ((∑ ab ∈ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)])
    have htail_bound := case2_secant_tail_bound S H hne hS hH D A_M B5_M hAM hBM K_idx w res act hw_nn hw_sum hact_imp
    have hR : ∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => ER (x 0) ∧ BR5 (x 1)),
          (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)
        ≤ ∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
            mod3LevelWt D.s (mod9SR D.s) A_M lv3 * primeLevelWt5 B5_M (1 - D.v5R) lv5 *
              hinge ((((1 + lv5 : ℕ) : ℚ) +
                ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wR a b) - t) := by
      have h0 := case2_one_branch_align S H hne hS hH D ER BR5 (mod9SR D.s) (1 - D.v5R) D.rR A_M B5_M hAM hBM
        hsR_gt ht5R hER_prob hBR5_prob hER_mod3 K_idx w res act hw_nn hw_sum hact_imp t
      refine le_trans (le_of_eq ?_) (le_trans h0 (le_of_eq ?_))
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · refine Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv5 _ => by congr 3
    have hB' : ∑ x ∈ Finset.univ.filter (fun x : HeadSpace2 H S => EB (x 0) ∧ BB5 (x 1)),
          (crtFibreMeasure2 H S hne).pmf x *
            hinge ((∑ ab ∈ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t)
        ≤ ∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
            mod3LevelWt D.s (mod9SB D.s) A_M lv3 * primeLevelWt5 B5_M (1 - D.v5B) lv5 *
              hinge ((((1 + lv5 : ℕ) : ℚ) +
                ∑ a ∈ Finset.Icc 1 lv3, ∑ b ∈ Finset.range (lv5 + 1), wB a b) - t) := by
      have h0 := case2_one_branch_align S H hne hS hH D EB BB5 (mod9SB D.s) (1 - D.v5B) D.rB A_M B5_M hAM hBM
        hsB_gt ht5B hEB_prob hBB5_prob hEB_mod3 K_idx w res act hw_nn hw_sum hact_imp t
      refine le_trans (le_of_eq ?_) (le_trans h0 (le_of_eq ?_))
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · refine Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv5 _ => by congr 3
    have hbox_comb := case2_secant_box_combine D.s D.v5R D.v5B A_M B5_M
      D.s_valid D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 hAM hBM wR wB hwR_nn hwB_nn hwRB_sum t
    rw [hGbr_split (fun x => (crtFibreMeasure2 H S hne).pmf x *
      hinge ((∑ ab ∈ truncBox, ∑ k ∈ K_idx, w ab.1 ab.2 k * indQ (act x ab.1 ab.2 k)) - t))] at hsplit_hinge
    unfold secant35
    linarith

private lemma clause2c_squarefree_stage_dominance :
    ∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
      (hvd : ValidStageDecomp35 H qAt eAt m S)
      (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
      (G : ∀ j : Fin m, Fin j.val → UnitGrid),
    DistinctOddModuliGtOne S →
    (∀ (j : Fin m) (i : Fin j.val) (a : Fin (eAt i.val + 1)),
      (G j i).covers (stageCap qAt δ i.val a.val)) →
    ¬ HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S →
    ∀ (j : Fin m),
      let q := qAt j.val
      let K := ((q : ℚ) - 1) * δ j.val
      let L_true := (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
      let stageExp :=
        ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S),
          (crtFibreMeasure2 H S hne).pmf x *
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre =>
                hinge (((q : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - K))
      (∀ (c3 : ℚ) (A B : ℕ),
        0 ≤ c3 → c3 ≤ 3 → H 0 ≤ A → H 1 ≤ B →
        (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ c3 / ((3 : ℚ) ^ a)) →
        stageExp ≤ ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
          gridProdWeight (G j) u *
            (sfWeightW qAt eAt δ j.val (G j) u
              * unshrunkHeadExp35 c3 A B (sfThreshT qAt eAt δ j.val (G j) u)
              - L_true * hinge (sfShiftA qAt δ j.val (G j) u - K))) ∧
      (∀ (D : ConcreteCase2Data35 H S hne) (A B A_M B5_M : ℕ)
          (useSec : (∀ i : Fin j.val, Fin (G j i).m) → Bool),
        max 3 (H 0) ≤ A → max 1 (H 1) ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
        stageExp ≤ ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
          gridProdWeight (G j) u *
            (sfWeightW qAt eAt δ j.val (G j) u
              * (if useSec u then
                   secant35 A_M B5_M D.s D.v5R D.v5B (sfThreshT qAt eAt δ j.val (G j) u)
                 else
                   branchExp35 A B D.s D.v5R D.v5B (sfThreshT qAt eAt δ j.val (G j) u))
              - (branchMass35 D.s D.v5R D.v5B - (1 - L_true))
                  * hinge (sfShiftA qAt δ j.val (G j) u - K))) := by
  classical
  intro S H qAt eAt m hne hvd δ hδ G hS hGcov hnoSqf j q K L_true stageExp
  let μ_H := crtFibreMeasure2 H S hne
  let allowedPairs := ((extMod qAt eAt j.val).divisors ×ˢ Finset.Icc 1 (eAt j.val)).filter
    (fun p => p.1 = 1 ∨ ¬ Squarefree p.1 ∨ 2 ≤ p.2)
  have hq7 : 7 ≤ q := (hvd.2.2.1 j).2.1
  have hqQ : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
  let actHead : HeadSpace2 H S → ℕ → ℕ → (ℕ × ℕ) → Prop := fun x a b p =>
    ∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b * p.1 * q ^ p.2 ∧ ActiveOnHead2 H S x c
  let resRow : ℕ → ℕ → (ℕ × ℕ) → ℤ := fun a b p =>
    if h : ∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b * p.1 * q ^ p.2 then (Classical.choose h).1 else 0
  have hact_imp : ∀ x a b p, p ∈ allowedPairs → actHead x a b p →
      (((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - resRow a b p) ∧
      (((5 ^ b : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - resRow a b p) := by
    intro x a b p hp ⟨c, hcS, hceq, hact⟩
    have hrow : ∃ c' ∈ S, c'.2 = 3 ^ a * 5 ^ b * p.1 * q ^ p.2 := ⟨c, hcS, hceq⟩
    have hc_eq_choose : Classical.choose hrow = c := by
      have hsp := Classical.choose_spec hrow
      by_contra hne'
      exact hS.2 _ hsp.1 c hcS hne' (hsp.2.trans hceq.symm)
    have hres_eq : resRow a b p = c.1 := by dsimp only [resRow]; simp only [hrow, ↓reduceDIte, hc_eq_choose]
    rw [hres_eq]
    have hd'_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
      (extMod_pos qAt eAt hvd.2.1 j.val)
    have hcop3 : ¬ (3 ∣ p.1 * q ^ p.2) := by
      have hp1 : Nat.Coprime 3 p.1 := by
        have hdd := (Nat.mem_divisors.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
        refine Nat.Coprime.coprime_dvd_right hdd ?_
        unfold extMod StageMod
        refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.pow_right _ ?_
        have hi7 : 7 ≤ qAt i.val := (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).2.1
        exact (Nat.coprime_primes (by norm_num) (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1).mpr (show 3 ≠ qAt i.val by omega)
      have hq3 : Nat.Coprime 3 (q ^ p.2) := Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) (hvd.2.2.1 j).1).mpr (by omega))
      exact (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mp (hp1.mul_right hq3)
    have hcop5 : ¬ (5 ∣ p.1 * q ^ p.2) := by
      have hp1 : Nat.Coprime 5 p.1 := by
        have hdd := (Nat.mem_divisors.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
        refine Nat.Coprime.coprime_dvd_right hdd ?_
        unfold extMod StageMod
        refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.pow_right _ ?_
        have hi7 : 7 ≤ qAt i.val := (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).2.1
        exact (Nat.coprime_primes (by norm_num) (hvd.2.2.1 ⟨i.val, lt_trans i.isLt j.isLt⟩).1).mpr (show 5 ≠ qAt i.val by omega)
      have hq5 : Nat.Coprime 5 (q ^ p.2) := Nat.Coprime.pow_right _ ((Nat.coprime_primes (by norm_num) (hvd.2.2.1 j).1).mpr (by omega))
      exact (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mp (hp1.mul_right hq5)
    have hf3 : c.2.factorization 3 = a := by
      have hrew : c.2 = (3 ^ a * 5 ^ b) * (p.1 * q ^ p.2) := by rw [hceq]; ring
      rw [hrew, Nat.factorization_mul (by positivity) (mul_ne_zero (ne_of_gt hd'_pos) (pow_ne_zero _ (hvd.2.1 j.val).ne')),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hcop3, add_zero,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5), add_zero]
    have hf5 : c.2.factorization 5 = b := by
      have hrew : c.2 = (3 ^ a * 5 ^ b) * (p.1 * q ^ p.2) := by rw [hceq]; ring
      rw [hrew, Nat.factorization_mul (by positivity) (mul_ne_zero (ne_of_gt hd'_pos) (pow_ne_zero _ (hvd.2.1 j.val).ne')),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hcop5, add_zero,
        Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
        (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same, zero_add]
    exact ⟨by have h0 := hact 0; simpa [headTuple2, hf3] using h0,
      by have h1 := hact 1; simpa [headTuple2, hf5] using h1⟩
  -- Common exterior alignment + `∑ x` / `∑ u` swap:
  have hext_step : stageExp ≤ ∑ u : (∀ i : Fin j.val, Fin (G j i).m), gridProdWeight (G j) u *
      ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x *
        hinge (sfShiftA qAt δ j.val (G j) u +
          (∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1), ∑ p ∈ allowedPairs,
            (((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ (G j) p.1 u * indQ (actHead x ab.1 ab.2 p)) - K) := by
    calc stageExp
        ≤ ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x *
            ∑ u : (∀ i : Fin j.val, Fin (G j i).m), gridProdWeight (G j) u *
              hinge (sfShiftA qAt δ j.val (G j) u +
                (∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1), ∑ p ∈ allowedPairs,
                  (((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ (G j) p.1 u * indQ (actHead x ab.1 ab.2 p)) - K) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
            (stage_j_ext_alignment_35 S H qAt eAt m hvd δ hδ j (G j) hS (hGcov j) hnoSqf x (Finset.mem_filter.mp hx).2)
            (μ_H.nonneg x)
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by ring
  -- Helper at fixed `u`: factor out `W_u = sfWeightW ... ≥ 1`:
  have hfactor : ∀ (u : ∀ i : Fin j.val, Fin (G j i).m) (Z : ℚ),
      hinge (sfShiftA qAt δ j.val (G j) u + Z - K) =
        sfWeightW qAt eAt δ j.val (G j) u * hinge (Z / sfWeightW qAt eAt δ j.val (G j) u - sfThreshT qAt eAt δ j.val (G j) u) := by
    intro u Z
    have hW1 : 1 ≤ sfWeightW qAt eAt δ j.val (G j) u := (divisors_extMod_sums qAt eAt m hvd.2.2.1 hvd.2.2.2.1 δ j (G j) u).2.2.2.2
    have hWpos : 0 < sfWeightW qAt eAt δ j.val (G j) u := by linarith
    rw [← hinge_mul_nonneg (le_of_lt hWpos)]
    congr 1; unfold sfThreshT; field_simp [ne_of_gt hWpos]; ring
  constructor
  · -- Sub-goal 1: Unshrunk Case 0 / Case 1
    intro c3 A B hc3_0 hc3_3 hHA hHB hcap3
    refine le_trans hext_step (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (gridProdWeight_nonneg _ u))
    have hsums := divisors_extMod_sums qAt eAt m hvd.2.2.1 hvd.2.2.2.1 δ j (G j) u
    set W_u := sfWeightW qAt eAt δ j.val (G j) u
    set A_u := sfShiftA qAt δ j.val (G j) u
    set t_u := sfThreshT qAt eAt δ j.val (G j) u
    have hWpos : 0 < W_u := by linarith [hsums.2.2.2.2]
    let Z : HeadSpace2 H S → ℚ := fun x =>
      ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1), ∑ p ∈ allowedPairs,
        (((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ (G j) p.1 u * indQ (actHead x ab.1 ab.2 p)
    have hZ_nn : ∀ x, 0 ≤ Z x := fun x => Finset.sum_nonneg fun ab _ => Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (extInd_nonneg _ _ _ _ _)) (indQ_nonneg _)
    -- Add `L_true * hinge (A_u - K)` over `hitHeadMixed2` and extend to all of `HeadSpace2`:
    have hadd_hit : (∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x * hinge (A_u + Z x - K)) +
        L_true * hinge (A_u - K) ≤ μ_H.exp (fun x => hinge (A_u + Z x - K)) := by
      have hhit_le : L_true * hinge (A_u - K) ≤ ∑ x ∈ Finset.univ.filter (hitHeadMixed2 H S), μ_H.pmf x * hinge (A_u + Z x - K) := by
        dsimp only [L_true]; unfold FinProb.prob; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hZ_nn x])) (μ_H.nonneg x)
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (HeadSpace2 H S))
        (hitHeadMixed2 H S) (fun x => μ_H.pmf x * hinge (A_u + Z x - K))
      unfold FinProb.exp at hpart ⊢; unfold liveHeadFibre2
      linarith
    -- Factor out `W_u` and apply `head_unshrunk_align_35`:
    let w_u : ℕ → ℕ → (ℕ × ℕ) → ℚ := fun _ _ p => ((((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ (G j) p.1 u) / W_u
    have halign := head_unshrunk_align_35 S H hne hS hvd.1 c3 A B hc3_0 hc3_3 hHA hHB hcap3
      allowedPairs w_u resRow (fun x a b p => p ∈ allowedPairs ∧ actHead x a b p)
      (fun _ _ p => div_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (extInd_nonneg _ _ _ _ _)) (le_of_lt hWpos))
      (fun _ _ => by dsimp only [w_u]; rw [← Finset.sum_div, div_le_one hWpos]; exact hsums.2.2.2.1)
      (fun x a b p h => hact_imp x a b p h.1 h.2) t_u
    have hexp_eq : μ_H.exp (fun x => hinge (A_u + Z x - K)) =
        W_u * μ_H.exp (fun x => hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
          ∑ p ∈ allowedPairs, w_u ab.1 ab.2 p * indQ (p ∈ allowedPairs ∧ actHead x ab.1 ab.2 p)) - t_u)) := by
      unfold FinProb.exp; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A_u, W_u, t_u]
      rw [hfactor u (Z x)]
      have hZ_div : Z x / W_u = ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
          ∑ p ∈ allowedPairs, w_u ab.1 ab.2 p * indQ (p ∈ allowedPairs ∧ actHead x ab.1 ab.2 p) := by
        dsimp only [Z, w_u]; simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun p hp => ?_
        have hi : indQ (p ∈ allowedPairs ∧ actHead x ab.1 ab.2 p) = indQ (actHead x ab.1 ab.2 p) := by
          unfold indQ; simp [hp]
        rw [hi]; ring
      rw [hZ_div]; ring
    have hmul_al := mul_le_mul_of_nonneg_left halign (le_of_lt hWpos)
    linarith
  · -- Sub-goal 2: Case 2 (`ConcreteCase2Data35`, selectable `useSec`)
    intro D A B A_M B5_M useSec hA hB hAM hBM
    refine le_trans hext_step (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (gridProdWeight_nonneg _ u))
    have hsums := divisors_extMod_sums qAt eAt m hvd.2.2.1 hvd.2.2.2.1 δ j (G j) u
    set W_u := sfWeightW qAt eAt δ j.val (G j) u
    set A_u := sfShiftA qAt δ j.val (G j) u
    set t_u := sfThreshT qAt eAt δ j.val (G j) u
    have hWpos : 0 < W_u := by linarith [hsums.2.2.2.2]
    let Z : HeadSpace2 H S → ℚ := fun x =>
      ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1), ∑ p ∈ allowedPairs,
        (((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ (G j) p.1 u * indQ (actHead x ab.1 ab.2 p)
    have hZ_nn : ∀ x, 0 ≤ Z x := fun x => Finset.sum_nonneg fun ab _ => Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (extInd_nonneg _ _ _ _ _)) (indQ_nonneg _)
    -- Add `(branchMass35 - (1 - L_true)) * hinge (A_u - K)` over `D.Gbr \ liveHeadFibre2`!
    have hadd_gbr : (∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x * hinge (A_u + Z x - K)) +
        (branchMass35 D.s D.v5R D.v5B - (1 - L_true)) * hinge (A_u - K)
        ≤ ∑ x ∈ Finset.univ.filter D.Gbr, μ_H.pmf x * hinge (A_u + Z x - K) := by
      have hsub_f : Finset.univ.filter (liveHeadFibre2 H S) ⊆ Finset.univ.filter D.Gbr := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, D.live_sub_Gbr x (Finset.mem_filter.mp hx).2⟩
      have hsdiff_mass : ∑ x ∈ (Finset.univ.filter D.Gbr) \ (Finset.univ.filter (liveHeadFibre2 H S)), μ_H.pmf x =
          branchMass35 D.s D.v5R D.v5B - (1 - L_true) := by
        have h1 := Finset.sum_sdiff hsub_f (f := μ_H.pmf)
        have hGbr_eq : ∑ x ∈ Finset.univ.filter D.Gbr, μ_H.pmf x = branchMass35 D.s D.v5R D.v5B := case2_prob_Gbr_eq D
        have hlive_eq : ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), μ_H.pmf x = 1 - L_true := by
          exact finprob_prob_compl μ_H (hitHeadMixed2 H S)
        linarith
      have hsdiff_le : (branchMass35 D.s D.v5R D.v5B - (1 - L_true)) * hinge (A_u - K) ≤
          ∑ x ∈ (Finset.univ.filter D.Gbr) \ (Finset.univ.filter (liveHeadFibre2 H S)), μ_H.pmf x * hinge (A_u + Z x - K) := by
        rw [← hsdiff_mass, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hZ_nn x])) (μ_H.nonneg x)
      have hsplit := Finset.sum_sdiff hsub_f (f := fun x => μ_H.pmf x * hinge (A_u + Z x - K))
      linarith
    let w_u : ℕ → ℕ → (ℕ × ℕ) → ℚ := fun _ _ p => ((((q : ℚ) - 1) / (q : ℚ) ^ p.2) * extInd qAt δ (G j) p.1 u) / W_u
    have halign := head_case2_align_35 S H hne hS hvd.1 D A B A_M B5_M hA hB hAM hBM
      allowedPairs w_u resRow (fun x a b p => p ∈ allowedPairs ∧ actHead x a b p)
      (fun _ _ p => div_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) (extInd_nonneg _ _ _ _ _)) (le_of_lt hWpos))
      (fun _ _ => by dsimp only [w_u]; rw [← Finset.sum_div, div_le_one hWpos]; exact hsums.2.2.2.1)
      (fun x a b p h => hact_imp x a b p h.1 h.2) (useSec u) t_u
    have hsum_eq : ∑ x ∈ Finset.univ.filter D.Gbr, μ_H.pmf x * hinge (A_u + Z x - K) =
        W_u * ∑ x ∈ Finset.univ.filter D.Gbr, μ_H.pmf x *
          hinge ((∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
            ∑ p ∈ allowedPairs, w_u ab.1 ab.2 p * indQ (p ∈ allowedPairs ∧ actHead x ab.1 ab.2 p)) - t_u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [A_u, W_u, t_u]
      rw [hfactor u (Z x)]
      have hZ_div : Z x / W_u = ∑ ab ∈ Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1),
          ∑ p ∈ allowedPairs, w_u ab.1 ab.2 p * indQ (p ∈ allowedPairs ∧ actHead x ab.1 ab.2 p) := by
        dsimp only [Z, w_u]; simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun p hp => ?_
        have hi : indQ (p ∈ allowedPairs ∧ actHead x ab.1 ab.2 p) = indQ (actHead x ab.1 ab.2 p) := by
          unfold indQ; simp [hp]
        rw [hi]; ring
      rw [hZ_div]; ring
    have hmul_al := mul_le_mul_of_nonneg_left halign (le_of_lt hWpos)
    linarith

-- ============================================================================
-- Section D.3: Clause 4c (Direct Forcing) & Master Theorem XV
-- ============================================================================

private lemma liveFibre_sqf_implies_coordFree (S : Finset Row) (H : Fin 2 → ℕ)
    (hS : DistinctOddModuliGtOne S)
    (hlive : HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S) :
    HasRepeatedSquarefreeMixed35FreeCofactor S := by
  rcases hlive with ⟨_, _, d, hd1, hcop15, hsqf, ⟨q₁, q₂, hq1p, hq2p, hqne, hq1d, hq2d⟩,
    c₁, hc1S, c₂, hc2S, _, _, hext1, hext2, hndvd⟩
  have hc1_eq : c₁.2 = headPart2 H c₁.2 * d := by
    rw [← hext1]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left c₁.2 (headMod2 H))).symm
  have hc2_eq : c₂.2 = headPart2 H c₂.2 * d := by
    rw [← hext2]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left c₂.2 (headMod2 H))).symm
  have hd_dvd_c1 : d ∣ c₁.2 := ⟨headPart2 H c₁.2, hc1_eq.trans (mul_comm _ _)⟩
  have hge7 : ∀ q : ℕ, q.Prime → q ∣ d → 7 ≤ q := by
    intro q hqp hqd
    have hq_odd : Odd q := by
      rcases (hS.1 c₁ hc1S).2 with ⟨k, hk⟩
      by_contra hev
      have h2q : 2 ∣ q := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hev) |> fun h => Nat.dvd_of_mod_eq_zero h
      have h2c1 : 2 ∣ c₁.2 := dvd_trans h2q (dvd_trans hqd hd_dvd_c1)
      omega
    have hq_ne3 : q ≠ 3 := by
      rintro rfl
      have h3d : 3 ∣ Nat.gcd 15 d := Nat.dvd_gcd (by decide) hqd
      rw [hcop15.gcd_eq_one] at h3d; exact absurd h3d (by decide)
    have hq_ne5 : q ≠ 5 := by
      rintro rfl
      have h5d : 5 ∣ Nat.gcd 15 d := Nat.dvd_gcd (by decide) hqd
      rw [hcop15.gcd_eq_one] at h5d; exact absurd h5d (by decide)
    have hq2 : 2 ≤ q := hqp.two_le
    rcases hq_odd with ⟨t, rfl⟩
    omega
  have hq1_7 : 7 ≤ q₁ := hge7 q₁ hq1p hq1d
  have hq2_7 : 7 ≤ q₂ := hge7 q₂ hq2p hq2d
  have h77 : 77 ≤ d := by
    have hmul_dvd : q₁ * q₂ ∣ d := ((Nat.coprime_primes hq1p hq2p).mpr hqne).mul_dvd_of_dvd_of_dvd hq1d hq2d
    have hle : q₁ * q₂ ≤ d := Nat.le_of_dvd (by omega) hmul_dvd
    have hnot8 : ∀ q : ℕ, q.Prime → q ≠ 8 ∧ q ≠ 9 ∧ q ≠ 10 := fun q hqp =>
      ⟨by rintro rfl; exact absurd hqp (by norm_num),
       by rintro rfl; exact absurd hqp (by norm_num),
       by rintro rfl; exact absurd hqp (by norm_num)⟩
    have h1 := hnot8 q₁ hq1p; have h2 := hnot8 q₂ hq2p
    by_cases h11 : 11 ≤ q₁
    · nlinarith
    · have : q₁ = 7 := by omega
      have : 11 ≤ q₂ := by omega
      nlinarith
  have hc_ne : c₁.2 ≠ c₂.2 := by
    intro heq
    have hceq : c₁ = c₂ := by by_contra hne; exact hS.2 c₁ hc1S c₂ hc2S hne heq
    rw [hceq, sub_self] at hndvd; exact hndvd (dvd_zero _)
  have hhead_primes : ∀ c : Row, ∀ p : ℕ, p.Prime → p ∣ headPart2 H c.2 → p = 3 ∨ p = 5 := by
    intro c p hp hpd
    have hpm : p ∣ 3 ^ (H 0) * 5 ^ (H 1) := by
      rw [← headMod2_eq H]; exact dvd_trans hpd (Nat.gcd_dvd_right c.2 (headMod2 H))
    rcases hp.dvd_mul.mp hpm with h3 | h5
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h5))
  exact ⟨d, h77, hcop15, hsqf, ⟨q₁, q₂, hq1p, hq2p, hq1_7, hq2_7, hqne, hq1d, hq2d⟩,
    c₁, hc1S, c₂, hc2S, hc_ne, hndvd,
    ⟨headPart2 H c₁.2, hc1_eq, hhead_primes c₁⟩,
    ⟨headPart2 H c₂.2, hc2_eq, hhead_primes c₂⟩⟩

private lemma clause4c_direct_forcing :
    ∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (A B A_M B5_M : ℕ) (δ : ℕ → ℚ)
      (G : ∀ j : Fin m, Fin j.val → UnitGrid)
      (useSec : ∀ j : Fin m, (∀ i : Fin j.val, Fin (G j i).m) → Bool)
      (pyDPBound : ℚ),
    CoversAllInt S →
    DistinctOddModuliGtOne S →
    ValidStageDecomp35 H qAt eAt m S →
    max 3 (H 0) ≤ A → max 1 (H 1) ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
    (∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1) →
    (∀ (j : Fin m) (i : Fin j.val) (a : Fin (eAt i.val + 1)),
      (G j i).covers (stageCap qAt δ i.val a.val)) →
    let ι := Σ j : Fin m, ∀ i : Fin j.val, Fin (G j i).m
    let c_stage : ι → ℚ := fun ⟨j, u⟩ =>
      ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1))
        * gridProdWeight (G j) u * sfWeightW qAt eAt δ j.val (G j) u
    let t_stage : ι → ℚ := fun ⟨j, u⟩ => sfThreshT qAt eAt δ j.val (G j) u
    let useSec_stage : ι → Bool := fun ⟨j, u⟩ => useSec j u
    let J_base_stage : ℚ := ∑ k : ι, c_stage k * hinge (-t_stage k)
    J_base_stage < 1 →
    All11EndpointsLe A B A_M B5_M c_stage t_stage useSec_stage J_base_stage pyDPBound →
    pyDPBound < 1 →
    HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S ∧
    HasRepeatedSquarefreeMixed35FreeCofactor S := by
  intro S H qAt eAt m A B A_M B5_M δ G useSec pyDPBound
    hcov hS hvd hA hB hAM hBM hδ hGcov ι c_stage t_stage useSec_stage J_base_stage hJ_lt1 hAll11 hpy
  suffices hlive : HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S by
    exact ⟨hlive, liveFibre_sqf_implies_coordFree S H hS hlive⟩
  by_contra hnoSqf
  have hA3 : 3 ≤ A := le_trans (le_max_left _ _) hA
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hHA : H 0 ≤ A := le_trans (le_max_right _ _) hA
  have hHB : H 1 ≤ B := le_trans (le_max_right _ _) hB
  have hcoef_nn : ∀ j : Fin m, 0 ≤ (1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1) := fun j => by
    have h1d : 0 < 1 - δ j.val := by linarith [(hδ j.val).2]
    have hq1 : (0 : ℚ) < (qAt j.val : ℚ) - 1 := by
      have : (7 : ℚ) ≤ (qAt j.val : ℚ) := by exact_mod_cast (hvd.2.2.1 j).2.1
      linarith
    positivity
  have hW_ge1 : ∀ (j : Fin m) (u : ∀ i : Fin j.val, Fin (G j i).m), 1 ≤ sfWeightW qAt eAt δ j.val (G j) u :=
    fun j u => (divisors_extMod_sums qAt eAt m hvd.2.2.1 hvd.2.2.2.1 δ j (G j) u).2.2.2.2
  have hc_nn : ∀ k : ι, 0 ≤ c_stage k := fun ⟨j, u⟩ =>
    mul_nonneg (mul_nonneg (hcoef_nn j) (gridProdWeight_nonneg _ u)) (by linarith [hW_ge1 j u])
  have hJ0 : 0 ≤ J_base_stage := Finset.sum_nonneg fun k _ => mul_nonneg (hc_nn k) (hinge_nonneg _)
  have hJ_eq : J_base_stage = ∑ j : Fin m, ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
      ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
        gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val) := by
    dsimp only [J_base_stage, c_stage, t_stage]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    have hWpos : 0 < sfWeightW qAt eAt δ j.val (G j) u := by linarith [hW_ge1 j u]
    have hh : sfWeightW qAt eAt δ j.val (G j) u * hinge (-sfThreshT qAt eAt δ j.val (G j) u) =
        hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val) := by
      rw [← hinge_mul_nonneg (le_of_lt hWpos)]; congr 1
      unfold sfThreshT; field_simp [ne_of_gt hWpos]; ring
    calc ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) * gridProdWeight (G j) u *
            sfWeightW qAt eAt δ j.val (G j) u * hinge (-sfThreshT qAt eAt δ j.val (G j) u)
        = ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) * (gridProdWeight (G j) u *
            (sfWeightW qAt eAt δ j.val (G j) u * hinge (-sfThreshT qAt eAt δ j.val (G j) u))) := by ring
      _ = _ := by rw [hh]
  rcases clause1_concrete_head35_extraction S H hS hvd.1 with ⟨hne, hcase0 | hcase1 | hcase2⟩
  · -- Case 0 (`L = 1/5, c3 = 6/5`):
    rcases hcase0 with ⟨_, hcap3, hL_le⟩
    have hmst := clause2b_master_covering_ineq S H qAt eAt m hne hvd δ hδ hcov
    have hdom := clause2c_squarefree_stage_dominance S H qAt eAt m hne hvd δ hδ G hS hGcov hnoSqf
    set L_true := (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
    have hsum_le : ∑ j : Fin m, ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
          ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), (crtFibreMeasure2 H S hne).pmf x *
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                - ((qAt j.val : ℚ) - 1) * δ j.val))
        ≤ (∑ k : ι, c_stage k * unshrunkHeadExp35 (6 / 5) A B (t_stage k)) - L_true * J_base_stage := by
      have h1 : ∀ j : Fin m,
          ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
            ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), (crtFibreMeasure2 H S hne).pmf x *
              (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                  - ((qAt j.val : ℚ) - 1) * δ j.val))
          ≤ (∑ u : (∀ i : Fin j.val, Fin (G j i).m), c_stage ⟨j, u⟩ * unshrunkHeadExp35 (6 / 5) A B (t_stage ⟨j, u⟩)) -
            L_true * (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
              ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val)) := by
        intro j
        have hj := (hdom j).1 (6 / 5) A B (by norm_num) (by norm_num) hHA hHB hcap3
        refine le_trans (mul_le_mul_of_nonneg_left hj (hcoef_nn j)) (le_of_eq ?_)
        rw [Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [c_stage, t_stage]; ring
        · refine Finset.sum_congr rfl fun u _ => by ring
      calc _ ≤ ∑ j : Fin m, ((∑ u, c_stage ⟨j, u⟩ * unshrunkHeadExp35 (6 / 5) A B (t_stage ⟨j, u⟩)) -
              L_true * (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
                ∑ u, gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val))) :=
            Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ k : ι, c_stage k * unshrunkHeadExp35 (6 / 5) A B (t_stage k)) - L_true * J_base_stage := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hJ_eq, Fintype.sum_sigma]
    have hobj := hAll11.2.2; unfold thm15UnshrunkObjRescaled at hobj
    have h1J : 0 ≤ 1 - J_base_stage := by linarith
    have hLmul : L_true * (1 - J_base_stage) ≤ (1 / 5 : ℚ) * (1 - J_base_stage) :=
      mul_le_mul_of_nonneg_right hL_le h1J
    linarith
  · -- Case 1 (`L = 3/11, c3 = 18/11`):
    rcases hcase1 with ⟨_, hcap3, hL_le⟩
    have hmst := clause2b_master_covering_ineq S H qAt eAt m hne hvd δ hδ hcov
    have hdom := clause2c_squarefree_stage_dominance S H qAt eAt m hne hvd δ hδ G hS hGcov hnoSqf
    set L_true := (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
    have hsum_le : ∑ j : Fin m, ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
          ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), (crtFibreMeasure2 H S hne).pmf x *
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                - ((qAt j.val : ℚ) - 1) * δ j.val))
        ≤ (∑ k : ι, c_stage k * unshrunkHeadExp35 (18 / 11) A B (t_stage k)) - L_true * J_base_stage := by
      have h1 : ∀ j : Fin m,
          ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
            ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), (crtFibreMeasure2 H S hne).pmf x *
              (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                  - ((qAt j.val : ℚ) - 1) * δ j.val))
          ≤ (∑ u : (∀ i : Fin j.val, Fin (G j i).m), c_stage ⟨j, u⟩ * unshrunkHeadExp35 (18 / 11) A B (t_stage ⟨j, u⟩)) -
            L_true * (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
              ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val)) := by
        intro j
        have hj := (hdom j).1 (18 / 11) A B (by norm_num) (by norm_num) hHA hHB hcap3
        refine le_trans (mul_le_mul_of_nonneg_left hj (hcoef_nn j)) (le_of_eq ?_)
        rw [Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [c_stage, t_stage]; ring
        · refine Finset.sum_congr rfl fun u _ => by ring
      calc _ ≤ ∑ j : Fin m, ((∑ u, c_stage ⟨j, u⟩ * unshrunkHeadExp35 (18 / 11) A B (t_stage ⟨j, u⟩)) -
              L_true * (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
                ∑ u, gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val))) :=
            Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ k : ι, c_stage k * unshrunkHeadExp35 (18 / 11) A B (t_stage k)) - L_true * J_base_stage := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hJ_eq, Fintype.sum_sigma]
    have hobj := hAll11.2.1; unfold thm15UnshrunkObjRescaled at hobj
    have h1J : 0 ≤ 1 - J_base_stage := by linarith
    have hLmul : L_true * (1 - J_base_stage) ≤ (3 / 11 : ℚ) * (1 - J_base_stage) :=
      mul_le_mul_of_nonneg_right hL_le h1J
    linarith
  · -- Case 2 (`ConcreteCase2Data35` + 9-endpoint reduction):
    rcases hcase2 with ⟨_, D, hL_le, _⟩
    have hmst := clause2b_master_covering_ineq S H qAt eAt m hne hvd δ hδ hcov
    have hdom := clause2c_squarefree_stage_dominance S H qAt eAt m hne hvd δ hδ G hS hGcov hnoSqf
    set L_true := (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
    have hsum_le : ∑ j : Fin m, ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
          ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), (crtFibreMeasure2 H S hne).pmf x *
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                - ((qAt j.val : ℚ) - 1) * δ j.val))
        ≤ (∑ k : ι, c_stage k * (if useSec_stage k then secant35 A_M B5_M D.s D.v5R D.v5B (t_stage k)
            else branchExp35 A B D.s D.v5R D.v5B (t_stage k))) -
          (branchMass35 D.s D.v5R D.v5B - (1 - L_true)) * J_base_stage := by
      have h1 : ∀ j : Fin m,
          ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
            ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S), (crtFibreMeasure2 H S hne).pmf x *
              (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                (fun y_pre => hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                  - ((qAt j.val : ℚ) - 1) * δ j.val))
          ≤ (∑ u : (∀ i : Fin j.val, Fin (G j i).m), c_stage ⟨j, u⟩ *
              (if useSec_stage ⟨j, u⟩ then secant35 A_M B5_M D.s D.v5R D.v5B (t_stage ⟨j, u⟩)
               else branchExp35 A B D.s D.v5R D.v5B (t_stage ⟨j, u⟩))) -
            (branchMass35 D.s D.v5R D.v5B - (1 - L_true)) * (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
              ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
                gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val)) := by
        intro j
        have hj := (hdom j).2 D A B A_M B5_M (useSec j) hA hB hAM hBM
        refine le_trans (mul_le_mul_of_nonneg_left hj (hcoef_nn j)) (le_of_eq ?_)
        rw [Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [c_stage, t_stage, useSec_stage]; ring
        · refine Finset.sum_congr rfl fun u _ => by ring
      calc _ ≤ ∑ j : Fin m, ((∑ u, c_stage ⟨j, u⟩ *
              (if useSec_stage ⟨j, u⟩ then secant35 A_M B5_M D.s D.v5R D.v5B (t_stage ⟨j, u⟩)
               else branchExp35 A B D.s D.v5R D.v5B (t_stage ⟨j, u⟩))) -
              (branchMass35 D.s D.v5R D.v5B - (1 - L_true)) * (((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
                ∑ u, gridProdWeight (G j) u * hinge (sfShiftA qAt δ j.val (G j) u - ((qAt j.val : ℚ) - 1) * δ j.val))) :=
            Finset.sum_le_sum fun j _ => h1 j
        _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hJ_eq, Fintype.sum_sigma]
    have hobj := clause4b_case2_9endpoint_reduction A B A_M B5_M c_stage t_stage useSec_stage
      J_base_stage pyDPBound hA3 hB1 hAM hBM hc_nn hJ0 hJ_lt1 hAll11.1 D.s D.v5R D.v5B
      D.s_valid D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2
    unfold thm15Case2ObjRescaled at hobj; dsimp only at hobj
    have h1J : 0 ≤ 1 - J_base_stage := by linarith
    have hLmul : L_true * (1 - J_base_stage) ≤ case2HeadBound35 D.s D.v5R D.v5B * (1 - J_base_stage) :=
      mul_le_mul_of_nonneg_right hL_le h1J
    linarith

theorem squarefree_all_stage_secant : SquarefreeAllStageSecantProp :=
  ⟨clause1_concrete_head35_extraction,
   ⟨clause2a_extMatchesDiv_le, clause2b_master_covering_ineq, clause2c_squarefree_stage_dominance⟩,
   clause3_secant35_convexity_interp,
   ⟨clause4a_rescaling, clause4b_case2_9endpoint_reduction, clause4c_direct_forcing, clause4d_exact_constants⟩⟩

end E7
