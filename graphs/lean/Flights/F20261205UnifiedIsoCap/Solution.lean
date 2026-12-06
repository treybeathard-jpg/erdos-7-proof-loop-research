import Flights.F20261205UnifiedIsoCap.Target
import Mathlib.Analysis.SpecificLimits.Normed

namespace E7

open Finset BigOperators

-- ============================================================================
-- Part 0: Elementary Hinge, Telescoping, and Mod-9 Simplex Convexity Helpers
-- ============================================================================

private lemma hinge_nonneg (z : ℚ) : 0 ≤ hinge z := le_max_left 0 z

private lemma hinge_ge_self (z : ℚ) : z ≤ hinge z := le_max_right 0 z

private lemma hinge_mono {a b : ℚ} (h : a ≤ b) : hinge a ≤ hinge b :=
  max_le_max_left 0 h

private lemma hinge_of_nonneg {z : ℚ} (hz : 0 ≤ z) : hinge z = z :=
  max_eq_right hz

private lemma hinge_of_nonpos {z : ℚ} (hz : z ≤ 0) : hinge z = 0 :=
  max_eq_left hz

private lemma hinge_add_le (a b : ℚ) : hinge (a + b) ≤ hinge a + hinge b := by
  refine max_le ?_ ?_
  · linarith [hinge_nonneg a, hinge_nonneg b]
  · linarith [hinge_ge_self a, hinge_ge_self b]

private lemma hinge_mul_nonneg {c : ℚ} (hc : 0 ≤ c) (z : ℚ) :
    c * hinge z = hinge (c * z) := by
  unfold hinge
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

private lemma hinge_sum_mul_le {ι : Type*} (s : Finset ι) (w z : ι → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    hinge (∑ i ∈ s, w i * z i) ≤ ∑ i ∈ s, w i * hinge (z i) := by
  refine max_le ?_ ?_
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hinge_nonneg _))
  · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hinge_ge_self _) (hw i hi))

private lemma hinge_inc_mono {a b d : ℚ} (hab : a ≤ b) (hd : 0 ≤ d) :
    hinge b - hinge a ≤ hinge (b + d) - hinge (a + d) := by
  unfold hinge
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 (a + d) with had | had <;> rcases le_total 0 (b + d) with hbd | hbd <;>
    simp only [max_eq_right, max_eq_left, ha, hb, had, hbd] <;> linarith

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

private lemma telescope_fin_lt {m : ℕ} (f : Fin (m + 1) → ℚ) (q : Fin (m + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < q.val), (f k.succ - f k.castSucc)
      = f q - f 0 := by
  rcases q with ⟨qv, hqv⟩
  induction qv with
  | zero =>
    have hemp : Finset.univ.filter (fun k : Fin m => k.val < 0) = ∅ := by
      ext k; simp
    rw [hemp, Finset.sum_empty]
    have h0 : (⟨0, hqv⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, sub_self]
  | succ n ih =>
    have hn_lt : n < m := by omega
    have hfilt : Finset.univ.filter (fun k : Fin m => k.val < n + 1)
        = insert (⟨n, hn_lt⟩ : Fin m) (Finset.univ.filter (fun k : Fin m => k.val < n)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨n, hn_lt⟩ : Fin m) ∉ Finset.univ.filter (fun k : Fin m => k.val < n) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem, ih (by omega)]
    have hs1 : (⟨n, hn_lt⟩ : Fin m).succ = (⟨n + 1, hqv⟩ : Fin (m + 1)) := by
      ext; rfl
    have hs2 : (⟨n, hn_lt⟩ : Fin m).castSucc = (⟨n, by omega⟩ : Fin (m + 1)) := by
      ext; rfl
    rw [hs1, hs2]
    ring

private lemma isConvexQ_const {α : Type} (c : ℚ) : IsConvexQ (fun _ : α → ℚ => c) := by
  intro _ _ t _ _; ring_nf; exact le_refl _

private lemma isConvexQ_eval {α : Type} (i : α) : IsConvexQ (fun x : α → ℚ => x i) := by
  intro _ _ _ _ _; exact le_refl _

private lemma isConvexQ_add {α : Type} {f g : (α → ℚ) → ℚ}
    (hf : IsConvexQ f) (hg : IsConvexQ g) : IsConvexQ (fun x => f x + g x) := by
  intro x y t ht0 ht1
  have h1 := hf x y t ht0 ht1
  have h2 := hg x y t ht0 ht1
  linarith

private lemma isConvexQ_mul_nonneg {α : Type} {c : ℚ} (hc : 0 ≤ c) {f : (α → ℚ) → ℚ}
    (hf : IsConvexQ f) : IsConvexQ (fun x => c * f x) := by
  intro x y t ht0 ht1
  have h1 := mul_le_mul_of_nonneg_left (hf x y t ht0 ht1) hc
  linarith

private lemma isConvexQ_max {α : Type} {f g : (α → ℚ) → ℚ}
    (hf : IsConvexQ f) (hg : IsConvexQ g) : IsConvexQ (fun x => max (f x) (g x)) := by
  intro x y t ht0 ht1
  refine max_le ?_ ?_
  · calc f (fun i => (1 - t) * x i + t * y i)
        ≤ (1 - t) * f x + t * f y := hf x y t ht0 ht1
      _ ≤ (1 - t) * max (f x) (g x) + t * max (f y) (g y) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
  · calc g (fun i => (1 - t) * x i + t * y i)
        ≤ (1 - t) * g x + t * g y := hg x y t ht0 ht1
      _ ≤ (1 - t) * max (f x) (g x) + t * max (f y) (g y) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)

private lemma isConvexQ_max5 {α : Type} (f : Fin 5 → (α → ℚ) → ℚ)
    (hf : ∀ i : Fin 5, IsConvexQ (f i)) :
    IsConvexQ (fun x => max5 (fun i => f i x)) := by
  unfold max5
  exact isConvexQ_max (isConvexQ_max (isConvexQ_max (isConvexQ_max (hf 0) (hf 1)) (hf 2)) (hf 3)) (hf 4)

private lemma isConvexQ_affine {α : Type} (f : (α → ℚ) → ℚ)
    (haff : ∀ x y t, f (fun i => (1 - t) * x i + t * y i) = (1 - t) * f x + t * f y) :
    IsConvexQ f := by
  intro x y t _ _; rw [haff x y t]

private lemma isConvexQ_fin_combo {α : Type} {f : (α → ℚ) → ℚ} (hf : IsConvexQ f)
    {n : ℕ} (w : Fin n → ℚ) (v : Fin n → α → ℚ)
    (hw0 : ∀ k, 0 ≤ w k) (hws : ∑ k : Fin n, w k = 1) :
    f (fun i => ∑ k : Fin n, w k * v k i) ≤ ∑ k : Fin n, w k * f (v k) := by
  induction n with
  | zero => simp at hws
  | succ m ih =>
    by_cases hm : w (Fin.last m) = 1
    · have hrest0 : ∀ k : Fin m, w k.castSucc = 0 := by
        have hsum0 : ∑ k : Fin m, w k.castSucc = 0 := by
          rw [Fin.sum_univ_castSucc] at hws; linarith
        intro k
        have hle : w k.castSucc ≤ ∑ j : Fin m, w j.castSucc :=
          Finset.single_le_sum (fun j _ => hw0 j.castSucc) (Finset.mem_univ k)
        linarith [hw0 k.castSucc]
      have harg : (fun i => ∑ k : Fin (m + 1), w k * v k i) = v (Fin.last m) := by
        ext i; rw [Fin.sum_univ_castSucc]
        have hz : ∑ k : Fin m, w k.castSucc * v k.castSucc i = 0 :=
          Finset.sum_eq_zero (fun k _ => by rw [hrest0 k, zero_mul])
        rw [hz, hm]; ring
      have hrhs : ∑ k : Fin (m + 1), w k * f (v k) = f (v (Fin.last m)) := by
        rw [Fin.sum_univ_castSucc]
        have hz : ∑ k : Fin m, w k.castSucc * f (v k.castSucc) = 0 :=
          Finset.sum_eq_zero (fun k _ => by rw [hrest0 k, zero_mul])
        rw [hz, hm]; ring
      rw [harg, hrhs]
    · have hw_last_lt : w (Fin.last m) < 1 := by
        have hle : w (Fin.last m) ≤ ∑ k : Fin (m + 1), w k :=
          Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ _)
        exact lt_of_le_of_ne (by linarith) hm
      have hden_pos : 0 < 1 - w (Fin.last m) := by linarith
      let w' : Fin m → ℚ := fun k => w k.castSucc / (1 - w (Fin.last m))
      have hw'0 : ∀ k, 0 ≤ w' k := fun k => div_nonneg (hw0 k.castSucc) (le_of_lt hden_pos)
      have hw's : ∑ k : Fin m, w' k = 1 := by
        dsimp only [w']
        rw [← Finset.sum_div, div_eq_one_iff_eq (ne_of_gt hden_pos)]
        rw [Fin.sum_univ_castSucc] at hws; linarith
      have harg : (fun i => ∑ k : Fin (m + 1), w k * v k i)
          = (fun i => (1 - w (Fin.last m)) * (∑ k : Fin m, w' k * v k.castSucc i)
              + w (Fin.last m) * v (Fin.last m) i) := by
        ext i; rw [Fin.sum_univ_castSucc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only [w']; field_simp [ne_of_gt hden_pos]
      rw [harg]
      have hstep := hf (fun i => ∑ k : Fin m, w' k * v k.castSucc i) (v (Fin.last m))
        (w (Fin.last m)) (hw0 (Fin.last m)) (le_of_lt hw_last_lt)
      have hih := ih w' (fun k => v k.castSucc) hw'0 hw's
      have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt hden_pos)
      have hrhs : (1 - w (Fin.last m)) * (∑ k : Fin m, w' k * f (v k.castSucc))
          + w (Fin.last m) * f (v (Fin.last m))
          = ∑ k : Fin (m + 1), w k * f (v k) := by
        rw [Fin.sum_univ_castSucc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun k _ => ?_)
        dsimp only [w']; field_simp [ne_of_gt hden_pos]
      linarith

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

private lemma convex_le_on_sSimplex {f : (Fin 5 → ℚ) → ℚ} {C : ℚ}
    (hf : IsConvexQ f) (hverts : ∀ k : Fin 6, f (sVert6 k) ≤ C)
    {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) : f s ≤ C := by
  let r : Fin 5 → ℚ := fun i => 1 / 9 - s i
  let w : Fin 6 → ℚ := fun k =>
    if k.val = 0 then 1 - 18 * (∑ i : Fin 5, r i)
    else if k.val = 1 then 18 * r 0
    else if k.val = 2 then 18 * r 1
    else if k.val = 3 then 18 * r 2
    else if k.val = 4 then 18 * r 3
    else 18 * r 4
  have hr_sum : ∑ i : Fin 5, r i = 5 / 9 - mod9M3 s := by
    dsimp only [r, mod9M3]; simp only [Fin.sum_univ_five]; ring
  have hw0 : ∀ k : Fin 6, 0 ≤ w k := by
    intro k; fin_cases k
    · simp only [w, ↓reduceIte]; rw [hr_sum]; linarith [hs.2.1]
    · simp only [w, r]; norm_num; linarith [(hs.1 0).2]
    · simp only [w, r]; norm_num; linarith [(hs.1 1).2]
    · simp only [w, r]; norm_num; linarith [(hs.1 2).2]
    · simp only [w, r]; norm_num; linarith [(hs.1 3).2]
    · simp only [w, r]; norm_num; linarith [(hs.1 4).2]
  have hws : ∑ k : Fin 6, w k = 1 := by
    rw [Fin.sum_univ_six]; simp only [w, Fin.sum_univ_five]; norm_num; ring
  have hs_eq : s = (fun i => ∑ k : Fin 6, w k * sVert6 k i) := by
    ext i
    rw [Fin.sum_univ_six]
    fin_cases i <;>
      (simp only [w, r, sVert6, Fin.sum_univ_five]; norm_num; ring)
  rw [hs_eq]
  calc f (fun i => ∑ k : Fin 6, w k * sVert6 k i)
      ≤ ∑ k : Fin 6, w k * f (sVert6 k) := isConvexQ_fin_combo hf w sVert6 hw0 hws
    _ ≤ ∑ k : Fin 6, w k * C :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hverts k) (hw0 k))
    _ = C := by rw [← Finset.sum_mul, hws, one_mul]

private lemma sVert6_valid (sk : Fin 6) : Mod9CellWeights (sVert6 sk) := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases sk <;> fin_cases i <;> norm_num [sVert6]
  · fin_cases sk <;> norm_num [sVert6, mod9M3, Fin.sum_univ_five]

-- ============================================================================
-- Part 1: Unified Iso-Cap Distortion Theorem (`UnifiedIsoCapProp`)
-- ============================================================================

private lemma isocap_distortion_kernel {α : Type} [Fintype α] (μ : FinProb α)
    (E_all M_evt : α → Prop) [DecidablePred E_all] [DecidablePred M_evt]
    (p : ℕ) (γ : ℚ) (hp : 3 ≤ p) (hγ1 : 1 < γ) (_hγp : γ < (p : ℚ)) :
    let δ : ℚ := 1 - 1 / γ
    let B_tot : α → Prop := fun x => E_all x ∨ M_evt x
    (0 < δ ∧ δ < 1 ∧ 0 < ((p : ℚ) - 1) * δ) ∧
    (∀ x, 0 ≤ distortionWeight μ B_tot δ x) ∧
    (∑ x : α, distortionWeight μ B_tot δ x * μ.pmf x = 1) ∧
    (∑ x ∈ Finset.univ.filter B_tot, distortionWeight μ B_tot δ x * μ.pmf x
      = γ * hinge (μ.prob B_tot - δ)) ∧
    (∀ (C : α → Prop) [DecidablePred C] (a : ℕ),
      μ.prob C ≤ 1 / (p : ℚ) ^ a →
      ∑ x ∈ Finset.univ.filter C, distortionWeight μ B_tot δ x * μ.pmf x
        ≤ min 1 (γ / (p : ℚ) ^ a)) := by
  intro δ B_tot
  have hγ_pos : 0 < γ := by linarith
  have hinv_lt : 1 / γ < 1 := (div_lt_one hγ_pos).mpr hγ1
  have hinv_pos : 0 < 1 / γ := div_pos zero_lt_one hγ_pos
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  have h1mδ : 1 - δ = 1 / γ := by dsimp only [δ]; ring
  have hinv1mδ : 1 / (1 - δ) = γ := by rw [h1mδ, one_div_one_div]
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  set a := μ.prob B_tot
  have ha_def : μ.prob B_tot = a := rfl
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun x _ => μ.nonneg x)
  have ha1 : a ≤ 1 := by
    calc a ≤ ∑ x : α, μ.pmf x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => μ.nonneg x)
      _ = 1 := μ.sum_eq_one
  have hnotB : ∑ x ∈ Finset.univ.filter (fun x => ¬ B_tot x), μ.pmf x = 1 - a := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ B_tot μ.pmf
    rw [μ.sum_eq_one] at hsplit
    have ha_eq : ∑ x ∈ Finset.univ.filter B_tot, μ.pmf x = a := rfl
    linarith
  have hw_nn : ∀ x, 0 ≤ distortionWeight μ B_tot δ x := by
    intro x
    unfold distortionWeight
    dsimp only
    by_cases hle : a ≤ δ
    · simp only [ha_def, hle, ↓reduceIte]
      split_ifs
      · exact le_refl 0
      · exact div_nonneg zero_le_one (by linarith)
    · simp only [ha_def, hle, ↓reduceIte]
      have ha_pos : 0 < a := by linarith
      split_ifs
      · exact div_nonneg (by linarith) (mul_nonneg (le_of_lt ha_pos) (by linarith))
      · exact div_nonneg zero_le_one (by linarith)
  have hw_le : ∀ x, distortionWeight μ B_tot δ x ≤ γ := by
    intro x
    unfold distortionWeight
    dsimp only
    by_cases hle : a ≤ δ
    · simp only [ha_def, hle, ↓reduceIte]
      split_ifs
      · linarith
      · rw [← hinv1mδ]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · simp only [ha_def, hle, ↓reduceIte]
      have ha_pos : 0 < a := by linarith
      rw [← hinv1mδ]
      split_ifs
      · have h1 : a - δ ≤ a := by linarith
        calc (a - δ) / (a * (1 - δ)) ≤ a / (a * (1 - δ)) :=
              div_le_div_of_nonneg_right h1 (mul_nonneg (le_of_lt ha_pos) (by linarith))
          _ = 1 / (1 - δ) := by field_simp [ne_of_gt ha_pos, ne_of_gt (sub_pos.mpr hδ1)]
      · exact le_refl _
  have hsum_B : ∑ x ∈ Finset.univ.filter B_tot, distortionWeight μ B_tot δ x * μ.pmf x
      = γ * hinge (a - δ) := by
    by_cases hle : a ≤ δ
    · have hzero : ∀ x ∈ Finset.univ.filter B_tot, distortionWeight μ B_tot δ x * μ.pmf x = 0 := by
        intro x hx
        have hBx : B_tot x := (Finset.mem_filter.mp hx).2
        unfold distortionWeight
        dsimp only
        simp only [ha_def, hle, hBx, ↓reduceIte, zero_mul]
      rw [Finset.sum_eq_zero hzero, hinge_of_nonpos (by linarith), mul_zero]
    · have ha_pos : 0 < a := by linarith
      have hconst : ∀ x ∈ Finset.univ.filter B_tot,
          distortionWeight μ B_tot δ x * μ.pmf x = ((a - δ) / (a * (1 - δ))) * μ.pmf x := by
        intro x hx
        have hBx : B_tot x := (Finset.mem_filter.mp hx).2
        unfold distortionWeight
        dsimp only
        simp only [ha_def, hle, hBx, ↓reduceIte]
      rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
      have ha_eq : ∑ x ∈ Finset.univ.filter B_tot, μ.pmf x = a := rfl
      rw [ha_eq, hinge_of_nonneg (by linarith), ← hinv1mδ]
      field_simp [ne_of_gt ha_pos, ne_of_gt (sub_pos.mpr hδ1)]
  have hsum_one : ∑ x : α, distortionWeight μ B_tot δ x * μ.pmf x = 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ B_tot
          (fun x => distortionWeight μ B_tot δ x * μ.pmf x), hsum_B]
    by_cases hle : a ≤ δ
    · have hnot : ∀ x ∈ Finset.univ.filter (fun x => ¬ B_tot x),
          distortionWeight μ B_tot δ x * μ.pmf x = (1 / (1 - a)) * μ.pmf x := by
        intro x hx
        have hBx : ¬ B_tot x := (Finset.mem_filter.mp hx).2
        unfold distortionWeight; dsimp only
        simp only [ha_def, hle, hBx, ↓reduceIte]
      rw [Finset.sum_congr rfl hnot, ← Finset.mul_sum, hnotB, hinge_of_nonpos (by linarith),
          mul_zero, zero_add]
      field_simp [ne_of_gt (by linarith : 0 < 1 - a)]
    · have hnot : ∀ x ∈ Finset.univ.filter (fun x => ¬ B_tot x),
          distortionWeight μ B_tot δ x * μ.pmf x = (1 / (1 - δ)) * μ.pmf x := by
        intro x hx
        have hBx : ¬ B_tot x := (Finset.mem_filter.mp hx).2
        unfold distortionWeight; dsimp only
        simp only [ha_def, hle, hBx, ↓reduceIte]
      rw [Finset.sum_congr rfl hnot, ← Finset.mul_sum, hnotB, hinge_of_nonneg (by linarith),
          ← hinv1mδ]
      field_simp [ne_of_gt (sub_pos.mpr hδ1)]
      ring
  refine ⟨⟨hδ0, hδ1, mul_pos hp1_pos hδ0⟩, hw_nn, hsum_one, hsum_B, ?_⟩
  intro C _ k hC
  refine le_min ?_ ?_
  · calc ∑ x ∈ Finset.univ.filter C, distortionWeight μ B_tot δ x * μ.pmf x
        ≤ ∑ x : α, distortionWeight μ B_tot δ x * μ.pmf x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => mul_nonneg (hw_nn x) (μ.nonneg x))
      _ = 1 := hsum_one
  · calc ∑ x ∈ Finset.univ.filter C, distortionWeight μ B_tot δ x * μ.pmf x
        ≤ ∑ x ∈ Finset.univ.filter C, γ * μ.pmf x :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hw_le x) (μ.nonneg x))
      _ = γ * μ.prob C := by rw [← Finset.mul_sum]; rfl
      _ ≤ γ * (1 / (p : ℚ) ^ k) := mul_le_mul_of_nonneg_left hC (le_of_lt hγ_pos)
      _ = γ / (p : ℚ) ^ k := by ring

private lemma e_jensen_isocap (p H_p : ℕ) (K u α_bad : ℚ) (M : Fin H_p → ℚ)
    (hp : 2 ≤ p)
    (hbad : α_bad ≤ u / ((p : ℚ) - 1) + ∑ e : Fin H_p, M e / (p : ℚ) ^ (e.val + 1)) :
    ((∑ e : Fin H_p, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) + 1 / (p : ℚ) ^ H_p = 1) ∧
    (hinge (α_bad - K / ((p : ℚ) - 1))
      ≤ (1 / ((p : ℚ) - 1)) *
          ((∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * hinge (M e - K + u))
           + (1 / (p : ℚ) ^ H_p) * hinge (u - K))) ∧
    (∀ {β : Type} [Fintype β] (Y : FinProb β) (yval : β → ℚ) (E_e : Fin H_p → ℚ),
      (∀ b, 1 ≤ yval b) →
      (∀ e : Fin H_p, E_e e ≤ Y.exp (fun b => hinge (yval b - 1 - K + u))) →
      (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * E_e e)
        + (1 / (p : ℚ) ^ H_p) * hinge (u - K)
        ≤ Y.exp (fun b => hinge (yval b - 1 - K + u))) := by
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hw_sum : (∑ e : Fin H_p, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) + 1 / (p : ℚ) ^ H_p = 1 := by
    have hterm : ∀ e : Fin H_p,
        ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)
        = (1 / (p : ℚ) ^ e.castSucc.val) - (1 / (p : ℚ) ^ e.succ.val) := by
      intro e
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
      have hpe : (p : ℚ) ^ e.val ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
      field_simp [hpe, ne_of_gt hp_pos]
    have htel := telescope_fin (fun k : Fin (H_p + 1) => -(1 / (p : ℚ) ^ k.val))
    have hsum_eq : (∑ e : Fin H_p, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1))
        = ∑ e : Fin H_p, (-(1 / (p : ℚ) ^ e.succ.val) - -(1 / (p : ℚ) ^ e.castSucc.val)) :=
      Finset.sum_congr rfl (fun e _ => by rw [hterm e]; ring)
    rw [hsum_eq, htel]
    simp only [Fin.val_last, Fin.val_zero, pow_zero, div_one]
    ring
  have hw_nn : ∀ e : Fin H_p, 0 ≤ ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1) :=
    fun e => div_nonneg (le_of_lt hp1_pos) (pow_nonneg (le_of_lt hp_pos) _)
  have hrem_nn : 0 ≤ (1 : ℚ) / (p : ℚ) ^ H_p :=
    div_nonneg zero_le_one (pow_nonneg (le_of_lt hp_pos) _)
  refine ⟨hw_sum, ?_, ?_⟩
  · have hscale : ((p : ℚ) - 1) * (α_bad - K / ((p : ℚ) - 1))
        ≤ (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (M e - K + u))
          + (1 / (p : ℚ) ^ H_p) * (u - K) := by
      have hmul := mul_le_mul_of_nonneg_left hbad (le_of_lt hp1_pos)
      have hrhs_eq :
          (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (M e - K + u))
            + (1 / (p : ℚ) ^ H_p) * (u - K)
          = (∑ e : Fin H_p, ((p : ℚ) - 1) * (M e / (p : ℚ) ^ (e.val + 1))) + (u - K) := by
        have h1 : ∀ e : Fin H_p,
            (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (M e - K + u)
            = ((p : ℚ) - 1) * (M e / (p : ℚ) ^ (e.val + 1))
              + (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (u - K) := fun e => by ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        calc _ = (∑ e : Fin H_p, ((p : ℚ) - 1) * (M e / (p : ℚ) ^ (e.val + 1)))
                  + ((∑ e : Fin H_p, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) + 1 / (p : ℚ) ^ H_p) * (u - K) := by ring
          _ = _ := by rw [hw_sum, one_mul]
      rw [hrhs_eq, ← Finset.mul_sum]
      have hcancel1 : ((p : ℚ) - 1) * (u / ((p : ℚ) - 1)) = u :=
        mul_div_cancel₀ u (ne_of_gt hp1_pos)
      have hcancel2 : ((p : ℚ) - 1) * (K / ((p : ℚ) - 1)) = K :=
        mul_div_cancel₀ K (ne_of_gt hp1_pos)
      linarith
    have hh : ((p : ℚ) - 1) * hinge (α_bad - K / ((p : ℚ) - 1))
        ≤ (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * hinge (M e - K + u))
          + (1 / (p : ℚ) ^ H_p) * hinge (u - K) := by
      rw [hinge_mul_nonneg (le_of_lt hp1_pos)]
      calc hinge (((p : ℚ) - 1) * (α_bad - K / ((p : ℚ) - 1)))
          ≤ hinge ((∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (M e - K + u))
              + (1 / (p : ℚ) ^ H_p) * (u - K)) := hinge_mono hscale
        _ ≤ hinge (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (M e - K + u))
            + hinge ((1 / (p : ℚ) ^ H_p) * (u - K)) := hinge_add_le _ _
        _ ≤ (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * hinge (M e - K + u))
            + (1 / (p : ℚ) ^ H_p) * hinge (u - K) := by
          rw [← hinge_mul_nonneg hrem_nn]
          exact add_le_add (hinge_sum_mul_le Finset.univ _ _ (fun e _ => hw_nn e)) (le_refl _)
    have hdiv := mul_le_mul_of_nonneg_left hh (div_nonneg zero_le_one (le_of_lt hp1_pos))
    have hcancel : (1 / ((p : ℚ) - 1)) * (((p : ℚ) - 1) * hinge (α_bad - K / ((p : ℚ) - 1)))
        = hinge (α_bad - K / ((p : ℚ) - 1)) := by field_simp [ne_of_gt hp1_pos]
    linarith
  · intro β _ Y yval E_e hy hEe
    set R := Y.exp (fun b => hinge (yval b - 1 - K + u))
    have hrem_le : hinge (u - K) ≤ R := by
      calc hinge (u - K) = (∑ b : β, Y.pmf b) * hinge (u - K) := by rw [Y.sum_eq_one, one_mul]
        _ = ∑ b : β, Y.pmf b * hinge (u - K) := Finset.sum_mul _ _ _
        _ ≤ ∑ b : β, Y.pmf b * hinge (yval b - 1 - K + u) :=
          Finset.sum_le_sum (fun b _ =>
            mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hy b])) (Y.nonneg b))
    calc (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * E_e e)
            + (1 / (p : ℚ) ^ H_p) * hinge (u - K)
        ≤ (∑ e : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * R)
            + (1 / (p : ℚ) ^ H_p) * R :=
          add_le_add
            (Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hEe e) (hw_nn e)))
            (mul_le_mul_of_nonneg_left hrem_le hrem_nn)
      _ = ((∑ e : Fin H_p, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) + 1 / (p : ℚ) ^ H_p) * R := by
          rw [← Finset.sum_mul]; ring
      _ = R := by rw [hw_sum, one_mul]

private lemma finite_inv_cube_tail_le (N : ℕ) (F : Finset ℕ) (hN : 2 ≤ N)
    (hF : ∀ q ∈ F, N < q) :
    ∑ q ∈ F, (1 : ℚ) / (((q : ℚ) - 1) ^ 3) ≤ 1 / (2 * ((N : ℚ) - 1) * (N : ℚ)) := by
  let M : ℕ := F.sup id + N
  have hsub : F ⊆ Finset.Icc (N + 1) M := by
    intro q hq
    refine Finset.mem_Icc.mpr ⟨by have := hF q hq; omega, ?_⟩
    have hle : q ≤ F.sup id := Finset.le_sup (f := id) hq
    dsimp only [M]; omega
  have h1 : (∑ q ∈ F, (1 : ℚ) / (((q : ℚ) - 1) ^ 3))
      ≤ ∑ n ∈ Finset.Icc (N + 1) M, (1 : ℚ) / (((n : ℚ) - 1) ^ 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => by
      have hq3 : (3 : ℚ) ≤ (q : ℚ) := by
        have := (Finset.mem_Icc.mp hq).1; exact_mod_cast (by omega : 3 ≤ q)
      have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity)
  have h2 : ∀ k : ℕ,
      (∑ n ∈ Finset.Icc (N + 1) (N + k), (1 : ℚ) / (((n : ℚ) - 1) ^ 3))
        ≤ 1 / (2 * ((N : ℚ) - 1) * (N : ℚ))
          - 1 / (2 * (((N + k : ℕ) : ℚ) - 1) * ((N + k : ℕ) : ℚ)) := by
    intro k
    induction k with
    | zero =>
      have hemp : Finset.Icc (N + 1) (N + 0) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]; simp
    | succ k ih =>
      have hsplit : Finset.Icc (N + 1) (N + (k + 1))
          = insert (N + k + 1) (Finset.Icc (N + 1) (N + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : N + k + 1 ∉ Finset.Icc (N + 1) (N + k) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm_ge_raw : (2 : ℚ) ≤ ((N + k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ N + k)
      set m : ℚ := ((N + k : ℕ) : ℚ)
      have hm_ge : (2 : ℚ) ≤ m := hm_ge_raw
      have hm1_pos : 0 < m - 1 := by linarith
      have hm_pos : 0 < m := by linarith
      have hmp1_pos : 0 < m + 1 := by linarith
      have hcast1 : (((N + k + 1 : ℕ) : ℚ) - 1) = m := by push_cast [m]; ring
      have hcast2 : (((N + (k + 1) : ℕ) : ℚ) - 1) = m := by push_cast [m]; ring
      have hcast3 : ((N + (k + 1) : ℕ) : ℚ) = m + 1 := by push_cast [m]; ring
      have hstep : (1 : ℚ) / m ^ 3
          ≤ 1 / (2 * (m - 1) * m) - 1 / (2 * m * (m + 1)) := by
        have hdiff : 1 / (2 * (m - 1) * m) - 1 / (2 * m * (m + 1))
            = 1 / ((m - 1) * m * (m + 1)) := by
          field_simp [ne_of_gt hm1_pos, ne_of_gt hm_pos, ne_of_gt hmp1_pos]; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le
          (mul_pos (mul_pos hm1_pos hm_pos) hmp1_pos) (by nlinarith)
      rw [hcast1, hcast2, hcast3]
      linarith
  have hM : M = N + F.sup id := by dsimp only [M]; omega
  rw [hM] at h1
  have h3 := h2 (F.sup id)
  have htail_nn : (0 : ℚ) ≤ 1 / (2 * (((N + F.sup id : ℕ) : ℚ) - 1) * ((N + F.sup id : ℕ) : ℚ)) := by
    have hge : (2 : ℚ) ≤ ((N + F.sup id : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ N + F.sup id)
    have : 0 < ((N + F.sup id : ℕ) : ℚ) - 1 := by linarith
    have : 0 < ((N + F.sup id : ℕ) : ℚ) := by linarith
    positivity
  linarith

private theorem unified_isocap_proof : UnifiedIsoCapProp := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (1a) 1-step combined-event distortion kernel
    intro α _ μ E_all M_evt _ _ p γ hp hγ1 hγp
    exact isocap_distortion_kernel μ E_all M_evt p γ hp hγ1 hγp
  · -- (1b) Finite convex-combination e-Jensen
    intro p H_p K u α_bad M hp hbad
    exact e_jensen_isocap p H_p K u α_bad M hp hbad
  · -- (1c.1) isoCapRem properties
    intro y K
    refine ⟨by simp [isoCapRem], ?_, ?_, ?_⟩
    · intro u hu; unfold isoCapRem; linarith [hinge_mono (by linarith : y - 1 - K ≤ y - 1 - K + u)]
    · intro u₁ u₂ hle; unfold isoCapRem
      linarith [hinge_mono (by linarith : y - 1 - K + u₁ ≤ y - 1 - K + u₂)]
    · intro u₁ u₂ t ht0 ht1
      unfold isoCapRem
      have harg : y - 1 - K + ((1 - t) * u₁ + t * u₂)
          = (1 - t) * (y - 1 - K + u₁) + t * (y - 1 - K + u₂) := by ring
      rw [harg]
      have hconv : hinge ((1 - t) * (y - 1 - K + u₁) + t * (y - 1 - K + u₂))
          ≤ (1 - t) * hinge (y - 1 - K + u₁) + t * hinge (y - 1 - K + u₂) := by
        calc hinge ((1 - t) * (y - 1 - K + u₁) + t * (y - 1 - K + u₂))
            ≤ hinge ((1 - t) * (y - 1 - K + u₁)) + hinge (t * (y - 1 - K + u₂)) := hinge_add_le _ _
          _ = (1 - t) * hinge (y - 1 - K + u₁) + t * hinge (y - 1 - K + u₂) := by
            rw [← hinge_mul_nonneg (by linarith), ← hinge_mul_nonneg ht0]
      linarith
  · -- (1c.2) Fibre integration on G ⊆ univ
    intro α _ ν G _ y K u hu
    have hsplit : ∀ x : α,
        ν.pmf x * hinge (y - 1 - K + u x)
        = ν.pmf x * hinge (y - 1 - K) + ν.pmf x * isoCapRem y K (u x) := by
      intro x; unfold isoCapRem; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hprob : ∑ x ∈ Finset.univ.filter G, ν.pmf x = ν.prob G := rfl
    rw [hprob]
    refine add_le_add (le_refl _) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => ?_)
    have hrem_nn : 0 ≤ isoCapRem y K (u x) := by
      unfold isoCapRem; linarith [hinge_mono (by linarith [hu x] : y - 1 - K ≤ y - 1 - K + u x)]
    exact mul_nonneg (ν.nonneg x) hrem_nn
  · -- (1c.3) Global OBJ_IsoCap & EXC_1^LIN exact (1 - J_base) cancellation
    intro ι _ c J A L_true L_H E_lin E_star pen J_DP r_max _ _ hpen hr_max hJle hJlt hpen_le hlin hmain
    set J_base : ℚ := ∑ p : ι, c p * J p
    have h1mJ_pos : 0 < 1 - J_base := by linarith
    have h1mJDP_pos : 0 < 1 - J_DP := by linarith
    let r_true : ℚ := pen / (1 - J_base)
    have hr0 : 0 ≤ r_true := div_nonneg hpen (le_of_lt h1mJ_pos)
    have hr1 : r_true ≤ r_max := by
      rw [div_le_iff₀ h1mJ_pos]
      have : r_max * (1 - J_DP) ≤ r_max * (1 - J_base) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr_max)
      linarith
    have hbound := mul_le_mul_of_nonneg_left (hlin r_true hr0 hr1) (le_of_lt h1mJ_pos)
    have hmul_r : (1 - J_base) * r_true = pen := mul_div_cancel₀ pen (ne_of_gt h1mJ_pos)
    have hlin_scaled : (1 - J_base) * L_true + pen * E_lin ≤ (1 - J_base) * L_H + pen * E_star := by
      calc (1 - J_base) * L_true + pen * E_lin
          = (1 - J_base) * (L_true + r_true * E_lin) := by rw [mul_add, ← mul_assoc, hmul_r]
        _ ≤ (1 - J_base) * (L_H + r_true * E_star) := hbound
        _ = (1 - J_base) * L_H + pen * E_star := by rw [mul_add, ← mul_assoc, hmul_r]
    have hlhs : L_true + (∑ p : ι, c p * ((1 - L_true) * J p + (A p - J p))) + pen * E_lin
        = (1 - J_base) * L_true + pen * E_lin + ∑ p : ι, c p * A p := by
      have hterm : ∀ p : ι, c p * ((1 - L_true) * J p + (A p - J p))
          = c p * A p - L_true * (c p * J p) := fun p => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hrhs : L_H + (∑ p : ι, c p * (A p - L_H * J p)) + pen * E_star
        = (1 - J_base) * L_H + pen * E_star + ∑ p : ι, c p * A p := by
      have hterm : ∀ p : ι, c p * (A p - L_H * J p)
          = c p * A p - L_H * (c p * J p) := fun p => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    linarith
  · -- (1d.1) Non-convex f_p(y) properties & sound #11 overflow clamp
    intro α _ μX X L_H K_p hX hL0 hL1 hK0
    have hlow : ∀ y, (1 - L_H) * hinge (y - 1 - K_p) ≤ isoCapBinIntegrand μX X L_H K_p y := by
      intro y
      unfold isoCapBinIntegrand FinProb.exp
      have hge : hinge (y - 1 - K_p) ≤ ∑ a : α, μX.pmf a * hinge (y + X a - 1 - K_p) := by
        calc hinge (y - 1 - K_p)
            = (∑ a : α, μX.pmf a) * hinge (y - 1 - K_p) := by rw [μX.sum_eq_one, one_mul]
          _ = ∑ a : α, μX.pmf a * hinge (y - 1 - K_p) := Finset.sum_mul _ _ _
          _ ≤ ∑ a : α, μX.pmf a * hinge (y + X a - 1 - K_p) :=
            Finset.sum_le_sum (fun a _ =>
              mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hX a])) (μX.nonneg a))
      linarith
    have hnn : ∀ y, 0 ≤ isoCapBinIntegrand μX X L_H K_p y :=
      fun y => le_trans (mul_nonneg (by linarith) (hinge_nonneg _)) (hlow y)
    have hmono : ∀ y₁ y₂, y₁ ≤ y₂ →
        isoCapBinIntegrand μX X L_H K_p y₁ ≤ isoCapBinIntegrand μX X L_H K_p y₂ := by
      intro y₁ y₂ hle
      unfold isoCapBinIntegrand FinProb.exp
      have hinc : hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p)
          ≤ (∑ a : α, μX.pmf a * hinge (y₂ + X a - 1 - K_p))
            - (∑ a : α, μX.pmf a * hinge (y₁ + X a - 1 - K_p)) := by
        rw [← Finset.sum_sub_distrib]
        calc hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p)
            = (∑ a : α, μX.pmf a) * (hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p)) := by
              rw [μX.sum_eq_one, one_mul]
          _ = ∑ a : α, μX.pmf a * (hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p)) := Finset.sum_mul _ _ _
          _ ≤ ∑ a : α, (μX.pmf a * hinge (y₂ + X a - 1 - K_p) - μX.pmf a * hinge (y₁ + X a - 1 - K_p)) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            have h1 := hinge_inc_mono (by linarith : y₁ - 1 - K_p ≤ y₂ - 1 - K_p) (hX a)
            have heq1 : y₂ - 1 - K_p + X a = y₂ + X a - 1 - K_p := by ring
            have heq2 : y₁ - 1 - K_p + X a = y₁ + X a - 1 - K_p := by ring
            rw [heq1, heq2] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (μX.nonneg a)
            linarith
      have hΔ_nn : 0 ≤ hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p) :=
        sub_nonneg.mpr (hinge_mono (by linarith))
      have hLΔ : L_H * (hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p))
          ≤ hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p) := by nlinarith
      linarith
    have hright : ∀ y, 1 + K_p ≤ y →
        isoCapBinIntegrand μX X L_H K_p y = μX.exp X + (1 - L_H) * (y - 1 - K_p) := by
      intro y hy
      unfold isoCapBinIntegrand FinProb.exp
      have h1 : ∀ a : α, μX.pmf a * hinge (y + X a - 1 - K_p)
          = μX.pmf a * X a + μX.pmf a * (y - 1 - K_p) := by
        intro a; rw [hinge_of_nonneg (by linarith [hX a])]; ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, μX.sum_eq_one, one_mul,
          hinge_of_nonneg (by linarith)]
      ring
    refine ⟨hlow, hnn, hmono, hright, ?_⟩
    intro G_max y hG hy
    rw [hright y (by linarith), hright G_max hG]
    have hdiff : (μX.exp X + (1 - L_H) * (y - 1 - K_p)) - (μX.exp X + (1 - L_H) * (G_max - 1 - K_p))
        = (1 - L_H) * (y - G_max) := by ring
    rw [hdiff]
    have hGp1_pos : 0 < G_max + 1 := by linarith
    have hy_le : y - G_max ≤ y ^ 3 / (G_max + 1) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hGp1_pos)]
      have h1 : (G_max + 1) ^ 2 ≤ y ^ 2 := by nlinarith
      have h2 : (y - G_max) * (G_max + 1) ^ 2 ≤ y * (G_max + 1) ^ 2 := by nlinarith
      have h3 : y * (G_max + 1) ^ 2 ≤ y * y ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_left hy_le (by linarith)
  · -- (1d.2) Exact CDF hinge formula (zero dropped mass)
    intro M μX t _
    unfold FinProb.exp exactCdfHingeExp
    dsimp only
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin (M + 1) => (k.val : ℚ) ≤ t)
          (fun k => μX.pmf k * hinge ((k.val : ℚ) - t))]
    have hlo : ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => (k.val : ℚ) ≤ t),
        μX.pmf k * hinge ((k.val : ℚ) - t) = 0 :=
      Finset.sum_eq_zero (fun k hk => by
        rw [hinge_of_nonpos (by linarith [(Finset.mem_filter.mp hk).2]), mul_zero])
    have hhi : ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => ¬ (k.val : ℚ) ≤ t),
        μX.pmf k * hinge ((k.val : ℚ) - t)
        = ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => ¬ (k.val : ℚ) ≤ t),
            (μX.pmf k * (k.val : ℚ) - μX.pmf k * t) :=
      Finset.sum_congr rfl (fun k hk => by
        have hgt : t < (k.val : ℚ) := lt_of_not_ge (Finset.mem_filter.mp hk).2
        rw [hinge_of_nonneg (by linarith)]; ring)
    rw [hlo, zero_add, hhi, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsplit_p := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (M + 1) => (k.val : ℚ) ≤ t) μX.pmf
    have hsplit_pk := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (M + 1) => (k.val : ℚ) ≤ t) (fun k => μX.pmf k * (k.val : ℚ))
    rw [μX.sum_eq_one] at hsplit_p
    have hmul_t := congrArg (· * t) hsplit_p
    linarith
  · -- (1d.3) Pointwise tail split
    intro θ y x K _ _ _ _ _
    have hle : y + x - 1 - K ≤ (y - (1 - θ) * K) + (x - θ * K) := by linarith
    exact le_trans (hinge_mono hle) (hinge_add_le _ _)
  · -- (1d.4) Sharp cubic hinge inequality: (4/27) z^3 - t^2 (z - t) = (1/27)(2z-3t)^2(z+3t) >= 0
    intro z t hz ht
    by_cases hzt : z ≤ t
    · rw [hinge_of_nonpos (by linarith)]
      positivity
    · rw [hinge_of_nonneg (by linarith)]
      rw [show (4 / 27 : ℚ) * (z ^ 3 / t ^ 2) = ((4 / 27 : ℚ) * z ^ 3) / t ^ 2 by ring,
          le_div_iff₀ (sq_pos_of_pos ht)]
      have hfact : (4 / 27 : ℚ) * z ^ 3 - (z - t) * t ^ 2
          = (1 / 27 : ℚ) * (2 * z - 3 * t) ^ 2 * (z + 3 * t) := by ring
      have hnn : 0 ≤ (1 / 27 : ℚ) * (2 * z - 3 * t) ^ 2 * (z + 3 * t) := by positivity
      linarith
  · -- (1d.5) Exact #38 Lock 2 terminal constants
    exact ⟨by norm_num, by norm_num⟩
  · -- (1d.6) Finite inverse-cube telescoping
    exact finite_inv_cube_tail_le

-- ============================================================================
-- Part 2: 100%-Convex Branch-Only Live-Shrunk Box Theorem (`BranchLiveBoxProp`)
-- ============================================================================

private lemma prime_disjoint_and_cap {p : ℕ} {vR vB : ℚ}
    (hp : 5 ≤ p) (hvR : 0 ≤ vR) (hvB : 0 ≤ vB) (hsum : vR + vB ≤ headBudget p) :
    headCap p / (p : ℚ) < 1 - headBudget p ∧
    headCap p / (p : ℚ) < 1 - max vR vB ∧
    0 < 1 - max vR vB ∧
    headCap p / ((p : ℚ) * (1 - vR)) ≤ 2 / 5 ∧
    headCap p / ((p : ℚ) * (1 - vB)) ≤ 2 / 5 := by
  have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp2_pos : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  have hmax_le : max vR vB ≤ headBudget p := max_le (by linarith) (by linarith)
  have hdisj : headCap p / (p : ℚ) < 1 - headBudget p := by
    unfold headCap headBudget
    rw [div_div, div_lt_iff₀ (mul_pos hp2_pos hp_pos)]
    have h1 : (1 - 1 / ((p : ℚ) - 2)) * (((p : ℚ) - 2) * (p : ℚ))
        = ((p : ℚ) - 3) * (p : ℚ) := by field_simp [ne_of_gt hp2_pos]; ring
    rw [h1]
    nlinarith
  have hdisj_max : headCap p / (p : ℚ) < 1 - max vR vB := by linarith
  have hcp_pos : 0 < headCap p / (p : ℚ) := by
    unfold headCap
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  have h1m_max : 0 < 1 - max vR vB := by linarith
  have hcap_one : ∀ v : ℚ, 0 ≤ v → v ≤ headBudget p →
      headCap p / ((p : ℚ) * (1 - v)) ≤ 2 / 5 := by
    intro v _ hv
    have h1mv_ge : ((p : ℚ) - 3) / ((p : ℚ) - 2) ≤ 1 - v := by
      unfold headBudget at hv
      have : 1 - 1 / ((p : ℚ) - 2) = ((p : ℚ) - 3) / ((p : ℚ) - 2) := by
        field_simp [ne_of_gt hp2_pos]; ring
      linarith
    have h1mv_pos : 0 < 1 - v := lt_of_lt_of_le (div_pos (by linarith) hp2_pos) h1mv_ge
    unfold headCap
    rw [div_le_iff₀ (mul_pos hp_pos h1mv_pos)]
    have hstep1 : ((p : ℚ) - 1) / ((p : ℚ) - 2)
        ≤ (2 / 5 : ℚ) * ((p : ℚ) * (((p : ℚ) - 3) / ((p : ℚ) - 2))) := by
      have : (2 / 5 : ℚ) * ((p : ℚ) * (((p : ℚ) - 3) / ((p : ℚ) - 2)))
          = ((2 / 5 : ℚ) * (p : ℚ) * ((p : ℚ) - 3)) / ((p : ℚ) - 2) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hp2_pos)
    have hstep2 : (2 / 5 : ℚ) * ((p : ℚ) * (((p : ℚ) - 3) / ((p : ℚ) - 2)))
        ≤ (2 / 5 : ℚ) * ((p : ℚ) * (1 - v)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mv_ge (le_of_lt hp_pos)) (by norm_num)
    linarith
  exact ⟨hdisj, hdisj_max, h1m_max, hcap_one vR hvR (by linarith), hcap_one vB hvB (by linarith)⟩

private lemma branch_hinge_superadd (m t z₁ z₂ : ℚ) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    (hinge (m + z₁ - t) - hinge (m - t)) + (hinge (m + z₂ - t) - hinge (m - t))
      ≤ hinge (m + (z₁ + z₂) - t) - hinge (m - t) := by
  have h := hinge_inc_mono (by linarith : m - t ≤ m + z₁ - t) hz₂
  have heq1 : m + z₁ - t + z₂ = m + (z₁ + z₂) - t := by ring
  have heq2 : m - t + z₂ = m + z₂ - t := by ring
  rw [heq1, heq2] at h
  linarith

private lemma branch_two_interval_bound {K : ℕ} (q_small q_big m t : ℚ)
    (mR mB rR rB r : Fin K → ℚ) (G : IntervalGrid q_big)
    (_hq0 : 0 ≤ q_small) (_hq_le : q_small ≤ q_big) (_hm : 0 ≤ m)
    (hm_bd : ∀ a, 0 ≤ mR a ∧ 0 ≤ mB a ∧ mR a + mB a ≤ m)
    (hr_bd : ∀ a, rR a ≤ r a ∧ rB a ≤ r a)
    (hcov : G.covers q_small) :
    (∑ k : Fin G.m, G.len k * hinge (m + (∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a)) - t))
    + (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => G.b k.succ ≤ q_small),
        G.len k * hinge (m + (∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)) - t))
      ≤ (∑ k : Fin G.m, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
        + q_small * hinge (m - t) := by
  let S_sm : Finset (Fin G.m) := Finset.univ.filter (fun k : Fin G.m => G.b k.succ ≤ q_small)
  let S_hi : Finset (Fin G.m) := Finset.univ.filter (fun k : Fin G.m => ¬ G.b k.succ ≤ q_small)
  have hlen_nn : ∀ k : Fin G.m, 0 ≤ G.len k :=
    fun k => sub_nonneg.mpr (G.mono (Fin.castSucc_le_succ k))
  -- Exact sum of lengths on S_sm equals q_small!
  have hlen_sm : ∑ k ∈ S_sm, G.len k = q_small := by
    let Qset : Finset (Fin (G.m + 1)) := Finset.univ.filter (fun q => G.b q ≤ q_small)
    have hQne : Qset.Nonempty := by
      rcases hcov with ⟨q₀, hq₀⟩
      exact ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hq₀⟩⟩
    let qmax : Fin (G.m + 1) := Qset.sup' hQne id
    have hqmax_mem : qmax ∈ Qset := by
      have hmax := Finset.exists_mem_eq_sup' hQne id
      rcases hmax with ⟨q', hq'm, hq'eq⟩
      have hqeq : qmax = q' := hq'eq
      rw [hqeq]; exact hq'm
    have hqmax_eq : G.b qmax = q_small := by
      refine le_antisymm (Finset.mem_filter.mp hqmax_mem).2 ?_
      rcases hcov with ⟨q₀, hq₀⟩
      have hle : q₀ ≤ qmax :=
        Finset.le_sup' (s := Qset) (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, le_of_eq hq₀⟩)
      rw [← hq₀]
      exact G.mono hle
    have hS_eq : S_sm = Finset.univ.filter (fun k : Fin G.m => k.val < qmax.val) := by
      ext k
      simp only [S_sm, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hle
        have hk_le : k.succ ≤ qmax :=
          Finset.le_sup' (s := Qset) (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ k.succ, hle⟩)
        have hval : k.val + 1 ≤ qmax.val := hk_le
        omega
      · intro hlt
        have hk_le : k.succ ≤ qmax := by
          change k.val + 1 ≤ qmax.val; omega
        rw [← hqmax_eq]
        exact G.mono hk_le
    rw [hS_eq]
    unfold IntervalGrid.len
    rw [telescope_fin_lt G.b qmax, hqmax_eq, G.b_zero, sub_zero]
  have hsplit_L := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin G.m => G.b k.succ ≤ q_small)
    (fun k => G.len k * hinge (m + (∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a)) - t))
  have hsplit_R := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin G.m => G.b k.succ ≤ q_small)
    (fun k => G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
  have hind_mono : ∀ (a : Fin K) (k : Fin G.m) (r' : ℚ), r' ≤ r a →
      indQ (G.b k.succ ≤ r') ≤ indQ (G.b k.succ ≤ r a) := by
    intro a k r' hr'
    unfold indQ
    split_ifs with h1 h2
    · exact le_refl 1
    · exfalso; exact h2 (le_trans h1 hr')
    · exact zero_le_one
    · exact le_refl 0
  have hind_nn : ∀ (P : Prop) [Decidable P], (0 : ℚ) ≤ indQ P := by
    intro P _; unfold indQ; split_ifs <;> norm_num
  have hsm_le :
      (∑ k ∈ S_sm, G.len k * hinge (m + (∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a)) - t))
      + (∑ k ∈ S_sm, G.len k * hinge (m + (∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)) - t))
      ≤ (∑ k ∈ S_sm, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
        + q_small * hinge (m - t) := by
    rw [← hlen_sm, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    set zR := ∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a)
    set zB := ∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)
    set Z := ∑ a : Fin K, m * indQ (G.b k.succ ≤ r a)
    have hzR0 : 0 ≤ zR := Finset.sum_nonneg (fun a _ => mul_nonneg (hm_bd a).1 (hind_nn _))
    have hzB0 : 0 ≤ zB := Finset.sum_nonneg (fun a _ => mul_nonneg (hm_bd a).2.1 (hind_nn _))
    have hsumZ : zR + zB ≤ Z := by
      dsimp only [zR, zB, Z]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have h1 := mul_le_mul_of_nonneg_left (hind_mono a k (rR a) (hr_bd a).1) (hm_bd a).1
      have h2 := mul_le_mul_of_nonneg_left (hind_mono a k (rB a) (hr_bd a).2) (hm_bd a).2.1
      have h3 := mul_le_mul_of_nonneg_right (hm_bd a).2.2 (hind_nn (G.b k.succ ≤ r a))
      linarith
    have hsup := branch_hinge_superadd m t zR zB hzR0 hzB0
    have hmon := hinge_mono (by linarith : m + (zR + zB) - t ≤ m + Z - t)
    have hZ_eq : m + Z - t = m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t := by
      dsimp only [Z]; rw [mul_add, mul_one, Finset.mul_sum]
    rw [hZ_eq] at hmon
    have hpt : hinge (m + zR - t) + hinge (m + zB - t)
        ≤ hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t) + hinge (m - t) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpt (hlen_nn k)
    linarith
  have hhi_le :
      (∑ k ∈ S_hi, G.len k * hinge (m + (∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a)) - t))
      ≤ ∑ k ∈ S_hi, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t) := by
    refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hinge_mono ?_) (hlen_nn k))
    have h1 : (∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a))
        ≤ ∑ a : Fin K, m * indQ (G.b k.succ ≤ r a) := by
      refine Finset.sum_le_sum (fun a _ => ?_)
      have hmR_le : mR a ≤ m := by linarith [(hm_bd a).2.1, (hm_bd a).2.2]
      calc mR a * indQ (G.b k.succ ≤ rR a)
          ≤ mR a * indQ (G.b k.succ ≤ r a) :=
            mul_le_mul_of_nonneg_left (hind_mono a k (rR a) (hr_bd a).1) (hm_bd a).1
        _ ≤ m * indQ (G.b k.succ ≤ r a) :=
            mul_le_mul_of_nonneg_right hmR_le (hind_nn _)
    rw [mul_add, mul_one, Finset.mul_sum]
    linarith
  change (∑ k ∈ S_sm, _) + (∑ k ∈ S_hi, _) = _ at hsplit_L hsplit_R
  linarith

private lemma mod9_strict_ordering {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) :
    (5 / 18 : ℚ) ≤ mod9SR s ∧ mod9SR s ≤ 1 / 3 ∧
    (1 / 6 : ℚ) ≤ mod9SB s ∧ mod9SB s ≤ 2 / 9 ∧
    (1 / 10 : ℚ) ≤ max5 s ∧ max5 s ≤ 1 / 9 ∧
    (1 / 27 : ℚ) < max5 s ∧ max5 s < mod9SB s ∧ mod9SB s < mod9SR s ∧
    mod9QB s < mod9QR s := by
  have hM : mod9M3 s = s 0 + s 1 + s 2 + s 3 + s 4 := by
    unfold mod9M3; simp only [Fin.sum_univ_five]
  have hs0 := hs.1 0; have hs1 := hs.1 1; have hs2 := hs.1 2; have hs3 := hs.1 3; have hs4 := hs.1 4
  have hMlo := hs.2.1; have hMhi := hs.2.2
  have hSR_lo : (5 / 18 : ℚ) ≤ mod9SR s := by unfold mod9SR; linarith
  have hSR_hi : mod9SR s ≤ 1 / 3 := by unfold mod9SR; linarith
  have hSB_lo : (1 / 6 : ℚ) ≤ mod9SB s := by unfold mod9SB; linarith
  have hSB_hi : mod9SB s ≤ 2 / 9 := by unfold mod9SB; linarith
  have hmax_ge : ∀ i : Fin 5, s i ≤ max5 s := by
    intro i; unfold max5
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hmax_lo : (1 / 10 : ℚ) ≤ max5 s := by
    linarith [hmax_ge 0, hmax_ge 1, hmax_ge 2, hmax_ge 3, hmax_ge 4]
  have hmax_hi : max5 s ≤ 1 / 9 := by
    unfold max5
    exact max_le (max_le (max_le (max_le hs0.2 hs1.2) hs2.2) hs3.2) hs4.2
  have hMpos : 0 < mod9M3 s := by linarith
  have hqB_lt_qR : mod9QB s < mod9QR s := by
    unfold mod9QB mod9QR
    exact div_lt_div_of_pos_right (by linarith) hMpos
  exact ⟨hSR_lo, hSR_hi, hSB_lo, hSB_hi, hmax_lo, hmax_hi, by linarith, by linarith, by linarith, hqB_lt_qR⟩

private lemma branchPhiFin_props {s : Fin 5 → ℚ} {s_br : ℚ} {A : ℕ} {m t : ℚ}
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) (hm : 0 ≤ m) :
    (mod9M3 s * branchPhiFin s s_br A m t
      = hinge (2 * m - t) * s_br + (hinge (3 * m - t) - hinge (2 * m - t)) * max5 s
        + branchPhiConst A m t) ∧
    ((s_br / mod9M3 s) * hinge (m - t) ≤ branchPhiFin s s_br A m t) ∧
    (branchPhiFin s s_br A m 0
      = m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
             + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A)))) := by
  have hMpos : 0 < mod9M3 s := by linarith [hs.2.1]
  have hMne : mod9M3 s ≠ 0 := ne_of_gt hMpos
  have hord := mod9_strict_ordering hs
  have h1 : ∀ t' : ℚ, mod9M3 s * branchPhiFin s s_br A m t'
      = hinge (2 * m - t') * s_br + (hinge (3 * m - t') - hinge (2 * m - t')) * max5 s
        + branchPhiConst A m t' := by
    intro t'
    unfold branchPhiFin branchPhiConst
    dsimp only
    have hsum_m :
        mod9M3 s * (∑ a ∈ Finset.Ico 3 A,
          (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t'))
        = ∑ a ∈ Finset.Ico 3 A,
          (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      field_simp [hMne]
    calc mod9M3 s * _
        = mod9M3 s * ((s_br / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - t'))
          + mod9M3 s * ((max5 s / mod9M3 s - 1 / mod9M3 s / 27) * hinge (3 * m - t'))
          + mod9M3 s * (∑ a ∈ Finset.Ico 3 A,
              (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t'))
          + mod9M3 s * ((1 / mod9M3 s / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t')) := by ring
      _ = _ := by
          rw [hsum_m]
          field_simp [hMne]
          ring
  have htel_pow : ∀ B : ℕ, 3 ≤ B →
      (∑ a ∈ Finset.Ico 3 B, ((1 : ℚ) / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1))) + 1 / (3 : ℚ) ^ B
      = 1 / 27 := by
    intro B hB
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
    induction d with
    | zero => simp; norm_num
    | succ d ih =>
      have hIco : Finset.Ico 3 (3 + (d + 1)) = insert (3 + d) (Finset.Ico 3 (3 + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : 3 + d ∉ Finset.Ico 3 (3 + d) := by simp
      rw [hIco, Finset.sum_insert hnot]
      have hih := ih (by omega)
      have heq : 3 + (d + 1) = (3 + d) + 1 := by omega
      rw [heq]
      linarith
  have h2 : (s_br / mod9M3 s) * hinge (m - t) ≤ branchPhiFin s s_br A m t := by
    have hmul_le : s_br * hinge (m - t) ≤ mod9M3 s * branchPhiFin s s_br A m t := by
      rw [h1 t]
      unfold branchPhiConst
      have hsum_ge :
          (1 / 27 : ℚ) * hinge (m - t)
          ≤ (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
            + (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by
        have hstep1 :
            (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (m - t))
              + (1 / (3 : ℚ) ^ A) * hinge (m - t)
            ≤ (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
              + (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum (fun a ha => ?_)
            have hw_nn : (0 : ℚ) ≤ 1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1) := by
              rw [pow_succ]; have : (0 : ℚ) < (3 : ℚ) ^ a := by positivity
              have : 1 / ((3 : ℚ) ^ a * 3) ≤ 1 / (3 : ℚ) ^ a :=
                one_div_le_one_div_of_le this (by linarith)
              linarith
            have ha1 : (1 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ a + 1)
            exact mul_le_mul_of_nonneg_left (hinge_mono (by nlinarith)) hw_nn
          · have hA1 : (1 : ℚ) ≤ ((A + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ A + 1)
            exact mul_le_mul_of_nonneg_left (hinge_mono (by nlinarith)) (by positivity)
        have hlhs_eq :
            (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (m - t))
              + (1 / (3 : ℚ) ^ A) * hinge (m - t)
            = (1 / 27 : ℚ) * hinge (m - t) := by
          rw [← Finset.sum_mul, ← add_mul, htel_pow A hA]
        linarith
      have hge1 : hinge (m - t) ≤ hinge (2 * m - t) := hinge_mono (by linarith)
      have hge2 : hinge (2 * m - t) ≤ hinge (3 * m - t) := hinge_mono (by linarith)
      have hbr_nn : 0 ≤ s_br - max5 s := by linarith
      have hmax_nn : 0 ≤ max5 s - 1 / 27 := by linarith [hord.2.2.2.2.2.2.1]
      have ha1 : (s_br - max5 s) * hinge (m - t) ≤ (s_br - max5 s) * hinge (2 * m - t) :=
        mul_le_mul_of_nonneg_left hge1 hbr_nn
      have ha2 : (max5 s - 1 / 27) * hinge (m - t) ≤ (max5 s - 1 / 27) * hinge (3 * m - t) :=
        mul_le_mul_of_nonneg_left (le_trans hge1 hge2) hmax_nn
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul_le (div_nonneg zero_le_one (le_of_lt hMpos))
    have hL : (1 / mod9M3 s) * (s_br * hinge (m - t)) = (s_br / mod9M3 s) * hinge (m - t) := by ring
    have hR : (1 / mod9M3 s) * (mod9M3 s * branchPhiFin s s_br A m t) = branchPhiFin s s_br A m t := by
      field_simp [hMne]
    linarith
  have h3 : branchPhiFin s s_br A m 0
      = m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
             + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A))) := by
    have hC0 : ∀ B : ℕ, 3 ≤ B →
        branchPhiConst B m 0 = m * (1 / 18 - 1 / (2 * (3 : ℚ) ^ B)) := by
      intro B hB
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hB
      induction d with
      | zero =>
        unfold branchPhiConst
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero, sub_zero]
        rw [hinge_of_nonneg (by linarith), hinge_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hm)]
        norm_num; ring
      | succ d ih =>
        have hih := ih (by omega)
        unfold branchPhiConst at hih ⊢
        have hIco : Finset.Ico 3 (3 + (d + 1)) = insert (3 + d) (Finset.Ico 3 (3 + d)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : 3 + d ∉ Finset.Ico 3 (3 + d) := by simp
        rw [hIco, Finset.sum_insert hnot]
        have heq1 : 3 + (d + 1) = (3 + d) + 1 := by omega
        rw [heq1]
        have hnn1 : 0 ≤ (((3 + d + 1 : ℕ) : ℚ) * m) := mul_nonneg (Nat.cast_nonneg _) hm
        have hnn2 : 0 ≤ (((3 + d + 1 + 1 : ℕ) : ℚ) * m) := mul_nonneg (Nat.cast_nonneg _) hm
        simp only [sub_zero] at hih ⊢
        rw [hinge_of_nonneg hnn1] at hih ⊢
        rw [hinge_of_nonneg hnn2]
        have hpow : (3 : ℚ) ^ (3 + d + 1) = (3 : ℚ) ^ (3 + d) * 3 := pow_succ _ _
        have hcast : (((3 + d + 1 + 1 : ℕ) : ℚ)) = (((3 + d + 1 : ℕ) : ℚ)) + 1 := by push_cast; ring
        have h3ne : (3 : ℚ) ^ (3 + d) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [hpow, hcast]
        have halg : (1 / (3 : ℚ) ^ (3 + d) - 1 / ((3 : ℚ) ^ (3 + d) * 3)) * (((3 + d + 1 : ℕ) : ℚ) * m)
            + 1 / ((3 : ℚ) ^ (3 + d) * 3) * ((((3 + d + 1 : ℕ) : ℚ) + 1) * m)
            - 1 / (3 : ℚ) ^ (3 + d) * (((3 + d + 1 : ℕ) : ℚ) * m)
            = m * (1 / (2 * (3 : ℚ) ^ (3 + d)) - 1 / (2 * ((3 : ℚ) ^ (3 + d) * 3))) := by
          field_simp [h3ne]; ring
        linarith
    have hmul : mod9M3 s * branchPhiFin s s_br A m 0
        = mod9M3 s * (m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
             + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A)))) := by
      rw [h1 0, hC0 A hA]
      simp only [sub_zero]
      rw [hinge_of_nonneg (by linarith), hinge_of_nonneg (by linarith)]
      field_simp [hMne]; ring
    exact mul_left_cancel₀ hMne hmul
  exact ⟨h1 t, h2, h3⟩

private lemma primeBranchFactor_sum_one (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B) :
    ∑ b ∈ Finset.range (B + 1), primeBranchFactor p B v b = 1 - v := by
  have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hsum_pos : ∀ k : ℕ, 1 ≤ k →
      (∑ b ∈ Finset.Ico 1 k, headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1)))
        + headCap p / (p : ℚ) ^ k = headCap p / (p : ℚ) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      have hIco : Finset.Ico 1 (1 + (d + 1)) = insert (1 + d) (Finset.Ico 1 (1 + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : 1 + d ∉ Finset.Ico 1 (1 + d) := by simp
      rw [hIco, Finset.sum_insert hnot]
      have hih := ih (by omega)
      have heq : 1 + (d + 1) = (1 + d) + 1 := by omega
      rw [heq]
      have halg : headCap p * (1 / (p : ℚ) ^ (1 + d) - 1 / (p : ℚ) ^ (1 + d + 1))
          + headCap p / (p : ℚ) ^ (1 + d + 1) = headCap p / (p : ℚ) ^ (1 + d) := by ring
      linarith
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < B)]
  have h0 : primeBranchFactor p B v 0 = 1 - headCap p / (p : ℚ) - v := by
    simp [primeBranchFactor]
  have hB_term : primeBranchFactor p B v B = headCap p / (p : ℚ) ^ B := by
    unfold primeBranchFactor
    have hB0 : B ≠ 0 := by omega
    simp only [hB0, lt_irrefl, ↓reduceIte]
  have hmid : ∑ b ∈ Finset.Ico 1 B, primeBranchFactor p B v b
      = ∑ b ∈ Finset.Ico 1 B, headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1)) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hbB : b < B := (Finset.mem_Ico.mp hb).2
    have hb0 : b ≠ 0 := by omega
    unfold primeBranchFactor
    simp only [hb0, hbB, ↓reduceIte]
  rw [h0, hB_term, hmid]
  have hp_tel := hsum_pos B hB
  linarith

private lemma primeBranchFactor_moment_eq (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B) :
    ∑ b ∈ Finset.range (B + 1), ((b + 1 : ℕ) : ℚ) * primeBranchFactor p B v b
      = headCap p - v - headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ B) := by
  have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hp2_ne : (p : ℚ) - 2 ≠ 0 := by linarith
  have hpos_mom : ∀ k : ℕ, 1 ≤ k →
      (∑ b ∈ Finset.Ico 1 k, ((b + 1 : ℕ) : ℚ) * (headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))))
        + ((k + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ k)
      = headCap p * (1 / (p : ℚ) + 1 / ((p : ℚ) - 1) - 1 / (((p : ℚ) - 1) * (p : ℚ) ^ k)) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero =>
      simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]
      push_cast
      field_simp [hp_ne, hp1_ne]; ring
    | succ d ih =>
      have hih := ih (by omega)
      have hIco : Finset.Ico 1 (1 + (d + 1)) = insert (1 + d) (Finset.Ico 1 (1 + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : 1 + d ∉ Finset.Ico 1 (1 + d) := by simp
      rw [hIco, Finset.sum_insert hnot]
      have heq : 1 + (d + 1) = (1 + d) + 1 := by omega
      rw [heq]
      have hpow : (p : ℚ) ^ (1 + d + 1) = (p : ℚ) ^ (1 + d) * (p : ℚ) := pow_succ _ _
      have hcast : ((1 + d + 1 + 1 : ℕ) : ℚ) = ((1 + d + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
      have hpd_ne : (p : ℚ) ^ (1 + d) ≠ 0 := pow_ne_zero _ hp_ne
      rw [hpow, hcast]
      have halg : ((1 + d + 1 : ℕ) : ℚ) * (headCap p * (1 / (p : ℚ) ^ (1 + d) - 1 / ((p : ℚ) ^ (1 + d) * (p : ℚ))))
          + (((1 + d + 1 : ℕ) : ℚ) + 1) * (headCap p / ((p : ℚ) ^ (1 + d) * (p : ℚ)))
          - ((1 + d + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ (1 + d))
          = headCap p * (1 / (((p : ℚ) - 1) * (p : ℚ) ^ (1 + d))
              - 1 / (((p : ℚ) - 1) * ((p : ℚ) ^ (1 + d) * (p : ℚ)))) := by
        field_simp [hpd_ne, hp_ne, hp1_ne]; ring
      linarith
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < B)]
  have h0 : ((0 + 1 : ℕ) : ℚ) * primeBranchFactor p B v 0 = 1 - headCap p / (p : ℚ) - v := by
    simp [primeBranchFactor]
  have hB_term : ((B + 1 : ℕ) : ℚ) * primeBranchFactor p B v B
      = ((B + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ B) := by
    unfold primeBranchFactor
    have hB0 : B ≠ 0 := by omega
    simp only [hB0, lt_irrefl, ↓reduceIte]
  have hmid : ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * primeBranchFactor p B v b
      = ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * (headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Ico.mp hb).1
    have hbB : b < B := (Finset.mem_Ico.mp hb).2
    have hb0 : b ≠ 0 := by omega
    unfold primeBranchFactor
    simp only [hb0, hbB, ↓reduceIte]
  rw [h0, hB_term, hmid]
  have hm := hpos_mom B hB
  have hcap_id : 1 + headCap p / ((p : ℚ) - 1) = headCap p := by
    unfold headCap; field_simp [hp1_ne, hp2_ne]; ring
  have hlin : (1 - headCap p / (p : ℚ) - v)
      + headCap p * (1 / (p : ℚ) + 1 / ((p : ℚ) - 1) - 1 / (((p : ℚ) - 1) * (p : ℚ) ^ B))
      = headCap p - v - headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ B) := by
    have : headCap p * (1 / ((p : ℚ) - 1)) = headCap p / ((p : ℚ) - 1) := by ring
    have : headCap p * (1 / (p : ℚ)) = headCap p / (p : ℚ) := by ring
    have : headCap p * (1 / (((p : ℚ) - 1) * (p : ℚ) ^ B))
        = headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ B) := by ring
    linarith
  linarith

private lemma prod_diff_le_of_shift {k : ℕ} (x y eps : Fin k → ℚ)
    (hy0 : ∀ j, 0 ≤ y j - eps j) (hyx : ∀ j, y j ≤ x j) (heps : ∀ j, 0 ≤ eps j) :
    (∏ j : Fin k, (x j - eps j)) - (∏ j : Fin k, (y j - eps j))
      ≤ (∏ j : Fin k, x j) - (∏ j : Fin k, y j) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    set Px := ∏ j : Fin m, x j.castSucc
    set Py := ∏ j : Fin m, y j.castSucc
    set Pxe := ∏ j : Fin m, (x j.castSucc - eps j.castSucc)
    set Pye := ∏ j : Fin m, (y j.castSucc - eps j.castSucc)
    have hPye0 : 0 ≤ Pye := Finset.prod_nonneg (fun j _ => hy0 j.castSucc)
    have hPxe_le : Pxe ≤ Px :=
      prod_le_prod_nn Finset.univ _ _ (fun j _ => by linarith [hy0 j.castSucc, hyx j.castSucc])
        (fun j _ => by linarith [heps j.castSucc])
    have hPye_le : Pye ≤ Py :=
      prod_le_prod_nn Finset.univ _ _ (fun j _ => hy0 j.castSucc) (fun j _ => by linarith [heps j.castSucc])
    have hPye_le_Pxe : Pye ≤ Pxe :=
      prod_le_prod_nn Finset.univ _ _ (fun j _ => hy0 j.castSucc) (fun j _ => by linarith [hyx j.castSucc])
    have hih := ih (fun j => x j.castSucc) (fun j => y j.castSucc) (fun j => eps j.castSucc)
      (fun j => hy0 j.castSucc) (fun j => hyx j.castSucc) (fun j => heps j.castSucc)
    have hlast_nn : 0 ≤ y (Fin.last m) - eps (Fin.last m) := hy0 (Fin.last m)
    have hlast_le : y (Fin.last m) - eps (Fin.last m) ≤ y (Fin.last m) := by linarith [heps (Fin.last m)]
    have hdiff_nn : 0 ≤ x (Fin.last m) - y (Fin.last m) := by linarith [hyx (Fin.last m)]
    have hid1 : Pxe * (x (Fin.last m) - eps (Fin.last m)) - Pye * (y (Fin.last m) - eps (Fin.last m))
        = Pxe * (x (Fin.last m) - y (Fin.last m)) + (Pxe - Pye) * (y (Fin.last m) - eps (Fin.last m)) := by ring
    have hid2 : Px * x (Fin.last m) - Py * y (Fin.last m)
        = Px * (x (Fin.last m) - y (Fin.last m)) + (Px - Py) * y (Fin.last m) := by ring
    rw [hid1, hid2]
    have ht1 : Pxe * (x (Fin.last m) - y (Fin.last m)) ≤ Px * (x (Fin.last m) - y (Fin.last m)) :=
      mul_le_mul_of_nonneg_right hPxe_le hdiff_nn
    have ht2 : (Pxe - Pye) * (y (Fin.last m) - eps (Fin.last m)) ≤ (Px - Py) * y (Fin.last m) := by
      calc (Pxe - Pye) * (y (Fin.last m) - eps (Fin.last m))
          ≤ (Px - Py) * (y (Fin.last m) - eps (Fin.last m)) :=
            mul_le_mul_of_nonneg_right hih hlast_nn
        _ ≤ (Px - Py) * y (Fin.last m) :=
            mul_le_mul_of_nonneg_left hlast_le (by linarith)
    linarith

private lemma primeBranchFactor_nonneg {p B : ℕ} {v : ℚ} {b : ℕ}
    (hp : 5 ≤ p) (hv : headCap p / (p : ℚ) < 1 - v) :
    0 ≤ primeBranchFactor p B v b := by
  have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hcp_nn : 0 ≤ headCap p := by
    unfold headCap
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have : (0 : ℚ) < (p : ℚ) - 2 := by linarith
    positivity
  unfold primeBranchFactor
  split_ifs with h0 hlt heq
  · linarith
  · have hpow_pos : (0 : ℚ) < (p : ℚ) ^ b := by positivity
    have hle : 1 / (p : ℚ) ^ (b + 1) ≤ 1 / (p : ℚ) ^ b := by
      rw [pow_succ]
      exact one_div_le_one_div_of_le hpow_pos (by nlinarith)
    exact mul_nonneg hcp_nn (by linarith)
  · positivity
  · exact le_refl 0

private lemma primeBranchFactor_antitone_v {p B : ℕ} {v₁ v₂ : ℚ} {b : ℕ} (h : v₁ ≤ v₂) :
    primeBranchFactor p B v₂ b ≤ primeBranchFactor p B v₁ b := by
  unfold primeBranchFactor
  split_ifs <;> linarith

private lemma infinite_geom_weighted_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) * r ^ n)) (r / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  simpa using h

private lemma infinite_E1_prime (p : ℕ) (v : ℝ) (hp : 5 ≤ p) :
    (1 - ((headCap p : ℚ) : ℝ) / (p : ℝ) - v)
      + ∑' b : ℕ, (((b + 2 : ℕ) : ℝ) * (((headCap p : ℚ) : ℝ) * (1 / (p : ℝ) ^ (b + 1) - 1 / (p : ℝ) ^ (b + 2))))
      = ((headCap p : ℚ) : ℝ) - v := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
  set r : ℝ := (p : ℝ)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hs0 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs1 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    infinite_geom_weighted_sum hr0 hr1
  set cpR : ℝ := ((headCap p : ℚ) : ℝ)
  have hcp_eq : cpR = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    dsimp only [cpR, headCap]; push_cast; rfl
  set c : ℝ := cpR * ((p : ℝ) - 1) / (p : ℝ) ^ 2
  have hfn : (fun b : ℕ => ((b + 2 : ℕ) : ℝ) * (cpR * (1 / (p : ℝ) ^ (b + 1) - 1 / (p : ℝ) ^ (b + 2))))
      = (fun b : ℕ => c * ((b : ℝ) * r ^ b) + (2 * c) * r ^ b) := by
    ext b
    dsimp only [c, r]
    push_cast
    rw [pow_succ, pow_succ, inv_pow]
    field_simp [hp_ne]
    ring
  rw [hfn]
  have hsum := (hs1.mul_left c).add (hs0.mul_left (2 * c))
  rw [hsum.tsum_eq]
  have h1mr : 1 - r = ((p : ℝ) - 1) / (p : ℝ) := by dsimp only [r]; field_simp [hp_ne]
  rw [h1mr]
  dsimp only [c, r]
  rw [hcp_eq]
  field_simp [hp_ne, hp1_ne, hp2_ne]
  ring

private lemma infinite_E1_mod3 (s : Fin 5 → ℚ) (s_br : ℚ) (_hs : Mod9CellWeights s) (_hbr : max5 s ≤ s_br) :
    let M3 : ℝ := (mod9M3 s : ℝ)
    let q_br : ℝ := (s_br : ℝ) / M3
    let q_max : ℝ := (max5 s : ℝ) / M3
    let c3 : ℝ := 1 / M3
    2 * (q_br - q_max) + 3 * (q_max - c3 / 27)
      + ∑' n : ℕ, (((n + 4 : ℕ) : ℝ) * (c3 / (3 : ℝ) ^ (n + 3) - c3 / (3 : ℝ) ^ (n + 4)))
      = 2 * q_br + q_max + c3 / 18 := by
  intro M3 q_br q_max c3
  set r : ℝ := (3 : ℝ)⁻¹
  have hr0 : 0 ≤ r := by norm_num
  have hr1 : r < 1 := by norm_num
  have hs0 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs1 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    infinite_geom_weighted_sum hr0 hr1
  set c : ℝ := 2 * c3 / 81
  have hfn : (fun n : ℕ => ((n + 4 : ℕ) : ℝ) * (c3 / (3 : ℝ) ^ (n + 3) - c3 / (3 : ℝ) ^ (n + 4)))
      = (fun n : ℕ => c * ((n : ℝ) * r ^ n) + (4 * c) * r ^ n) := by
    ext n
    dsimp only [c, r]
    push_cast
    rw [pow_add, pow_add, inv_pow]
    have h3ne : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h3ne]
    ring
  rw [hfn]
  have hsum := (hs1.mul_left c).add (hs0.mul_left (4 * c))
  rw [hsum.tsum_eq]
  dsimp only [c, r]
  ring

private lemma simplex3_max (g : ℚ × ℚ → ℚ) (S : ℚ) (hS : 0 ≤ S)
    (hconv : ∀ p₁ p₂ lam, 0 ≤ lam → lam ≤ 1 →
      0 ≤ p₁.1 → 0 ≤ p₁.2 → p₁.1 + p₁.2 ≤ S →
      0 ≤ p₂.1 → 0 ≤ p₂.2 → p₂.1 + p₂.2 ≤ S →
      g ((1 - lam) * p₁.1 + lam * p₂.1, (1 - lam) * p₁.2 + lam * p₂.2)
        ≤ (1 - lam) * g p₁ + lam * g p₂)
    (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ S) :
    g (x, y) ≤ max (g (0, 0)) (max (g (S, 0)) (g (0, S))) := by
  by_cases h0 : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    exact le_max_left _ _
  · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hS_pos : 0 < S := lt_of_lt_of_le hxy_pos hxy
    let t : ℚ := (x + y) / S
    let u : ℚ := y / (x + y)
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hxy_pos) (le_of_lt hS_pos)
    have ht1 : t ≤ 1 := (div_le_one hS_pos).mpr hxy
    have hu0 : 0 ≤ u := div_nonneg hy (le_of_lt hxy_pos)
    have hu1 : u ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
    let q : ℚ × ℚ := ((1 - u) * S, u * S)
    have hq_eq : q = ((1 - u) * S + u * 0, (1 - u) * 0 + u * S) := by dsimp only [q]; ring_nf
    have hq_le : g q ≤ (1 - u) * g (S, 0) + u * g (0, S) := by
      rw [hq_eq]
      exact hconv (S, 0) (0, S) u hu0 hu1 hS (le_refl 0) (by linarith)
        (le_refl 0) hS (by linarith)
    have hq_max : g q ≤ max (g (S, 0)) (g (0, S)) := by
      calc g q ≤ (1 - u) * g (S, 0) + u * g (0, S) := hq_le
        _ ≤ (1 - u) * max (g (S, 0)) (g (0, S)) + u * max (g (S, 0)) (g (0, S)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hu0)
        _ = max (g (S, 0)) (g (0, S)) := by ring
    have hxy_eq : (x, y) = ((1 - t) * 0 + t * q.1, (1 - t) * 0 + t * q.2) := by
      ext <;> dsimp only [q, t, u] <;> field_simp [ne_of_gt hS_pos, ne_of_gt hxy_pos] <;> ring
    have hq1_nn : 0 ≤ q.1 := mul_nonneg (by linarith) hS
    have hq2_nn : 0 ≤ q.2 := mul_nonneg hu0 hS
    have hq_sum : q.1 + q.2 ≤ S := by dsimp only [q]; linarith
    have hmain : g (x, y) ≤ (1 - t) * g (0, 0) + t * g q := by
      rw [hxy_eq]
      exact hconv (0, 0) q t ht0 ht1 (le_refl 0) (le_refl 0) (by linarith) hq1_nn hq2_nn hq_sum
    calc g (x, y) ≤ (1 - t) * g (0, 0) + t * g q := hmain
      _ ≤ (1 - t) * max (g (0, 0)) (max (g (S, 0)) (g (0, S)))
          + t * max (g (0, 0)) (max (g (S, 0)) (g (0, S))) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_trans hq_max (le_max_right _ _)) ht0)
      _ = max (g (0, 0)) (max (g (S, 0)) (g (0, S))) := by ring

private theorem branch_livebox_proof : BranchLiveBoxProp := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩⟩
  · -- (2a) Disjointness and conditional cap <= 2/5
    intro p vR vB hp hvR hvB hsum
    exact prime_disjoint_and_cap hp hvR hvB hsum
  · -- (2b.1) Branch-split hinge superadditivity
    exact branch_hinge_superadd
  · -- (2b.2) Exact 2-branch FREE-partition interval bound
    intro K q_small q_big m t mR mB rR rB r G hq0 hq_le hm hm_bd hr_bd hcov
    exact branch_two_interval_bound q_small q_big m t mR mB rR rB r G hq0 hq_le hm hm_bd hr_bd hcov
  · -- (2c.1) Case-2 Mod-9 strict ordering
    intro s hs; exact mod9_strict_ordering hs
  · -- (2c.2) Exact M3-scaled Phi_A identity & properties
    intro s s_br A m t hs hbr hA hm
    exact branchPhiFin_props hs hbr hA hm
  · -- (2c.3) Weight nonnegativity/dominance, exact total mass M_br, and exact E1 upper bound
    intro k P A B s vR vB hs hA hB hP hv
    dsimp only
    have hord := mod9_strict_ordering hs
    have hdisj : ∀ j, headCap (P j) / (P j : ℚ) < 1 - max (vR j) (vB j) :=
      fun j => (prime_disjoint_and_cap (hP j) (hv j).1 (hv j).2.1 (hv j).2.2).2.1
    have hdisjR : ∀ j, headCap (P j) / (P j : ℚ) < 1 - vR j :=
      fun j => lt_of_lt_of_le (hdisj j) (by linarith [le_max_left (vR j) (vB j)])
    have hdisjB : ∀ j, headCap (P j) / (P j : ℚ) < 1 - vB j :=
      fun j => lt_of_lt_of_le (hdisj j) (by linarith [le_max_right (vR j) (vB j)])
    have hw_props : ∀ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (B + 1)),
        0 ≤ prodBranchWeight P B (fun j => max (vR j) (vB j)) b ∧
        prodBranchWeight P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight P B vB b ∧
        prodBranchWeight P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight P B vR b := by
      intro b _
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.prod_nonneg (fun j _ => primeBranchFactor_nonneg (hP j) (hdisj j))
      · exact prod_le_prod_nn Finset.univ _ _ (fun j _ => primeBranchFactor_nonneg (hP j) (hdisj j))
          (fun j _ => primeBranchFactor_antitone_v (le_max_right _ _))
      · exact prod_le_prod_nn Finset.univ _ _ (fun j _ => primeBranchFactor_nonneg (hP j) (hdisj j))
          (fun j _ => primeBranchFactor_antitone_v (le_max_left _ _))
    have hprod_sum_wt : ∀ (v : Fin k → ℚ),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (B + 1)), prodBranchWeight P B v b
        = ∏ j : Fin k, (1 - v j) := by
      intro v
      unfold prodBranchWeight
      rw [← Finset.prod_univ_sum]
      refine Finset.prod_congr rfl (fun j _ => primeBranchFactor_sum_one (P j) B (v j) (hP j) hB)
    have htot_mass :
        ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (B + 1)),
          (prodBranchWeight P B vR b * mod9QR s
           + (prodBranchWeight P B vB b - prodBranchWeight P B (fun j => max (vR j) (vB j)) b) * mod9QB s
           + prodBranchWeight P B (fun j => max (vR j) (vB j)) b * mod9QB s)
        = branchTotalMass s vR vB := by
      have hsimp : ∀ b : Fin k → ℕ,
          prodBranchWeight P B vR b * mod9QR s
            + (prodBranchWeight P B vB b - prodBranchWeight P B (fun j => max (vR j) (vB j)) b) * mod9QB s
            + prodBranchWeight P B (fun j => max (vR j) (vB j)) b * mod9QB s
          = prodBranchWeight P B vR b * mod9QR s + prodBranchWeight P B vB b * mod9QB s := fun _ => by ring
      simp_rw [hsimp]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          hprod_sum_wt vR, hprod_sum_wt vB]
      unfold branchTotalMass; ring
    have hE1_le :
        ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (B + 1)),
          branchTerm P A B s vR vB b 0
        ≤ branchExactE1 P s vR vB := by
      let fR : ℚ := 2 * mod9QR s + max5 s / mod9M3 s + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A))
      let fB : ℚ := 2 * mod9QB s + max5 s / mod9M3 s + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A))
      let fR_ex : ℚ := 2 * mod9QR s + max5 s / mod9M3 s + (1 / mod9M3 s) / 18
      let fB_ex : ℚ := 2 * mod9QB s + max5 s / mod9M3 s + (1 / mod9M3 s) / 18
      have hMpos : 0 < mod9M3 s := by linarith [hs.2.1]
      have hfR_le : fR ≤ fR_ex := by
        dsimp only [fR, fR_ex]
        have : (0 : ℚ) ≤ (1 / mod9M3 s) * (1 / (2 * (3 : ℚ) ^ A)) := by positivity
        linarith
      have hfB_le : fB ≤ fB_ex := by
        dsimp only [fB, fB_ex]
        have : (0 : ℚ) ≤ (1 / mod9M3 s) * (1 / (2 * (3 : ℚ) ^ A)) := by positivity
        linarith
      have hqB_nn : 0 ≤ mod9QB s := div_nonneg (by linarith [hord.2.2.1]) (le_of_lt hMpos)
      have hqR_nn : 0 ≤ mod9QR s := div_nonneg (by linarith [hord.1]) (le_of_lt hMpos)
      have hqmax_nn : 0 ≤ max5 s / mod9M3 s := div_nonneg (by linarith [hord.2.2.2.2.1]) (le_of_lt hMpos)
      have htail3_nn : (0 : ℚ) ≤ 1 / 18 - 1 / (2 * (3 : ℚ) ^ A) := by
        have h3A : (27 : ℚ) ≤ (3 : ℚ) ^ A := by
          calc (27 : ℚ) = (3 : ℚ) ^ 3 := by norm_num
            _ ≤ (3 : ℚ) ^ A := by exact_mod_cast Nat.pow_le_pow_right (by decide) hA
        have : 1 / (2 * (3 : ℚ) ^ A) ≤ 1 / 54 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hfR_nn : 0 ≤ fR := by
        dsimp only [fR]; linarith [mul_nonneg (div_nonneg zero_le_one (le_of_lt hMpos)) htail3_nn]
      have hfB_ge_qB : mod9QB s ≤ fB := by
        dsimp only [fB]; linarith [mul_nonneg (div_nonneg zero_le_one (le_of_lt hMpos)) htail3_nn]
      have hterm0 : ∀ b : Fin k → ℕ,
          branchTerm P A B s vR vB b 0
          = fR * ((∏ j : Fin k, ((b j + 1 : ℕ) : ℚ)) * prodBranchWeight P B vR b)
            + (fB - mod9QB s) * ((∏ j : Fin k, ((b j + 1 : ℕ) : ℚ)) * prodBranchWeight P B vB b
                - (∏ j : Fin k, ((b j + 1 : ℕ) : ℚ)) * prodBranchWeight P B (fun j => max (vR j) (vB j)) b)
            + mod9QB s * ((∏ j : Fin k, ((b j + 1 : ℕ) : ℚ)) * prodBranchWeight P B vB b) := by
        intro b
        unfold branchTerm
        dsimp only
        have hm0 : 0 ≤ ∏ j : Fin k, ((b j + 1 : ℕ) : ℚ) := Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _)
        have hphiR := (branchPhiFin_props (t := 0) hs (le_trans (le_of_lt hord.2.2.2.2.2.2.2.1) (le_of_lt hord.2.2.2.2.2.2.2.2.1)) hA hm0).2.2
        have hphiB := (branchPhiFin_props (t := 0) hs (le_of_lt hord.2.2.2.2.2.2.2.1) hA hm0).2.2
        rw [hphiR, hphiB, sub_zero, hinge_of_nonneg hm0]
        change _ = fR * _ + (fB - mod9QB s) * _ + mod9QB s * _
        dsimp only [fR, fB, mod9QR, mod9QB]
        ring
      have hprod_mom : ∀ (v : Fin k → ℚ),
          ∑ b ∈ Fintype.piFinset (fun _ : Fin k => Finset.range (B + 1)),
            (∏ j : Fin k, ((b j + 1 : ℕ) : ℚ)) * prodBranchWeight P B v b
          = ∏ j : Fin k, (headCap (P j) - v j - headCap (P j) / (((P j : ℚ) - 1) * (P j : ℚ) ^ B)) := by
        intro v
        let F : Fin k → ℕ → ℚ := fun j b => ((b + 1 : ℕ) : ℚ) * primeBranchFactor (P j) B (v j) b
        have hcombine : ∀ b : Fin k → ℕ,
            (∏ j : Fin k, ((b j + 1 : ℕ) : ℚ)) * prodBranchWeight P B v b
            = ∏ j : Fin k, F j (b j) := by
          intro b; unfold prodBranchWeight; dsimp only [F]; rw [← Finset.prod_mul_distrib]
        simp_rw [hcombine]
        rw [← Finset.prod_univ_sum]
        refine Finset.prod_congr rfl (fun j _ => primeBranchFactor_moment_eq (P j) B (v j) (hP j) hB)
      simp_rw [hterm0]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_sub_distrib,
          hprod_mom vR, hprod_mom vB, hprod_mom (fun j => max (vR j) (vB j))]
      let eps : Fin k → ℚ := fun j => headCap (P j) / (((P j : ℚ) - 1) * (P j : ℚ) ^ B)
      have heps_nn : ∀ j, 0 ≤ eps j := by
        intro j; dsimp only [eps, headCap]
        have hpq : (5 : ℚ) ≤ (P j : ℚ) := by exact_mod_cast hP j
        have : (0 : ℚ) < (P j : ℚ) - 1 := by linarith
        have : (0 : ℚ) < (P j : ℚ) - 2 := by linarith
        positivity
      have hmom_nn : ∀ (v : Fin k → ℚ), (∀ j, headCap (P j) / (P j : ℚ) < 1 - v j) →
          ∀ j, 0 ≤ headCap (P j) - v j - eps j := by
        intro v hdv j
        rw [← primeBranchFactor_moment_eq (P j) B (v j) (hP j) hB]
        exact Finset.sum_nonneg (fun b _ =>
          mul_nonneg (Nat.cast_nonneg _) (primeBranchFactor_nonneg (hP j) (hdv j)))
      have hER_le : ∏ j : Fin k, (headCap (P j) - vR j - eps j) ≤ ∏ j : Fin k, (headCap (P j) - vR j) :=
        prod_le_prod_nn Finset.univ _ _ (fun j _ => hmom_nn vR hdisjR j) (fun j _ => by linarith [heps_nn j])
      have hEB_le : ∏ j : Fin k, (headCap (P j) - vB j - eps j) ≤ ∏ j : Fin k, (headCap (P j) - vB j) :=
        prod_le_prod_nn Finset.univ _ _ (fun j _ => hmom_nn vB hdisjB j) (fun j _ => by linarith [heps_nn j])
      have hdiff_le :
          (∏ j : Fin k, (headCap (P j) - vB j - eps j))
          - (∏ j : Fin k, (headCap (P j) - max (vR j) (vB j) - eps j))
          ≤ (∏ j : Fin k, (headCap (P j) - vB j))
            - (∏ j : Fin k, (headCap (P j) - max (vR j) (vB j))) :=
        prod_diff_le_of_shift (fun j => headCap (P j) - vB j) (fun j => headCap (P j) - max (vR j) (vB j))
          eps (fun j => hmom_nn (fun l => max (vR l) (vB l)) hdisj j)
          (fun j => by linarith [le_max_right (vR j) (vB j)]) heps_nn
      have hdiff_nn : 0 ≤ (∏ j : Fin k, (headCap (P j) - vB j)) - (∏ j : Fin k, (headCap (P j) - max (vR j) (vB j))) := by
        have hnn_rb : ∀ j, 0 ≤ headCap (P j) - max (vR j) (vB j) :=
          fun j => by linarith [hmom_nn (fun l => max (vR l) (vB l)) hdisj j, heps_nn j]
        have hle := prod_le_prod_nn Finset.univ
          (fun j => headCap (P j) - max (vR j) (vB j)) (fun j => headCap (P j) - vB j)
          (fun j _ => hnn_rb j) (fun j _ => by linarith [le_max_right (vR j) (vB j)])
        linarith
      have hPR_nn : 0 ≤ ∏ j : Fin k, (headCap (P j) - vR j) :=
        Finset.prod_nonneg (fun j _ => by linarith [hmom_nn vR hdisjR j, heps_nn j])
      have h1 : fR * (∏ j : Fin k, (headCap (P j) - vR j - eps j))
          ≤ fR_ex * (∏ j : Fin k, (headCap (P j) - vR j)) :=
        le_trans (mul_le_mul_of_nonneg_left hER_le hfR_nn) (mul_le_mul_of_nonneg_right hfR_le hPR_nn)
      have h2 : (fB - mod9QB s) * ((∏ j : Fin k, (headCap (P j) - vB j - eps j))
            - (∏ j : Fin k, (headCap (P j) - max (vR j) (vB j) - eps j)))
          ≤ (fB_ex - mod9QB s) * ((∏ j : Fin k, (headCap (P j) - vB j))
            - (∏ j : Fin k, (headCap (P j) - max (vR j) (vB j)))) :=
        le_trans (mul_le_mul_of_nonneg_left hdiff_le (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) hdiff_nn)
      have h3 : mod9QB s * (∏ j : Fin k, (headCap (P j) - vB j - eps j))
          ≤ mod9QB s * (∏ j : Fin k, (headCap (P j) - vB j)) :=
        mul_le_mul_of_nonneg_left hEB_le hqB_nn
      have hE1_eq : branchExactE1 P s vR vB
          = fR_ex * (∏ j : Fin k, (headCap (P j) - vR j))
            + (fB_ex - mod9QB s) * ((∏ j : Fin k, (headCap (P j) - vB j))
                - (∏ j : Fin k, (headCap (P j) - max (vR j) (vB j))))
            + mod9QB s * (∏ j : Fin k, (headCap (P j) - vB j)) := by
        unfold branchExactE1; dsimp only [fR_ex, fB_ex]; ring
      rw [hE1_eq]
      linarith
    exact ⟨hw_props, htot_mass, hE1_le⟩
  · -- (2c.4) Exact infinite real first moment for prime p >= 5
    exact infinite_E1_prime
  · -- (2c.5) Exact infinite real first moment for mod-3 branch
    exact infinite_E1_mod3
  · -- (2d.1) Coordinate-wise convexity of branchTerm and exact affinity of -M_br * J_base
    intro k P A B s vR vB b t J_base j₀ hs hA _ hP hv _
    have hord := mod9_strict_ordering hs
    have hdisj : ∀ j, headCap (P j) / (P j : ℚ) < 1 - max (vR j) (vB j) :=
      fun j => (prime_disjoint_and_cap (hP j) (hv j).1 (hv j).2.1 (hv j).2.2).2.1
    refine ⟨?_, ?_⟩
    · intro uR uB lam hlam0 hlam1 hu
      set xR := (1 - lam) * uR 0 + lam * uR 1
      set xB := (1 - lam) * uB 0 + lam * uB 1
      have hsplit_wt : ∀ (v : Fin k → ℚ) (x : ℚ),
          prodBranchWeight P B (Function.update v j₀ x) b
          = primeBranchFactor (P j₀) B x (b j₀)
            * (∏ j ∈ Finset.univ.erase j₀, primeBranchFactor (P j) B (v j) (b j)) := by
        intro v x
        unfold prodBranchWeight
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl (fun j hj => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hupd_max : ∀ (a c : ℚ),
          (fun j => max (Function.update vR j₀ a j) (Function.update vB j₀ c j))
          = Function.update (fun j => max (vR j) (vB j)) j₀ (max a c) := by
        intro a c; ext j
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      let pR_rest := ∏ j ∈ Finset.univ.erase j₀, primeBranchFactor (P j) B (vR j) (b j)
      let pB_rest := ∏ j ∈ Finset.univ.erase j₀, primeBranchFactor (P j) B (vB j) (b j)
      let pRB_rest := ∏ j ∈ Finset.univ.erase j₀, primeBranchFactor (P j) B (max (vR j) (vB j)) (b j)
      let m : ℚ := ∏ j : Fin k, (((b j + 1 : ℕ) : ℚ))
      have hm0 : 0 ≤ m := Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _)
      let PhiR := branchPhiFin s (mod9SR s) A m t
      let PhiB := branchPhiFin s (mod9SB s) A m t
      let gapB := PhiB - mod9QB s * hinge (m - t)
      have hgapB_nn : 0 ≤ gapB := by
        dsimp only [gapB, PhiB, mod9QB]
        have h := (branchPhiFin_props (t := t) hs (le_of_lt hord.2.2.2.2.2.2.2.1) hA hm0).2.1
        linarith
      have hpRB_nn : 0 ≤ pRB_rest :=
        Finset.prod_nonneg (fun j _ => primeBranchFactor_nonneg (hP j) (hdisj j))
      have hrew : ∀ (a c : ℚ),
          branchTerm P A B s (Function.update vR j₀ a) (Function.update vB j₀ c) b t
          = primeBranchFactor (P j₀) B a (b j₀) * (pR_rest * PhiR)
            + primeBranchFactor (P j₀) B c (b j₀) * (pB_rest * PhiB)
            - primeBranchFactor (P j₀) B (max a c) (b j₀) * (pRB_rest * gapB) := by
        intro a c
        unfold branchTerm
        rw [hupd_max a c, hsplit_wt vR a, hsplit_wt vB c, hsplit_wt (fun j => max (vR j) (vB j)) (max a c)]
        dsimp only [pR_rest, pB_rest, pRB_rest, m, PhiR, PhiB, gapB]
        ring
      rw [hrew xR xB, hrew (uR 0) (uB 0), hrew (uR 1) (uB 1)]
      by_cases hb0 : b j₀ = 0
      · have hfac : ∀ z : ℚ, primeBranchFactor (P j₀) B z (b j₀) = 1 - headCap (P j₀) / (P j₀ : ℚ) - z := by
          intro z; unfold primeBranchFactor; simp only [hb0, ↓reduceIte]
        simp_rw [hfac]
        have hmax_conv : max xR xB ≤ (1 - lam) * max (uR 0) (uB 0) + lam * max (uR 1) (uB 1) := by
          refine max_le ?_ ?_
          · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hlam0)
          · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hlam0)
        have hmul_max := mul_le_mul_of_nonneg_right hmax_conv (mul_nonneg hpRB_nn hgapB_nn)
        dsimp only [xR, xB] at hmul_max ⊢
        linarith
      · have hconst : ∀ z₁ z₂ : ℚ, primeBranchFactor (P j₀) B z₁ (b j₀) = primeBranchFactor (P j₀) B z₂ (b j₀) := by
          intro z₁ z₂; unfold primeBranchFactor; simp only [hb0, ↓reduceIte]
        rw [hconst xR 0, hconst xB 0, hconst (max xR xB) 0,
            hconst (uR 0) 0, hconst (uB 0) 0, hconst (max (uR 0) (uB 0)) 0,
            hconst (uR 1) 0, hconst (uB 1) 0, hconst (max (uR 1) (uB 1)) 0]
        ring_nf; exact le_refl _
    · intro uR uB lam
      have hprod_upd : ∀ (v : Fin k → ℚ) (x : ℚ),
          ∏ j : Fin k, (1 - Function.update v j₀ x j)
          = (1 - x) * (∏ j ∈ Finset.univ.erase j₀, (1 - v j)) := by
        intro v x
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl (fun j hj => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      unfold branchTotalMass
      simp_rw [hprod_upd]
      ring
  · -- (2d.2) 3-corner simplex maximum theorem
    exact simplex3_max
  · -- (2d.3) Quasiconvexity in s on Mod9CellWeights -> attained at sVert6
    intro k P A B vR vB b t J_base K_bd hA _ hP hv _ hverts s hs
    have hdisj : ∀ j, headCap (P j) / (P j : ℚ) < 1 - max (vR j) (vB j) :=
      fun j => (prime_disjoint_and_cap (hP j) (hv j).1 (hv j).2.1 (hv j).2.2).2.1
    have hdisjR : ∀ j, headCap (P j) / (P j : ℚ) < 1 - vR j :=
      fun j => lt_of_lt_of_le (hdisj j) (by linarith [le_max_left (vR j) (vB j)])
    let m : ℚ := ∏ j : Fin k, (((b j + 1 : ℕ) : ℚ))
    have hm0 : 0 ≤ m := Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _)
    let wR := prodBranchWeight P B vR b
    let wB := prodBranchWeight P B vB b
    let wRB := prodBranchWeight P B (fun j => max (vR j) (vB j)) b
    have hwR_nn : 0 ≤ wR := Finset.prod_nonneg (fun j _ => primeBranchFactor_nonneg (hP j) (hdisjR j))
    have hwRB_le_wB : wRB ≤ wB :=
      prod_le_prod_nn Finset.univ _ _ (fun j _ => primeBranchFactor_nonneg (hP j) (hdisj j))
        (fun j _ => primeBranchFactor_antitone_v (le_max_right _ _))
    let PR := ∏ j : Fin k, (1 - vR j)
    let PB := ∏ j : Fin k, (1 - vB j)
    let numS (x : Fin 5 → ℚ) : ℚ :=
      wR * (hinge (2 * m - t) * mod9SR x + branchPhiConst A m t)
      + (wB - wRB) * (hinge (2 * m - t) * mod9SB x + branchPhiConst A m t)
      + (wR + (wB - wRB)) * (hinge (3 * m - t) - hinge (2 * m - t)) * max5 x
      + wRB * mod9SB x * hinge (m - t)
      - (mod9SR x * PR + mod9SB x * PB) * J_base
      - K_bd * mod9M3 x
    have hiff : ∀ (x : Fin 5 → ℚ), Mod9CellWeights x →
        (branchTerm P A B x vR vB b t - branchTotalMass x vR vB * J_base ≤ K_bd ↔ numS x ≤ 0) := by
      intro x hx
      have hMx_pos : 0 < mod9M3 x := by linarith [hx.2.1]
      have hMx_ne : mod9M3 x ≠ 0 := ne_of_gt hMx_pos
      have hordx := mod9_strict_ordering hx
      have hphiR := (branchPhiFin_props (t := t) hx (le_trans (le_of_lt hordx.2.2.2.2.2.2.2.1) (le_of_lt hordx.2.2.2.2.2.2.2.2.1)) hA hm0).1
      have hphiB := (branchPhiFin_props (t := t) hx (le_of_lt hordx.2.2.2.2.2.2.2.1) hA hm0).1
      have hmul_eq : mod9M3 x * (branchTerm P A B x vR vB b t - branchTotalMass x vR vB * J_base - K_bd)
          = numS x := by
        unfold branchTerm branchTotalMass mod9QR mod9QB
        change mod9M3 x * (wR * branchPhiFin x (mod9SR x) A m t
            + (wB - wRB) * branchPhiFin x (mod9SB x) A m t
            + wRB * (mod9SB x / mod9M3 x) * hinge (m - t)
            - (mod9SR x / mod9M3 x * PR + mod9SB x / mod9M3 x * PB) * J_base
            - K_bd) = numS x
        have h1 : mod9M3 x * (wR * branchPhiFin x (mod9SR x) A m t)
            = wR * (mod9M3 x * branchPhiFin x (mod9SR x) A m t) := by ring
        have h2 : mod9M3 x * ((wB - wRB) * branchPhiFin x (mod9SB x) A m t)
            = (wB - wRB) * (mod9M3 x * branchPhiFin x (mod9SB x) A m t) := by ring
        have h3 : mod9M3 x * (wRB * (mod9SB x / mod9M3 x) * hinge (m - t))
            = wRB * mod9SB x * hinge (m - t) := by field_simp [hMx_ne]
        have h4 : mod9M3 x * ((mod9SR x / mod9M3 x * PR + mod9SB x / mod9M3 x * PB) * J_base)
            = (mod9SR x * PR + mod9SB x * PB) * J_base := by field_simp [hMx_ne]
        calc mod9M3 x * _
            = mod9M3 x * (wR * branchPhiFin x (mod9SR x) A m t)
              + mod9M3 x * ((wB - wRB) * branchPhiFin x (mod9SB x) A m t)
              + mod9M3 x * (wRB * (mod9SB x / mod9M3 x) * hinge (m - t))
              - mod9M3 x * ((mod9SR x / mod9M3 x * PR + mod9SB x / mod9M3 x * PB) * J_base)
              - K_bd * mod9M3 x := by ring
          _ = _ := by rw [h1, h2, h3, h4, hphiR, hphiB]; dsimp only [numS]; ring
      constructor
      · intro h
        rw [← hmul_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hMx_pos) (by linarith)
      · intro h
        rw [← hmul_eq] at h
        have hle0 : branchTerm P A B x vR vB b t - branchTotalMass x vR vB * J_base - K_bd ≤ 0 := by
          by_contra hgt
          push Not at hgt
          linarith [mul_pos hMx_pos hgt]
        linarith
    rw [hiff s hs]
    have hcoeff_nn : 0 ≤ (wR + (wB - wRB)) * (hinge (3 * m - t) - hinge (2 * m - t)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (hinge_mono (by linarith)))
    have hconv_num : IsConvexQ numS := by
      have hrew : numS = fun x : Fin 5 → ℚ =>
          (wR + (wB - wRB)) * (hinge (3 * m - t) - hinge (2 * m - t)) * max5 x
          + (wR * (hinge (2 * m - t) * mod9SR x + branchPhiConst A m t)
             + (wB - wRB) * (hinge (2 * m - t) * mod9SB x + branchPhiConst A m t)
             + wRB * mod9SB x * hinge (m - t)
             - (mod9SR x * PR + mod9SB x * PB) * J_base
             - K_bd * mod9M3 x) := by
        ext x; dsimp only [numS]; ring
      rw [hrew]
      refine isConvexQ_add
        (isConvexQ_mul_nonneg hcoeff_nn (isConvexQ_max5 (fun i x => x i) (fun i => isConvexQ_eval i)))
        (isConvexQ_affine _ (fun x y lam => by
          unfold mod9SR mod9SB mod9M3
          simp only [Fin.sum_univ_five]
          ring))
    exact convex_le_on_sSimplex hconv_num (fun sk => (hiff (sVert6 sk) (sVert6_valid sk)).mp (hverts sk)) hs
  · -- (2d.4a) Coupled Iso-Cap inclusion G ⊆ Gbr
    intro α _ ν G Gbr _ _ y K X hsub hX
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Gbr) G
      (fun x => ν.pmf x * hinge (y + X x - 1 - K))
    have hGG : (Finset.univ.filter Gbr).filter G = Finset.univ.filter G := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
    rw [hGG] at hsplit
    have hprob_split := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Gbr) G ν.pmf
    rw [hGG] at hprob_split
    have hprob_diff : ∑ x ∈ (Finset.univ.filter Gbr).filter (fun x => ¬ G x), ν.pmf x
        = ν.prob Gbr - ν.prob G := by
      have h1 : ∑ x ∈ Finset.univ.filter Gbr, ν.pmf x = ν.prob Gbr := rfl
      have h2 : ∑ x ∈ Finset.univ.filter G, ν.pmf x = ν.prob G := rfl
      linarith
    have hdiff_ge :
        (ν.prob Gbr - ν.prob G) * hinge (y - 1 - K)
        ≤ ∑ x ∈ (Finset.univ.filter Gbr).filter (fun x => ¬ G x),
            ν.pmf x * hinge (y + X x - 1 - K) := by
      rw [← hprob_diff, Finset.sum_mul]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hX x])) (ν.nonneg x))
    linarith
  · -- (2d.4b) Non-convex Branch-LiveBox per-bin integrand h_p(y) with exact M_br cancellation
    intro ι _ w x M_br L_H K_p hw hx hsum hL0 hL1 hMbr hK0
    have hlow : ∀ y, (1 - L_H) * hinge (y - 1 - K_p) ≤ branchLiveBoxBinIntegrand w x M_br L_H K_p y := by
      intro y
      unfold branchLiveBoxBinIntegrand
      have hge : M_br * hinge (y - 1 - K_p) ≤ ∑ i : ι, w i * hinge (y + x i - 1 - K_p) := by
        rw [← hsum, Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hx i])) (hw i))
      linarith
    have hnn : ∀ y, 0 ≤ branchLiveBoxBinIntegrand w x M_br L_H K_p y :=
      fun y => le_trans (mul_nonneg (by linarith) (hinge_nonneg _)) (hlow y)
    have hmono : ∀ y₁ y₂, y₁ ≤ y₂ →
        branchLiveBoxBinIntegrand w x M_br L_H K_p y₁ ≤ branchLiveBoxBinIntegrand w x M_br L_H K_p y₂ := by
      intro y₁ y₂ hle
      unfold branchLiveBoxBinIntegrand
      have hinc : M_br * (hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p))
          ≤ (∑ i : ι, w i * hinge (y₂ + x i - 1 - K_p))
            - (∑ i : ι, w i * hinge (y₁ + x i - 1 - K_p)) := by
        rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 := hinge_inc_mono (by linarith : y₁ - 1 - K_p ≤ y₂ - 1 - K_p) (hx i)
        have heq1 : y₂ - 1 - K_p + x i = y₂ + x i - 1 - K_p := by ring
        have heq2 : y₁ - 1 - K_p + x i = y₁ + x i - 1 - K_p := by ring
        rw [heq1, heq2] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
        linarith
      have hΔ_nn : 0 ≤ hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p) :=
        sub_nonneg.mpr (hinge_mono (by linarith))
      have hsub_le : (M_br - (1 - L_H)) * (hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p))
          ≤ M_br * (hinge (y₂ - 1 - K_p) - hinge (y₁ - 1 - K_p)) := by nlinarith
      linarith
    have hright : ∀ y, 1 + K_p ≤ y →
        branchLiveBoxBinIntegrand w x M_br L_H K_p y
          = (∑ i : ι, w i * x i) + (1 - L_H) * (y - 1 - K_p) := by
      intro y hy
      unfold branchLiveBoxBinIntegrand
      have h1 : ∀ i : ι, w i * hinge (y + x i - 1 - K_p)
          = w i * x i + w i * (y - 1 - K_p) := by
        intro i; rw [hinge_of_nonneg (by linarith [hx i])]; ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, hinge_of_nonneg (by linarith)]
      ring
    refine ⟨hlow, hnn, hmono, hright, ?_⟩
    intro G_max y hG hy
    rw [hright y (by linarith), hright G_max hG]
    have hdiff : ((∑ i : ι, w i * x i) + (1 - L_H) * (y - 1 - K_p))
        - ((∑ i : ι, w i * x i) + (1 - L_H) * (G_max - 1 - K_p))
        = (1 - L_H) * (y - G_max) := by ring
    rw [hdiff]
    have hGp1_pos : 0 < G_max + 1 := by linarith
    have hy_le : y - G_max ≤ y ^ 3 / (G_max + 1) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hGp1_pos)]
      have h1 : (G_max + 1) ^ 2 ≤ y ^ 2 := by nlinarith
      have h2 : (y - G_max) * (G_max + 1) ^ 2 ≤ y * (G_max + 1) ^ 2 := by nlinarith
      have h3 : y * (G_max + 1) ^ 2 ≤ y * y ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_left hy_le (by linarith)

-- ============================================================================
-- Main Theorem Export (Matching `Challenge.lean` Exactly)
-- ============================================================================

theorem unified_isocap_and_branch_livebox :
    UnifiedIsoCapProp ∧ BranchLiveBoxProp :=
  ⟨unified_isocap_proof, branch_livebox_proof⟩

end E7
