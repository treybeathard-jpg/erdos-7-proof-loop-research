import Flights.F20261205CoveringToCell45AndSecant7.Target

open scoped BigOperators

namespace E7

-- ============================================================================
-- Local Private Support Definitions (IntervalGrid, cellPhiConst, cell45Regime1..3)
-- ============================================================================

private structure IntervalGrid (Q : ℚ) where
  m : ℕ
  b : Fin (m + 1) → ℚ
  b_zero : b 0 = 0
  b_last : b ⟨m, Nat.lt_succ_self m⟩ = Q
  mono : ∀ k : Fin m, b k.castSucc ≤ b k.succ

private def IntervalGrid.len {Q : ℚ} (G : IntervalGrid Q) (k : Fin G.m) : ℚ :=
  G.b k.succ - G.b k.castSucc

private def IntervalGrid.covers {Q : ℚ} (G : IntervalGrid Q) (r : ℚ) : Prop :=
  ∃ i : Fin (G.m + 1), G.b i = r

private def cellPhiConst (A : ℕ) (m t : ℚ) : ℚ :=
  -(1 / 27 : ℚ) * hinge (3 * m - t)
    + (∑ a ∈ Finset.Ico 3 A,
        (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
    + (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t)

private def cell45Regime1 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t v5R v5B w0 : ℚ) : ℚ :=
  let phiR := cellPhiFin s (mod9SR s) A m t
  let phiRc := cellPhiFin s (mod9SRcut s) A m t
  let phiB := cellPhiFin s (mod9SB s) A m t
  let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
  let cA := wRB * pairRB + wRo * phiR + wBo * phiB
  let cC := (wRB + wRo) * phiR
  let cD := (wRB + wRo) * phiRc
  tBtop v5B * (cA - cC) + tRcut v5R w0 * (cC - cD) + tRtop v5R * cD

private def cell45Regime2 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t v5R v5B w0 : ℚ) : ℚ :=
  let phiR := cellPhiFin s (mod9SR s) A m t
  let phiRc := cellPhiFin s (mod9SRcut s) A m t
  let phiB := cellPhiFin s (mod9SB s) A m t
  let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
  let pairRcB := cellPairFin s (mod9SRcut s) (mod9SB s) A m t
  let cA := wRB * pairRB + wRo * phiR + wBo * phiB
  let cB := wRB * pairRcB + wRo * phiRc + wBo * phiB
  let cD := (wRB + wRo) * phiRc
  tRcut v5R w0 * (cA - cB) + tBtop v5B * (cB - cD) + tRtop v5R * cD

private def cell45Regime3 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t v5R v5B w0 : ℚ) : ℚ :=
  let phiR := cellPhiFin s (mod9SR s) A m t
  let phiRc := cellPhiFin s (mod9SRcut s) A m t
  let phiB := cellPhiFin s (mod9SB s) A m t
  let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
  let pairRcB := cellPairFin s (mod9SRcut s) (mod9SB s) A m t
  let cA := wRB * pairRB + wRo * phiR + wBo * phiB
  let cB := wRB * pairRcB + wRo * phiRc + wBo * phiB
  let cE := (wRB + wBo) * phiB
  tRcut v5R w0 * (cA - cB) + tRtop v5R * (cB - cE) + tBtop v5B * cE

-- ============================================================================
-- Section 1: Elementary Hinge, Max5, Simplex, & Polytope Convexity Helpers
-- ============================================================================

private lemma hinge_nonneg (x : ℚ) : 0 ≤ hinge x := le_max_left 0 x

private lemma hinge_le_hinge {x y : ℚ} (h : x ≤ y) : hinge x ≤ hinge y :=
  max_le_max_left 0 h

private lemma hinge_eq_self {x : ℚ} (h : 0 ≤ x) : hinge x = x := max_eq_right h

private lemma hinge_superadd (m t z₁ z₂ : ℚ) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    (hinge (m + z₁ - t) - hinge (m - t)) + (hinge (m + z₂ - t) - hinge (m - t))
      ≤ hinge (m + (z₁ + z₂) - t) - hinge (m - t) := by
  unfold hinge
  rcases le_total 0 (m - t) with h0 | h0
  · rw [max_eq_right h0, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left h0]
    rcases le_total 0 (m + z₁ - t) with h1 | h1 <;>
    rcases le_total 0 (m + z₂ - t) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2, max_eq_right (by linarith)]
      linarith
    · rw [max_eq_right h1, max_eq_left h2, max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, max_eq_right (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_left h2]
      have h3 : 0 ≤ max 0 (m + (z₁ + z₂) - t) := le_max_left _ _
      linarith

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

private lemma max5_mono {f g : Fin 5 → ℚ} (h : ∀ i, f i ≤ g i) : max5 f ≤ max5 g :=
  max5_le (fun i => le_trans (h i) (max5_ge g i))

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

private lemma max3_convex (a₁ b₁ c₁ a₂ b₂ c₂ lam : ℚ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    max ((1 - lam) * a₁ + lam * a₂)
        (max ((1 - lam) * b₁ + lam * b₂) ((1 - lam) * c₁ + lam * c₂))
      ≤ (1 - lam) * max a₁ (max b₁ c₁) + lam * max a₂ (max b₂ c₂) := by
  have hbc := max2_convex b₁ c₁ b₂ c₂ lam h0 h1
  have h1' := max2_convex a₁ (max b₁ c₁) a₂ (max b₂ c₂) lam h0 h1
  exact le_trans (max_le_max_left _ hbc) h1'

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

private lemma prism3_max_bound (g : ℚ × ℚ × ℚ → ℚ) (S W K : ℚ) (hS : 0 ≤ S) (hW : 0 < W)
    (hconv : ∀ p₁ p₂ lam, 0 ≤ lam → lam ≤ 1 →
      0 ≤ p₁.1 → 0 ≤ p₁.2.1 → p₁.1 + p₁.2.1 ≤ S → 0 ≤ p₁.2.2 → p₁.2.2 ≤ W →
      0 ≤ p₂.1 → 0 ≤ p₂.2.1 → p₂.1 + p₂.2.1 ≤ S → 0 ≤ p₂.2.2 → p₂.2.2 ≤ W →
      g ((1 - lam) * p₁.1 + lam * p₂.1,
         (1 - lam) * p₁.2.1 + lam * p₂.2.1,
         (1 - lam) * p₁.2.2 + lam * p₂.2.2)
        ≤ (1 - lam) * g p₁ + lam * g p₂)
    (hbd : ∀ (k : Fin 3) (kw : Fin 2),
      let p := simplexCorner3 S k
      g (p.1, p.2, if kw.val = 0 then 0 else W) ≤ K)
    (x y w : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ S) (hw0 : 0 ≤ w) (hwW : w ≤ W) :
    g (x, y, w) ≤ K := by
  have hw_step : g (x, y, w) ≤ (1 - w / W) * g (x, y, 0) + (w / W) * g (x, y, W) := by
    have hlam0 : 0 ≤ w / W := div_nonneg hw0 (le_of_lt hW)
    have hlam1 : w / W ≤ 1 := (div_le_one hW).2 hwW
    have hpt : ((1 - w / W) * x + (w / W) * x,
                (1 - w / W) * y + (w / W) * y,
                (1 - w / W) * 0 + (w / W) * W) = (x, y, w) := by
      ext <;> field_simp [ne_of_gt hW] <;> ring
    rw [← hpt]
    exact hconv (x, y, 0) (x, y, W) (w / W) hlam0 hlam1
      hx hy hxy le_rfl (le_of_lt hW) hx hy hxy (le_of_lt hW) le_rfl
  have h0 : g (x, y, 0) ≤ K := by
    apply simplex3_max_bound (fun p => g (p.1, p.2, 0)) S K hS
    · intro p₁ p₂ lam hl0 hl1 h11 h12 h1s h21 h22 h2s
      have h := hconv (p₁.1, p₁.2, 0) (p₂.1, p₂.2, 0) lam hl0 hl1
        h11 h12 h1s le_rfl (le_of_lt hW) h21 h22 h2s le_rfl (le_of_lt hW)
      simpa using h
    · intro k; simpa using hbd k 0
    · exact hx
    · exact hy
    · exact hxy
  have h1 : g (x, y, W) ≤ K := by
    apply simplex3_max_bound (fun p => g (p.1, p.2, W)) S K hS
    · intro p₁ p₂ lam hl0 hl1 h11 h12 h1s h21 h22 h2s
      have h := hconv (p₁.1, p₁.2, W) (p₂.1, p₂.2, W) lam hl0 hl1
        h11 h12 h1s (le_of_lt hW) le_rfl h21 h22 h2s (le_of_lt hW) le_rfl
      have hW' : (1 - lam) * W + lam * W = W := by ring
      simpa [hW'] using h
    · intro k; simpa using hbd k 1
    · exact hx
    · exact hy
    · exact hxy
  have hlam0 : 0 ≤ w / W := div_nonneg hw0 (le_of_lt hW)
  have hlam1 : w / W ≤ 1 := (div_le_one hW).2 hwW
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

private lemma sVert6_mem (sk : Fin 6) : Mod9CellWeights (sVert6 sk) := by
  constructor
  · intro i
    fin_cases sk <;> fin_cases i <;> norm_num [sVert6]
  · fin_cases sk <;> norm_num [sVert6, Fin.sum_univ_five]

private lemma Mod9CellWeights_conv {s₁ s₂ : Fin 5 → ℚ} {lam : ℚ}
    (h1 : Mod9CellWeights s₁) (h2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    Mod9CellWeights (fun i => (1 - lam) * s₁ i + lam * s₂ i) := by
  constructor
  · intro i
    have h1i := h1.1 i
    have h2i := h2.1 i
    nlinarith
  · have hs : ∑ i : Fin 5, ((1 / 9 : ℚ) - ((1 - lam) * s₁ i + lam * s₂ i))
        = (1 - lam) * (∑ i : Fin 5, ((1 / 9 : ℚ) - s₁ i))
          + lam * (∑ i : Fin 5, ((1 / 9 : ℚ) - s₂ i)) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hs]
    have h1s := h1.2
    have h2s := h2.2
    nlinarith

private lemma sVert6_convex_nonpos (g : (Fin 5 → ℚ) → ℚ)
    (hconv : ∀ s₁ s₂ lam, Mod9CellWeights s₁ → Mod9CellWeights s₂ → 0 ≤ lam → lam ≤ 1 →
      g (fun i => (1 - lam) * s₁ i + lam * s₂ i) ≤ (1 - lam) * g s₁ + lam * g s₂)
    (hverts : ∀ sk : Fin 6, g (sVert6 sk) ≤ 0)
    (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    g s ≤ 0 := by
  let d : Fin 5 → ℚ := fun i => (1 / 9 : ℚ) - s i
  have hd_nn : ∀ i, 0 ≤ d i := fun i => by dsimp only [d]; linarith [hs.1 i]
  have hD_eq : ∑ i : Fin 5, d i = (5 / 9 : ℚ) - ∑ i : Fin 5, s i := by
    simp [d, Finset.sum_sub_distrib, Fin.sum_univ_five]
    ring
  have hD_le : ∑ i : Fin 5, d i ≤ 1 / 18 := by linarith [hs.2]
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

-- ============================================================================
-- Section 2: Clause (1) Proofs
-- ============================================================================

private lemma clause1a_zone_props (v5R v5B w0 : ℚ)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hsum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15) :
    (4 / 15 : ℚ) < tRcut v5R w0 ∧
    (4 / 15 : ℚ) < tBtop v5B ∧
    (4 / 15 : ℚ) < zoneLenA v5R v5B w0 ∧
    0 ≤ zoneLenA v5R v5B w0 ∧ 0 ≤ zoneLenB v5R v5B w0 ∧
    0 ≤ zoneLenC v5R v5B w0 ∧ 0 ≤ zoneLenD v5R v5B w0 ∧ 0 ≤ zoneLenE v5R v5B ∧
    zoneLenA v5R v5B w0 + zoneLenC v5R v5B w0 = tRcut v5R w0 ∧
    zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenC v5R v5B w0 + zoneLenD v5R v5B w0 = tRtop v5R ∧
    zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenE v5R v5B = tBtop v5B ∧
    zoneLenB v5R v5B w0 + zoneLenD v5R v5B w0 = w0 ∧
    zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenC v5R v5B w0
      + zoneLenD v5R v5B w0 + zoneLenE v5R v5B = max (tRtop v5R) (tBtop v5B) := by
  unfold zoneLenA zoneLenB zoneLenC zoneLenD zoneLenE tRcut tRtop tBtop
  have h1 : (4 / 15 : ℚ) < 1 - v5R - w0 := by linarith
  have h2 : (4 / 15 : ℚ) < 1 - v5B := by linarith
  have h3 : (4 / 15 : ℚ) < min (1 - v5R - w0) (1 - v5B) := lt_min h1 h2
  have hids :
      zoneLenA v5R v5B w0 + zoneLenC v5R v5B w0 = tRcut v5R w0 ∧
      zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenC v5R v5B w0 + zoneLenD v5R v5B w0 = tRtop v5R ∧
      zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenE v5R v5B = tBtop v5B ∧
      zoneLenB v5R v5B w0 + zoneLenD v5R v5B w0 = w0 ∧
      zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenC v5R v5B w0
        + zoneLenD v5R v5B w0 + zoneLenE v5R v5B = max (tRtop v5R) (tBtop v5B) := by
    unfold zoneLenA zoneLenB zoneLenC zoneLenD zoneLenE tRcut tRtop tBtop
    rcases le_total (1 - v5B) (1 - v5R - w0) with hB1 | hB1
    · have hB2 : 1 - v5B ≤ 1 - v5R := by linarith
      have hm1 : min (1 - v5R - w0) (1 - v5B) = 1 - v5B := min_eq_right hB1
      have hm2 : min (1 - v5R) (1 - v5B) = 1 - v5B := min_eq_right hB2
      have hx1 : max (1 - v5B) (1 - v5R - w0) = 1 - v5R - w0 := max_eq_right hB1
      have hx2 : max (1 - v5R) (1 - v5B) = 1 - v5R := max_eq_left hB2
      have hzB : max 0 ((1 - v5B) - (1 - v5R - w0)) = 0 := max_eq_left (by linarith)
      have hzC : max 0 ((1 - v5R - w0) - (1 - v5B)) = (1 - v5R - w0) - (1 - v5B) := max_eq_right (by linarith)
      have hzD : max 0 ((1 - v5R) - (1 - v5R - w0)) = w0 := by
        rw [max_eq_right (by linarith)]; ring
      have hzE : max 0 ((1 - v5B) - (1 - v5R)) = 0 := max_eq_left (by linarith)
      simp only [hm1, hm2, hx1, hx2, hzB, hzC, hzD, hzE]
      refine ⟨by ring, by ring, by ring, by ring, by ring⟩
    · rcases le_total (1 - v5B) (1 - v5R) with hB2 | hB2
      · have hm1 : min (1 - v5R - w0) (1 - v5B) = 1 - v5R - w0 := min_eq_left hB1
        have hm2 : min (1 - v5R) (1 - v5B) = 1 - v5B := min_eq_right hB2
        have hx1 : max (1 - v5B) (1 - v5R - w0) = 1 - v5B := max_eq_left hB1
        have hx2 : max (1 - v5R) (1 - v5B) = 1 - v5R := max_eq_left hB2
        have hzB : max 0 ((1 - v5B) - (1 - v5R - w0)) = (1 - v5B) - (1 - v5R - w0) := max_eq_right (by linarith)
        have hzC : max 0 ((1 - v5R - w0) - (1 - v5B)) = 0 := max_eq_left (by linarith)
        have hzD : max 0 ((1 - v5R) - (1 - v5B)) = (1 - v5R) - (1 - v5B) := max_eq_right (by linarith)
        have hzE : max 0 ((1 - v5B) - (1 - v5R)) = 0 := max_eq_left (by linarith)
        simp only [hm1, hm2, hx1, hx2, hzB, hzC, hzD, hzE]
        refine ⟨by ring, by ring, by ring, by ring, by ring⟩
      · have hm1 : min (1 - v5R - w0) (1 - v5B) = 1 - v5R - w0 := min_eq_left hB1
        have hm2 : min (1 - v5R) (1 - v5B) = 1 - v5R := min_eq_left hB2
        have hx1 : max (1 - v5B) (1 - v5R - w0) = 1 - v5B := max_eq_left hB1
        have hx2 : max (1 - v5R) (1 - v5B) = 1 - v5B := max_eq_right hB2
        have hzB : max 0 ((1 - v5R) - (1 - v5R - w0)) = w0 := by
          rw [max_eq_right (by linarith)]; ring
        have hzC : max 0 ((1 - v5R - w0) - (1 - v5B)) = 0 := max_eq_left (by linarith)
        have hzD : max 0 ((1 - v5R) - (1 - v5B)) = 0 := max_eq_left (by linarith)
        have hzE : max 0 ((1 - v5B) - (1 - v5R)) = (1 - v5B) - (1 - v5R) := max_eq_right (by linarith)
        simp only [hm1, hm2, hx1, hx2, hzB, hzC, hzD, hzE]
        refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  exact ⟨h1, h2, h3, by linarith, le_max_left _ _, le_max_left _ _,
    le_max_left _ _, le_max_left _ _, hids.1, hids.2.1, hids.2.2.1, hids.2.2.2.1, hids.2.2.2.2⟩

private lemma headBudget_le_of_le {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
    headBudget q ≤ headBudget p := by
  unfold headBudget
  have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpq' : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq
  exact one_div_le_one_div_of_le hp2 (by linarith)

private lemma headBudget_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ headBudget p := by
  unfold headBudget
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  positivity

private lemma discL_sub_le (q c₁ c₂ : Fin 5 → ℚ)
    (hq : ∀ i, 0 ≤ q i) (hle : ∀ i, c₁ i ≤ c₂ i) :
    let d (c : Fin 5 → ℚ) : ℚ :=
      (∑ i : Fin 5, q i * (1 - c i))
      + max (q 0 * (1 - c 0) + q 1 * (1 - c 1) + q 2 * (1 - c 2))
            (q 3 * (1 - c 3) + q 4 * (1 - c 4))
      + max5 (fun i => q i * (1 - c i))
    d c₁ - d c₂ ≤ 3 * ∑ i : Fin 5, q i * (c₂ i - c₁ i) := by
  intro d
  have hδ : ∀ i, 0 ≤ q i * (c₂ i - c₁ i) := fun i => mul_nonneg (hq i) (by linarith [hle i])
  set S := ∑ i : Fin 5, q i * (c₂ i - c₁ i)
  have hS_eq : S = q 0 * (c₂ 0 - c₁ 0) + q 1 * (c₂ 1 - c₁ 1) + q 2 * (c₂ 2 - c₁ 2)
      + q 3 * (c₂ 3 - c₁ 3) + q 4 * (c₂ 4 - c₁ 4) := by
    simp only [S, Fin.sum_univ_five]
  have h1 : (∑ i : Fin 5, q i * (1 - c₁ i)) - (∑ i : Fin 5, q i * (1 - c₂ i)) = S := by
    simp only [Fin.sum_univ_five, hS_eq]; ring
  have h2 : max (q 0 * (1 - c₁ 0) + q 1 * (1 - c₁ 1) + q 2 * (1 - c₁ 2))
                (q 3 * (1 - c₁ 3) + q 4 * (1 - c₁ 4))
      ≤ max (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2))
            (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4)) + S := by
    have hR : q 0 * (1 - c₁ 0) + q 1 * (1 - c₁ 1) + q 2 * (1 - c₁ 2)
        ≤ q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2) + S := by
      have h3 := hδ 3; have h4 := hδ 4; linarith [hS_eq]
    have hB : q 3 * (1 - c₁ 3) + q 4 * (1 - c₁ 4)
        ≤ q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4) + S := by
      have h0 := hδ 0; have h1' := hδ 1; have h2' := hδ 2; linarith [hS_eq]
    have hml := le_max_left
      (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2))
      (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4))
    have hmr := le_max_right
      (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2))
      (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4))
    exact max_le (by linarith) (by linarith)
  have h3 : max5 (fun i => q i * (1 - c₁ i))
      ≤ max5 (fun i => q i * (1 - c₂ i)) + S := by
    apply max5_le
    intro i
    have hi_le : q i * (c₂ i - c₁ i) ≤ S := by
      have h0 := hδ 0; have h1' := hδ 1; have h2' := hδ 2; have h3' := hδ 3; have h4 := hδ 4
      fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        linarith [hS_eq]
    have hm := max5_ge (fun j => q j * (1 - c₂ j)) i
    linarith
  dsimp only [d]
  linarith

private lemma clause1c_v12_mono (p1 p2 : ℕ) (q : Fin 5 → ℚ) (cov₁ cov₂ : Fin 5 → Fin 3 → ℚ)
    (hp1 : 11 ≤ p1) (hp2 : 13 ≤ p2) (hq : ∀ i, 0 ≤ q i)
    (hc0 : ∀ i, 0 ≤ cov₁ i 0 ∧ cov₁ i 0 ≤ cov₂ i 0 ∧ cov₂ i 0 ≤ 2 / 3)
    (hc1 : ∀ i, 0 ≤ cov₁ i 1 ∧ cov₁ i 1 ≤ cov₂ i 1 ∧ cov₂ i 1 ≤ 2 / 9)
    (hc2 : ∀ i, 0 ≤ cov₁ i 2 ∧ cov₁ i 2 ≤ cov₂ i 2 ∧ cov₂ i 2 ≤ 2 / 11) :
    cellV12PlusDisc p1 p2 q cov₁ ≤ cellV12PlusDisc p1 p2 q cov₂ := by
  have hs1_le : headBudget p1 ≤ 1 / 9 := by
    have h := headBudget_le_of_le (p := 11) (by omega) hp1
    have h11 : headBudget 11 = 1 / 9 := by norm_num [headBudget]
    linarith
  have hs2_le : headBudget p2 ≤ 1 / 11 := by
    have h := headBudget_le_of_le (p := 13) (by omega) hp2
    have h13 : headBudget 13 = 1 / 11 := by norm_num [headBudget]
    linarith
  have hs1_nn : 0 ≤ headBudget p1 := headBudget_nonneg (by omega)
  have hs2_nn : 0 ≤ headBudget p2 := headBudget_nonneg (by omega)
  let m1 : Fin 5 → Fin 3 → ℚ := fun i j => if j = 0 then cov₂ i 0 else cov₁ i j
  let m2 : Fin 5 → Fin 3 → ℚ := fun i j => if j = 2 then cov₁ i 2 else cov₂ i j
  have hstep0 : cellV12PlusDisc p1 p2 q cov₁ ≤ cellV12PlusDisc p1 p2 q m1 := by
    unfold cellV12PlusDisc
    have hsame1 : ∀ i, m1 i 1 = cov₁ i 1 := fun _ => by simp [m1]
    have hsame2 : ∀ i, m1 i 2 = cov₁ i 2 := fun _ => by simp [m1]
    have hsame0 : ∀ i, m1 i 0 = cov₂ i 0 := fun _ => by simp [m1]
    simp only [hsame1, hsame2, hsame0]
    have hd0 := discL_sub_le q (fun i => cov₁ i 0) (fun i => cov₂ i 0) hq (fun i => (hc0 i).2.1)
    have hv : (∑ i : Fin 5, q i * (1 - (1 - cov₂ i 0) * (1 - cov₁ i 1) * (1 - cov₁ i 2)))
        - (∑ i : Fin 5, q i * (1 - (1 - cov₁ i 0) * (1 - cov₁ i 1) * (1 - cov₁ i 2)))
        ≥ (7 / 11 : ℚ) * ∑ i : Fin 5, q i * (cov₂ i 0 - cov₁ i 0) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hdiff : q i * (1 - (1 - cov₂ i 0) * (1 - cov₁ i 1) * (1 - cov₁ i 2))
          - q i * (1 - (1 - cov₁ i 0) * (1 - cov₁ i 1) * (1 - cov₁ i 2))
          = q i * (cov₂ i 0 - cov₁ i 0) * ((1 - cov₁ i 1) * (1 - cov₁ i 2)) := by ring
      rw [hdiff]
      have h1 : (7 / 9 : ℚ) ≤ 1 - cov₁ i 1 := by linarith [(hc1 i).2.1, (hc1 i).2.2]
      have h2 : (9 / 11 : ℚ) ≤ 1 - cov₁ i 2 := by linarith [(hc2 i).2.1, (hc2 i).2.2]
      have hprod : (7 / 11 : ℚ) ≤ (1 - cov₁ i 1) * (1 - cov₁ i 2) := by nlinarith
      have hqδ : 0 ≤ q i * (cov₂ i 0 - cov₁ i 0) := mul_nonneg (hq i) (by linarith [(hc0 i).2.1])
      nlinarith
    have hps : 3 * (headBudget p1 * headBudget p2) ≤ 7 / 11 := by nlinarith
    have hSnn : 0 ≤ ∑ i : Fin 5, q i * (cov₂ i 0 - cov₁ i 0) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (by linarith [(hc0 i).2.1]))
    have hps_nn : 0 ≤ headBudget p1 * headBudget p2 := mul_nonneg hs1_nn hs2_nn
    nlinarith
  have hstep1 : cellV12PlusDisc p1 p2 q m1 ≤ cellV12PlusDisc p1 p2 q m2 := by
    unfold cellV12PlusDisc
    have ha0 : ∀ i, m1 i 0 = cov₂ i 0 := fun _ => by simp [m1]
    have ha1 : ∀ i, m1 i 1 = cov₁ i 1 := fun _ => by simp [m1]
    have ha2 : ∀ i, m1 i 2 = cov₁ i 2 := fun _ => by simp [m1]
    have hb0 : ∀ i, m2 i 0 = cov₂ i 0 := fun _ => by simp [m2]
    have hb1 : ∀ i, m2 i 1 = cov₂ i 1 := fun _ => by simp [m2]
    have hb2 : ∀ i, m2 i 2 = cov₁ i 2 := fun _ => by simp [m2]
    simp only [ha0, ha1, ha2, hb0, hb1, hb2]
    have hd1 := discL_sub_le q (fun i => cov₁ i 1) (fun i => cov₂ i 1) hq (fun i => (hc1 i).2.1)
    have hv : (∑ i : Fin 5, q i * (1 - (1 - cov₂ i 0) * (1 - cov₂ i 1) * (1 - cov₁ i 2)))
        - (∑ i : Fin 5, q i * (1 - (1 - cov₂ i 0) * (1 - cov₁ i 1) * (1 - cov₁ i 2)))
        ≥ (3 / 11 : ℚ) * ∑ i : Fin 5, q i * (cov₂ i 1 - cov₁ i 1) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hdiff : q i * (1 - (1 - cov₂ i 0) * (1 - cov₂ i 1) * (1 - cov₁ i 2))
          - q i * (1 - (1 - cov₂ i 0) * (1 - cov₁ i 1) * (1 - cov₁ i 2))
          = q i * (cov₂ i 1 - cov₁ i 1) * ((1 - cov₂ i 0) * (1 - cov₁ i 2)) := by ring
      rw [hdiff]
      have h1 : (1 / 3 : ℚ) ≤ 1 - cov₂ i 0 := by linarith [(hc0 i).2.2]
      have h2 : (9 / 11 : ℚ) ≤ 1 - cov₁ i 2 := by linarith [(hc2 i).2.1, (hc2 i).2.2]
      have hprod : (3 / 11 : ℚ) ≤ (1 - cov₂ i 0) * (1 - cov₁ i 2) := by nlinarith
      have hqδ : 0 ≤ q i * (cov₂ i 1 - cov₁ i 1) := mul_nonneg (hq i) (by linarith [(hc1 i).2.1])
      nlinarith
    have hps : 3 * ((1 / 3 : ℚ) * headBudget p2) ≤ 3 / 11 := by linarith
    have hSnn : 0 ≤ ∑ i : Fin 5, q i * (cov₂ i 1 - cov₁ i 1) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (by linarith [(hc1 i).2.1]))
    have hps_nn : 0 ≤ (1 / 3 : ℚ) * headBudget p2 := by linarith
    nlinarith
  have hstep2 : cellV12PlusDisc p1 p2 q m2 ≤ cellV12PlusDisc p1 p2 q cov₂ := by
    unfold cellV12PlusDisc
    have hb0 : ∀ i, m2 i 0 = cov₂ i 0 := fun _ => by simp [m2]
    have hb1 : ∀ i, m2 i 1 = cov₂ i 1 := fun _ => by simp [m2]
    have hb2 : ∀ i, m2 i 2 = cov₁ i 2 := fun _ => by simp [m2]
    simp only [hb0, hb1, hb2]
    have hd2 := discL_sub_le q (fun i => cov₁ i 2) (fun i => cov₂ i 2) hq (fun i => (hc2 i).2.1)
    have hv : (∑ i : Fin 5, q i * (1 - (1 - cov₂ i 0) * (1 - cov₂ i 1) * (1 - cov₂ i 2)))
        - (∑ i : Fin 5, q i * (1 - (1 - cov₂ i 0) * (1 - cov₂ i 1) * (1 - cov₁ i 2)))
        ≥ (7 / 27 : ℚ) * ∑ i : Fin 5, q i * (cov₂ i 2 - cov₁ i 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hdiff : q i * (1 - (1 - cov₂ i 0) * (1 - cov₂ i 1) * (1 - cov₂ i 2))
          - q i * (1 - (1 - cov₂ i 0) * (1 - cov₂ i 1) * (1 - cov₁ i 2))
          = q i * (cov₂ i 2 - cov₁ i 2) * ((1 - cov₂ i 0) * (1 - cov₂ i 1)) := by ring
      rw [hdiff]
      have h1 : (1 / 3 : ℚ) ≤ 1 - cov₂ i 0 := by linarith [(hc0 i).2.2]
      have h2 : (7 / 9 : ℚ) ≤ 1 - cov₂ i 1 := by linarith [(hc1 i).2.2]
      have hprod : (7 / 27 : ℚ) ≤ (1 - cov₂ i 0) * (1 - cov₂ i 1) := by nlinarith
      have hqδ : 0 ≤ q i * (cov₂ i 2 - cov₁ i 2) := mul_nonneg (hq i) (by linarith [(hc2 i).2.1])
      nlinarith
    have hps : 3 * ((1 / 3 : ℚ) * headBudget p1) ≤ 7 / 27 := by linarith
    have hSnn : 0 ≤ ∑ i : Fin 5, q i * (cov₂ i 2 - cov₁ i 2) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (by linarith [(hc2 i).2.1]))
    have hps_nn : 0 ≤ (1 / 3 : ℚ) * headBudget p1 := by linarith
    nlinarith
  exact le_trans hstep0 (le_trans hstep1 hstep2)

private lemma cellV12PlusDisc_convex_in_coord (p1 p2 : ℕ) (q : Fin 5 → ℚ)
    (baseCov : Fin 5 → Fin 3 → ℚ) (l : Fin 3)
    (hp1 : 3 ≤ p1) (hp2 : 3 ≤ p2)
    (a₁ a₂ : Fin 5 → ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let g (a : Fin 5 → ℚ) : ℚ :=
      cellV12PlusDisc p1 p2 q (fun i j => baseCov i j + if j = l then a i else 0)
    g (fun i => (1 - lam) * a₁ i + lam * a₂ i) ≤ (1 - lam) * g a₁ + lam * g a₂ := by
  intro g
  have hs1_nn : 0 ≤ headBudget p1 := headBudget_nonneg hp1
  have hs2_nn : 0 ≤ headBudget p2 := headBudget_nonneg hp2
  have hdisc_conv : ∀ (c₁ c₂ : Fin 5 → ℚ),
      let d (c : Fin 5 → ℚ) : ℚ :=
        (∑ i : Fin 5, q i * (1 - c i))
        + max (q 0 * (1 - c 0) + q 1 * (1 - c 1) + q 2 * (1 - c 2))
              (q 3 * (1 - c 3) + q 4 * (1 - c 4))
        + max5 (fun i => q i * (1 - c i))
      d (fun i => (1 - lam) * c₁ i + lam * c₂ i) ≤ (1 - lam) * d c₁ + lam * d c₂ := by
    intro c₁ c₂ d
    dsimp only [d]
    have hsum : ∑ i : Fin 5, q i * (1 - ((1 - lam) * c₁ i + lam * c₂ i))
        = (1 - lam) * (∑ i : Fin 5, q i * (1 - c₁ i))
          + lam * (∑ i : Fin 5, q i * (1 - c₂ i)) := by
      simp only [Fin.sum_univ_five]; ring
    have hmax2_eq :
        max (q 0 * (1 - ((1 - lam) * c₁ 0 + lam * c₂ 0))
             + q 1 * (1 - ((1 - lam) * c₁ 1 + lam * c₂ 1))
             + q 2 * (1 - ((1 - lam) * c₁ 2 + lam * c₂ 2)))
            (q 3 * (1 - ((1 - lam) * c₁ 3 + lam * c₂ 3))
             + q 4 * (1 - ((1 - lam) * c₁ 4 + lam * c₂ 4)))
        = max ((1 - lam) * (q 0 * (1 - c₁ 0) + q 1 * (1 - c₁ 1) + q 2 * (1 - c₁ 2))
               + lam * (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2)))
              ((1 - lam) * (q 3 * (1 - c₁ 3) + q 4 * (1 - c₁ 4))
               + lam * (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4))) := by
      congr 1 <;> ring
    have hmax2 := max2_convex
      (q 0 * (1 - c₁ 0) + q 1 * (1 - c₁ 1) + q 2 * (1 - c₁ 2))
      (q 3 * (1 - c₁ 3) + q 4 * (1 - c₁ 4))
      (q 0 * (1 - c₂ 0) + q 1 * (1 - c₂ 1) + q 2 * (1 - c₂ 2))
      (q 3 * (1 - c₂ 3) + q 4 * (1 - c₂ 4)) lam hl0 hl1
    have hmax5_eq : (fun i => q i * (1 - ((1 - lam) * c₁ i + lam * c₂ i)))
        = (fun i => (1 - lam) * (q i * (1 - c₁ i)) + lam * (q i * (1 - c₂ i))) := by
      ext i; ring
    have hmax5 := max5_convex (fun i => q i * (1 - c₁ i)) (fun i => q i * (1 - c₂ i)) lam hl0 hl1
    rw [hsum, hmax2_eq, hmax5_eq]
    linarith
  fin_cases l
  · dsimp only [g]
    unfold cellV12PlusDisc
    simp only [Fin.zero_eta, ↓reduceIte, Fin.reduceEq, add_zero]
    have hlin : (∑ i : Fin 5, q i * (1 - (1 - (baseCov i 0 + ((1 - lam) * a₁ i + lam * a₂ i)))
          * (1 - baseCov i 1) * (1 - baseCov i 2)))
        = (1 - lam) * (∑ i : Fin 5, q i * (1 - (1 - (baseCov i 0 + a₁ i)) * (1 - baseCov i 1) * (1 - baseCov i 2)))
          + lam * (∑ i : Fin 5, q i * (1 - (1 - (baseCov i 0 + a₂ i)) * (1 - baseCov i 1) * (1 - baseCov i 2))) := by
      simp only [Fin.sum_univ_five]; ring
    have hd := hdisc_conv (fun i => baseCov i 0 + a₁ i) (fun i => baseCov i 0 + a₂ i)
    have heq : (fun i => baseCov i 0 + ((1 - lam) * a₁ i + lam * a₂ i))
        = (fun i => (1 - lam) * (baseCov i 0 + a₁ i) + lam * (baseCov i 0 + a₂ i)) := by ext i; ring
    have hmul : 0 ≤ headBudget p1 * headBudget p2 := mul_nonneg hs1_nn hs2_nn
    have h0_eq : ∀ i : Fin 5, baseCov i 0 + ((1 - lam) * a₁ i + lam * a₂ i)
        = (1 - lam) * (baseCov i 0 + a₁ i) + lam * (baseCov i 0 + a₂ i) := fun i => by ring
    dsimp only at hd
    simp only [h0_eq]
    rw [← hlin] at *
    have hlin' : (∑ i : Fin 5, q i * (1 - (1 - ((1 - lam) * (baseCov i 0 + a₁ i) + lam * (baseCov i 0 + a₂ i)))
          * (1 - baseCov i 1) * (1 - baseCov i 2)))
        = (1 - lam) * (∑ i : Fin 5, q i * (1 - (1 - (baseCov i 0 + a₁ i)) * (1 - baseCov i 1) * (1 - baseCov i 2)))
          + lam * (∑ i : Fin 5, q i * (1 - (1 - (baseCov i 0 + a₂ i)) * (1 - baseCov i 1) * (1 - baseCov i 2))) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hlin']
    nlinarith
  · dsimp only [g]
    unfold cellV12PlusDisc
    simp only [Fin.mk_one, ↓reduceIte, Fin.reduceEq, add_zero]
    have hd := hdisc_conv (fun i => baseCov i 1 + a₁ i) (fun i => baseCov i 1 + a₂ i)
    have hmul : 0 ≤ (1 / 3 : ℚ) * headBudget p2 := by linarith
    have h1_eq : ∀ i : Fin 5, baseCov i 1 + ((1 - lam) * a₁ i + lam * a₂ i)
        = (1 - lam) * (baseCov i 1 + a₁ i) + lam * (baseCov i 1 + a₂ i) := fun i => by ring
    dsimp only at hd
    simp only [h1_eq]
    have hlin1 : (∑ i : Fin 5, q i * (1 - (1 - baseCov i 0)
          * (1 - ((1 - lam) * (baseCov i 1 + a₁ i) + lam * (baseCov i 1 + a₂ i))) * (1 - baseCov i 2)))
        = (1 - lam) * (∑ i : Fin 5, q i * (1 - (1 - baseCov i 0) * (1 - (baseCov i 1 + a₁ i)) * (1 - baseCov i 2)))
          + lam * (∑ i : Fin 5, q i * (1 - (1 - baseCov i 0) * (1 - (baseCov i 1 + a₂ i)) * (1 - baseCov i 2))) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hlin1]
    nlinarith
  · dsimp only [g]
    unfold cellV12PlusDisc
    simp only [Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq, add_zero]
    have hd := hdisc_conv (fun i => baseCov i 2 + a₁ i) (fun i => baseCov i 2 + a₂ i)
    have hmul : 0 ≤ (1 / 3 : ℚ) * headBudget p1 := by linarith
    have h2_eq : ∀ i : Fin 5, baseCov i 2 + ((1 - lam) * a₁ i + lam * a₂ i)
        = (1 - lam) * (baseCov i 2 + a₁ i) + lam * (baseCov i 2 + a₂ i) := fun i => by ring
    dsimp only at hd
    simp only [h2_eq]
    have hlin2 : (∑ i : Fin 5, q i * (1 - (1 - baseCov i 0) * (1 - baseCov i 1)
          * (1 - ((1 - lam) * (baseCov i 2 + a₁ i) + lam * (baseCov i 2 + a₂ i)))))
        = (1 - lam) * (∑ i : Fin 5, q i * (1 - (1 - baseCov i 0) * (1 - baseCov i 1) * (1 - (baseCov i 2 + a₁ i))))
          + lam * (∑ i : Fin 5, q i * (1 - (1 - baseCov i 0) * (1 - baseCov i 1) * (1 - (baseCov i 2 + a₂ i)))) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hlin2]
    nlinarith

private lemma clause1d_simplex5_concentration (p1 p2 : ℕ) (q : Fin 5 → ℚ)
    (baseCov : Fin 5 → Fin 3 → ℚ) (l : Fin 3) (W : ℚ) (alloc : Fin 5 → ℚ)
    (hp1 : 11 ≤ p1) (hp2 : 13 ≤ p2) (_hq : ∀ i, 0 ≤ q i) (hW : 0 ≤ W)
    (ha_nn : ∀ i, 0 ≤ alloc i) (ha_sum : ∑ i : Fin 5, alloc i = W) :
    ∃ y : Fin 5,
      cellV12PlusDisc p1 p2 q
          (fun i j => baseCov i j + if j = l then alloc i else 0)
        ≤ cellV12PlusDisc p1 p2 q
            (fun i j => baseCov i j + if j = l ∧ i = y then W else 0) := by
  let g : (Fin 5 → ℚ) → ℚ :=
    fun a => cellV12PlusDisc p1 p2 q (fun i j => baseCov i j + if j = l then a i else 0)
  let e : Fin 5 → Fin 5 → ℚ := fun y i => if i = y then W else 0
  have he_eq : ∀ y : Fin 5,
      g (e y) = cellV12PlusDisc p1 p2 q
        (fun i j => baseCov i j + if j = l ∧ i = y then W else 0) := by
    intro y
    dsimp only [g, e]
    congr 1; ext i j
    by_cases hj : j = l <;> by_cases hi : i = y <;> simp [hj, hi]
  by_cases hW0 : W = 0
  · refine ⟨0, ?_⟩
    have ha0 : alloc = e 0 := by
      ext i
      have h0 : alloc i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ha_nn k)).1 (by linarith) i (Finset.mem_univ i)
      simp [e, h0, hW0]
    rw [← he_eq 0, ← ha0]
  · have hWpos : 0 < W := lt_of_le_of_ne hW (Ne.symm hW0)
    have hex_max : ∃ y : Fin 5, ∀ k : Fin 5, g (e k) ≤ g (e y) := by
      obtain ⟨y, _, hy⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) (fun k => g (e k))
        Finset.univ_nonempty
      exact ⟨y, fun k => hy k (Finset.mem_univ k)⟩
    obtain ⟨y, hy⟩ := hex_max
    refine ⟨y, ?_⟩
    rw [← he_eq y]
    let w : Fin 5 → ℚ := fun k => alloc k / W
    have hw_nn : ∀ k, 0 ≤ w k := fun k => div_nonneg (ha_nn k) (le_of_lt hWpos)
    have hw_sum : ∑ k : Fin 5, w k = 1 := by
      simp only [w, ← Finset.sum_div, ha_sum]
      exact div_self (ne_of_gt hWpos)
    have halloc_eq : alloc = (fun i => ∑ k : Fin 5, w k * e k i) := by
      ext i
      have hterm : ∑ k : Fin 5, w k * e k i = w i * W := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro k _ hki; simp [e, Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hterm]
      dsimp only [w]
      field_simp [ne_of_gt hWpos]
    have hres := convex_comb_fin_le g (fun _ => True)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun a₁ a₂ lam _ _ hl0 hl1 =>
        cellV12PlusDisc_convex_in_coord p1 p2 q baseCov l (by omega) (by omega) a₁ a₂ lam hl0 hl1)
      e w (g (e y)) (fun _ => trivial) hw_nn hw_sum hy
    change g alloc ≤ g (e y)
    rw [halloc_eq]
    exact hres.2

-- ============================================================================
-- Section 3: Clause (2) Proofs
-- ============================================================================

private lemma clause2a_mod9_ordering (s : Fin 5 → ℚ) (hs : Mod9CellWeights s) :
    (1 / 2 : ℚ) ≤ mod9M3 s ∧ mod9M3 s ≤ 5 / 9 ∧
    (1 / 27 : ℚ) < max5 s ∧ max5 s < mod9SRcut s ∧
    max5 s < mod9SB s ∧ mod9SB s < mod9SR s ∧
    1 / (27 * mod9M3 s) < max5 s / mod9M3 s := by
  unfold mod9M3 mod9SRcut mod9SB mod9SR
  have hsum_eq : ∑ i : Fin 5, s i = s 0 + s 1 + s 2 + s 3 + s 4 := Fin.sum_univ_five s
  have hdef : ∑ i : Fin 5, ((1 / 9 : ℚ) - s i) = 5 / 9 - ∑ i : Fin 5, s i := by
    simp only [Fin.sum_univ_five]; ring
  have hM3_lo : (1 / 2 : ℚ) ≤ ∑ i : Fin 5, s i := by linarith [hs.2, hdef]
  have h0 := hs.1 0; have h1 := hs.1 1; have h2 := hs.1 2; have h3 := hs.1 3; have h4 := hs.1 4
  have hM3_hi : ∑ i : Fin 5, s i ≤ 5 / 9 := by linarith
  have hmax_hi : max5 s ≤ 1 / 9 := max5_le (fun i => hs.1 i)
  have hmax_lo : (1 / 10 : ℚ) ≤ max5 s := by
    have hge := fun i => max5_ge s i
    linarith [hge 0, hge 1, hge 2, hge 3, hge 4]
  have hsRcut_lo : (1 / 6 : ℚ) ≤ s 1 + s 2 := by linarith
  have hsB_lo : (1 / 6 : ℚ) ≤ s 3 + s 4 := by linarith
  have hsB_hi : s 3 + s 4 ≤ 2 / 9 := by linarith
  have hsR_lo : (5 / 18 : ℚ) ≤ s 0 + s 1 + s 2 := by linarith
  have hM3_pos : (0 : ℚ) < ∑ i : Fin 5, s i := by linarith
  have hdiv : 1 / (27 * ∑ i : Fin 5, s i) < max5 s / ∑ i : Fin 5, s i := by
    rw [show 1 / (27 * ∑ i : Fin 5, s i) = (1 / 27 : ℚ) / ∑ i : Fin 5, s i by ring]
    exact div_lt_div_of_pos_right (by linarith) hM3_pos
  exact ⟨hM3_lo, hM3_hi, by linarith, by linarith, by linarith, by linarith, hdiv⟩

private lemma ico3_telescope (A : ℕ) (hA : 3 ≤ A) (m : ℚ) :
    (∑ a ∈ Finset.Ico 3 A,
        (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * (((a + 1 : ℕ) : ℚ) * m))
      + (1 / (3 : ℚ) ^ A) * (((A + 1 : ℕ) : ℚ) * m)
      = m * (4 / 27 + 1 / 54 - 1 / (2 * (3 : ℚ) ^ A)) := by
  induction A, hA using Nat.le_induction with
  | base =>
    simp
    ring
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hk_eq : (1 / (3 : ℚ) ^ k - 1 / (3 : ℚ) ^ (k + 1)) * (((k + 1 : ℕ) : ℚ) * m)
        + (1 / (3 : ℚ) ^ (k + 1)) * (((k + 1 + 1 : ℕ) : ℚ) * m)
        = (1 / (3 : ℚ) ^ k) * (((k + 1 : ℕ) : ℚ) * m) + m / (3 : ℚ) ^ (k + 1) := by
      push_cast
      ring
    have hpow : (3 : ℚ) ^ (k + 1) = (3 : ℚ) ^ k * 3 := pow_succ (3 : ℚ) k
    have h3ne : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    calc (∑ a ∈ Finset.Ico 3 k,
            (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * (((a + 1 : ℕ) : ℚ) * m))
          + (1 / (3 : ℚ) ^ k - 1 / (3 : ℚ) ^ (k + 1)) * (((k + 1 : ℕ) : ℚ) * m)
          + (1 / (3 : ℚ) ^ (k + 1)) * (((k + 1 + 1 : ℕ) : ℚ) * m)
        = (∑ a ∈ Finset.Ico 3 k,
            (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * (((a + 1 : ℕ) : ℚ) * m))
          + (1 / (3 : ℚ) ^ k) * (((k + 1 : ℕ) : ℚ) * m)
          + m / (3 : ℚ) ^ (k + 1) := by linarith
      _ = m * (4 / 27 + 1 / 54 - 1 / (2 * (3 : ℚ) ^ k)) + m / (3 : ℚ) ^ (k + 1) := by rw [ih]
      _ = m * (4 / 27 + 1 / 54 - 1 / (2 * (3 : ℚ) ^ (k + 1))) := by
          rw [hpow]; field_simp [h3ne]; ring

private lemma ico3_mass_telescope (A : ℕ) (hA : 3 ≤ A) :
    (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)))
      + 1 / (3 : ℚ) ^ A = 1 / 27 := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    linarith

private lemma clause2b_phi_pair_props (s : Fin 5 → ℚ) (s_br s_a s_b : ℚ) (A : ℕ) (m t : ℚ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (_ha : max5 s ≤ s_a) (_hb : max5 s ≤ s_b)
    (hA : 3 ≤ A) (hm : 0 ≤ m) :
    (mod9M3 s * cellPhiFin s s_br A m t
      = hinge (2 * m - t) * s_br + (hinge (3 * m - t) - hinge (2 * m - t)) * max5 s
        + cellPhiConst A m t) ∧
    ((s_br / mod9M3 s) * hinge (m - t) ≤ cellPhiFin s s_br A m t) ∧
    (cellPairFin s s_a s_b A m t
      = max (cellPhiFin s s_a A m t + (s_b / mod9M3 s) * hinge (m - t))
            (cellPhiFin s s_b A m t + (s_a / mod9M3 s) * hinge (m - t))) ∧
    (cellPhiFin s s_br A m 0
      = m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
             + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A)))) := by
  have hord := clause2a_mod9_ordering s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
  have hM3_ne : mod9M3 s ≠ 0 := ne_of_gt hM3_pos
  have hM3_phi : ∀ sb : ℚ,
      mod9M3 s * cellPhiFin s sb A m t
        = hinge (2 * m - t) * sb + (hinge (3 * m - t) - hinge (2 * m - t)) * max5 s
          + cellPhiConst A m t := by
    intro sb
    unfold cellPhiFin cellPhiConst
    have hsum : mod9M3 s * ∑ a ∈ Finset.Ico 3 A,
          (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1))
            * hinge (((a + 1 : ℕ) : ℚ) * m - t)
        = ∑ a ∈ Finset.Ico 3 A,
          (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      field_simp [hM3_ne]
    have h1 : mod9M3 s * ((sb / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - t)
        + (max5 s / mod9M3 s - 1 / mod9M3 s / 27) * hinge (3 * m - t)
        + (∑ a ∈ Finset.Ico 3 A,
            (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1))
              * hinge (((a + 1 : ℕ) : ℚ) * m - t))
        + 1 / mod9M3 s / (3 : ℚ) ^ A * hinge (((A + 1 : ℕ) : ℚ) * m - t))
        = mod9M3 s * ((sb / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - t))
          + mod9M3 s * ((max5 s / mod9M3 s - 1 / mod9M3 s / 27) * hinge (3 * m - t))
          + mod9M3 s * (∑ a ∈ Finset.Ico 3 A,
              (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1))
                * hinge (((a + 1 : ℕ) : ℚ) * m - t))
          + mod9M3 s * (1 / mod9M3 s / (3 : ℚ) ^ A * hinge (((A + 1 : ℕ) : ℚ) * m - t)) := by ring
    rw [h1, hsum]
    field_simp [hM3_ne]
    ring
  have hbase : ∀ sb : ℚ, max5 s ≤ sb → (sb / mod9M3 s) * hinge (m - t) ≤ cellPhiFin s sb A m t := by
    intro sb hsb
    have hmul : mod9M3 s * ((sb / mod9M3 s) * hinge (m - t)) ≤ mod9M3 s * cellPhiFin s sb A m t := by
      rw [hM3_phi sb]
      have h1 : mod9M3 s * ((sb / mod9M3 s) * hinge (m - t)) = sb * hinge (m - t) := by
        field_simp [hM3_ne]
      rw [h1]
      have hterm_ge : ∀ a ∈ Finset.Ico 3 A,
          (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (3 * m - t)
            ≤ (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
        intro a ha
        have ha3 : 3 ≤ a := (Finset.mem_Ico.1 ha).1
        have hcoeff : 0 ≤ 1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1) := by
          rw [pow_succ]
          have hpos : (0 : ℚ) < (3 : ℚ) ^ a := by positivity
          exact sub_nonneg.2 (one_div_le_one_div_of_le hpos (by linarith))
        have harg : 3 * m - t ≤ ((a + 1 : ℕ) : ℚ) * m - t := by
          have : (3 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 3 ≤ a + 1)
          nlinarith
        exact mul_le_mul_of_nonneg_left (hinge_le_hinge harg) hcoeff
      have hlast_ge : (1 / (3 : ℚ) ^ A) * hinge (3 * m - t)
          ≤ (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t) := by
        have harg : 3 * m - t ≤ ((A + 1 : ℕ) : ℚ) * m - t := by
          have : (3 : ℚ) ≤ ((A + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 3 ≤ A + 1)
          nlinarith
        exact mul_le_mul_of_nonneg_left (hinge_le_hinge harg) (by positivity)
      have hconst_nn : 0 ≤ cellPhiConst A m t := by
        unfold cellPhiConst
        have hsum_ge := Finset.sum_le_sum hterm_ge
        rw [← Finset.sum_mul] at hsum_ge
        have htel := ico3_mass_telescope A hA
        have htel_m : (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1))) * hinge (3 * m - t)
            + (1 / (3 : ℚ) ^ A) * hinge (3 * m - t) = (1 / 27 : ℚ) * hinge (3 * m - t) := by
          linear_combination hinge (3 * m - t) * htel
        linarith
      have hh12 : hinge (m - t) ≤ hinge (2 * m - t) := hinge_le_hinge (by linarith)
      have hh23 : hinge (2 * m - t) ≤ hinge (3 * m - t) := hinge_le_hinge (by linarith)
      have hmax_nn : 0 ≤ max5 s := by linarith [hord.2.2.1]
      have hsb_nn : 0 ≤ sb := le_trans hmax_nn hsb
      nlinarith
    exact le_of_mul_le_mul_left hmul hM3_pos
  have hpair : cellPairFin s s_a s_b A m t
      = max (cellPhiFin s s_a A m t + (s_b / mod9M3 s) * hinge (m - t))
            (cellPhiFin s s_b A m t + (s_a / mod9M3 s) * hinge (m - t)) := by
    unfold cellPairFin
    have hdiff : ∀ x y : ℚ, x ≤ y →
        cellPhiFin s x A m t + (y / mod9M3 s) * hinge (m - t)
          ≤ cellPhiFin s y A m t + (x / mod9M3 s) * hinge (m - t) := by
      intro x y hxy
      have hmul : mod9M3 s * (cellPhiFin s x A m t + (y / mod9M3 s) * hinge (m - t))
          ≤ mod9M3 s * (cellPhiFin s y A m t + (x / mod9M3 s) * hinge (m - t)) := by
        rw [mul_add, mul_add, hM3_phi x, hM3_phi y]
        have hx : mod9M3 s * (x / mod9M3 s * hinge (m - t)) = x * hinge (m - t) := by
          field_simp [hM3_ne]
        have hy : mod9M3 s * (y / mod9M3 s * hinge (m - t)) = y * hinge (m - t) := by
          field_simp [hM3_ne]
        rw [hx, hy]
        have hh12 : hinge (m - t) ≤ hinge (2 * m - t) := hinge_le_hinge (by linarith)
        nlinarith
      exact le_of_mul_le_mul_left hmul hM3_pos
    rcases le_total s_a s_b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab, max_eq_right (hdiff s_a s_b hab)]
    · rw [max_eq_left hba, min_eq_right hba, max_eq_left (hdiff s_b s_a hba)]
  have hzero : cellPhiFin s s_br A m 0
      = m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
             + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A))) := by
    apply mul_left_cancel₀ hM3_ne
    have hM := hM3_phi s_br
    -- Instantiate hM at t = 0 directly via cellPhiFin definition:
    have hM0 : mod9M3 s * cellPhiFin s s_br A m 0
        = hinge (2 * m - 0) * s_br + (hinge (3 * m - 0) - hinge (2 * m - 0)) * max5 s
          + cellPhiConst A m 0 := by
      unfold cellPhiFin cellPhiConst
      have hsum : mod9M3 s * ∑ a ∈ Finset.Ico 3 A,
            (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1))
              * hinge (((a + 1 : ℕ) : ℚ) * m - 0)
          = ∑ a ∈ Finset.Ico 3 A,
            (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        field_simp [hM3_ne]
      have h1 : mod9M3 s * ((s_br / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - 0)
          + (max5 s / mod9M3 s - 1 / mod9M3 s / 27) * hinge (3 * m - 0)
          + (∑ a ∈ Finset.Ico 3 A,
              (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1))
                * hinge (((a + 1 : ℕ) : ℚ) * m - 0))
          + 1 / mod9M3 s / (3 : ℚ) ^ A * hinge (((A + 1 : ℕ) : ℚ) * m - 0))
          = mod9M3 s * ((s_br / mod9M3 s - max5 s / mod9M3 s) * hinge (2 * m - 0))
            + mod9M3 s * ((max5 s / mod9M3 s - 1 / mod9M3 s / 27) * hinge (3 * m - 0))
            + mod9M3 s * (∑ a ∈ Finset.Ico 3 A,
                (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1))
                  * hinge (((a + 1 : ℕ) : ℚ) * m - 0))
            + mod9M3 s * (1 / mod9M3 s / (3 : ℚ) ^ A * hinge (((A + 1 : ℕ) : ℚ) * m - 0)) := by ring
      rw [h1, hsum]
      field_simp [hM3_ne]
      ring
    rw [hM0]
    unfold cellPhiConst
    have hh2 : hinge (2 * m - 0) = 2 * m := by rw [sub_zero]; exact hinge_eq_self (by linarith)
    have hh3 : hinge (3 * m - 0) = 3 * m := by rw [sub_zero]; exact hinge_eq_self (by linarith)
    have hha : ∀ a : ℕ, hinge (((a + 1 : ℕ) : ℚ) * m - 0) = ((a + 1 : ℕ) : ℚ) * m := by
      intro a; rw [sub_zero]; exact hinge_eq_self (by positivity)
    simp only [hh2, hh3, hha]
    have htel := ico3_telescope A hA m
    have hrhs : mod9M3 s * (m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
        + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A))))
        = 2 * m * s_br + m * max5 s + m * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A)) := by
      field_simp [hM3_ne]
    rw [hrhs]
    linarith
  exact ⟨hM3_phi s_br, hbase s_br hbr, hpair, hzero⟩

private lemma intervalGrid_len_nonneg {q : ℚ} (G : IntervalGrid q) (k : Fin G.m) :
    0 ≤ G.len k := sub_nonneg.2 (G.mono k)

private lemma intervalGrid_sum_len_prefix {q : ℚ} (G : IntervalGrid q) (i : Fin (G.m + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin G.m => k.val < i.val), G.len k = G.b i := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    simp [G.b_zero]
  | succ r ih =>
    have hr : r < G.m := Nat.lt_of_succ_lt_succ hn
    have hsplit : Finset.univ.filter (fun k : Fin G.m => k.val < r + 1)
        = insert ⟨r, hr⟩ (Finset.univ.filter (fun k : Fin G.m => k.val < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨r, hr⟩ : Fin G.m) ∉ Finset.univ.filter (fun k : Fin G.m => k.val < r) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.lt_of_succ_lt hn)]
    unfold IntervalGrid.len
    have hc : (⟨r, hr⟩ : Fin G.m).castSucc = ⟨r, Nat.lt_of_succ_lt hn⟩ := rfl
    have hs : (⟨r, hr⟩ : Fin G.m).succ = ⟨r + 1, hn⟩ := rfl
    rw [hc, hs]
    ring

private lemma intervalGrid_mono_le {q : ℚ} (G : IntervalGrid q) {i j : Fin (G.m + 1)}
    (hij : i ≤ j) : G.b i ≤ G.b j := by
  have hnat : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < G.m + 1),
      G.b ⟨a, by omega⟩ ≤ G.b ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a _; exact le_rfl
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := G.mono ⟨a + d, by omega⟩
      exact le_trans h1 h2
  have hd : j.val = i.val + (j.val - i.val) := by omega
  have h := hnat (j.val - i.val) i.val (by omega)
  convert h using 2
  exact Fin.ext hd

private lemma clause2c_free_sigma_dominance {K : ℕ} (q_small q_big m t : ℚ)
    (mA mB rA rB r : Fin K → ℚ) (G : IntervalGrid q_big)
    (_hq0 : 0 ≤ q_small) (_hqle : q_small ≤ q_big) (hm : 0 ≤ m)
    (hmAB : ∀ a, 0 ≤ mA a ∧ 0 ≤ mB a ∧ mA a + mB a ≤ m)
    (hrAB : ∀ a, rA a ≤ r a ∧ rB a ≤ r a)
    (hcov : G.covers q_small) :
    (∑ k : Fin G.m, G.len k * hinge (m + (∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)) - t))
    + (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => G.b k.succ ≤ q_small),
        G.len k * hinge (m + (∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)) - t))
      ≤ (∑ k : Fin G.m, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
        + q_small * hinge (m - t) := by
  set S := Finset.univ.filter (fun k : Fin G.m => G.b k.succ ≤ q_small)
  have hlenS : ∑ k ∈ S, G.len k = q_small := by
    obtain ⟨i0, hi0⟩ := hcov
    have hsplit_eq : ∑ k ∈ S, G.len k
        = ∑ k ∈ Finset.univ.filter (fun k : Fin G.m => k.val < i0.val), G.len k := by
      have h1 : ∑ k ∈ S, G.len k
          = ∑ k ∈ (Finset.univ.filter (fun k : Fin G.m => k.val < i0.val))
              ∪ (S \ Finset.univ.filter (fun k : Fin G.m => k.val < i0.val)), G.len k := by
        congr 1
        ext k
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · intro hk; by_cases hlt : k.val < i0.val
          · exact Or.inl hlt
          · exact Or.inr ⟨hk, hlt⟩
        · rintro (hlt | ⟨hk, _⟩)
          · have hle : k.succ ≤ i0 := by
              change k.val + 1 ≤ i0.val; omega
            exact le_trans (intervalGrid_mono_le G hle) (le_of_eq hi0)
          · exact hk
      rw [h1, Finset.sum_union Finset.disjoint_sdiff]
      have hzero : ∑ k ∈ S \ Finset.univ.filter (fun k : Fin G.m => k.val < i0.val), G.len k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S] at hk
        have hge : i0 ≤ k.castSucc := by
          change i0.val ≤ k.val; omega
        have hb1 : q_small ≤ G.b k.castSucc := by rw [← hi0]; exact intervalGrid_mono_le G hge
        have hb2 : G.b k.castSucc ≤ G.b k.succ := G.mono k
        unfold IntervalGrid.len; linarith [hk.1]
      linarith
    rw [hsplit_eq, intervalGrid_sum_len_prefix G i0, hi0]
  have hsum_q : q_small * hinge (m - t) = ∑ k ∈ S, G.len k * hinge (m - t) := by
    rw [← Finset.sum_mul, hlenS]
  rw [hsum_q]
  have hsplit_all :
      (∑ k : Fin G.m, G.len k * hinge (m + (∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)) - t))
        = (∑ k ∈ S, G.len k * hinge (m + (∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)) - t))
          + (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => ¬(G.b k.succ ≤ q_small)),
              G.len k * hinge (m + (∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)) - t)) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hsplit_rhs :
      (∑ k : Fin G.m, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
        = (∑ k ∈ S, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
          + (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => ¬(G.b k.succ ≤ q_small)),
              G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t)) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [hsplit_all, hsplit_rhs]
  have hS_le :
      (∑ k ∈ S, G.len k * hinge (m + (∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)) - t))
        + (∑ k ∈ S, G.len k * hinge (m + (∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)) - t))
      ≤ (∑ k ∈ S, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
        + (∑ k ∈ S, G.len k * hinge (m - t)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hlen : 0 ≤ G.len k := intervalGrid_len_nonneg G k
    set z₁ := ∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)
    set z₂ := ∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)
    have hz1 : 0 ≤ z₁ := Finset.sum_nonneg (fun a _ => mul_nonneg (hmAB a).1
      (by unfold indQ; split_ifs <;> norm_num))
    have hz2 : 0 ≤ z₂ := Finset.sum_nonneg (fun a _ => mul_nonneg (hmAB a).2.1
      (by unfold indQ; split_ifs <;> norm_num))
    have hsup := hinge_superadd m t z₁ z₂ hz1 hz2
    have hdom : z₁ + z₂ ≤ m * ∑ a : Fin K, indQ (G.b k.succ ≤ r a) := by
      simp only [z₁, z₂, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      unfold indQ
      by_cases hA' : G.b k.succ ≤ rA a <;> by_cases hB' : G.b k.succ ≤ rB a
      · have hr' : G.b k.succ ≤ r a := le_trans hA' (hrAB a).1
        simp only [hA', hB', hr', ↓reduceIte]; linarith [(hmAB a).2.2]
      · have hr' : G.b k.succ ≤ r a := le_trans hA' (hrAB a).1
        simp only [hA', hB', hr', ↓reduceIte]; linarith [(hmAB a).2.1, (hmAB a).2.2]
      · have hr' : G.b k.succ ≤ r a := le_trans hB' (hrAB a).2
        simp only [hA', hB', hr', ↓reduceIte]; linarith [(hmAB a).1, (hmAB a).2.2]
      · by_cases hr' : G.b k.succ ≤ r a <;> simp only [hA', hB', hr', ↓reduceIte] <;> linarith
    have hhinge_le : hinge (m + (z₁ + z₂) - t)
        ≤ hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t) :=
      hinge_le_hinge (by linarith)
    nlinarith
  have hSc_le :
      (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => ¬(G.b k.succ ≤ q_small)),
          G.len k * hinge (m + (∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)) - t))
      ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => ¬(G.b k.succ ≤ q_small)),
          G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t)) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left (hinge_le_hinge ?_) (intervalGrid_len_nonneg G k)
    have hdom : ∑ a : Fin K, mA a * indQ (G.b k.succ ≤ rA a)
        ≤ m * ∑ a : Fin K, indQ (G.b k.succ ≤ r a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      unfold indQ
      by_cases hA' : G.b k.succ ≤ rA a
      · have hr' : G.b k.succ ≤ r a := le_trans hA' (hrAB a).1
        simp only [hA', hr', ↓reduceIte]; linarith [(hmAB a).2.1, (hmAB a).2.2]
      · by_cases hr' : G.b k.succ ≤ r a <;> simp only [hA', hr', ↓reduceIte] <;> linarith
    linarith
  linarith

private lemma headCap_gt_zero (p : ℕ) (hp : 5 ≤ p) : 0 < headCap p := by
  unfold headCap
  have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  positivity

private lemma primeBranchAtom_nonneg (p B : ℕ) (v : ℚ) (b : ℕ)
    (hp : 5 ≤ p) (_hB : 1 ≤ B) (hv_le : v ≤ headBudget p) :
    0 ≤ primeBranchAtom p B v b := by
  unfold primeBranchAtom
  have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  have hcp : 0 < headCap p := headCap_gt_zero p hp
  split_ifs with h0 hlt heq
  · unfold headCap
    unfold headBudget at hv_le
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
    have hpos : (0 : ℚ) < (p : ℚ) ^ b := by positivity
    exact sub_nonneg.2 (one_div_le_one_div_of_le hpos h1)
  · positivity
  · exact le_rfl

private lemma primeBranchAtom_le_of_le (p B : ℕ) {v₁ v₂ : ℚ} (b : ℕ) (hv : v₁ ≤ v₂) :
    primeBranchAtom p B v₂ b ≤ primeBranchAtom p B v₁ b := by
  unfold primeBranchAtom
  split_ifs <;> linarith

private lemma primeBranchAtom_sum (p B : ℕ) (v : ℚ) (_hp : 5 ≤ p) (hB : 1 ≤ B) :
    ∑ b ∈ Finset.range (B + 1), primeBranchAtom p B v b = 1 - v := by
  have h1 : ∀ B : ℕ, 1 ≤ B →
      ∑ b ∈ Finset.Ico 1 B, headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))
        + headCap p / (p : ℚ) ^ B = headCap p / (p : ℚ) := by
    intro B hB
    induction B, hB using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hdist : headCap p * (1 / (p : ℚ) ^ k - 1 / (p : ℚ) ^ (k + 1))
          = headCap p / (p : ℚ) ^ k - headCap p / (p : ℚ) ^ (k + 1) := by ring
      linarith
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < B + 1)]
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ B)]
  have h0 : primeBranchAtom p B v 0 = 1 - headCap p / (p : ℚ) - v := by
    unfold primeBranchAtom; simp
  have hB' : primeBranchAtom p B v B = headCap p / (p : ℚ) ^ B := by
    unfold primeBranchAtom
    have hne : B ≠ 0 := by omega
    simp [hne]
  have hmid : ∑ b ∈ Finset.Ico 1 B, primeBranchAtom p B v b
      = ∑ b ∈ Finset.Ico 1 B, headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1)) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Ico.1 hb).1
    have hblt : b < B := (Finset.mem_Ico.1 hb).2
    have hne : b ≠ 0 := by omega
    unfold primeBranchAtom
    simp [hne, hblt]
  rw [h0, hB', hmid]
  have ht := h1 B hB
  linarith

private lemma primeBranchAtom_first_moment (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B) :
    ∑ b ∈ Finset.range (B + 1), ((b + 1 : ℕ) : ℚ) * primeBranchAtom p B v b
      = (headCap p - v) - headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ B) := by
  have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have htel : ∀ B : ℕ, 1 ≤ B →
      ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * (headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1)))
        + ((B + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ B)
        = headCap p / (p : ℚ) + headCap p / ((p : ℚ) - 1) - headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ B) := by
    intro B hB
    induction B, hB using Nat.le_induction with
    | base =>
      simp
      field_simp [hp1_ne, hp_ne]
      ring
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hpow : (p : ℚ) ^ (k + 1) = (p : ℚ) ^ k * (p : ℚ) := pow_succ (p : ℚ) k
      have hpk_ne : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp_ne
      have hstep : ((k + 1 : ℕ) : ℚ) * (headCap p * (1 / (p : ℚ) ^ k - 1 / (p : ℚ) ^ (k + 1)))
          + ((k + 1 + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ (k + 1))
          = ((k + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ k) + headCap p / (p : ℚ) ^ (k + 1) := by
        push_cast; ring
      have hdiff : headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ k) - headCap p / (p : ℚ) ^ (k + 1)
          = headCap p / (((p : ℚ) - 1) * (p : ℚ) ^ (k + 1)) := by
        rw [hpow]; field_simp [hp1_ne, hpk_ne, hp_ne]; ring
      linarith
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < B + 1)]
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ B)]
  have h0 : ((0 + 1 : ℕ) : ℚ) * primeBranchAtom p B v 0 = 1 - headCap p / (p : ℚ) - v := by
    unfold primeBranchAtom; simp
  have hB' : ((B + 1 : ℕ) : ℚ) * primeBranchAtom p B v B = ((B + 1 : ℕ) : ℚ) * (headCap p / (p : ℚ) ^ B) := by
    unfold primeBranchAtom
    have hne : B ≠ 0 := by omega
    simp [hne]
  have hmid : ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * primeBranchAtom p B v b
      = ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * (headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Ico.1 hb).1
    have hblt : b < B := (Finset.mem_Ico.1 hb).2
    have hne : b ≠ 0 := by omega
    unfold primeBranchAtom
    simp [hne, hblt]
  rw [h0, hB', hmid]
  have hcap_id : 1 + headCap p / ((p : ℚ) - 1) = headCap p := by
    unfold headCap
    have hp2_ne : (p : ℚ) - 2 ≠ 0 := by linarith
    field_simp [hp1_ne, hp2_ne]
    ring
  linarith [htel B hB]

private lemma prime5HighAtom_nonneg (B b : ℕ) : 0 ≤ prime5HighAtom B b := by
  unfold prime5HighAtom
  split_ifs with h1 h2
  · rw [pow_succ]
    have hpos : (0 : ℚ) < (5 : ℚ) ^ b := by positivity
    have hle : (5 : ℚ) ^ b ≤ (5 : ℚ) ^ b * 5 := by linarith
    exact mul_nonneg (by norm_num) (sub_nonneg.2 (one_div_le_one_div_of_le hpos hle))
  · positivity
  · exact le_rfl

private lemma prime5HighAtom_sum (B : ℕ) (hB : 1 ≤ B) :
    ∑ b ∈ Finset.Icc 1 B, prime5HighAtom B b = 4 / 15 := by
  have htel : ∀ B : ℕ, 1 ≤ B →
      ∑ b ∈ Finset.Ico 1 B, (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1))
        + (4 / 3 : ℚ) / (5 : ℚ) ^ B = 4 / 15 := by
    intro B hB
    induction B, hB using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hdist : (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ k - 1 / (5 : ℚ) ^ (k + 1))
          = (4 / 3 : ℚ) / (5 : ℚ) ^ k - (4 / 3 : ℚ) / (5 : ℚ) ^ (k + 1) := by ring
      linarith
  have hIcc : Finset.Icc 1 B = insert B (Finset.Ico 1 B) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hB' : prime5HighAtom B B = (4 / 3 : ℚ) / (5 : ℚ) ^ B := by
    unfold prime5HighAtom
    simp [hB]
  have hmid : ∑ b ∈ Finset.Ico 1 B, prime5HighAtom B b
      = ∑ b ∈ Finset.Ico 1 B, (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1)) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Ico.1 hb).1
    have hblt : b < B := (Finset.mem_Ico.1 hb).2
    unfold prime5HighAtom
    simp [hb1, hblt]
  rw [hB', hmid]
  linarith [htel B hB]

private lemma prime5HighAtom_first_moment (B : ℕ) (hB : 1 ≤ B) :
    ∑ b ∈ Finset.Icc 1 B, ((b + 1 : ℕ) : ℚ) * prime5HighAtom B b
      = 4 / 15 + 1 / 3 - 1 / (3 * (5 : ℚ) ^ B) := by
  have htel : ∀ B : ℕ, 1 ≤ B →
      ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1)))
        + ((B + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) / (5 : ℚ) ^ B)
        = 4 / 15 + 1 / 3 - 1 / (3 * (5 : ℚ) ^ B) := by
    intro B hB
    induction B, hB using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hpow : (5 : ℚ) ^ (k + 1) = (5 : ℚ) ^ k * 5 := pow_succ (5 : ℚ) k
      have h5ne : (5 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hstep : ((k + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) * (1 / (5 : ℚ) ^ k - 1 / (5 : ℚ) ^ (k + 1)))
          + ((k + 1 + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) / (5 : ℚ) ^ (k + 1))
          = ((k + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) / (5 : ℚ) ^ k) + (4 / 3 : ℚ) / (5 : ℚ) ^ (k + 1) := by
        push_cast; ring
      have hdiff : 1 / (3 * (5 : ℚ) ^ k) - (4 / 3 : ℚ) / (5 : ℚ) ^ (k + 1)
          = 1 / (3 * (5 : ℚ) ^ (k + 1)) := by
        rw [hpow]; field_simp [h5ne]; ring
      linarith
  have hIcc : Finset.Icc 1 B = insert B (Finset.Ico 1 B) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hB' : ((B + 1 : ℕ) : ℚ) * prime5HighAtom B B = ((B + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) / (5 : ℚ) ^ B) := by
    unfold prime5HighAtom; simp [hB]
  have hmid : ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * prime5HighAtom B b
      = ∑ b ∈ Finset.Ico 1 B, ((b + 1 : ℕ) : ℚ) * ((4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1))) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Ico.1 hb).1
    have hblt : b < B := (Finset.mem_Ico.1 hb).2
    unfold prime5HighAtom; simp [hb1, hblt]
  rw [hB', hmid]
  linarith [htel B hB]

private lemma prodBranchWeight12_props (P : Fin 2 → ℕ) (B : ℕ) (vR vB : Fin 2 → ℚ) (b : Fin 2 → ℕ)
    (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv : ∀ j, 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P j)) :
    0 ≤ prodBranchWeight12 P B (fun j => max (vR j) (vB j)) b ∧
    prodBranchWeight12 P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight12 P B vR b ∧
    prodBranchWeight12 P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight12 P B vB b := by
  unfold prodBranchWeight12
  simp only [Fin.prod_univ_two]
  have hnn : ∀ j, 0 ≤ primeBranchAtom (P j) B (max (vR j) (vB j)) (b j) := fun j =>
    primeBranchAtom_nonneg (P j) B _ (b j) (hP j) hB
      (max_le (by linarith [(hv j).2.1, (hv j).2.2]) (by linarith [(hv j).1, (hv j).2.2]))
  have hleR : ∀ j, primeBranchAtom (P j) B (max (vR j) (vB j)) (b j)
      ≤ primeBranchAtom (P j) B (vR j) (b j) := fun j =>
    primeBranchAtom_le_of_le (P j) B (b j) (le_max_left _ _)
  have hleB : ∀ j, primeBranchAtom (P j) B (max (vR j) (vB j)) (b j)
      ≤ primeBranchAtom (P j) B (vB j) (b j) := fun j =>
    primeBranchAtom_le_of_le (P j) B (b j) (le_max_right _ _)
  refine ⟨mul_nonneg (hnn 0) (hnn 1),
    mul_le_mul (hleR 0) (hleR 1) (hnn 1) (le_trans (hnn 0) (hleR 0)),
    mul_le_mul (hleB 0) (hleB 1) (hnn 1) (le_trans (hnn 0) (hleB 0))⟩

private lemma clause2d_mass (P : Fin 2 → ℕ) (B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ)
    (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15) :
    let supp : Finset (Fin 2 → ℕ) := Fintype.piFinset (fun _ : Fin 2 => Finset.range (B + 1))
    (∑ b12 ∈ supp,
        (let wR := prodBranchWeight12 P B vR12 b12
         let wB := prodBranchWeight12 P B vB12 b12
         let wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
         let wRo := wR - wRB
         let wBo := wB - wRB
         zoneLenA v5R v5B w0 * (wRB * (mod9QR s + mod9QB s) + wRo * mod9QR s + wBo * mod9QB s)
           + zoneLenB v5R v5B w0 * (wRB * (mod9QRcut s + mod9QB s) + wRo * mod9QRcut s + wBo * mod9QB s)
           + zoneLenC v5R v5B w0 * wR * mod9QR s
           + zoneLenD v5R v5B w0 * wR * mod9QRcut s
           + zoneLenE v5R v5B * wB * mod9QB s))
      = cell45TotalMass s v5R v5B w0 vR12 vB12 := by
  intro supp
  have hz := clause1a_zone_props v5R v5B w0 hv5R hv5B hv5sum hw0 hw0_le
  have hsum_w : ∀ v : Fin 2 → ℚ,
      ∑ b12 ∈ supp, prodBranchWeight12 P B v b12 = ∏ j : Fin 2, (1 - v j) := by
    intro v
    unfold prodBranchWeight12
    dsimp only [supp]
    rw [← Finset.prod_univ_sum]
    refine Finset.prod_congr rfl (fun j _ => primeBranchAtom_sum (P j) B (v j) (hP j) hB)
  have hsimp : ∀ b12 : Fin 2 → ℕ,
      (let wR := prodBranchWeight12 P B vR12 b12
       let wB := prodBranchWeight12 P B vB12 b12
       let wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
       let wRo := wR - wRB
       let wBo := wB - wRB
       zoneLenA v5R v5B w0 * (wRB * (mod9QR s + mod9QB s) + wRo * mod9QR s + wBo * mod9QB s)
         + zoneLenB v5R v5B w0 * (wRB * (mod9QRcut s + mod9QB s) + wRo * mod9QRcut s + wBo * mod9QB s)
         + zoneLenC v5R v5B w0 * wR * mod9QR s
         + zoneLenD v5R v5B w0 * wR * mod9QRcut s
         + zoneLenE v5R v5B * wB * mod9QB s)
      = (mod9QR s * (1 - v5R) - (s 0 / mod9M3 s) * w0) * prodBranchWeight12 P B vR12 b12
        + (mod9QB s * (1 - v5B)) * prodBranchWeight12 P B vB12 b12 := by
    intro b12
    dsimp only
    have hQR_sub : mod9QR s - mod9QRcut s = s 0 / mod9M3 s := by
      unfold mod9QR mod9QRcut mod9SR mod9SRcut; ring
    have hAC : zoneLenA v5R v5B w0 + zoneLenC v5R v5B w0 = 1 - v5R - w0 := hz.2.2.2.2.2.2.2.2.1
    have hBD : zoneLenB v5R v5B w0 + zoneLenD v5R v5B w0 = w0 := hz.2.2.2.2.2.2.2.2.2.2.2.1
    have hABE : zoneLenA v5R v5B w0 + zoneLenB v5R v5B w0 + zoneLenE v5R v5B = 1 - v5B :=
      hz.2.2.2.2.2.2.2.2.2.2.1
    have h1 : zoneLenA v5R v5B w0 * mod9QR s + zoneLenB v5R v5B w0 * mod9QRcut s
        + zoneLenC v5R v5B w0 * mod9QR s + zoneLenD v5R v5B w0 * mod9QRcut s
        = mod9QR s * (1 - v5R) - (s 0 / mod9M3 s) * w0 := by
      calc zoneLenA v5R v5B w0 * mod9QR s + zoneLenB v5R v5B w0 * mod9QRcut s
            + zoneLenC v5R v5B w0 * mod9QR s + zoneLenD v5R v5B w0 * mod9QRcut s
          = (zoneLenA v5R v5B w0 + zoneLenC v5R v5B w0) * mod9QR s
            + (zoneLenB v5R v5B w0 + zoneLenD v5R v5B w0) * mod9QRcut s := by ring
        _ = (1 - v5R - w0) * mod9QR s + w0 * mod9QRcut s := by rw [hAC, hBD]
        _ = mod9QR s * (1 - v5R) - (mod9QR s - mod9QRcut s) * w0 := by ring
        _ = mod9QR s * (1 - v5R) - (s 0 / mod9M3 s) * w0 := by rw [hQR_sub]
    linear_combination prodBranchWeight12 P B vR12 b12 * h1
      + prodBranchWeight12 P B vB12 b12 * mod9QB s * hABE
  simp only [hsimp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w]
  unfold cell45TotalMass
  simp only [Fin.prod_univ_two]
  ring

private lemma clause2d_term_e1_bound (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (b12 : Fin 2 → ℕ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j)) :
    let wR := prodBranchWeight12 P B vR12 b12
    let wB := prodBranchWeight12 P B vB12 b12
    let wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
    let wRo := wR - wRB
    let wBo := wB - wRB
    let m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
    cell45Term P A B s v5R v5B w0 vR12 vB12 b12 0
      ≤ m12 *
        ((zoneLenA v5R v5B w0 + 1 / 3) *
            (wRB * cellPair1 s (mod9SR s) (mod9SB s)
             + wRo * cellPhi1 s (mod9SR s)
             + wBo * cellPhi1 s (mod9SB s))
         + zoneLenB v5R v5B w0 *
            (wRB * cellPair1 s (mod9SRcut s) (mod9SB s)
             + wRo * cellPhi1 s (mod9SRcut s)
             + wBo * cellPhi1 s (mod9SB s))
         + zoneLenC v5R v5B w0 * wR * cellPhi1 s (mod9SR s)
         + zoneLenD v5R v5B w0 * wR * cellPhi1 s (mod9SRcut s)
         + zoneLenE v5R v5B * wB * cellPhi1 s (mod9SB s)) := by
  dsimp only
  have hz := clause1a_zone_props v5R v5B w0 hv5R hv5B hv5sum hw0 hw0_le
  have hord := clause2a_mod9_ordering s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
  have hphi_le : ∀ (s_br m : ℚ), max5 s ≤ s_br → 0 ≤ m →
      cellPhiFin s s_br A m 0 ≤ m * cellPhi1 s s_br := by
    intro s_br m hbr hm
    have h0 := (clause2b_phi_pair_props s s_br s_br s_br A m 0 hs hbr hbr hbr hA hm).2.2.2
    rw [h0]
    unfold cellPhi1
    have hM3_ne : mod9M3 s ≠ 0 := ne_of_gt hM3_pos
    have htail : 0 ≤ (1 / mod9M3 s) * (1 / (2 * (3 : ℚ) ^ A)) := by positivity
    have heq : 1 / mod9M3 s * (1 / 18) = 1 / (18 * mod9M3 s) := by field_simp [hM3_ne]
    nlinarith
  have hpair_le : ∀ (s_a s_b m : ℚ), max5 s ≤ s_a → max5 s ≤ s_b → 0 ≤ m →
      cellPairFin s s_a s_b A m 0 ≤ m * cellPair1 s s_a s_b := by
    intro s_a s_b m ha _ hm
    unfold cellPairFin cellPair1
    have hmax : max5 s ≤ max s_a s_b := le_trans ha (le_max_left _ _)
    have h1 := hphi_le (max s_a s_b) m hmax hm
    have hh : hinge (m - 0) = m := by rw [sub_zero]; exact hinge_eq_self hm
    rw [hh]
    linarith
  set wR := prodBranchWeight12 P B vR12 b12
  set wB := prodBranchWeight12 P B vB12 b12
  set wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
  set wRo := wR - wRB
  set wBo := wB - wRB
  set m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
  have hm12_nn : 0 ≤ m12 := by positivity
  have hwp := prodBranchWeight12_props P B vR12 vB12 b12 hB hP hv12
  have hwRB_nn : 0 ≤ wRB := hwp.1
  have hwRo_nn : 0 ≤ wRo := sub_nonneg.2 hwp.2.1
  have hwBo_nn : 0 ≤ wBo := sub_nonneg.2 hwp.2.2
  have hwR_nn : 0 ≤ wR := by linarith
  have hwB_nn : 0 ≤ wB := by linarith
  have hsR_ge : max5 s ≤ mod9SR s := le_of_lt (lt_trans hord.2.2.2.2.1 hord.2.2.2.2.2.1)
  have hsRc_ge : max5 s ≤ mod9SRcut s := le_of_lt hord.2.2.2.1
  have hsB_ge : max5 s ≤ mod9SB s := le_of_lt hord.2.2.2.2.1
  have hphiR := hphi_le (mod9SR s) m12 hsR_ge hm12_nn
  have hphiRc := hphi_le (mod9SRcut s) m12 hsRc_ge hm12_nn
  have hphiB := hphi_le (mod9SB s) m12 hsB_ge hm12_nn
  have hpairRcB := hpair_le (mod9SRcut s) (mod9SB s) m12 hsRc_ge hsB_ge hm12_nn
  have hcA_bound : ∀ m : ℚ, 0 ≤ m →
      wRB * cellPairFin s (mod9SR s) (mod9SB s) A m 0
        + wRo * cellPhiFin s (mod9SR s) A m 0
        + wBo * cellPhiFin s (mod9SB s) A m 0
      ≤ m * (wRB * cellPair1 s (mod9SR s) (mod9SB s)
             + wRo * cellPhi1 s (mod9SR s)
             + wBo * cellPhi1 s (mod9SB s)) := by
    intro m hm
    have h1 := mul_le_mul_of_nonneg_left (hpair_le (mod9SR s) (mod9SB s) m hsR_ge hsB_ge hm) hwRB_nn
    have h2 := mul_le_mul_of_nonneg_left (hphi_le (mod9SR s) m hsR_ge hm) hwRo_nn
    have h3 := mul_le_mul_of_nonneg_left (hphi_le (mod9SB s) m hsB_ge hm) hwBo_nn
    linarith
  have hsum5_le : ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
      (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) 0
       + wRo * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) 0
       + wBo * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) 0)
      ≤ (4 / 15 + 1 / 3) * m12 *
        (wRB * cellPair1 s (mod9SR s) (mod9SB s)
         + wRo * cellPhi1 s (mod9SR s)
         + wBo * cellPhi1 s (mod9SB s)) := by
    have h1 : ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
        (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) 0
         + wRo * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) 0
         + wBo * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) 0)
        ≤ ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          ((m12 * ((b5 + 1 : ℕ) : ℚ)) *
            (wRB * cellPair1 s (mod9SR s) (mod9SB s)
             + wRo * cellPhi1 s (mod9SR s)
             + wBo * cellPhi1 s (mod9SB s))) := by
      refine Finset.sum_le_sum (fun b5 _ => ?_)
      exact mul_le_mul_of_nonneg_left
        (hcA_bound (m12 * ((b5 + 1 : ℕ) : ℚ)) (by positivity))
        (prime5HighAtom_nonneg B b5)
    have h2 : ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          ((m12 * ((b5 + 1 : ℕ) : ℚ)) *
            (wRB * cellPair1 s (mod9SR s) (mod9SB s)
             + wRo * cellPhi1 s (mod9SR s)
             + wBo * cellPhi1 s (mod9SB s)))
        = (∑ b5 ∈ Finset.Icc 1 B, ((b5 + 1 : ℕ) : ℚ) * prime5HighAtom B b5)
          * (m12 * (wRB * cellPair1 s (mod9SR s) (mod9SB s)
             + wRo * cellPhi1 s (mod9SR s)
             + wBo * cellPhi1 s (mod9SB s))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b5 _ => by ring)
    rw [h2, prime5HighAtom_first_moment B hB] at h1
    have hP1_nn : 0 ≤ m12 * (wRB * cellPair1 s (mod9SR s) (mod9SB s)
        + wRo * cellPhi1 s (mod9SR s) + wBo * cellPhi1 s (mod9SB s)) := by
      have hmax_nn : 0 ≤ max5 s := by linarith [hord.2.2.1]
      have hsB_nn' : 0 ≤ mod9SB s := by linarith [hord.2.2.2.2.1]
      have hsR_nn' : 0 ≤ mod9SR s := by linarith [hord.2.2.2.2.2.1]
      have hpR_nn : 0 ≤ cellPhi1 s (mod9SR s) := by unfold cellPhi1; positivity
      have hpB_nn : 0 ≤ cellPhi1 s (mod9SB s) := by unfold cellPhi1; positivity
      have hpRB_nn : 0 ≤ cellPair1 s (mod9SR s) (mod9SB s) := by
        unfold cellPair1; rw [max_eq_left (le_of_lt hord.2.2.2.2.2.1),
          min_eq_right (le_of_lt hord.2.2.2.2.2.1)]
        have h2 : 0 ≤ mod9SB s / mod9M3 s := by positivity
        linarith
      exact mul_nonneg hm12_nn (add_nonneg (add_nonneg (mul_nonneg hwRB_nn hpRB_nn)
        (mul_nonneg hwRo_nn hpR_nn)) (mul_nonneg hwBo_nn hpB_nn))
    have h5pos : 0 ≤ 1 / (3 * (5 : ℚ) ^ B) := by positivity
    have hmul_sub := mul_nonneg h5pos hP1_nn
    linarith
  unfold cell45Term cell45Zone5
  have hlA_sub : 0 ≤ zoneLenA v5R v5B w0 - 4 / 15 := by linarith [hz.2.2.1]
  have hA_term : (zoneLenA v5R v5B w0 - 4 / 15) *
      (wRB * cellPairFin s (mod9SR s) (mod9SB s) A m12 0
       + wRo * cellPhiFin s (mod9SR s) A m12 0
       + wBo * cellPhiFin s (mod9SB s) A m12 0)
      ≤ (zoneLenA v5R v5B w0 - 4 / 15) * (m12 *
        (wRB * cellPair1 s (mod9SR s) (mod9SB s)
         + wRo * cellPhi1 s (mod9SR s)
         + wBo * cellPhi1 s (mod9SB s))) :=
    mul_le_mul_of_nonneg_left (hcA_bound m12 hm12_nn) hlA_sub
  have hB_term : zoneLenB v5R v5B w0 *
      (wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m12 0
       + wRo * cellPhiFin s (mod9SRcut s) A m12 0
       + wBo * cellPhiFin s (mod9SB s) A m12 0)
      ≤ zoneLenB v5R v5B w0 * (m12 *
        (wRB * cellPair1 s (mod9SRcut s) (mod9SB s)
         + wRo * cellPhi1 s (mod9SRcut s)
         + wBo * cellPhi1 s (mod9SB s))) := by
    have hB_in : wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m12 0
        + wRo * cellPhiFin s (mod9SRcut s) A m12 0
        + wBo * cellPhiFin s (mod9SB s) A m12 0
        ≤ m12 * (wRB * cellPair1 s (mod9SRcut s) (mod9SB s)
          + wRo * cellPhi1 s (mod9SRcut s)
          + wBo * cellPhi1 s (mod9SB s)) := by
      have h1' := mul_le_mul_of_nonneg_left hpairRcB hwRB_nn
      have h2' := mul_le_mul_of_nonneg_left hphiRc hwRo_nn
      have h3' := mul_le_mul_of_nonneg_left hphiB hwBo_nn
      linarith
    exact mul_le_mul_of_nonneg_left hB_in hz.2.2.2.2.1
  have hC_term : zoneLenC v5R v5B w0 * ((wRB + wRo) * cellPhiFin s (mod9SR s) A m12 0)
      ≤ zoneLenC v5R v5B w0 * (m12 * wR * cellPhi1 s (mod9SR s)) := by
    have hw : wRB + wRo = wR := by simp [wRo]
    rw [hw]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphiR hwR_nn) hz.2.2.2.2.2.1
    linarith
  have hD_term : zoneLenD v5R v5B w0 * ((wRB + wRo) * cellPhiFin s (mod9SRcut s) A m12 0)
      ≤ zoneLenD v5R v5B w0 * (m12 * wR * cellPhi1 s (mod9SRcut s)) := by
    have hw : wRB + wRo = wR := by simp [wRo]
    rw [hw]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphiRc hwR_nn) hz.2.2.2.2.2.2.1
    linarith
  have hE_term : zoneLenE v5R v5B * ((wRB + wBo) * cellPhiFin s (mod9SB s) A m12 0)
      ≤ zoneLenE v5R v5B * (m12 * wB * cellPhi1 s (mod9SB s)) := by
    have hw : wRB + wBo = wB := by simp [wBo]
    rw [hw]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphiB hwB_nn) hz.2.2.2.2.2.2.2.1
    linarith
  linarith

private lemma clause2d_e1 (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j)) :
    let supp : Finset (Fin 2 → ℕ) := Fintype.piFinset (fun _ : Fin 2 => Finset.range (B + 1))
    ∑ b12 ∈ supp, cell45Term P A B s v5R v5B w0 vR12 vB12 b12 0
      ≤ cell45ExactE1 P s v5R v5B w0 vR12 vB12 := by
  intro supp
  have hz := clause1a_zone_props v5R v5B w0 hv5R hv5B hv5sum hw0 hw0_le
  have hord := clause2a_mod9_ordering s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
  have hterm_le : ∀ b12 ∈ supp,
      cell45Term P A B s v5R v5B w0 vR12 vB12 b12 0
        ≤ (((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)) *
          ((zoneLenA v5R v5B w0 + 1 / 3) *
              (prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12 * cellPair1 s (mod9SR s) (mod9SB s)
               + (prodBranchWeight12 P B vR12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SR s)
               + (prodBranchWeight12 P B vB12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SB s))
           + zoneLenB v5R v5B w0 *
              (prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12 * cellPair1 s (mod9SRcut s) (mod9SB s)
               + (prodBranchWeight12 P B vR12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SRcut s)
               + (prodBranchWeight12 P B vB12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SB s))
           + zoneLenC v5R v5B w0 * prodBranchWeight12 P B vR12 b12 * cellPhi1 s (mod9SR s)
           + zoneLenD v5R v5B w0 * prodBranchWeight12 P B vR12 b12 * cellPhi1 s (mod9SRcut s)
           + zoneLenE v5R v5B * prodBranchWeight12 P B vB12 b12 * cellPhi1 s (mod9SB s)) :=
    fun b12 _ => clause2d_term_e1_bound P A B s v5R v5B w0 vR12 vB12 b12 hs hA hB hP hv5R hv5B hv5sum hw0 hw0_le hv12
  have hsum_e : ∀ v : Fin 2 → ℚ,
      ∑ b12 ∈ supp, (∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B v b12
        = ∏ j : Fin 2, ((headCap (P j) - v j) - headCap (P j) / (((P j : ℚ) - 1) * (P j : ℚ) ^ B)) := by
    intro v
    let g : Fin 2 → ℕ → ℚ := fun j b => ((b + 1 : ℕ) : ℚ) * primeBranchAtom (P j) B (v j) b
    have hfac : ∀ b12 : Fin 2 → ℕ,
        (∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B v b12
          = ∏ j : Fin 2, g j (b12 j) := by
      intro b12; unfold prodBranchWeight12; rw [Finset.prod_mul_distrib]
    simp only [hfac]
    dsimp only [supp]
    rw [← Finset.prod_univ_sum]
    refine Finset.prod_congr rfl (fun j _ => primeBranchAtom_first_moment (P j) B (v j) (hP j) hB)
  have hshift : ∀ (x₀ x₁ y₀ y₁ ε₀ ε₁ : ℚ),
      0 ≤ y₀ → y₀ ≤ x₀ → 0 ≤ y₁ → y₁ ≤ x₁ → 0 ≤ ε₀ → ε₀ ≤ y₀ → 0 ≤ ε₁ → ε₁ ≤ y₁ →
      (x₀ - ε₀) * (x₁ - ε₁) - (y₀ - ε₀) * (y₁ - ε₁) ≤ x₀ * x₁ - y₀ * y₁ := by
    intro x₀ x₁ y₀ y₁ ε₀ ε₁ _ hxy0 _ hxy1 hε0 _ hε1 _
    have hid : (x₀ * x₁ - y₀ * y₁) - ((x₀ - ε₀) * (x₁ - ε₁) - (y₀ - ε₀) * (y₁ - ε₁))
        = ε₀ * (x₁ - y₁) + ε₁ * (x₀ - y₀) := by ring
    have h1 := mul_nonneg hε0 (sub_nonneg.2 hxy1)
    have h2 := mul_nonneg hε1 (sub_nonneg.2 hxy0)
    linarith
  set eR_f := ∑ b12 ∈ supp, (∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B vR12 b12
  set eB_f := ∑ b12 ∈ supp, (∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B vB12 b12
  set eRB_f := ∑ b12 ∈ supp, (∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ))
    * prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
  set eR := ∏ j : Fin 2, (headCap (P j) - vR12 j)
  set eB := ∏ j : Fin 2, (headCap (P j) - vB12 j)
  set eRB := ∏ j : Fin 2, (headCap (P j) - max (vR12 j) (vB12 j))
  have hε_le : ∀ j : Fin 2,
      0 ≤ headCap (P j) / (((P j : ℚ) - 1) * (P j : ℚ) ^ B)
      ∧ headCap (P j) / (((P j : ℚ) - 1) * (P j : ℚ) ^ B) ≤ headCap (P j) - max (vR12 j) (vB12 j) := by
    intro j
    have hp5 : (5 : ℚ) ≤ (P j : ℚ) := by exact_mod_cast hP j
    have hcp : 0 < headCap (P j) := headCap_gt_zero (P j) (hP j)
    have hpow : (5 : ℚ) ≤ (P j : ℚ) ^ B := by
      have h1 : (P j : ℚ) ^ 1 ≤ (P j : ℚ) ^ B := pow_le_pow_right₀ (by linarith) hB
      rw [pow_one] at h1
      linarith
    have hden : (20 : ℚ) ≤ ((P j : ℚ) - 1) * (P j : ℚ) ^ B := by
      have h4 : (4 : ℚ) ≤ (P j : ℚ) - 1 := by linarith
      have hm := mul_le_mul h4 hpow (by norm_num) (by linarith)
      linarith
    have hε_hi : headCap (P j) / (((P j : ℚ) - 1) * (P j : ℚ) ^ B) ≤ headCap (P j) / 20 := by
      exact div_le_div_of_nonneg_left (le_of_lt hcp) (by norm_num) hden
    have hmax_le : max (vR12 j) (vB12 j) ≤ headBudget (P j) :=
      max_le (by linarith [(hv12 j).2.1, (hv12 j).2.2]) (by linarith [(hv12 j).1, (hv12 j).2.2])
    have hdiff : headCap (P j) - headBudget (P j) = 1 := by
      unfold headCap headBudget
      have hne : (P j : ℚ) - 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    have hcp_le : headCap (P j) ≤ 4 / 3 := by
      unfold headCap
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact ⟨by positivity, by linarith⟩
  have heRB_le : eRB_f ≤ eRB := by
    dsimp only [eRB_f, eRB]
    rw [hsum_e, Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 := hε_le 0; have h1 := hε_le 1
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have heR_le : eR_f ≤ eR := by
    dsimp only [eR_f, eR]
    rw [hsum_e, Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 := hε_le 0; have h1 := hε_le 1
    have hm0 : vR12 0 ≤ max (vR12 0) (vB12 0) := le_max_left _ _
    have hm1 : vR12 1 ≤ max (vR12 1) (vB12 1) := le_max_left _ _
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have heB_le : eB_f ≤ eB := by
    dsimp only [eB_f, eB]
    rw [hsum_e, Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 := hε_le 0; have h1 := hε_le 1
    have hm0 : vB12 0 ≤ max (vR12 0) (vB12 0) := le_max_right _ _
    have hm1 : vB12 1 ≤ max (vR12 1) (vB12 1) := le_max_right _ _
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have heRo_le : eR_f - eRB_f ≤ eR - eRB := by
    dsimp only [eR_f, eRB_f, eR, eRB]
    rw [hsum_e, hsum_e, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 := hε_le 0; have h1 := hε_le 1
    exact hshift _ _ _ _ _ _ (by linarith) (by linarith [le_max_left (vR12 0) (vB12 0)])
      (by linarith) (by linarith [le_max_left (vR12 1) (vB12 1)]) h0.1 h0.2 h1.1 h1.2
  have heBo_le : eB_f - eRB_f ≤ eB - eRB := by
    dsimp only [eB_f, eRB_f, eB, eRB]
    rw [hsum_e, hsum_e, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    have h0 := hε_le 0; have h1 := hε_le 1
    exact hshift _ _ _ _ _ _ (by linarith) (by linarith [le_max_right (vR12 0) (vB12 0)])
      (by linarith) (by linarith [le_max_right (vR12 1) (vB12 1)]) h0.1 h0.2 h1.1 h1.2
  have hphi_nn : ∀ sb : ℚ, 0 ≤ sb → 0 ≤ cellPhi1 s sb := fun sb hsb => by
    unfold cellPhi1
    have : 0 ≤ max5 s := by linarith [hord.2.2.1]
    positivity
  have hpair_nn : ∀ sa sb : ℚ, 0 ≤ sa → 0 ≤ sb → 0 ≤ cellPair1 s sa sb := fun sa sb hsa hsb => by
    unfold cellPair1
    have h1 := hphi_nn (max sa sb) (le_trans hsa (le_max_left _ _))
    have h2 : 0 ≤ min sa sb / mod9M3 s := div_nonneg (le_min hsa hsb) (le_of_lt hM3_pos)
    linarith
  have hsR_nn : 0 ≤ mod9SR s := by linarith [hord.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1]
  have hsRc_nn : 0 ≤ mod9SRcut s := by linarith [hord.2.2.1, hord.2.2.2.1]
  have hsB_nn : 0 ≤ mod9SB s := by linarith [hord.2.2.1, hord.2.2.2.2.1]
  have hsum_step := Finset.sum_le_sum hterm_le
  have hsum_exp :
      ∑ b12 ∈ supp, (((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)) *
        ((zoneLenA v5R v5B w0 + 1 / 3) *
            (prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12 * cellPair1 s (mod9SR s) (mod9SB s)
             + (prodBranchWeight12 P B vR12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SR s)
             + (prodBranchWeight12 P B vB12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SB s))
         + zoneLenB v5R v5B w0 *
            (prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12 * cellPair1 s (mod9SRcut s) (mod9SB s)
             + (prodBranchWeight12 P B vR12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SRcut s)
             + (prodBranchWeight12 P B vB12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SB s))
         + zoneLenC v5R v5B w0 * prodBranchWeight12 P B vR12 b12 * cellPhi1 s (mod9SR s)
         + zoneLenD v5R v5B w0 * prodBranchWeight12 P B vR12 b12 * cellPhi1 s (mod9SRcut s)
         + zoneLenE v5R v5B * prodBranchWeight12 P B vB12 b12 * cellPhi1 s (mod9SB s))
      = (zoneLenA v5R v5B w0 + 1 / 3) *
          (eRB_f * cellPair1 s (mod9SR s) (mod9SB s)
           + (eR_f - eRB_f) * cellPhi1 s (mod9SR s)
           + (eB_f - eRB_f) * cellPhi1 s (mod9SB s))
        + zoneLenB v5R v5B w0 *
          (eRB_f * cellPair1 s (mod9SRcut s) (mod9SB s)
           + (eR_f - eRB_f) * cellPhi1 s (mod9SRcut s)
           + (eB_f - eRB_f) * cellPhi1 s (mod9SB s))
        + zoneLenC v5R v5B w0 * eR_f * cellPhi1 s (mod9SR s)
        + zoneLenD v5R v5B w0 * eR_f * cellPhi1 s (mod9SRcut s)
        + zoneLenE v5R v5B * eB_f * cellPhi1 s (mod9SB s) := by
    have hterm_re : ∀ b12 : Fin 2 → ℕ,
        (((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)) *
          ((zoneLenA v5R v5B w0 + 1 / 3) *
              (prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12 * cellPair1 s (mod9SR s) (mod9SB s)
               + (prodBranchWeight12 P B vR12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SR s)
               + (prodBranchWeight12 P B vB12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SB s))
           + zoneLenB v5R v5B w0 *
              (prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12 * cellPair1 s (mod9SRcut s) (mod9SB s)
               + (prodBranchWeight12 P B vR12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SRcut s)
               + (prodBranchWeight12 P B vB12 b12 - prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12) * cellPhi1 s (mod9SB s))
           + zoneLenC v5R v5B w0 * prodBranchWeight12 P B vR12 b12 * cellPhi1 s (mod9SR s)
           + zoneLenD v5R v5B w0 * prodBranchWeight12 P B vR12 b12 * cellPhi1 s (mod9SRcut s)
           + zoneLenE v5R v5B * prodBranchWeight12 P B vB12 b12 * cellPhi1 s (mod9SB s))
        = ((zoneLenA v5R v5B w0 + 1 / 3) * cellPair1 s (mod9SR s) (mod9SB s)
             + zoneLenB v5R v5B w0 * cellPair1 s (mod9SRcut s) (mod9SB s)
             - (zoneLenA v5R v5B w0 + 1 / 3) * cellPhi1 s (mod9SR s)
             - (zoneLenA v5R v5B w0 + 1 / 3) * cellPhi1 s (mod9SB s)
             - zoneLenB v5R v5B w0 * cellPhi1 s (mod9SRcut s)
             - zoneLenB v5R v5B w0 * cellPhi1 s (mod9SB s))
            * ((∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12)
          + ((zoneLenA v5R v5B w0 + 1 / 3) * cellPhi1 s (mod9SR s)
             + zoneLenB v5R v5B w0 * cellPhi1 s (mod9SRcut s)
             + zoneLenC v5R v5B w0 * cellPhi1 s (mod9SR s)
             + zoneLenD v5R v5B w0 * cellPhi1 s (mod9SRcut s))
            * ((∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B vR12 b12)
          + ((zoneLenA v5R v5B w0 + 1 / 3) * cellPhi1 s (mod9SB s)
             + zoneLenB v5R v5B w0 * cellPhi1 s (mod9SB s)
             + zoneLenE v5R v5B * cellPhi1 s (mod9SB s))
            * ((∏ j : Fin 2, ((b12 j + 1 : ℕ) : ℚ)) * prodBranchWeight12 P B vB12 b12) := by
      intro b12; simp only [Fin.prod_univ_two]; ring
    simp only [hterm_re, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum_exp] at hsum_step
  refine le_trans hsum_step ?_
  unfold cell45ExactE1
  dsimp only
  have heR_eq : (headCap (P 0) - vR12 0) * (headCap (P 1) - vR12 1) = eR := by
    simp only [eR, Fin.prod_univ_two]
  have heB_eq : (headCap (P 0) - vB12 0) * (headCap (P 1) - vB12 1) = eB := by
    simp only [eB, Fin.prod_univ_two]
  have heRB_eq : (headCap (P 0) - max (vR12 0) (vB12 0)) * (headCap (P 1) - max (vR12 1) (vB12 1)) = eRB := by
    simp only [eRB, Fin.prod_univ_two]
  rw [heR_eq, heB_eq, heRB_eq]
  have hA_nn : 0 ≤ zoneLenA v5R v5B w0 + 1 / 3 := by linarith [hz.2.2.2.1]
  have hB_nn : 0 ≤ zoneLenB v5R v5B w0 := hz.2.2.2.2.1
  have hC_nn : 0 ≤ zoneLenC v5R v5B w0 := hz.2.2.2.2.2.1
  have hD_nn : 0 ≤ zoneLenD v5R v5B w0 := hz.2.2.2.2.2.2.1
  have hE_nn : 0 ≤ zoneLenE v5R v5B := hz.2.2.2.2.2.2.2.1
  have hpR := hphi_nn (mod9SR s) hsR_nn
  have hpRc := hphi_nn (mod9SRcut s) hsRc_nn
  have hpB := hphi_nn (mod9SB s) hsB_nn
  have hpRB := hpair_nn (mod9SR s) (mod9SB s) hsR_nn hsB_nn
  have hpRcB := hpair_nn (mod9SRcut s) (mod9SB s) hsRc_nn hsB_nn
  have h1 : eRB_f * cellPair1 s (mod9SR s) (mod9SB s)
      + (eR_f - eRB_f) * cellPhi1 s (mod9SR s)
      + (eB_f - eRB_f) * cellPhi1 s (mod9SB s)
      ≤ eRB * cellPair1 s (mod9SR s) (mod9SB s)
      + (eR - eRB) * cellPhi1 s (mod9SR s)
      + (eB - eRB) * cellPhi1 s (mod9SB s) := by
    have ha := mul_le_mul_of_nonneg_right heRB_le hpRB
    have hb := mul_le_mul_of_nonneg_right heRo_le hpR
    have hc := mul_le_mul_of_nonneg_right heBo_le hpB
    linarith
  have h2 : eRB_f * cellPair1 s (mod9SRcut s) (mod9SB s)
      + (eR_f - eRB_f) * cellPhi1 s (mod9SRcut s)
      + (eB_f - eRB_f) * cellPhi1 s (mod9SB s)
      ≤ eRB * cellPair1 s (mod9SRcut s) (mod9SB s)
      + (eR - eRB) * cellPhi1 s (mod9SRcut s)
      + (eB - eRB) * cellPhi1 s (mod9SB s) := by
    have ha := mul_le_mul_of_nonneg_right heRB_le hpRcB
    have hb := mul_le_mul_of_nonneg_right heRo_le hpRc
    have hc := mul_le_mul_of_nonneg_right heBo_le hpB
    linarith
  have hA_m := mul_le_mul_of_nonneg_left h1 hA_nn
  have hB_m := mul_le_mul_of_nonneg_left h2 hB_nn
  have hC_m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heR_le hC_nn) hpR
  have hD_m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heR_le hD_nn) hpRc
  have hE_m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heB_le hE_nn) hpB
  linarith

-- ============================================================================
-- Section 4: Clause (3) Proofs (`Z_5 = max(F1, F2, F3)`, `w_0 = 1/6` Kink,
--            216-Endpoint Subcase B & 81-Endpoint Subcase A Global Reductions!)
-- ============================================================================

private lemma clause3a_zone5_eq_max3 (s : Fin 5 → ℚ) (A : ℕ)
    (wRB wRo wBo m t v5R v5B w0 : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hm : 0 ≤ m)
    (hwRB : 0 ≤ wRB) (_hwRo : 0 ≤ wRo) (_hwBo : 0 ≤ wBo) (hw0 : 0 ≤ w0) :
    cell45Zone5 s A wRB wRo wBo m t v5R v5B w0
      = max (cell45Regime1 s A wRB wRo wBo m t v5R v5B w0)
            (max (cell45Regime2 s A wRB wRo wBo m t v5R v5B w0)
                 (cell45Regime3 s A wRB wRo wBo m t v5R v5B w0)) := by
  have hord := clause2a_mod9_ordering s hs
  have hsR_ge : max5 s ≤ mod9SR s := le_of_lt (lt_trans hord.2.2.2.2.1 hord.2.2.2.2.2.1)
  have hsRc_ge : max5 s ≤ mod9SRcut s := le_of_lt hord.2.2.2.1
  have hsB_ge : max5 s ≤ mod9SB s := le_of_lt hord.2.2.2.2.1
  have hpairRB_eq : cellPairFin s (mod9SR s) (mod9SB s) A m t
      = cellPhiFin s (mod9SR s) A m t + (mod9SB s / mod9M3 s) * hinge (m - t) := by
    unfold cellPairFin
    rw [max_eq_left (le_of_lt hord.2.2.2.2.2.1), min_eq_right (le_of_lt hord.2.2.2.2.2.1)]
  have hpairRcB_max :=
    (clause2b_phi_pair_props s (mod9SRcut s) (mod9SRcut s) (mod9SB s) A m t
      hs hsRc_ge hsRc_ge hsB_ge hA hm).2.2.1
  have hΔ1_nn : 0 ≤ wRB * (cellPairFin s (mod9SRcut s) (mod9SB s) A m t
      - cellPhiFin s (mod9SRcut s) A m t - (mod9SB s / mod9M3 s) * hinge (m - t)) := by
    apply mul_nonneg hwRB
    have hge : cellPhiFin s (mod9SRcut s) A m t + (mod9SB s / mod9M3 s) * hinge (m - t)
        ≤ cellPairFin s (mod9SRcut s) (mod9SB s) A m t := by
      rw [hpairRcB_max]; exact le_max_left _ _
    linarith
  have hΔ2_nn : 0 ≤ wRB * (cellPhiFin s (mod9SRcut s) A m t + cellPhiFin s (mod9SB s) A m t
      - cellPairFin s (mod9SRcut s) (mod9SB s) A m t) := by
    apply mul_nonneg hwRB
    unfold cellPairFin
    have hmin_ge : max5 s ≤ min (mod9SRcut s) (mod9SB s) := le_min hsRc_ge hsB_ge
    have hbase_min := (clause2b_phi_pair_props s (min (mod9SRcut s) (mod9SB s))
        (mod9SRcut s) (mod9SB s) A m t hs hmin_ge hsRc_ge hsB_ge hA hm).2.1
    rcases le_total (mod9SRcut s) (mod9SB s) with h | h
    · rw [min_eq_left h] at hbase_min; rw [max_eq_right h, min_eq_left h]; linarith
    · rw [min_eq_right h] at hbase_min; rw [max_eq_left h, min_eq_right h]; linarith
  unfold cell45Zone5 cell45Regime1 cell45Regime2 cell45Regime3
  unfold zoneLenA zoneLenB zoneLenC zoneLenD zoneLenE tRcut tRtop tBtop
  dsimp only
  set F1 := (1 - v5B) * (wRB * cellPairFin s (mod9SR s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SR s) A m t
        + wBo * cellPhiFin s (mod9SB s) A m t - (wRB + wRo) * cellPhiFin s (mod9SR s) A m t)
      + (1 - v5R - w0) * ((wRB + wRo) * cellPhiFin s (mod9SR s) A m t - (wRB + wRo) * cellPhiFin s (mod9SRcut s) A m t)
      + (1 - v5R) * ((wRB + wRo) * cellPhiFin s (mod9SRcut s) A m t)
  set F2 := (1 - v5R - w0) * (wRB * cellPairFin s (mod9SR s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SR s) A m t
        + wBo * cellPhiFin s (mod9SB s) A m t
        - (wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SRcut s) A m t
           + wBo * cellPhiFin s (mod9SB s) A m t))
      + (1 - v5B) * (wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SRcut s) A m t
        + wBo * cellPhiFin s (mod9SB s) A m t - (wRB + wRo) * cellPhiFin s (mod9SRcut s) A m t)
      + (1 - v5R) * ((wRB + wRo) * cellPhiFin s (mod9SRcut s) A m t)
  set F3 := (1 - v5R - w0) * (wRB * cellPairFin s (mod9SR s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SR s) A m t
        + wBo * cellPhiFin s (mod9SB s) A m t
        - (wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SRcut s) A m t
           + wBo * cellPhiFin s (mod9SB s) A m t))
      + (1 - v5R) * (wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m t + wRo * cellPhiFin s (mod9SRcut s) A m t
        + wBo * cellPhiFin s (mod9SB s) A m t - (wRB + wBo) * cellPhiFin s (mod9SB s) A m t)
      + (1 - v5B) * ((wRB + wBo) * cellPhiFin s (mod9SB s) A m t)
  have hF21 : F2 - F1 = ((1 - v5B) - (1 - v5R - w0))
      * (wRB * (cellPairFin s (mod9SRcut s) (mod9SB s) A m t
        - cellPhiFin s (mod9SRcut s) A m t - (mod9SB s / mod9M3 s) * hinge (m - t))) := by
    dsimp only [F1, F2]; rw [hpairRB_eq]; ring
  have hF32 : F3 - F2 = ((1 - v5B) - (1 - v5R))
      * (wRB * (cellPhiFin s (mod9SRcut s) A m t + cellPhiFin s (mod9SB s) A m t
        - cellPairFin s (mod9SRcut s) (mod9SB s) A m t)) := by
    dsimp only [F2, F3]; ring
  rcases le_total (1 - v5B) (1 - v5R - w0) with hB1 | hB1
  · have hB2 : 1 - v5B ≤ 1 - v5R := by linarith
    have h21 : F2 ≤ F1 := by
      have hm := mul_nonpos_of_nonpos_of_nonneg (show (1 - v5B) - (1 - v5R - w0) ≤ 0 by linarith) hΔ1_nn
      linarith [hF21]
    have h32 : F3 ≤ F2 := by
      have hm := mul_nonpos_of_nonpos_of_nonneg (show (1 - v5B) - (1 - v5R) ≤ 0 by linarith) hΔ2_nn
      linarith [hF32]
    rw [max_eq_left h32, max_eq_left h21]
    rw [min_eq_right hB1, min_eq_right hB2, max_eq_right hB1]
    rw [max_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
    dsimp only [F1]; ring
  · rcases le_total (1 - v5B) (1 - v5R) with hB2 | hB2
    · have h12 : F1 ≤ F2 := by
        have hm := mul_nonneg (show 0 ≤ (1 - v5B) - (1 - v5R - w0) by linarith) hΔ1_nn
        linarith [hF21]
      have h32 : F3 ≤ F2 := by
        have hm := mul_nonpos_of_nonpos_of_nonneg (show (1 - v5B) - (1 - v5R) ≤ 0 by linarith) hΔ2_nn
        linarith [hF32]
      rw [max_eq_left h32, max_eq_right h12]
      rw [min_eq_left hB1, min_eq_right hB2, max_eq_left hB1]
      rw [max_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith)]
      dsimp only [F2]; ring
    · have h12 : F1 ≤ F2 := by
        have hm := mul_nonneg (show 0 ≤ (1 - v5B) - (1 - v5R - w0) by linarith) hΔ1_nn
        linarith [hF21]
      have h23 : F2 ≤ F3 := by
        have hm := mul_nonneg (show 0 ≤ (1 - v5B) - (1 - v5R) by linarith) hΔ2_nn
        linarith [hF32]
      rw [max_eq_right h23, max_eq_right (le_trans h12 h23)]
      rw [min_eq_left hB1, min_eq_left hB2, max_eq_left hB1]
      rw [max_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_right (by linarith)]
      dsimp only [F3]; ring

-- Convexity of `cell45LHAtom` in `(v5R, v5B, w_main)` and in `(vR12 j, vB12 j)`:
private lemma cell45LHAtom_convex_v5w (P : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (y5_main y5_hi y1 y2 : Fin 5)
    (hP0 : 3 ≤ P 0) (hP1 : 3 ≤ P 1)
    (p₁ p₂ : ℚ × ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45LHAtom P s
        ((1 - lam) * p₁.1 + lam * p₂.1)
        ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
        ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
        vR12 vB12 y5_main y5_hi y1 y2
      ≤ (1 - lam) * cell45LHAtom P s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 y5_main y5_hi y1 y2
        + lam * cell45LHAtom P s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 y5_main y5_hi y1 y2 := by
  unfold cell45LHAtom cell45LHBase mod9Q
  dsimp only
  have hcov_eq : ∀ (a b c : ℚ),
      cell45CovMatrix P a b c vR12 vB12 y5_main y5_hi y1 y2
        = (fun i j =>
            (if j = 0 then (if i = y5_hi then (1 / 15 : ℚ) else 0)
             else if j = 1 then (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)
             else (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))
            + if j = 0 then ((if i.val < 3 then a else b) + (if i = y5_main then c else 0)) else 0) := by
    intro a b c; ext i j
    unfold cell45CovMatrix
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · by_cases hj1 : j = 1 <;> simp [hj0, hj1]
  simp only [hcov_eq]
  have haff_pt : ∀ i : Fin 5,
      (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2.1 + lam * p₂.2.1)
      + (if i = y5_main then (1 - lam) * p₁.2.2 + lam * p₂.2.2 else 0)
      = (1 - lam) * ((if i.val < 3 then p₁.1 else p₁.2.1) + (if i = y5_main then p₁.2.2 else 0))
        + lam * ((if i.val < 3 then p₂.1 else p₂.2.1) + (if i = y5_main then p₂.2.2 else 0)) := by
    intro i
    split_ifs <;> ring
  simp only [haff_pt]
  have hc := cellV12PlusDisc_convex_in_coord (P 0) (P 1) (fun i => s i / mod9M3 s)
    (fun i j =>
      if j = 0 then (if i = y5_hi then (1 / 15 : ℚ) else 0)
      else if j = 1 then (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)
      else (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))
    0 hP0 hP1
    (fun i => (if i.val < 3 then p₁.1 else p₁.2.1) + (if i = y5_main then p₁.2.2 else 0))
    (fun i => (if i.val < 3 then p₂.1 else p₂.2.1) + (if i = y5_main then p₂.2.2 else 0))
    lam hl0 hl1
  dsimp only at hc
  linarith

private lemma cell45LHAtom_convex_v12 (P : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w_main : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2)
    (y5_main y5_hi y1 y2 : Fin 5) (hP0 : 3 ≤ P 0) (hP1 : 3 ≤ P 1)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45LHAtom P s v5R v5B w_main
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        y5_main y5_hi y1 y2
      ≤ (1 - lam) * cell45LHAtom P s v5R v5B w_main
          (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) y5_main y5_hi y1 y2
        + lam * cell45LHAtom P s v5R v5B w_main
          (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) y5_main y5_hi y1 y2 := by
  unfold cell45LHAtom cell45LHBase mod9Q
  dsimp only
  fin_cases j₀
  · simp only [Fin.zero_eta]
    have hcov_eq : ∀ (a b : ℚ),
        cell45CovMatrix P v5R v5B w_main (Function.update vR12 0 a) (Function.update vB12 0 b)
          y5_main y5_hi y1 y2
        = (fun i j =>
            (if j = 0 then (if i.val < 3 then v5R else v5B) + (if i = y5_main then w_main else 0)
                + (if i = y5_hi then (1 / 15 : ℚ) else 0)
             else if j = 1 then (if i = y1 then headBudget (P 0) else 0)
             else (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))
            + if j = 1 then (if i.val < 3 then a else b) else 0) := by
      intro a b; ext i j; unfold cell45CovMatrix
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp; ring
        · simp [hj0, hj1]
    simp only [hcov_eq]
    have haff_pt : ∀ i : Fin 5,
        (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2 + lam * p₂.2)
        = (1 - lam) * (if i.val < 3 then p₁.1 else p₁.2)
          + lam * (if i.val < 3 then p₂.1 else p₂.2) := by
      intro i; split_ifs <;> ring
    simp only [haff_pt]
    have hc := cellV12PlusDisc_convex_in_coord (P 0) (P 1) (fun i => s i / mod9M3 s)
      (fun i j =>
        if j = 0 then (if i.val < 3 then v5R else v5B) + (if i = y5_main then w_main else 0)
            + (if i = y5_hi then (1 / 15 : ℚ) else 0)
        else if j = 1 then (if i = y1 then headBudget (P 0) else 0)
        else (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P 1) else 0))
      1 hP0 hP1
      (fun i => if i.val < 3 then p₁.1 else p₁.2)
      (fun i => if i.val < 3 then p₂.1 else p₂.2)
      lam hl0 hl1
    dsimp only at hc
    linarith
  · simp only [Fin.mk_one]
    have hcov_eq : ∀ (a b : ℚ),
        cell45CovMatrix P v5R v5B w_main (Function.update vR12 1 a) (Function.update vB12 1 b)
          y5_main y5_hi y1 y2
        = (fun i j =>
            (if j = 0 then (if i.val < 3 then v5R else v5B) + (if i = y5_main then w_main else 0)
                + (if i = y5_hi then (1 / 15 : ℚ) else 0)
             else if j = 1 then (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)
             else (if i = y2 then headBudget (P 1) else 0))
            + if j = 2 then (if i.val < 3 then a else b) else 0) := by
      intro a b; ext i j; unfold cell45CovMatrix
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · have hj2 : j = 2 := by fin_cases j <;> simp_all
          subst hj2; simp; ring
    simp only [hcov_eq]
    have haff_pt : ∀ i : Fin 5,
        (if i.val < 3 then (1 - lam) * p₁.1 + lam * p₂.1 else (1 - lam) * p₁.2 + lam * p₂.2)
        = (1 - lam) * (if i.val < 3 then p₁.1 else p₁.2)
          + lam * (if i.val < 3 then p₂.1 else p₂.2) := by
      intro i; split_ifs <;> ring
    simp only [haff_pt]
    have hc := cellV12PlusDisc_convex_in_coord (P 0) (P 1) (fun i => s i / mod9M3 s)
      (fun i j =>
        if j = 0 then (if i.val < 3 then v5R else v5B) + (if i = y5_main then w_main else 0)
            + (if i = y5_hi then (1 / 15 : ℚ) else 0)
        else if j = 1 then (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P 0) else 0)
        else (if i = y2 then headBudget (P 1) else 0))
      2 hP0 hP1
      (fun i => if i.val < 3 then p₁.1 else p₁.2)
      (fun i => if i.val < 3 then p₂.1 else p₂.2)
      lam hl0 hl1
    dsimp only at hc
    linarith

private lemma cell45LHAtom_M3_convex_s (P : Fin 2 → ℕ)
    (v5R v5B w_main : ℚ) (vR12 vB12 : Fin 2 → ℚ) (y5_main y5_hi y1 y2 : Fin 5)
    (hP0 : 3 ≤ P 0) (hP1 : 3 ≤ P 1)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cell45LHAtom P sM v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2
      ≤ (1 - lam) * (mod9M3 s₁ * cell45LHAtom P s₁ v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2)
        + lam * (mod9M3 s₂ * cell45LHAtom P s₂ v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM1 : 0 < mod9M3 s₁ := by linarith [(clause2a_mod9_ordering s₁ hs1).1]
  have hM2 : 0 < mod9M3 s₂ := by linarith [(clause2a_mod9_ordering s₂ hs2).1]
  have hMM : 0 < mod9M3 sM := by linarith [(clause2a_mod9_ordering sM hsM).1]
  set cov := cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2
  have hM3_formula : ∀ s : Fin 5 → ℚ, 0 < mod9M3 s →
      mod9M3 s * cell45LHAtom P s v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2
      = (∑ i : Fin 5, s i * (1 - (1 - cov i 0) * (1 - cov i 1) * (1 - cov i 2)))
        + ((∑ i : Fin 5, s i * (1 - cov i 2))
           + max (s 0 * (1 - cov 0 2) + s 1 * (1 - cov 1 2) + s 2 * (1 - cov 2 2))
                 (s 3 * (1 - cov 3 2) + s 4 * (1 - cov 4 2))
           + max5 (fun i => s i * (1 - cov i 2))) * ((1 / 3 : ℚ) * headBudget (P 0))
        + ((∑ i : Fin 5, s i * (1 - cov i 1))
           + max (s 0 * (1 - cov 0 1) + s 1 * (1 - cov 1 1) + s 2 * (1 - cov 2 1))
                 (s 3 * (1 - cov 3 1) + s 4 * (1 - cov 4 1))
           + max5 (fun i => s i * (1 - cov i 1))) * ((1 / 3 : ℚ) * headBudget (P 1))
        + ((∑ i : Fin 5, s i * (1 - cov i 0))
           + max (s 0 * (1 - cov 0 0) + s 1 * (1 - cov 1 0) + s 2 * (1 - cov 2 0))
                 (s 3 * (1 - cov 3 0) + s 4 * (1 - cov 4 0))
           + max5 (fun i => s i * (1 - cov i 0))) * (headBudget (P 0) * headBudget (P 1))
        + (1 / 18 : ℚ) * ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1))
        + (1 / 18 : ℚ) * ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1)
            + headBudget (P 0) * headBudget (P 1))
        + ((1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1))
            * (mod9M3 s + max (mod9SR s) (mod9SB s) + max5 s + 1 / 18) := by
    intro s hMs
    have hMne : mod9M3 s ≠ 0 := ne_of_gt hMs
    have hMnn : 0 ≤ mod9M3 s := le_of_lt hMs
    unfold cell45LHAtom cell45LHBase mod9M3Tot mod9A3 mod9Q cellV12PlusDisc
    dsimp only
    have hmax5_q : max5 (fun i => s i / mod9M3 s) = max5 s / mod9M3 s := by
      have := max5_smul_of_nonneg (1 / mod9M3 s) (by positivity) s
      simpa [div_eq_mul_inv, one_div, mul_comm] using this.symm
    rw [hmax5_q]
    have hv12 : mod9M3 s * ∑ i : Fin 5, s i / mod9M3 s * (1 - (1 - cov i 0) * (1 - cov i 1) * (1 - cov i 2))
        = ∑ i : Fin 5, s i * (1 - (1 - cov i 0) * (1 - cov i 1) * (1 - cov i 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by field_simp [hMne])
    have hdisc : ∀ l : Fin 3,
        mod9M3 s * ((∑ i : Fin 5, s i / mod9M3 s * (1 - cov i l))
          + max (s 0 / mod9M3 s * (1 - cov 0 l) + s 1 / mod9M3 s * (1 - cov 1 l) + s 2 / mod9M3 s * (1 - cov 2 l))
                (s 3 / mod9M3 s * (1 - cov 3 l) + s 4 / mod9M3 s * (1 - cov 4 l))
          + max5 (fun i => s i / mod9M3 s * (1 - cov i l)))
        = (∑ i : Fin 5, s i * (1 - cov i l))
          + max (s 0 * (1 - cov 0 l) + s 1 * (1 - cov 1 l) + s 2 * (1 - cov 2 l))
                (s 3 * (1 - cov 3 l) + s 4 * (1 - cov 4 l))
          + max5 (fun i => s i * (1 - cov i l)) := by
      intro l
      have h1 : mod9M3 s * ∑ i : Fin 5, s i / mod9M3 s * (1 - cov i l)
          = ∑ i : Fin 5, s i * (1 - cov i l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by field_simp [hMne])
      have h2 : mod9M3 s * max (s 0 / mod9M3 s * (1 - cov 0 l) + s 1 / mod9M3 s * (1 - cov 1 l) + s 2 / mod9M3 s * (1 - cov 2 l))
            (s 3 / mod9M3 s * (1 - cov 3 l) + s 4 / mod9M3 s * (1 - cov 4 l))
          = max (s 0 * (1 - cov 0 l) + s 1 * (1 - cov 1 l) + s 2 * (1 - cov 2 l))
                (s 3 * (1 - cov 3 l) + s 4 * (1 - cov 4 l)) := by
        rw [mul_max_of_nonneg _ _ hMnn]
        congr 1 <;> field_simp [hMne]
      have h3 : mod9M3 s * max5 (fun i => s i / mod9M3 s * (1 - cov i l))
          = max5 (fun i => s i * (1 - cov i l)) := by
        rw [max5_smul_of_nonneg _ hMnn]
        congr 1; ext i; field_simp [hMne]
      linarith
    have hbase : mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s * ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1))
          + (1 / 18 : ℚ) / mod9M3 s * ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1)
              + headBudget (P 0) * headBudget (P 1))
          + (1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1) * (1 + max (mod9QR s) (mod9QB s)
              + max5 s / mod9M3 s + (1 / 18 : ℚ) / mod9M3 s))
        = (1 / 18 : ℚ) * ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1))
          + (1 / 18 : ℚ) * ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1)
              + headBudget (P 0) * headBudget (P 1))
          + (1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1)
              * (mod9M3 s + max (mod9SR s) (mod9SB s) + max5 s + 1 / 18) := by
      have hmaxRB : mod9M3 s * max (mod9QR s) (mod9QB s) = max (mod9SR s) (mod9SB s) := by
        rw [mul_max_of_nonneg _ _ hMnn]
        unfold mod9QR mod9QB
        congr 1 <;> field_simp [hMne]
      have h1 : mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s) = 1 / 18 := by field_simp [hMne]
      have h2 : mod9M3 s * (max5 s / mod9M3 s) = max5 s := by field_simp [hMne]
      calc mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s * ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1))
            + (1 / 18 : ℚ) / mod9M3 s * ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1)
                + headBudget (P 0) * headBudget (P 1))
            + (1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1) * (1 + max (mod9QR s) (mod9QB s)
                + max5 s / mod9M3 s + (1 / 18 : ℚ) / mod9M3 s))
          = (mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s)) * ((1 / 3 : ℚ) + headBudget (P 0) + headBudget (P 1))
            + (mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s)) * ((1 / 3 : ℚ) * headBudget (P 0) + (1 / 3 : ℚ) * headBudget (P 1)
                + headBudget (P 0) * headBudget (P 1))
            + (1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1)
                * (mod9M3 s + mod9M3 s * max (mod9QR s) (mod9QB s)
                   + mod9M3 s * (max5 s / mod9M3 s) + mod9M3 s * ((1 / 18 : ℚ) / mod9M3 s)) := by ring
        _ = _ := by rw [h1, h2, hmaxRB]
    have hd0 := hdisc 0; have hd1 := hdisc 1; have hd2 := hdisc 2
    linear_combination hv12 + ((1 / 3 : ℚ) * headBudget (P 0)) * hd2
      + ((1 / 3 : ℚ) * headBudget (P 1)) * hd1
      + (headBudget (P 0) * headBudget (P 1)) * hd0 + hbase
  rw [hM3_formula sM hMM, hM3_formula s₁ hM1, hM3_formula s₂ hM2]
  have hs0_nn : 0 ≤ headBudget (P 0) := headBudget_nonneg hP0
  have hs1_nn : 0 ≤ headBudget (P 1) := headBudget_nonneg hP1
  have hlin_sum : ∀ f : Fin 5 → ℚ,
      ∑ i : Fin 5, sM i * f i = (1 - lam) * (∑ i : Fin 5, s₁ i * f i) + lam * (∑ i : Fin 5, s₂ i * f i) := by
    intro f; simp only [sM, Fin.sum_univ_five]; ring
  have hdisc_c : ∀ l : Fin 3,
      ((∑ i : Fin 5, sM i * (1 - cov i l))
       + max (sM 0 * (1 - cov 0 l) + sM 1 * (1 - cov 1 l) + sM 2 * (1 - cov 2 l))
             (sM 3 * (1 - cov 3 l) + sM 4 * (1 - cov 4 l))
       + max5 (fun i => sM i * (1 - cov i l)))
      ≤ (1 - lam) * ((∑ i : Fin 5, s₁ i * (1 - cov i l))
          + max (s₁ 0 * (1 - cov 0 l) + s₁ 1 * (1 - cov 1 l) + s₁ 2 * (1 - cov 2 l))
                (s₁ 3 * (1 - cov 3 l) + s₁ 4 * (1 - cov 4 l))
          + max5 (fun i => s₁ i * (1 - cov i l)))
        + lam * ((∑ i : Fin 5, s₂ i * (1 - cov i l))
          + max (s₂ 0 * (1 - cov 0 l) + s₂ 1 * (1 - cov 1 l) + s₂ 2 * (1 - cov 2 l))
                (s₂ 3 * (1 - cov 3 l) + s₂ 4 * (1 - cov 4 l))
          + max5 (fun i => s₂ i * (1 - cov i l))) := by
    intro l
    rw [hlin_sum]
    have hmax2_eq :
        max (sM 0 * (1 - cov 0 l) + sM 1 * (1 - cov 1 l) + sM 2 * (1 - cov 2 l))
            (sM 3 * (1 - cov 3 l) + sM 4 * (1 - cov 4 l))
        = max ((1 - lam) * (s₁ 0 * (1 - cov 0 l) + s₁ 1 * (1 - cov 1 l) + s₁ 2 * (1 - cov 2 l))
               + lam * (s₂ 0 * (1 - cov 0 l) + s₂ 1 * (1 - cov 1 l) + s₂ 2 * (1 - cov 2 l)))
              ((1 - lam) * (s₁ 3 * (1 - cov 3 l) + s₁ 4 * (1 - cov 4 l))
               + lam * (s₂ 3 * (1 - cov 3 l) + s₂ 4 * (1 - cov 4 l))) := by
      dsimp only [sM]; congr 1 <;> ring
    have hm2 := max2_convex
      (s₁ 0 * (1 - cov 0 l) + s₁ 1 * (1 - cov 1 l) + s₁ 2 * (1 - cov 2 l))
      (s₁ 3 * (1 - cov 3 l) + s₁ 4 * (1 - cov 4 l))
      (s₂ 0 * (1 - cov 0 l) + s₂ 1 * (1 - cov 1 l) + s₂ 2 * (1 - cov 2 l))
      (s₂ 3 * (1 - cov 3 l) + s₂ 4 * (1 - cov 4 l)) lam hl0 hl1
    have hm5_eq : (fun i => sM i * (1 - cov i l))
        = (fun i => (1 - lam) * (s₁ i * (1 - cov i l)) + lam * (s₂ i * (1 - cov i l))) := by
      ext i; dsimp only [sM]; ring
    have hm5 := max5_convex (fun i => s₁ i * (1 - cov i l)) (fun i => s₂ i * (1 - cov i l)) lam hl0 hl1
    rw [hmax2_eq, hm5_eq]
    linarith
  have hM3_lin : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
    unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
  have hRB_c : max (mod9SR sM) (mod9SB sM)
      ≤ (1 - lam) * max (mod9SR s₁) (mod9SB s₁) + lam * max (mod9SR s₂) (mod9SB s₂) := by
    have hR : mod9SR sM = (1 - lam) * mod9SR s₁ + lam * mod9SR s₂ := by
      unfold mod9SR; dsimp only [sM]; ring
    have hB : mod9SB sM = (1 - lam) * mod9SB s₁ + lam * mod9SB s₂ := by
      unfold mod9SB; dsimp only [sM]; ring
    rw [hR, hB]
    exact max2_convex _ _ _ _ lam hl0 hl1
  have hmax5_c : max5 sM ≤ (1 - lam) * max5 s₁ + lam * max5 s₂ := max5_convex s₁ s₂ lam hl0 hl1
  have hv12_lin := hlin_sum (fun i => 1 - (1 - cov i 0) * (1 - cov i 1) * (1 - cov i 2))
  have hc0 := hdisc_c 0; have hc1 := hdisc_c 1; have hc2 := hdisc_c 2
  have hw0 : 0 ≤ (1 / 3 : ℚ) * headBudget (P 0) := by linarith
  have hw1 : 0 ≤ (1 / 3 : ℚ) * headBudget (P 1) := by linarith
  have hw2 : 0 ≤ headBudget (P 0) * headBudget (P 1) := mul_nonneg hs0_nn hs1_nn
  have hw3 : 0 ≤ (1 / 3 : ℚ) * headBudget (P 0) * headBudget (P 1) := by nlinarith
  nlinarith

-- Convexity of `cell45Term` in `(v5R, v5B, w0)`, in `(vR12 j, vB12 j)`, and `M_3 * cell45Term` in `s`:
private lemma cell45Term_convex_v5w (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (b12 : Fin 2 → ℕ) (t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j))
    (p₁ p₂ : ℚ × ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hw1 : 0 ≤ p₁.2.2) (hw2 : 0 ≤ p₂.2.2) :
    cell45Term P A B s
        ((1 - lam) * p₁.1 + lam * p₂.1)
        ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
        ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 b12 t
      ≤ (1 - lam) * cell45Term P A B s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 b12 t
        + lam * cell45Term P A B s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 b12 t := by
  unfold cell45Term
  dsimp only
  set wR := prodBranchWeight12 P B vR12 b12
  set wB := prodBranchWeight12 P B vB12 b12
  set wRB := prodBranchWeight12 P B (fun j => max (vR12 j) (vB12 j)) b12
  set wRo := wR - wRB
  set wBo := wB - wRB
  set m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
  have hwp := prodBranchWeight12_props P B vR12 vB12 b12 hB hP hv12
  have hm12 : 0 ≤ m12 := by positivity
  have hwM : 0 ≤ (1 - lam) * p₁.2.2 + lam * p₂.2.2 := by nlinarith
  have hzM := clause3a_zone5_eq_max3 s A wRB wRo wBo m12 t
    ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
    ((1 - lam) * p₁.2.2 + lam * p₂.2.2) hs hA hm12 hwp.1 (sub_nonneg.2 hwp.2.1)
    (sub_nonneg.2 hwp.2.2) hwM
  have hz1 := clause3a_zone5_eq_max3 s A wRB wRo wBo m12 t
    p₁.1 p₁.2.1 p₁.2.2 hs hA hm12 hwp.1 (sub_nonneg.2 hwp.2.1) (sub_nonneg.2 hwp.2.2) hw1
  have hz2 := clause3a_zone5_eq_max3 s A wRB wRo wBo m12 t
    p₂.1 p₂.2.1 p₂.2.2 hs hA hm12 hwp.1 (sub_nonneg.2 hwp.2.1) (sub_nonneg.2 hwp.2.2) hw2
  have hR1 : cell45Regime1 s A wRB wRo wBo m12 t
      ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
      ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
      = (1 - lam) * cell45Regime1 s A wRB wRo wBo m12 t p₁.1 p₁.2.1 p₁.2.2
        + lam * cell45Regime1 s A wRB wRo wBo m12 t p₂.1 p₂.2.1 p₂.2.2 := by
    unfold cell45Regime1 tBtop tRcut tRtop; ring
  have hR2 : cell45Regime2 s A wRB wRo wBo m12 t
      ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
      ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
      = (1 - lam) * cell45Regime2 s A wRB wRo wBo m12 t p₁.1 p₁.2.1 p₁.2.2
        + lam * cell45Regime2 s A wRB wRo wBo m12 t p₂.1 p₂.2.1 p₂.2.2 := by
    unfold cell45Regime2 tBtop tRcut tRtop; ring
  have hR3 : cell45Regime3 s A wRB wRo wBo m12 t
      ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
      ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
      = (1 - lam) * cell45Regime3 s A wRB wRo wBo m12 t p₁.1 p₁.2.1 p₁.2.2
        + lam * cell45Regime3 s A wRB wRo wBo m12 t p₂.1 p₂.2.1 p₂.2.2 := by
    unfold cell45Regime3 tBtop tRcut tRtop; ring
  have hz_conv : cell45Zone5 s A wRB wRo wBo m12 t
      ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
      ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
      ≤ (1 - lam) * cell45Zone5 s A wRB wRo wBo m12 t p₁.1 p₁.2.1 p₁.2.2
        + lam * cell45Zone5 s A wRB wRo wBo m12 t p₂.1 p₂.2.1 p₂.2.2 := by
    rw [hzM, hz1, hz2, hR1, hR2, hR3]
    exact max3_convex _ _ _ _ _ _ lam hl0 hl1
  linarith

private lemma primeBranchAtom_aff (p B : ℕ) (b : ℕ) (x₁ x₂ lam : ℚ) :
    primeBranchAtom p B ((1 - lam) * x₁ + lam * x₂) b
      = (1 - lam) * primeBranchAtom p B x₁ b + lam * primeBranchAtom p B x₂ b := by
  unfold primeBranchAtom
  split_ifs <;> ring

private lemma primeBranchAtom_max_concave (p B : ℕ) (b : ℕ)
    (x₁ y₁ x₂ y₂ lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * primeBranchAtom p B (max x₁ y₁) b + lam * primeBranchAtom p B (max x₂ y₂) b
      ≤ primeBranchAtom p B (max ((1 - lam) * x₁ + lam * x₂) ((1 - lam) * y₁ + lam * y₂)) b := by
  have hmax : max ((1 - lam) * x₁ + lam * x₂) ((1 - lam) * y₁ + lam * y₂)
      ≤ (1 - lam) * max x₁ y₁ + lam * max x₂ y₂ := max2_convex x₁ y₁ x₂ y₂ lam hl0 hl1
  calc (1 - lam) * primeBranchAtom p B (max x₁ y₁) b + lam * primeBranchAtom p B (max x₂ y₂) b
      = primeBranchAtom p B ((1 - lam) * max x₁ y₁ + lam * max x₂ y₂) b :=
        (primeBranchAtom_aff p B b _ _ lam).symm
    _ ≤ primeBranchAtom p B (max ((1 - lam) * x₁ + lam * x₂) ((1 - lam) * y₁ + lam * y₂)) b :=
        primeBranchAtom_le_of_le p B b hmax

private lemma cell45Term_convex_v12 (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2) (b12 : Fin 2 → ℕ) (t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv12 : ∀ j, j ≠ j₀ → 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j))
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45Term P A B s v5R v5B w0
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) b12 t
      ≤ (1 - lam) * cell45Term P A B s v5R v5B w0
          (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) b12 t
        + lam * cell45Term P A B s v5R v5B w0
          (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) b12 t := by
  have hz := clause1a_zone_props v5R v5B w0 hv5R hv5B hv5sum hw0 hw0_le
  have hord := clause2a_mod9_ordering s hs
  have hsR_ge : max5 s ≤ mod9SR s := le_of_lt (lt_trans hord.2.2.2.2.1 hord.2.2.2.2.2.1)
  have hsRc_ge : max5 s ≤ mod9SRcut s := le_of_lt hord.2.2.2.1
  have hsB_ge : max5 s ≤ mod9SB s := le_of_lt hord.2.2.2.2.1
  have hrew : ∀ (wR wB wRB : ℚ) (m : ℚ), 0 ≤ m →
      (wRB * cellPairFin s (mod9SR s) (mod9SB s) A m t
        + (wR - wRB) * cellPhiFin s (mod9SR s) A m t
        + (wB - wRB) * cellPhiFin s (mod9SB s) A m t
      = wR * cellPhiFin s (mod9SR s) A m t + wB * cellPhiFin s (mod9SB s) A m t
        - wRB * (cellPhiFin s (mod9SB s) A m t - (mod9SB s / mod9M3 s) * hinge (m - t))) ∧
      (wRB * cellPairFin s (mod9SRcut s) (mod9SB s) A m t
        + (wR - wRB) * cellPhiFin s (mod9SRcut s) A m t
        + (wB - wRB) * cellPhiFin s (mod9SB s) A m t
      = wR * cellPhiFin s (mod9SRcut s) A m t + wB * cellPhiFin s (mod9SB s) A m t
        - wRB * (cellPhiFin s (min (mod9SRcut s) (mod9SB s)) A m t
                  - (min (mod9SRcut s) (mod9SB s) / mod9M3 s) * hinge (m - t))) := by
    intro wR wB wRB m _
    constructor
    · unfold cellPairFin
      rw [max_eq_left (le_of_lt hord.2.2.2.2.2.1), min_eq_right (le_of_lt hord.2.2.2.2.2.1)]
      ring
    · unfold cellPairFin
      rcases le_total (mod9SRcut s) (mod9SB s) with h | h
      · rw [max_eq_right h, min_eq_left h]; ring
      · rw [max_eq_left h, min_eq_right h]; ring
  have hcoeffA_nn : ∀ m : ℚ, 0 ≤ m →
      0 ≤ cellPhiFin s (mod9SB s) A m t - (mod9SB s / mod9M3 s) * hinge (m - t) := by
    intro m hm
    have hb := (clause2b_phi_pair_props s (mod9SB s) (mod9SB s) (mod9SB s) A m t
      hs hsB_ge hsB_ge hsB_ge hA hm).2.1
    linarith
  have hcoeffB_nn : ∀ m : ℚ, 0 ≤ m →
      0 ≤ cellPhiFin s (min (mod9SRcut s) (mod9SB s)) A m t
          - (min (mod9SRcut s) (mod9SB s) / mod9M3 s) * hinge (m - t) := by
    intro m hm
    have hmin_ge : max5 s ≤ min (mod9SRcut s) (mod9SB s) := le_min hsRc_ge hsB_ge
    have hb := (clause2b_phi_pair_props s (min (mod9SRcut s) (mod9SB s))
      (mod9SRcut s) (mod9SB s) A m t hs hmin_ge hsRc_ge hsB_ge hA hm).2.1
    linarith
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
          (max_le (by linarith [(hv12 1 (by decide)).2.1, (hv12 1 (by decide)).2.2])
            (by linarith [(hv12 1 (by decide)).1, (hv12 1 (by decide)).2.2]))
      have hc := primeBranchAtom_max_concave (P 0) B (b12 0) p₁.1 p₁.2 p₂.1 p₂.2 lam hl0 hl1
      nlinarith
    · simp only [Fin.mk_one, Fin.prod_univ_two, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      have hother_nn : 0 ≤ primeBranchAtom (P 0) B (max (vR12 0) (vB12 0)) (b12 0) :=
        primeBranchAtom_nonneg (P 0) B _ (b12 0) (hP 0) hB
          (max_le (by linarith [(hv12 0 (by decide)).2.1, (hv12 0 (by decide)).2.2])
            (by linarith [(hv12 0 (by decide)).1, (hv12 0 (by decide)).2.2]))
      have hc := primeBranchAtom_max_concave (P 1) B (b12 1) p₁.1 p₁.2 p₂.1 p₂.2 lam hl0 hl1
      nlinarith
  -- Express `cell45Term` as affine in `(wR, wB)` minus nonnegative * `wRB`:
  have hexp : ∀ (wR wB wRB : ℚ),
      let m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
      let cA1 := wRB * cellPairFin s (mod9SR s) (mod9SB s) A m12 t
                 + (wR - wRB) * cellPhiFin s (mod9SR s) A m12 t
                 + (wB - wRB) * cellPhiFin s (mod9SB s) A m12 t
      (cell45Zone5 s A wRB (wR - wRB) (wB - wRB) m12 t v5R v5B w0 - (4 / 15 : ℚ) * cA1)
        + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
            (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wR - wRB) * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wB - wRB) * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
      = wR * ((zoneLenA v5R v5B w0 - 4 / 15) * cellPhiFin s (mod9SR s) A m12 t
              + zoneLenB v5R v5B w0 * cellPhiFin s (mod9SRcut s) A m12 t
              + zoneLenC v5R v5B w0 * cellPhiFin s (mod9SR s) A m12 t
              + zoneLenD v5R v5B w0 * cellPhiFin s (mod9SRcut s) A m12 t
              + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
        + wB * ((zoneLenA v5R v5B w0 - 4 / 15) * cellPhiFin s (mod9SB s) A m12 t
              + zoneLenB v5R v5B w0 * cellPhiFin s (mod9SB s) A m12 t
              + zoneLenE v5R v5B * cellPhiFin s (mod9SB s) A m12 t
              + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
        - wRB * ((zoneLenA v5R v5B w0 - 4 / 15) * (cellPhiFin s (mod9SB s) A m12 t - (mod9SB s / mod9M3 s) * hinge (m12 - t))
              + zoneLenB v5R v5B w0 * (cellPhiFin s (min (mod9SRcut s) (mod9SB s)) A m12 t
                  - (min (mod9SRcut s) (mod9SB s) / mod9M3 s) * hinge (m12 - t))
              + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
                  (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
                   - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t))) := by
    intro wR wB wRB
    dsimp only
    set m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
    have hm12 : 0 ≤ m12 := by positivity
    have hr1 := hrew wR wB wRB m12 hm12
    have hsum5 : ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + (wR - wRB) * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + (wB - wRB) * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
        = wR * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
          + wB * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
          - wRB * (∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
              (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
               - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t))) := by
      have hpoint : ∀ b5 ∈ Finset.Icc 1 B,
          prime5HighAtom B b5 *
            (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wR - wRB) * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
             + (wB - wRB) * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
          = wR * (prime5HighAtom B b5 * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
            + wB * (prime5HighAtom B b5 * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
            - wRB * (prime5HighAtom B b5 *
                (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
                 - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t))) := by
        intro b5 _
        have hrb := (hrew wR wB wRB (m12 * ((b5 + 1 : ℕ) : ℚ)) (by positivity)).1
        rw [hrb]; ring
      rw [Finset.sum_congr rfl hpoint]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold cell45Zone5
    dsimp only
    rw [hr1.1, hr1.2, hsum5]
    ring
  unfold cell45Term
  dsimp only
  rw [hexp, hexp, hexp]
  set m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
  have hm12 : 0 ≤ m12 := by positivity
  have hK_nn : 0 ≤ (zoneLenA v5R v5B w0 - 4 / 15) *
        (cellPhiFin s (mod9SB s) A m12 t - (mod9SB s / mod9M3 s) * hinge (m12 - t))
      + zoneLenB v5R v5B w0 * (cellPhiFin s (min (mod9SRcut s) (mod9SB s)) A m12 t
          - (min (mod9SRcut s) (mod9SB s) / mod9M3 s) * hinge (m12 - t))
      + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t)) := by
    have h1 : 0 ≤ (zoneLenA v5R v5B w0 - 4 / 15) *
        (cellPhiFin s (mod9SB s) A m12 t - (mod9SB s / mod9M3 s) * hinge (m12 - t)) :=
      mul_nonneg (by linarith [hz.2.2.1]) (hcoeffA_nn m12 hm12)
    have h2 : 0 ≤ zoneLenB v5R v5B w0 * (cellPhiFin s (min (mod9SRcut s) (mod9SB s)) A m12 t
          - (min (mod9SRcut s) (mod9SB s) / mod9M3 s) * hinge (m12 - t)) :=
      mul_nonneg hz.2.2.2.2.1 (hcoeffB_nn m12 hm12)
    have h3 : 0 ≤ ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
          (cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           - (mod9SB s / mod9M3 s) * hinge (m12 * ((b5 + 1 : ℕ) : ℚ) - t)) :=
      Finset.sum_nonneg (fun b5 _ =>
        mul_nonneg (prime5HighAtom_nonneg B b5) (hcoeffA_nn _ (by positivity)))
    linarith
  have hmul_K := mul_le_mul_of_nonneg_right hwRB_conc hK_nn
  rw [hwR_aff, hwB_aff]
  linarith

private lemma cellPhiFin_M3_convex_s (A : ℕ) (m t : ℚ) (s_br : (Fin 5 → ℚ) → ℚ)
    (hA : 3 ≤ A) (hm : 0 ≤ m)
    (hlin : ∀ s₁ s₂ lam, s_br (fun i => (1 - lam) * s₁ i + lam * s₂ i) = (1 - lam) * s_br s₁ + lam * s_br s₂)
    (hge : ∀ s, Mod9CellWeights s → max5 s ≤ s_br s)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cellPhiFin sM (s_br sM) A m t
      ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (s_br s₁) A m t)
        + lam * (mod9M3 s₂ * cellPhiFin s₂ (s_br s₂) A m t) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM := (clause2b_phi_pair_props sM (s_br sM) (s_br sM) (s_br sM) A m t
    hsM (hge sM hsM) (hge sM hsM) (hge sM hsM) hA hm).1
  have h1 := (clause2b_phi_pair_props s₁ (s_br s₁) (s_br s₁) (s_br s₁) A m t
    hs1 (hge s₁ hs1) (hge s₁ hs1) (hge s₁ hs1) hA hm).1
  have h2 := (clause2b_phi_pair_props s₂ (s_br s₂) (s_br s₂) (s_br s₂) A m t
    hs2 (hge s₂ hs2) (hge s₂ hs2) (hge s₂ hs2) hA hm).1
  rw [hM, h1, h2, hlin s₁ s₂ lam]
  have hmax_c := max5_convex s₁ s₂ lam hl0 hl1
  have hcoeff : 0 ≤ hinge (3 * m - t) - hinge (2 * m - t) :=
    sub_nonneg.2 (hinge_le_hinge (by linarith))
  nlinarith

private lemma cellPairFin_M3_convex_s (A : ℕ) (m t : ℚ) (s_a s_b : (Fin 5 → ℚ) → ℚ)
    (hA : 3 ≤ A) (hm : 0 ≤ m)
    (hlinA : ∀ s₁ s₂ lam, s_a (fun i => (1 - lam) * s₁ i + lam * s₂ i) = (1 - lam) * s_a s₁ + lam * s_a s₂)
    (hlinB : ∀ s₁ s₂ lam, s_b (fun i => (1 - lam) * s₁ i + lam * s₂ i) = (1 - lam) * s_b s₁ + lam * s_b s₂)
    (hgeA : ∀ s, Mod9CellWeights s → max5 s ≤ s_a s)
    (hgeB : ∀ s, Mod9CellWeights s → max5 s ≤ s_b s)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cellPairFin sM (s_a sM) (s_b sM) A m t
      ≤ (1 - lam) * (mod9M3 s₁ * cellPairFin s₁ (s_a s₁) (s_b s₁) A m t)
        + lam * (mod9M3 s₂ * cellPairFin s₂ (s_a s₂) (s_b s₂) A m t) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM3_pair : ∀ s : Fin 5 → ℚ, Mod9CellWeights s →
      mod9M3 s * cellPairFin s (s_a s) (s_b s) A m t
        = max (mod9M3 s * cellPhiFin s (s_a s) A m t + s_b s * hinge (m - t))
              (mod9M3 s * cellPhiFin s (s_b s) A m t + s_a s * hinge (m - t)) := by
    intro s hs
    have hMpos : 0 < mod9M3 s := by linarith [(clause2a_mod9_ordering s hs).1]
    have hMne : mod9M3 s ≠ 0 := ne_of_gt hMpos
    have hp := (clause2b_phi_pair_props s (s_a s) (s_a s) (s_b s) A m t
      hs (hgeA s hs) (hgeA s hs) (hgeB s hs) hA hm).2.2.1
    rw [hp, mul_max_of_nonneg _ _ (le_of_lt hMpos)]
    congr 1
    · rw [mul_add]; congr 1; field_simp [hMne]
    · rw [mul_add]; congr 1; field_simp [hMne]
  rw [hM3_pair sM hsM, hM3_pair s₁ hs1, hM3_pair s₂ hs2]
  have hA_c := cellPhiFin_M3_convex_s A m t s_a hA hm hlinA hgeA s₁ s₂ lam hs1 hs2 hl0 hl1
  have hB_c := cellPhiFin_M3_convex_s A m t s_b hA hm hlinB hgeB s₁ s₂ lam hs1 hs2 hl0 hl1
  have hleft : mod9M3 sM * cellPhiFin sM (s_a sM) A m t + s_b sM * hinge (m - t)
      ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (s_a s₁) A m t + s_b s₁ * hinge (m - t))
        + lam * (mod9M3 s₂ * cellPhiFin s₂ (s_a s₂) A m t + s_b s₂ * hinge (m - t)) := by
    rw [hlinB s₁ s₂ lam]; linarith
  have hright : mod9M3 sM * cellPhiFin sM (s_b sM) A m t + s_a sM * hinge (m - t)
      ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (s_b s₁) A m t + s_a s₁ * hinge (m - t))
        + lam * (mod9M3 s₂ * cellPhiFin s₂ (s_b s₂) A m t + s_a s₂ * hinge (m - t)) := by
    rw [hlinA s₁ s₂ lam]; linarith
  exact le_trans (max_le_max hleft hright) (max2_convex _ _ _ _ lam hl0 hl1)

private lemma cell45Term_M3_convex_s (P : Fin 2 → ℕ) (A B : ℕ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (b12 : Fin 2 → ℕ) (t : ℚ)
    (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j))
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cell45Term P A B sM v5R v5B w0 vR12 vB12 b12 t
      ≤ (1 - lam) * (mod9M3 s₁ * cell45Term P A B s₁ v5R v5B w0 vR12 vB12 b12 t)
        + lam * (mod9M3 s₂ * cell45Term P A B s₂ v5R v5B w0 vR12 vB12 b12 t) := by
  intro sM
  have hz := clause1a_zone_props v5R v5B w0 hv5R hv5B hv5sum hw0 hw0_le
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
  have hm12_nn : 0 ≤ m12 := by positivity
  have hlinR : ∀ x y l, mod9SR (fun i => (1 - l) * x i + l * y i) = (1 - l) * mod9SR x + l * mod9SR y :=
    fun _ _ _ => by unfold mod9SR; ring
  have hlinRc : ∀ x y l, mod9SRcut (fun i => (1 - l) * x i + l * y i) = (1 - l) * mod9SRcut x + l * mod9SRcut y :=
    fun _ _ _ => by unfold mod9SRcut; ring
  have hlinB : ∀ x y l, mod9SB (fun i => (1 - l) * x i + l * y i) = (1 - l) * mod9SB x + l * mod9SB y :=
    fun _ _ _ => by unfold mod9SB; ring
  have hgeR : ∀ s, Mod9CellWeights s → max5 s ≤ mod9SR s := fun s hs =>
    le_of_lt (lt_trans (clause2a_mod9_ordering s hs).2.2.2.2.1 (clause2a_mod9_ordering s hs).2.2.2.2.2.1)
  have hgeRc : ∀ s, Mod9CellWeights s → max5 s ≤ mod9SRcut s := fun s hs =>
    le_of_lt (clause2a_mod9_ordering s hs).2.2.2.1
  have hgeB : ∀ s, Mod9CellWeights s → max5 s ≤ mod9SB s := fun s hs =>
    le_of_lt (clause2a_mod9_ordering s hs).2.2.2.2.1
  have hc_phiR : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPhiFin sM (mod9SR sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (mod9SR s₁) A m t)
          + lam * (mod9M3 s₂ * cellPhiFin s₂ (mod9SR s₂) A m t) :=
    fun m hm => cellPhiFin_M3_convex_s A m t mod9SR hA hm hlinR hgeR s₁ s₂ lam hs1 hs2 hl0 hl1
  have hc_phiRc : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPhiFin sM (mod9SRcut sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (mod9SRcut s₁) A m t)
          + lam * (mod9M3 s₂ * cellPhiFin s₂ (mod9SRcut s₂) A m t) :=
    fun m hm => cellPhiFin_M3_convex_s A m t mod9SRcut hA hm hlinRc hgeRc s₁ s₂ lam hs1 hs2 hl0 hl1
  have hc_phiB : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPhiFin sM (mod9SB sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPhiFin s₁ (mod9SB s₁) A m t)
          + lam * (mod9M3 s₂ * cellPhiFin s₂ (mod9SB s₂) A m t) :=
    fun m hm => cellPhiFin_M3_convex_s A m t mod9SB hA hm hlinB hgeB s₁ s₂ lam hs1 hs2 hl0 hl1
  have hc_pairRB : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPairFin sM (mod9SR sM) (mod9SB sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPairFin s₁ (mod9SR s₁) (mod9SB s₁) A m t)
          + lam * (mod9M3 s₂ * cellPairFin s₂ (mod9SR s₂) (mod9SB s₂) A m t) :=
    fun m hm => cellPairFin_M3_convex_s A m t mod9SR mod9SB hA hm hlinR hlinB hgeR hgeB s₁ s₂ lam hs1 hs2 hl0 hl1
  have hc_pairRcB : ∀ m : ℚ, 0 ≤ m →
      mod9M3 sM * cellPairFin sM (mod9SRcut sM) (mod9SB sM) A m t
        ≤ (1 - lam) * (mod9M3 s₁ * cellPairFin s₁ (mod9SRcut s₁) (mod9SB s₁) A m t)
          + lam * (mod9M3 s₂ * cellPairFin s₂ (mod9SRcut s₂) (mod9SB s₂) A m t) :=
    fun m hm => cellPairFin_M3_convex_s A m t mod9SRcut mod9SB hA hm hlinRc hlinB hgeRc hgeB s₁ s₂ lam hs1 hs2 hl0 hl1
  have hform : ∀ s : Fin 5 → ℚ,
      mod9M3 s * cell45Term P A B s v5R v5B w0 vR12 vB12 b12 t
        = (zoneLenA v5R v5B w0 - 4 / 15) *
            (wRB * (mod9M3 s * cellPairFin s (mod9SR s) (mod9SB s) A m12 t)
             + wRo * (mod9M3 s * cellPhiFin s (mod9SR s) A m12 t)
             + wBo * (mod9M3 s * cellPhiFin s (mod9SB s) A m12 t))
          + zoneLenB v5R v5B w0 *
            (wRB * (mod9M3 s * cellPairFin s (mod9SRcut s) (mod9SB s) A m12 t)
             + wRo * (mod9M3 s * cellPhiFin s (mod9SRcut s) A m12 t)
             + wBo * (mod9M3 s * cellPhiFin s (mod9SB s) A m12 t))
          + zoneLenC v5R v5B w0 * wR * (mod9M3 s * cellPhiFin s (mod9SR s) A m12 t)
          + zoneLenD v5R v5B w0 * wR * (mod9M3 s * cellPhiFin s (mod9SRcut s) A m12 t)
          + zoneLenE v5R v5B * wB * (mod9M3 s * cellPhiFin s (mod9SB s) A m12 t)
          + ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
              (wRB * (mod9M3 s * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
               + wRo * (mod9M3 s * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
               + wBo * (mod9M3 s * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)) := by
    intro s
    unfold cell45Term cell45Zone5
    dsimp only
    rw [mul_add, Finset.mul_sum]
    have hsum_eq : ∑ b5 ∈ Finset.Icc 1 B, mod9M3 s * (prime5HighAtom B b5 *
          (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + wRo * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + wBo * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t))
        = ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5 *
            (wRB * (mod9M3 s * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
             + wRo * (mod9M3 s * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)
             + wBo * (mod9M3 s * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)) := by
      refine Finset.sum_congr rfl (fun b5 _ => by ring)
    rw [hsum_eq]
    have hw1 : wRB + wRo = wR := by simp [wRo]
    have hw2 : wRB + wBo = wB := by simp [wBo]
    rw [hw1, hw2]
    ring
  rw [hform sM, hform s₁, hform s₂]
  have hcomb3 : ∀ (c w1 w2 w3 xM x1 x2 yM y1 y2 zM z1 z2 : ℚ),
      0 ≤ c → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 →
      xM ≤ (1 - lam) * x1 + lam * x2 →
      yM ≤ (1 - lam) * y1 + lam * y2 →
      zM ≤ (1 - lam) * z1 + lam * z2 →
      c * (w1 * xM + w2 * yM + w3 * zM)
        ≤ (1 - lam) * (c * (w1 * x1 + w2 * y1 + w3 * z1))
          + lam * (c * (w1 * x2 + w2 * y2 + w3 * z2)) := by
    intro c w1 w2 w3 xM x1 x2 yM y1 y2 zM z1 z2 hc hw1 hw2 hw3 hx hy hz'
    have h1' := mul_le_mul_of_nonneg_left hx hw1
    have h2' := mul_le_mul_of_nonneg_left hy hw2
    have h3' := mul_le_mul_of_nonneg_left hz' hw3
    have hsum' : w1 * xM + w2 * yM + w3 * zM
        ≤ (1 - lam) * (w1 * x1 + w2 * y1 + w3 * z1) + lam * (w1 * x2 + w2 * y2 + w3 * z2) := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum' hc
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
    exact hcomb3 _ wRB wRo wBo _ _ _ _ _ _ _ _ _
      (prime5HighAtom_nonneg B b5) hwRB_nn hwRo_nn hwBo_nn
      (hc_pairRB _ hmb) (hc_phiR _ hmb) (hc_phiB _ hmb)
  have h1 := hc_pairRB m12 hm12_nn
  have h2 := hc_phiR m12 hm12_nn
  have h3 := hc_phiB m12 hm12_nn
  have h4 := hc_pairRcB m12 hm12_nn
  have h5 := hc_phiRc m12 hm12_nn
  have hlA : 0 ≤ zoneLenA v5R v5B w0 - 4 / 15 := by linarith [hz.2.2.1]
  have hlB : 0 ≤ zoneLenB v5R v5B w0 := hz.2.2.2.2.1
  have hlC : 0 ≤ zoneLenC v5R v5B w0 := hz.2.2.2.2.2.1
  have hlD : 0 ≤ zoneLenD v5R v5B w0 := hz.2.2.2.2.2.2.1
  have hlE : 0 ≤ zoneLenE v5R v5B := hz.2.2.2.2.2.2.2.1
  have hA_c := hcomb3 (zoneLenA v5R v5B w0 - 4 / 15) wRB wRo wBo _ _ _ _ _ _ _ _ _
    hlA hwRB_nn hwRo_nn hwBo_nn h1 h2 h3
  have hB_c := hcomb3 (zoneLenB v5R v5B w0) wRB wRo wBo _ _ _ _ _ _ _ _ _
    hlB hwRB_nn hwRo_nn hwBo_nn h4 h5 h3
  have hC_c : zoneLenC v5R v5B w0 * wR * (mod9M3 sM * cellPhiFin sM (mod9SR sM) A m12 t)
      ≤ (1 - lam) * (zoneLenC v5R v5B w0 * wR * (mod9M3 s₁ * cellPhiFin s₁ (mod9SR s₁) A m12 t))
        + lam * (zoneLenC v5R v5B w0 * wR * (mod9M3 s₂ * cellPhiFin s₂ (mod9SR s₂) A m12 t)) := by
    have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg hlC hwR_nn); linarith
  have hD_c : zoneLenD v5R v5B w0 * wR * (mod9M3 sM * cellPhiFin sM (mod9SRcut sM) A m12 t)
      ≤ (1 - lam) * (zoneLenD v5R v5B w0 * wR * (mod9M3 s₁ * cellPhiFin s₁ (mod9SRcut s₁) A m12 t))
        + lam * (zoneLenD v5R v5B w0 * wR * (mod9M3 s₂ * cellPhiFin s₂ (mod9SRcut s₂) A m12 t)) := by
    have hm := mul_le_mul_of_nonneg_left h5 (mul_nonneg hlD hwR_nn); linarith
  have hE_c : zoneLenE v5R v5B * wB * (mod9M3 sM * cellPhiFin sM (mod9SB sM) A m12 t)
      ≤ (1 - lam) * (zoneLenE v5R v5B * wB * (mod9M3 s₁ * cellPhiFin s₁ (mod9SB s₁) A m12 t))
        + lam * (zoneLenE v5R v5B * wB * (mod9M3 s₂ * cellPhiFin s₂ (mod9SB s₂) A m12 t)) := by
    have hm := mul_le_mul_of_nonneg_left h3 (mul_nonneg hlE hwB_nn); linarith
  linarith

-- Symmetry of `sVert6` under swapping cells `1 ↔ 2`, `3 ↔ 4`, and (for Subcase A) `0 ↔ 1`:
private lemma cell45_perm_invariance (σ : Equiv.Perm (Fin 5))
    (hbranch : ∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3)
    (P : Fin 2 → ℕ) (s : Fin 5 → ℚ) (v5R v5B w_main : ℚ) (vR12 vB12 : Fin 2 → ℚ)
    (y5_main y5_hi y1 y2 : Fin 5) :
    cell45LHAtom P (s ∘ σ) v5R v5B w_main vR12 vB12 (σ.symm y5_main) (σ.symm y5_hi) (σ.symm y1) (σ.symm y2)
      = cell45LHAtom P s v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 := by
  have hM3 : mod9M3 (s ∘ σ) = mod9M3 s := by
    unfold mod9M3
    exact Equiv.sum_comp σ s
  have hmax : max5 (s ∘ σ) = max5 s := by
    apply le_antisymm
    · exact max5_le (fun i => max5_ge s (σ i))
    · exact max5_le (fun i => by
        have h := max5_ge (s ∘ σ) (σ.symm i)
        simpa using h)
  have hSR : mod9SR (s ∘ σ) = mod9SR s := by
    have hfilt : ∀ f : Fin 5 → ℚ, mod9SR f = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), f i := by
      intro f; unfold mod9SR
      have hset : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
      rw [hset]; simp [add_assoc]
    rw [hfilt, hfilt]
    refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hbranch i).2 hi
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
  have hcov : ∀ i j,
      cell45CovMatrix P v5R v5B w_main vR12 vB12 (σ.symm y5_main) (σ.symm y5_hi) (σ.symm y1) (σ.symm y2) i j
        = cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ i) j := by
    intro i j
    unfold cell45CovMatrix
    have hbr : (i.val < 3) ↔ ((σ i).val < 3) := (hbranch i).symm
    have heq_iff : ∀ y : Fin 5, (i = σ.symm y) ↔ (σ i = y) := fun y =>
      ⟨fun h => by subst h; simp, fun h => by rw [← h, σ.symm_apply_apply]⟩
    simp only [hbr, heq_iff]
  unfold cell45LHAtom cell45LHBase mod9M3Tot mod9A3 mod9Q
  dsimp only
  have hQR : mod9QR (s ∘ σ) = mod9QR s := by unfold mod9QR; rw [hSR, hM3]
  have hQB : mod9QB (s ∘ σ) = mod9QB s := by unfold mod9QB; rw [hSB, hM3]
  have hmax_q : max5 (fun i => (s ∘ σ) i / mod9M3 (s ∘ σ)) = max5 (fun i => s i / mod9M3 s) := by
    rw [hM3]; apply le_antisymm
    · exact max5_le (fun i => max5_ge (fun k => s k / mod9M3 s) (σ i))
    · exact max5_le (fun i => by have h := max5_ge (fun k => (s ∘ σ) k / mod9M3 s) (σ.symm i); simpa using h)
  rw [hmax_q, hM3, hQR, hQB]
  congr 1
  unfold cellV12PlusDisc
  dsimp only
  simp only [hcov]
  have hv12 : ∑ i : Fin 5, (s ∘ σ) i / mod9M3 s *
        (1 - (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ i) 0)
           * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ i) 1)
           * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ i) 2))
      = ∑ i : Fin 5, s i / mod9M3 s *
        (1 - (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i 0)
           * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i 1)
           * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i 2)) :=
    Equiv.sum_comp σ (fun i => s i / mod9M3 s *
      (1 - (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i 0)
         * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i 1)
         * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i 2)))
  have hdisc : ∀ l : Fin 3,
      ((∑ i : Fin 5, (s ∘ σ) i / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ i) l))
       + max ((s ∘ σ) 0 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ 0) l)
              + (s ∘ σ) 1 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ 1) l)
              + (s ∘ σ) 2 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ 2) l))
             ((s ∘ σ) 3 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ 3) l)
              + (s ∘ σ) 4 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ 4) l))
       + max5 (fun i => (s ∘ σ) i / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 (σ i) l)))
      = ((∑ i : Fin 5, s i / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i l))
       + max (s 0 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 0 l)
              + s 1 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 1 l)
              + s 2 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 2 l))
             (s 3 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 3 l)
              + s 4 / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 4 l))
       + max5 (fun i => s i / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i l))) := by
    intro l
    let F : Fin 5 → ℚ := fun i =>
      s i / mod9M3 s * (1 - cell45CovMatrix P v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2 i l)
    have h1 : ∑ i : Fin 5, F (σ i) = ∑ i : Fin 5, F i := Equiv.sum_comp σ F
    have h2 : F (σ 0) + F (σ 1) + F (σ 2) = F 0 + F 1 + F 2 := by
      have hfilt : ∀ g : Fin 5 → ℚ, g 0 + g 1 + g 2
          = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), g i := by
        intro g
        have hset : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
        rw [hset]; simp [add_assoc]
      rw [hfilt (fun i => F (σ i)), hfilt F]
      refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hbranch i).2 hi
      · intro a _ b _ hab; exact σ.injective hab
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hbranch (σ.symm j)).1 (by simpa using hj)
      · intro _ _; rfl
    have h3 : F (σ 3) + F (σ 4) = F 3 + F 4 := by
      have htot1 : (F (σ 0) + F (σ 1) + F (σ 2)) + (F (σ 3) + F (σ 4)) = ∑ i : Fin 5, F (σ i) := by
        simp [Fin.sum_univ_five]; ring
      have htot2 : (F 0 + F 1 + F 2) + (F 3 + F 4) = ∑ i : Fin 5, F i := by
        simp [Fin.sum_univ_five]; ring
      linarith
    have h4 : max5 (fun i => F (σ i)) = max5 F := by
      apply le_antisymm
      · exact max5_le (fun i => max5_ge F (σ i))
      · exact max5_le (fun i => by have h := max5_ge (fun k => F (σ k)) (σ.symm i); simpa using h)
    change (∑ i : Fin 5, F (σ i)) + max (F (σ 0) + F (σ 1) + F (σ 2)) (F (σ 3) + F (σ 4))
        + max5 (fun i => F (σ i))
      = (∑ i : Fin 5, F i) + max (F 0 + F 1 + F 2) (F 3 + F 4) + max5 F
    rw [h1, h2, h3, h4]
  rw [hv12, hdisc 0, hdisc 1, hdisc 2]

-- ============================================================================
-- Part 4: Clause 2a Standalone Lemma XIV.1 Properties & Clause 3 Secant-7
--         Convexity, M_3-Scaled Quasiconvexity, & Permutation Invariance
-- ============================================================================

private lemma secSlope_nonneg {A0 : ℚ} {lv3 : ℕ} (t : ℚ)
    (hA0 : 0 < A0) (hlv : 1 ≤ lv3) : 0 ≤ secSlope A0 lv3 t := by
  unfold secSlope
  have hM : 0 < (lv3 : ℚ) * A0 := by
    have h1 : (0 : ℚ) < (lv3 : ℚ) := by exact_mod_cast (show 0 < lv3 by omega)
    exact mul_pos h1 hA0
  have hle : hinge (A0 - t) ≤ hinge (A0 + (lv3 : ℚ) * A0 - t) :=
    hinge_le_hinge (by linarith)
  exact div_nonneg (sub_nonneg.2 hle) (le_of_lt hM)

private lemma secSlope_one_le_two {A0 : ℚ} (t : ℚ) (hA0 : 0 < A0) :
    secSlope A0 1 t ≤ secSlope A0 2 t := by
  unfold secSlope
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [div_le_div_iff₀ hA0 (by linarith)]
  have hmid : 2 * hinge (A0 + A0 - t) ≤ hinge (A0 + 2 * A0 - t) + hinge (A0 - t) := by
    unfold hinge
    have h0 : 0 ≤ max 0 (A0 + 2 * A0 - t) + max 0 (A0 - t) :=
      add_nonneg (le_max_left _ _) (le_max_left _ _)
    have h1 : 2 * (A0 + A0 - t) ≤ max 0 (A0 + 2 * A0 - t) + max 0 (A0 - t) := by
      linarith [le_max_right 0 (A0 + 2 * A0 - t), le_max_right 0 (A0 - t)]
    by_cases h : 0 ≤ A0 + A0 - t
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (le_of_not_ge h)]; linarith
  nlinarith

private lemma secant_pointwise_le {A0 t : ℚ} {lv3 : ℕ} {Z : ℚ}
    (hA0 : 0 < A0) (hlv : 1 ≤ lv3) (hZ0 : 0 ≤ Z) (hZM : Z ≤ (lv3 : ℚ) * A0) :
    hinge (A0 + Z - t) ≤ hinge (A0 - t) + secSlope A0 lv3 t * Z := by
  unfold secSlope
  set M : ℚ := (lv3 : ℚ) * A0
  have hM : 0 < M := by
    have h1 : (0 : ℚ) < (lv3 : ℚ) := by exact_mod_cast (show 0 < lv3 by omega)
    exact mul_pos h1 hA0
  have hMne : M ≠ 0 := ne_of_gt hM
  have hmul : M * hinge (A0 + Z - t)
      ≤ (M - Z) * hinge (A0 - t) + Z * hinge (A0 + M - t) := by
    by_cases h : 0 ≤ A0 + Z - t
    · have hh : hinge (A0 + Z - t) = A0 + Z - t := hinge_eq_self h
      rw [hh]
      have h1 : (M - Z) * (A0 - t) ≤ (M - Z) * hinge (A0 - t) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) (by linarith)
      have h2 : Z * (A0 + M - t) ≤ Z * hinge (A0 + M - t) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) hZ0
      linarith
    · have hh : hinge (A0 + Z - t) = 0 := max_eq_left (le_of_not_ge h)
      rw [hh, mul_zero]
      exact add_nonneg (mul_nonneg (by linarith) (hinge_nonneg _))
        (mul_nonneg hZ0 (hinge_nonneg _))
  have hrhs : M * (hinge (A0 - t) + (hinge (A0 + M - t) - hinge (A0 - t)) / M * Z)
      = (M - Z) * hinge (A0 - t) + Z * hinge (A0 + M - t) := by
    field_simp [hMne]; ring
  nlinarith

private lemma clause2a_standalone :
    (∀ (rR rB : ℕ) (c : Row), rR < 3 → rB < 3 → rR ≠ rB → 3 ∣ c.2 →
      ¬ ((3 : ℤ) ∣ (rR : ℤ) - c.1 ∧ (3 : ℤ) ∣ (rB : ℤ) - c.1)) ∧
    (∀ (s : Fin 5 → ℚ) (A_M : ℕ), Mod9CellWeights s → 3 ≤ A_M →
      (1 / 27 : ℚ) < max5 s ∧ max5 s < mod9SRcut s ∧ mod9SRcut s < mod9SR s ∧
      mod3LevelWt s (mod9SR s) A_M 1 - mod3LevelWt s (mod9SRcut s) A_M 1 = s 0 / mod9M3 s ∧
      ∀ lv3 : ℕ, 2 ≤ lv3 → mod3LevelWt s (mod9SR s) A_M lv3 = mod3LevelWt s (mod9SRcut s) A_M lv3) ∧
    (∀ (A0 t : ℚ), 0 < A0 →
      (∀ (lv3 : ℕ) (Z : ℚ), 1 ≤ lv3 → 0 ≤ Z → Z ≤ (lv3 : ℚ) * A0 →
        hinge (A0 + Z - t) ≤ hinge (A0 - t) + secSlope A0 lv3 t * Z) ∧
      (0 ≤ secSlope A0 1 t ∧ secSlope A0 1 t ≤ secSlope A0 2 t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rR rB c hR hB hne _ ⟨h1, h2⟩
    omega
  · intro s A_M hs hA
    have hord := clause2a_mod9_ordering s hs
    have hs0_pos : (0 : ℚ) < s 0 := by
      have hsum : ∑ i : Fin 5, (1 / 9 - s i) ≤ 1 / 18 := hs.2
      have hge : 1 / 9 - s 0 ≤ ∑ i : Fin 5, (1 / 9 - s i) :=
        Finset.single_le_sum (f := fun i : Fin 5 => (1 / 9 : ℚ) - s i)
          (fun i _ => sub_nonneg.2 (hs.1 i)) (Finset.mem_univ 0)
      linarith
    refine ⟨hord.2.2.1, hord.2.2.2.1, ?_, ?_, ?_⟩
    · unfold mod9SR mod9SRcut; linarith
    · unfold mod3LevelWt mod9SR mod9SRcut; simp; ring
    · intro lv3 hlv
      have hne1 : lv3 ≠ 1 := by omega
      unfold mod3LevelWt; simp [hne1]
  · intro A0 t hA0
    exact ⟨fun lv3 Z hlv hZ0 hZM => secant_pointwise_le hA0 hlv hZ0 hZM,
      secSlope_nonneg t hA0 le_rfl, secSlope_one_le_two t hA0⟩

private lemma boxA0_pos (lv5 lv1 lv2 : ℕ) : (0 : ℚ) < boxA0 lv5 lv1 lv2 := by
  unfold boxA0; positivity

private lemma primeLevelWt_aff (p B_M : ℕ) (t1 t2 lam : ℚ) (lv : ℕ) :
    primeLevelWt p B_M ((1 - lam) * t1 + lam * t2) lv
      = (1 - lam) * primeLevelWt p B_M t1 lv + lam * primeLevelWt p B_M t2 lv := by
  unfold primeLevelWt
  split_ifs <;> ring

private lemma primeLevelWt_nonneg (p B_M : ℕ) (tlen : ℚ) (lv : ℕ)
    (hp : 5 ≤ p) (_hB : 1 ≤ B_M) (ht : headCap p / (p : ℚ) ≤ tlen) :
    0 ≤ primeLevelWt p B_M tlen lv := by
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hcap_pos : 0 < headCap p := headCap_gt_zero p hp
  unfold primeLevelWt
  split_ifs with h0 h1 h2
  · linarith
  · refine mul_nonneg (le_of_lt hcap_pos) ?_
    rw [sub_nonneg]
    have hpow : (p : ℚ) ^ lv ≤ (p : ℚ) ^ (lv + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hp_pos lv]
    exact one_div_le_one_div_of_le (pow_pos hp_pos lv) hpow
  · exact div_nonneg (le_of_lt hcap_pos) (pow_nonneg (le_of_lt hp_pos) B_M)
  · exact le_rfl

private lemma headCap_div_p_le_one_sub_budget (p : ℕ) (hp : 5 ≤ p) :
    headCap p / (p : ℚ) ≤ 1 - headBudget p := by
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp2 : (p : ℚ) - 2 ≠ 0 := by linarith
  unfold headCap headBudget
  rw [sub_nonneg.symm]
  have hdiff : (1 - 1 / ((p : ℚ) - 2)) - (((p : ℚ) - 1) / ((p : ℚ) - 2)) / (p : ℚ)
      = ((p : ℚ) ^ 2 - 4 * (p : ℚ) + 1) / ((p : ℚ) * ((p : ℚ) - 2)) := by
    field_simp [hp0, hp2]; ring
  rw [hdiff]
  exact div_nonneg (by nlinarith) (by nlinarith)

private lemma secantBaseBox_aff_t5 (P_tail : Fin 2 → ℕ) (B5_M B1_M B2_M : ℕ)
    (q_br t1 t2 t a b lam : ℚ) :
    secantBaseBox P_tail B5_M B1_M B2_M q_br ((1 - lam) * a + lam * b) t1 t2 t
      = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M q_br a t1 t2 t
        + lam * secantBaseBox P_tail B5_M B1_M B2_M q_br b t1 t2 t := by
  unfold secantBaseBox
  simp only [primeLevelWt_aff]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma secantBaseBox_aff_t1 (P_tail : Fin 2 → ℕ) (B5_M B1_M B2_M : ℕ)
    (q_br t5 t2 t a b lam : ℚ) :
    secantBaseBox P_tail B5_M B1_M B2_M q_br t5 ((1 - lam) * a + lam * b) t2 t
      = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M q_br t5 a t2 t
        + lam * secantBaseBox P_tail B5_M B1_M B2_M q_br t5 b t2 t := by
  unfold secantBaseBox
  have h : ∀ lv5,
      (∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
        primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M ((1 - lam) * a + lam * b) lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t))
      = (1 - lam) * (∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
        primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M a lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t))
        + lam * (∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
        primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M b lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t)) := by
    intro lv5
    have hinner : ∀ lv1 lv2,
        primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M ((1 - lam) * a + lam * b) lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t)
        = (1 - lam) * (primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M a lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t))
          + lam * (primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M b lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t)) := by
      intro lv1 lv2; rw [primeLevelWt_aff]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma secantBaseBox_aff_t2 (P_tail : Fin 2 → ℕ) (B5_M B1_M B2_M : ℕ)
    (q_br t5 t1 t a b lam : ℚ) :
    secantBaseBox P_tail B5_M B1_M B2_M q_br t5 t1 ((1 - lam) * a + lam * b) t
      = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M q_br t5 t1 a t
        + lam * secantBaseBox P_tail B5_M B1_M B2_M q_br t5 t1 b t := by
  unfold secantBaseBox
  have hinner : ∀ lv5 lv1 lv2,
      primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M t1 lv1
        * primeLevelWt (P_tail 1) B2_M ((1 - lam) * a + lam * b) lv2 * hinge (boxA0 lv5 lv1 lv2 - t)
      = (1 - lam) * (primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M t1 lv1
          * primeLevelWt (P_tail 1) B2_M a lv2 * hinge (boxA0 lv5 lv1 lv2 - t))
        + lam * (primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M t1 lv1
          * primeLevelWt (P_tail 1) B2_M b lv2 * hinge (boxA0 lv5 lv1 lv2 - t)) := by
    intro lv5 lv1 lv2; rw [primeLevelWt_aff]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma secantBaseRcutSlice_aff_t1 (P_tail : Fin 2 → ℕ) (B1_M B2_M : ℕ)
    (q_rcut w0 t2 t a b lam : ℚ) :
    secantBaseRcutSlice P_tail B1_M B2_M q_rcut w0 ((1 - lam) * a + lam * b) t2 t
      = (1 - lam) * secantBaseRcutSlice P_tail B1_M B2_M q_rcut w0 a t2 t
        + lam * secantBaseRcutSlice P_tail B1_M B2_M q_rcut w0 b t2 t := by
  unfold secantBaseRcutSlice
  have hinner : ∀ lv1 lv2,
      primeLevelWt (P_tail 0) B1_M ((1 - lam) * a + lam * b) lv1
        * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 0 lv1 lv2 - t)
      = (1 - lam) * (primeLevelWt (P_tail 0) B1_M a lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 0 lv1 lv2 - t))
        + lam * (primeLevelWt (P_tail 0) B1_M b lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * hinge (boxA0 0 lv1 lv2 - t)) := by
    intro lv1 lv2; rw [primeLevelWt_aff]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma secantBaseRcutSlice_aff_t2 (P_tail : Fin 2 → ℕ) (B1_M B2_M : ℕ)
    (q_rcut w0 t1 t a b lam : ℚ) :
    secantBaseRcutSlice P_tail B1_M B2_M q_rcut w0 t1 ((1 - lam) * a + lam * b) t
      = (1 - lam) * secantBaseRcutSlice P_tail B1_M B2_M q_rcut w0 t1 a t
        + lam * secantBaseRcutSlice P_tail B1_M B2_M q_rcut w0 t1 b t := by
  unfold secantBaseRcutSlice
  have hinner : ∀ lv1 lv2,
      primeLevelWt (P_tail 0) B1_M t1 lv1
        * primeLevelWt (P_tail 1) B2_M ((1 - lam) * a + lam * b) lv2 * hinge (boxA0 0 lv1 lv2 - t)
      = (1 - lam) * (primeLevelWt (P_tail 0) B1_M t1 lv1
          * primeLevelWt (P_tail 1) B2_M a lv2 * hinge (boxA0 0 lv1 lv2 - t))
        + lam * (primeLevelWt (P_tail 0) B1_M t1 lv1
          * primeLevelWt (P_tail 1) B2_M b lv2 * hinge (boxA0 0 lv1 lv2 - t)) := by
    intro lv1 lv2; rw [primeLevelWt_aff]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma secantWBox_aff_t5 (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (s_br t1 t2 t : ℚ) (a b5 b1 b2 : ℕ) (x y lam : ℚ) :
    secantWBox P_tail A_M B5_M B1_M B2_M s s_br ((1 - lam) * x + lam * y) t1 t2 t a b5 b1 b2
      = (1 - lam) * secantWBox P_tail A_M B5_M B1_M B2_M s s_br x t1 t2 t a b5 b1 b2
        + lam * secantWBox P_tail A_M B5_M B1_M B2_M s s_br y t1 t2 t a b5 b1 b2 := by
  unfold secantWBox
  have hinner : ∀ lv3 lv5 lv1 lv2,
      mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M ((1 - lam) * x + lam * y) lv5
        * primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2
        * secSlope (boxA0 lv5 lv1 lv2) lv3 t
      = (1 - lam) * (mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M x lv5
          * primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2
          * secSlope (boxA0 lv5 lv1 lv2) lv3 t)
        + lam * (mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M y lv5
          * primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2
          * secSlope (boxA0 lv5 lv1 lv2) lv3 t) := by
    intro lv3 lv5 lv1 lv2; rw [primeLevelWt_aff]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma secantWBox_aff_t1 (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (s_br t5 t2 t : ℚ) (a b5 b1 b2 : ℕ) (x y lam : ℚ) :
    secantWBox P_tail A_M B5_M B1_M B2_M s s_br t5 ((1 - lam) * x + lam * y) t2 t a b5 b1 b2
      = (1 - lam) * secantWBox P_tail A_M B5_M B1_M B2_M s s_br t5 x t2 t a b5 b1 b2
        + lam * secantWBox P_tail A_M B5_M B1_M B2_M s s_br t5 y t2 t a b5 b1 b2 := by
  unfold secantWBox
  have hinner : ∀ lv3 lv5 lv1 lv2,
      mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
        * primeLevelWt (P_tail 0) B1_M ((1 - lam) * x + lam * y) lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2
        * secSlope (boxA0 lv5 lv1 lv2) lv3 t
      = (1 - lam) * (mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
          * primeLevelWt (P_tail 0) B1_M x lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2
          * secSlope (boxA0 lv5 lv1 lv2) lv3 t)
        + lam * (mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
          * primeLevelWt (P_tail 0) B1_M y lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2
          * secSlope (boxA0 lv5 lv1 lv2) lv3 t) := by
    intro lv3 lv5 lv1 lv2; rw [primeLevelWt_aff]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma secantWBox_aff_t2 (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (s_br t5 t1 t : ℚ) (a b5 b1 b2 : ℕ) (x y lam : ℚ) :
    secantWBox P_tail A_M B5_M B1_M B2_M s s_br t5 t1 ((1 - lam) * x + lam * y) t a b5 b1 b2
      = (1 - lam) * secantWBox P_tail A_M B5_M B1_M B2_M s s_br t5 t1 x t a b5 b1 b2
        + lam * secantWBox P_tail A_M B5_M B1_M B2_M s s_br t5 t1 y t a b5 b1 b2 := by
  unfold secantWBox
  have hinner : ∀ lv3 lv5 lv1 lv2,
      mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
        * primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M ((1 - lam) * x + lam * y) lv2
        * secSlope (boxA0 lv5 lv1 lv2) lv3 t
      = (1 - lam) * (mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
          * primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M x lv2
          * secSlope (boxA0 lv5 lv1 lv2) lv3 t)
        + lam * (mod3LevelWt s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
          * primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M y lv2
          * secSlope (boxA0 lv5 lv1 lv2) lv3 t) := by
    intro lv3 lv5 lv1 lv2; rw [primeLevelWt_aff]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma secantWRcutSlice_aff_t1 (P_tail : Fin 2 → ℕ) (A_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (w0 t2 t : ℚ) (a b5 b1 b2 : ℕ) (x y lam : ℚ) :
    secantWRcutSlice P_tail A_M B1_M B2_M s w0 ((1 - lam) * x + lam * y) t2 t a b5 b1 b2
      = (1 - lam) * secantWRcutSlice P_tail A_M B1_M B2_M s w0 x t2 t a b5 b1 b2
        + lam * secantWRcutSlice P_tail A_M B1_M B2_M s w0 y t2 t a b5 b1 b2 := by
  unfold secantWRcutSlice
  split_ifs
  · have hinner : ∀ lv3 lv1 lv2,
        mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M ((1 - lam) * x + lam * y) lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t
        = (1 - lam) * (mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M x lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t)
          + lam * (mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M y lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t) := by
      intro lv3 lv1 lv2; rw [primeLevelWt_aff]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  · ring

private lemma secantWRcutSlice_aff_t2 (P_tail : Fin 2 → ℕ) (A_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (w0 t1 t : ℚ) (a b5 b1 b2 : ℕ) (x y lam : ℚ) :
    secantWRcutSlice P_tail A_M B1_M B2_M s w0 t1 ((1 - lam) * x + lam * y) t a b5 b1 b2
      = (1 - lam) * secantWRcutSlice P_tail A_M B1_M B2_M s w0 t1 x t a b5 b1 b2
        + lam * secantWRcutSlice P_tail A_M B1_M B2_M s w0 t1 y t a b5 b1 b2 := by
  unfold secantWRcutSlice
  split_ifs
  · have hinner : ∀ lv3 lv1 lv2,
        mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M t1 lv1
          * primeLevelWt (P_tail 1) B2_M ((1 - lam) * x + lam * y) lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t
        = (1 - lam) * (mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M t1 lv1
            * primeLevelWt (P_tail 1) B2_M x lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t)
          + lam * (mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M t1 lv1
            * primeLevelWt (P_tail 1) B2_M y lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t) := by
      intro lv3 lv1 lv2; rw [primeLevelWt_aff]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  · ring

private lemma secantStage7_convex_v5w (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (p₁ p₂ : ℚ × ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    secantStage7 P_tail A_M B5_M B1_M B2_M s
        ((1 - lam) * p₁.1 + lam * p₂.1)
        ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
        ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 t
      ≤ (1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 t
        + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 t := by
  unfold secantStage7
  have htR : 1 - ((1 - lam) * p₁.1 + lam * p₂.1) - ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
      = (1 - lam) * (1 - p₁.1 - p₁.2.2) + lam * (1 - p₂.1 - p₂.2.2) := by ring
  have htB : 1 - ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
      = (1 - lam) * (1 - p₁.2.1) + lam * (1 - p₂.2.1) := by ring
  have hb1 : secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s)
        (1 - ((1 - lam) * p₁.1 + lam * p₂.1) - ((1 - lam) * p₁.2.2 + lam * p₂.2.2))
        (1 - vR12 0) (1 - vR12 1) t
      = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - p₁.1 - p₁.2.2) (1 - vR12 0) (1 - vR12 1) t
        + lam * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - p₂.1 - p₂.2.2) (1 - vR12 0) (1 - vR12 1) t := by
    rw [htR, secantBaseBox_aff_t5]
  have hb2 : secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s)
        ((1 - lam) * p₁.2.2 + lam * p₂.2.2) (1 - vR12 0) (1 - vR12 1) t
      = (1 - lam) * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) p₁.2.2 (1 - vR12 0) (1 - vR12 1) t
        + lam * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) p₂.2.2 (1 - vR12 0) (1 - vR12 1) t := by
    unfold secantBaseRcutSlice; ring
  have hb3 : secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s)
        (1 - ((1 - lam) * p₁.2.1 + lam * p₂.2.1)) (1 - vB12 0) (1 - vB12 1) t
      = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - p₁.2.1) (1 - vB12 0) (1 - vB12 1) t
        + lam * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - p₂.2.1) (1 - vB12 0) (1 - vB12 1) t := by
    rw [htB, secantBaseBox_aff_t5]
  have hsum :
      (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
        ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
          max (secantWR P_tail A_M B5_M B1_M B2_M s ((1 - lam) * p₁.1 + lam * p₂.1)
                ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 t a b5 b1 b2)
              (secantWB P_tail A_M B5_M B1_M B2_M s ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
                vB12 t a b5 b1 b2))
      ≤ (1 - lam) * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (secantWR P_tail A_M B5_M B1_M B2_M s p₁.1 p₁.2.2 vR12 t a b5 b1 b2)
                (secantWB P_tail A_M B5_M B1_M B2_M s p₁.2.1 vB12 t a b5 b1 b2))
        + lam * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (secantWR P_tail A_M B5_M B1_M B2_M s p₂.1 p₂.2.2 vR12 t a b5 b1 b2)
                (secantWB P_tail A_M B5_M B1_M B2_M s p₂.2.1 vB12 t a b5 b1 b2)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b5 _ =>
      Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
    have hWR : secantWR P_tail A_M B5_M B1_M B2_M s ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 t a b5 b1 b2
        = (1 - lam) * secantWR P_tail A_M B5_M B1_M B2_M s p₁.1 p₁.2.2 vR12 t a b5 b1 b2
          + lam * secantWR P_tail A_M B5_M B1_M B2_M s p₂.1 p₂.2.2 vR12 t a b5 b1 b2 := by
      unfold secantWR
      rw [htR, secantWBox_aff_t5]
      have hcut : secantWRcutSlice P_tail A_M B1_M B2_M s ((1 - lam) * p₁.2.2 + lam * p₂.2.2)
            (1 - vR12 0) (1 - vR12 1) t a b5 b1 b2
          = (1 - lam) * secantWRcutSlice P_tail A_M B1_M B2_M s p₁.2.2 (1 - vR12 0) (1 - vR12 1) t a b5 b1 b2
            + lam * secantWRcutSlice P_tail A_M B1_M B2_M s p₂.2.2 (1 - vR12 0) (1 - vR12 1) t a b5 b1 b2 := by
        unfold secantWRcutSlice; split_ifs <;> ring
      linarith
    have hWB : secantWB P_tail A_M B5_M B1_M B2_M s ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
          vB12 t a b5 b1 b2
        = (1 - lam) * secantWB P_tail A_M B5_M B1_M B2_M s p₁.2.1 vB12 t a b5 b1 b2
          + lam * secantWB P_tail A_M B5_M B1_M B2_M s p₂.2.1 vB12 t a b5 b1 b2 := by
      unfold secantWB; rw [htB, secantWBox_aff_t5]
    rw [hWR, hWB]
    exact max2_convex _ _ _ _ lam hl0 hl1
  linarith

private lemma secantStage7_convex_v12 (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2) (t : ℚ)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) t
      ≤ (1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0
          (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) t
        + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0
          (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) t := by
  have ht1 : 1 - ((1 - lam) * p₁.1 + lam * p₂.1) = (1 - lam) * (1 - p₁.1) + lam * (1 - p₂.1) := by ring
  have ht2 : 1 - ((1 - lam) * p₁.2 + lam * p₂.2) = (1 - lam) * (1 - p₁.2) + lam * (1 - p₂.2) := by ring
  unfold secantStage7
  fin_cases j₀
  · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hb1 : secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0)
          (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) (1 - vR12 1) t
        = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0) (1 - p₁.1) (1 - vR12 1) t
          + lam * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0) (1 - p₂.1) (1 - vR12 1) t := by
      rw [ht1, secantBaseBox_aff_t1]
    have hb2 : secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0
          (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) (1 - vR12 1) t
        = (1 - lam) * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - p₁.1) (1 - vR12 1) t
          + lam * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - p₂.1) (1 - vR12 1) t := by
      rw [ht1, secantBaseRcutSlice_aff_t1]
    have hb3 : secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B)
          (1 - ((1 - lam) * p₁.2 + lam * p₂.2)) (1 - vB12 1) t
        = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B) (1 - p₁.2) (1 - vB12 1) t
          + lam * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B) (1 - p₂.2) (1 - vB12 1) t := by
      rw [ht2, secantBaseBox_aff_t1]
    have hsum :
        (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0
                  (Function.update vR12 0 ((1 - lam) * p₁.1 + lam * p₂.1)) t a b5 b1 b2)
                (secantWB P_tail A_M B5_M B1_M B2_M s v5B
                  (Function.update vB12 0 ((1 - lam) * p₁.2 + lam * p₂.2)) t a b5 b1 b2))
        ≤ (1 - lam) * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 0 p₁.1) t a b5 b1 b2)
                  (secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 0 p₁.2) t a b5 b1 b2))
          + lam * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 0 p₂.1) t a b5 b1 b2)
                  (secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 0 p₂.2) t a b5 b1 b2)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b5 _ =>
        Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
      have hWR : secantWR P_tail A_M B5_M B1_M B2_M s v5R w0
            (Function.update vR12 0 ((1 - lam) * p₁.1 + lam * p₂.1)) t a b5 b1 b2
          = (1 - lam) * secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 0 p₁.1) t a b5 b1 b2
            + lam * secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 0 p₂.1) t a b5 b1 b2 := by
        unfold secantWR
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [ht1, secantWBox_aff_t1, secantWRcutSlice_aff_t1]; ring
      have hWB : secantWB P_tail A_M B5_M B1_M B2_M s v5B
            (Function.update vB12 0 ((1 - lam) * p₁.2 + lam * p₂.2)) t a b5 b1 b2
          = (1 - lam) * secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 0 p₁.2) t a b5 b1 b2
            + lam * secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 0 p₂.2) t a b5 b1 b2 := by
        unfold secantWB
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [ht2, secantWBox_aff_t1]
      rw [hWR, hWB]
      exact max2_convex _ _ _ _ lam hl0 hl1
    linarith
  · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hb1 : secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0)
          (1 - vR12 0) (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) t
        = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0) (1 - vR12 0) (1 - p₁.1) t
          + lam * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0) (1 - vR12 0) (1 - p₂.1) t := by
      rw [ht1, secantBaseBox_aff_t2]
    have hb2 : secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0
          (1 - vR12 0) (1 - ((1 - lam) * p₁.1 + lam * p₂.1)) t
        = (1 - lam) * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - vR12 0) (1 - p₁.1) t
          + lam * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - vR12 0) (1 - p₂.1) t := by
      rw [ht1, secantBaseRcutSlice_aff_t2]
    have hb3 : secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B)
          (1 - vB12 0) (1 - ((1 - lam) * p₁.2 + lam * p₂.2)) t
        = (1 - lam) * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B) (1 - vB12 0) (1 - p₁.2) t
          + lam * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B) (1 - vB12 0) (1 - p₂.2) t := by
      rw [ht2, secantBaseBox_aff_t2]
    have hsum :
        (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0
                  (Function.update vR12 1 ((1 - lam) * p₁.1 + lam * p₂.1)) t a b5 b1 b2)
                (secantWB P_tail A_M B5_M B1_M B2_M s v5B
                  (Function.update vB12 1 ((1 - lam) * p₁.2 + lam * p₂.2)) t a b5 b1 b2))
        ≤ (1 - lam) * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 1 p₁.1) t a b5 b1 b2)
                  (secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 1 p₁.2) t a b5 b1 b2))
          + lam * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 1 p₂.1) t a b5 b1 b2)
                  (secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 1 p₂.2) t a b5 b1 b2)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b5 _ =>
        Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
      have hWR : secantWR P_tail A_M B5_M B1_M B2_M s v5R w0
            (Function.update vR12 1 ((1 - lam) * p₁.1 + lam * p₂.1)) t a b5 b1 b2
          = (1 - lam) * secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 1 p₁.1) t a b5 b1 b2
            + lam * secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 (Function.update vR12 1 p₂.1) t a b5 b1 b2 := by
        unfold secantWR
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rw [ht1, secantWBox_aff_t2, secantWRcutSlice_aff_t2]; ring
      have hWB : secantWB P_tail A_M B5_M B1_M B2_M s v5B
            (Function.update vB12 1 ((1 - lam) * p₁.2 + lam * p₂.2)) t a b5 b1 b2
          = (1 - lam) * secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 1 p₁.2) t a b5 b1 b2
            + lam * secantWB P_tail A_M B5_M B1_M B2_M s v5B (Function.update vB12 1 p₂.2) t a b5 b1 b2 := by
        unfold secantWB
        simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rw [ht2, secantWBox_aff_t2]
      rw [hWR, hWB]
      exact max2_convex _ _ _ _ lam hl0 hl1
    linarith

private lemma mod3LevelWt_M3_sum_convex (A_M a : ℕ) (A0 t : ℚ)
    (hA_M : 3 ≤ A_M) (ha : 1 ≤ a) (hA0 : 0 < A0)
    (s_br : (Fin 5 → ℚ) → ℚ) (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hlin : s_br (fun i => (1 - lam) * s₁ i + lam * s₂ i) = (1 - lam) * s_br s₁ + lam * s_br s₂) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    (∑ lv3 ∈ Finset.Icc a A_M, mod9M3 sM * mod3LevelWt sM (s_br sM) A_M lv3 * secSlope A0 lv3 t)
      ≤ (1 - lam) * (∑ lv3 ∈ Finset.Icc a A_M, mod9M3 s₁ * mod3LevelWt s₁ (s_br s₁) A_M lv3 * secSlope A0 lv3 t)
        + lam * (∑ lv3 ∈ Finset.Icc a A_M, mod9M3 s₂ * mod3LevelWt s₂ (s_br s₂) A_M lv3 * secSlope A0 lv3 t) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM1 : mod9M3 s₁ ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering s₁ hs1).1])
  have hM2 : mod9M3 s₂ ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering s₂ hs2).1])
  have hMM : mod9M3 sM ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering sM hsM).1])
  have hwt_eval : ∀ (s : Fin 5 → ℚ), mod9M3 s ≠ 0 → ∀ lv3 : ℕ,
      mod9M3 s * mod3LevelWt s (s_br s) A_M lv3 =
        if lv3 = 1 then s_br s - max5 s
        else if lv3 = 2 then max5 s - 1 / 27
        else if 3 ≤ lv3 ∧ lv3 < A_M then 1 / (3 : ℚ) ^ lv3 - 1 / (3 : ℚ) ^ (lv3 + 1)
        else if lv3 = A_M then 1 / (3 : ℚ) ^ A_M
        else 0 := by
    intro s hM lv3
    unfold mod3LevelWt; dsimp only
    split_ifs
    · field_simp [hM]
    · field_simp [hM]
    · field_simp [hM]
    · field_simp [hM]
    · simp
  have htail_const : ∀ lv3 ∈ Finset.Icc 3 A_M,
      mod9M3 sM * mod3LevelWt sM (s_br sM) A_M lv3 * secSlope A0 lv3 t
      = (1 - lam) * (mod9M3 s₁ * mod3LevelWt s₁ (s_br s₁) A_M lv3 * secSlope A0 lv3 t)
        + lam * (mod9M3 s₂ * mod3LevelWt s₂ (s_br s₂) A_M lv3 * secSlope A0 lv3 t) := by
    intro lv3 hlv
    have hge3 : 3 ≤ lv3 := (Finset.mem_Icc.mp hlv).1
    have hne1 : lv3 ≠ 1 := by omega
    have hne2 : lv3 ≠ 2 := by omega
    rw [hwt_eval sM hMM lv3, hwt_eval s₁ hM1 lv3, hwt_eval s₂ hM2 lv3]
    simp only [hne1, hne2, ↓reduceIte]; ring
  have hmax5_c := max5_convex s₁ s₂ lam hl0 hl1
  have hs1_nn := secSlope_nonneg (lv3 := 1) t hA0 le_rfl
  have hs2_ge := secSlope_one_le_two t hA0
  have hs2_nn : 0 ≤ secSlope A0 2 t := le_trans hs1_nn hs2_ge
  by_cases ha1 : a = 1
  · subst ha1
    have hsplit : ∀ f : ℕ → ℚ,
        ∑ lv3 ∈ Finset.Icc 1 A_M, f lv3 = f 1 + f 2 + ∑ lv3 ∈ Finset.Icc 3 A_M, f lv3 := by
      intro f
      have h1 : Finset.Icc 1 A_M = insert 1 (Finset.Icc 2 A_M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 2 A_M = insert 2 (Finset.Icc 3 A_M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]; ring
    rw [hsplit, hsplit, hsplit]
    have htail_sum :
        (∑ lv3 ∈ Finset.Icc 3 A_M, mod9M3 sM * mod3LevelWt sM (s_br sM) A_M lv3 * secSlope A0 lv3 t)
        = (1 - lam) * (∑ lv3 ∈ Finset.Icc 3 A_M, mod9M3 s₁ * mod3LevelWt s₁ (s_br s₁) A_M lv3 * secSlope A0 lv3 t)
          + lam * (∑ lv3 ∈ Finset.Icc 3 A_M, mod9M3 s₂ * mod3LevelWt s₂ (s_br s₂) A_M lv3 * secSlope A0 lv3 t) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl htail_const
    rw [hwt_eval sM hMM 1, hwt_eval sM hMM 2, hwt_eval s₁ hM1 1, hwt_eval s₁ hM1 2,
      hwt_eval s₂ hM2 1, hwt_eval s₂ hM2 2]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
    have hdiff : 0 ≤ secSlope A0 2 t - secSlope A0 1 t := sub_nonneg.2 hs2_ge
    nlinarith
  · by_cases ha2 : a = 2
    · subst ha2
      have hsplit : ∀ f : ℕ → ℚ,
          ∑ lv3 ∈ Finset.Icc 2 A_M, f lv3 = f 2 + ∑ lv3 ∈ Finset.Icc 3 A_M, f lv3 := by
        intro f
        have h2 : Finset.Icc 2 A_M = insert 2 (Finset.Icc 3 A_M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h2, Finset.sum_insert (by simp)]
      rw [hsplit, hsplit, hsplit]
      have htail_sum :
          (∑ lv3 ∈ Finset.Icc 3 A_M, mod9M3 sM * mod3LevelWt sM (s_br sM) A_M lv3 * secSlope A0 lv3 t)
          = (1 - lam) * (∑ lv3 ∈ Finset.Icc 3 A_M, mod9M3 s₁ * mod3LevelWt s₁ (s_br s₁) A_M lv3 * secSlope A0 lv3 t)
            + lam * (∑ lv3 ∈ Finset.Icc 3 A_M, mod9M3 s₂ * mod3LevelWt s₂ (s_br s₂) A_M lv3 * secSlope A0 lv3 t) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl htail_const
      rw [hwt_eval sM hMM 2, hwt_eval s₁ hM1 2, hwt_eval s₂ hM2 2]
      simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
      nlinarith
    · have ha3 : 3 ≤ a := by omega
      have hsub : ∀ lv3 ∈ Finset.Icc a A_M, lv3 ∈ Finset.Icc 3 A_M := fun lv3 h =>
        Finset.mem_Icc.mpr ⟨le_trans ha3 (Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2⟩
      have heq :
          (∑ lv3 ∈ Finset.Icc a A_M, mod9M3 sM * mod3LevelWt sM (s_br sM) A_M lv3 * secSlope A0 lv3 t)
          = (1 - lam) * (∑ lv3 ∈ Finset.Icc a A_M, mod9M3 s₁ * mod3LevelWt s₁ (s_br s₁) A_M lv3 * secSlope A0 lv3 t)
            + lam * (∑ lv3 ∈ Finset.Icc a A_M, mod9M3 s₂ * mod3LevelWt s₂ (s_br s₂) A_M lv3 * secSlope A0 lv3 t) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun lv3 h => htail_const lv3 (hsub lv3 h))
      linarith

private lemma secantWBox_M3_convex_s (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (t5 t1 t2 t : ℚ) (a b5 b1 b2 : ℕ)
    (hP0 : 5 ≤ P_tail 0) (hP1 : 5 ≤ P_tail 1)
    (hA_M : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M) (ha : 1 ≤ a)
    (ht5 : headCap 5 / 5 ≤ t5) (ht1 : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ t1)
    (ht2 : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ t2)
    (s_br : (Fin 5 → ℚ) → ℚ) (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hlin : s_br (fun i => (1 - lam) * s₁ i + lam * s₂ i) = (1 - lam) * s_br s₁ + lam * s_br s₂) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * secantWBox P_tail A_M B5_M B1_M B2_M sM (s_br sM) t5 t1 t2 t a b5 b1 b2
      ≤ (1 - lam) * (mod9M3 s₁ * secantWBox P_tail A_M B5_M B1_M B2_M s₁ (s_br s₁) t5 t1 t2 t a b5 b1 b2)
        + lam * (mod9M3 s₂ * secantWBox P_tail A_M B5_M B1_M B2_M s₂ (s_br s₂) t5 t1 t2 t a b5 b1 b2) := by
  intro sM
  have hre : ∀ s : Fin 5 → ℚ,
      mod9M3 s * secantWBox P_tail A_M B5_M B1_M B2_M s (s_br s) t5 t1 t2 t a b5 b1 b2
      = ∑ lv5 ∈ Finset.Icc b5 B5_M, ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M,
          (primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M t1 lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2) *
            (∑ lv3 ∈ Finset.Icc a A_M,
              mod9M3 s * mod3LevelWt s (s_br s) A_M lv3 * secSlope (boxA0 lv5 lv1 lv2) lv3 t) := by
    intro s
    unfold secantWBox
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lv5 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lv1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lv2 _ => ?_
    refine Finset.sum_congr rfl fun lv3 _ => by ring
  rw [hre sM, hre s₁, hre s₂]
  have hpush3 : ∀ (c : ℚ) (f : ℕ → ℕ → ℕ → ℚ),
      c * (∑ lv5 ∈ Finset.Icc b5 B5_M, ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, f lv5 lv1 lv2)
        = ∑ lv5 ∈ Finset.Icc b5 B5_M, ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, c * f lv5 lv1 lv2 := by
    intro c f
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
  rw [hpush3, hpush3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun lv5 _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun lv1 _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun lv2 _ => ?_
  have hw_nn : 0 ≤ primeLevelWt 5 B5_M t5 lv5 * primeLevelWt (P_tail 0) B1_M t1 lv1
      * primeLevelWt (P_tail 1) B2_M t2 lv2 :=
    mul_nonneg (mul_nonneg (primeLevelWt_nonneg 5 B5_M t5 lv5 (by decide) hB5 ht5)
      (primeLevelWt_nonneg (P_tail 0) B1_M t1 lv1 hP0 hB1 ht1))
      (primeLevelWt_nonneg (P_tail 1) B2_M t2 lv2 hP1 hB2 ht2)
  have hc := mod3LevelWt_M3_sum_convex A_M a (boxA0 lv5 lv1 lv2) t hA_M ha
    (boxA0_pos lv5 lv1 lv2) s_br s₁ s₂ lam hs1 hs2 hl0 hl1 hlin
  dsimp only [sM]
  dsimp only at hc
  exact le_trans (mul_le_mul_of_nonneg_left hc hw_nn) (le_of_eq (by ring))

private lemma secantWRcutSlice_M3_convex_s (P_tail : Fin 2 → ℕ) (A_M B1_M B2_M : ℕ)
    (w0 t1 t2 t : ℚ) (a b5 b1 b2 : ℕ)
    (hP0 : 5 ≤ P_tail 0) (hP1 : 5 ≤ P_tail 1)
    (hA_M : 3 ≤ A_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M) (ha : 1 ≤ a) (hw0 : 0 ≤ w0)
    (ht1 : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ t1)
    (ht2 : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ t2)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * secantWRcutSlice P_tail A_M B1_M B2_M sM w0 t1 t2 t a b5 b1 b2
      ≤ (1 - lam) * (mod9M3 s₁ * secantWRcutSlice P_tail A_M B1_M B2_M s₁ w0 t1 t2 t a b5 b1 b2)
        + lam * (mod9M3 s₂ * secantWRcutSlice P_tail A_M B1_M B2_M s₂ w0 t1 t2 t a b5 b1 b2) := by
  intro sM
  unfold secantWRcutSlice
  split_ifs
  · have hre : ∀ s : Fin 5 → ℚ,
        mod9M3 s * (w0 * ∑ lv3 ∈ Finset.Icc a A_M, ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M,
            mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M t1 lv1
              * primeLevelWt (P_tail 1) B2_M t2 lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t)
        = w0 * ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M,
            (primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2) *
              (∑ lv3 ∈ Finset.Icc a A_M,
                mod9M3 s * mod3LevelWt s (mod9SRcut s) A_M lv3 * secSlope (boxA0 0 lv1 lv2) lv3 t) := by
      intro s
      have h1 : mod9M3 s * (w0 * ∑ lv3 ∈ Finset.Icc a A_M, ∑ lv1 ∈ Finset.Icc b1 B1_M,
            ∑ lv2 ∈ Finset.Icc b2 B2_M,
              mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M t1 lv1
                * primeLevelWt (P_tail 1) B2_M t2 lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t)
          = w0 * ∑ lv3 ∈ Finset.Icc a A_M, ∑ lv1 ∈ Finset.Icc b1 B1_M,
              ∑ lv2 ∈ Finset.Icc b2 B2_M,
                mod9M3 s * (mod3LevelWt s (mod9SRcut s) A_M lv3 * primeLevelWt (P_tail 0) B1_M t1 lv1
                  * primeLevelWt (P_tail 1) B2_M t2 lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t) := by
        rw [← mul_assoc, mul_comm (mod9M3 s) w0, mul_assoc]
        congr 1; simp_rw [Finset.mul_sum]
      rw [h1]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lv1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lv2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lv3 _ => by ring
    rw [hre sM, hre s₁, hre s₂]
    have hsum :
        (∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M,
          (primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2) *
            (∑ lv3 ∈ Finset.Icc a A_M,
              mod9M3 sM * mod3LevelWt sM (mod9SRcut sM) A_M lv3 * secSlope (boxA0 0 lv1 lv2) lv3 t))
        ≤ (1 - lam) * (∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M,
            (primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2) *
              (∑ lv3 ∈ Finset.Icc a A_M,
                mod9M3 s₁ * mod3LevelWt s₁ (mod9SRcut s₁) A_M lv3 * secSlope (boxA0 0 lv1 lv2) lv3 t))
          + lam * (∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M,
            (primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2) *
              (∑ lv3 ∈ Finset.Icc a A_M,
                mod9M3 s₂ * mod3LevelWt s₂ (mod9SRcut s₂) A_M lv3 * secSlope (boxA0 0 lv1 lv2) lv3 t)) := by
      have hpush2 : ∀ (c : ℚ) (f : ℕ → ℕ → ℚ),
          c * (∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, f lv1 lv2)
            = ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, c * f lv1 lv2 := by
        intro c f
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
      rw [hpush2, hpush2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun lv1 _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun lv2 _ => ?_
      have hw_nn : 0 ≤ primeLevelWt (P_tail 0) B1_M t1 lv1 * primeLevelWt (P_tail 1) B2_M t2 lv2 :=
        mul_nonneg (primeLevelWt_nonneg (P_tail 0) B1_M t1 lv1 hP0 hB1 ht1)
          (primeLevelWt_nonneg (P_tail 1) B2_M t2 lv2 hP1 hB2 ht2)
      have hlin : mod9SRcut sM = (1 - lam) * mod9SRcut s₁ + lam * mod9SRcut s₂ := by
        unfold mod9SRcut; dsimp only [sM]; ring
      have hc := mod3LevelWt_M3_sum_convex A_M a (boxA0 0 lv1 lv2) t hA_M ha
        (boxA0_pos 0 lv1 lv2) mod9SRcut s₁ s₂ lam hs1 hs2 hl0 hl1 hlin
      dsimp only [sM]
      dsimp only at hc
      exact le_trans (mul_le_mul_of_nonneg_left hc hw_nn) (le_of_eq (by ring))
    have hm := mul_le_mul_of_nonneg_left hsum hw0
    linarith
  · simp

private lemma secantStage7_M3_convex_s (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (hP0 : 11 ≤ P_tail 0) (hP1 : 13 ≤ P_tail 1)
    (hA_M : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j))
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * secantStage7 P_tail A_M B5_M B1_M B2_M sM v5R v5B w0 vR12 vB12 t
      ≤ (1 - lam) * (mod9M3 s₁ * secantStage7 P_tail A_M B5_M B1_M B2_M s₁ v5R v5B w0 vR12 vB12 t)
        + lam * (mod9M3 s₂ * secantStage7 P_tail A_M B5_M B1_M B2_M s₂ v5R v5B w0 vR12 vB12 t) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM1_pos : 0 < mod9M3 s₁ := by linarith [(clause2a_mod9_ordering s₁ hs1).1]
  have hM2_pos : 0 < mod9M3 s₂ := by linarith [(clause2a_mod9_ordering s₂ hs2).1]
  have hMM_pos : 0 < mod9M3 sM := by linarith [(clause2a_mod9_ordering sM hsM).1]
  have hP0_5 : 5 ≤ P_tail 0 := by omega
  have hP1_5 : 5 ≤ P_tail 1 := by omega
  have ht5R : headCap 5 / 5 ≤ 1 - v5R - w0 := by
    have : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    linarith
  have ht5B : headCap 5 / 5 ≤ 1 - v5B := by
    have : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    linarith
  have ht1R : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ 1 - vR12 0 :=
    le_trans (headCap_div_p_le_one_sub_budget (P_tail 0) hP0_5) (by linarith [(hv12 0).2.1, (hv12 0).2.2])
  have ht2R : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ 1 - vR12 1 :=
    le_trans (headCap_div_p_le_one_sub_budget (P_tail 1) hP1_5) (by linarith [(hv12 1).2.1, (hv12 1).2.2])
  have ht1B : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ 1 - vB12 0 :=
    le_trans (headCap_div_p_le_one_sub_budget (P_tail 0) hP0_5) (by linarith [(hv12 0).1, (hv12 0).2.2])
  have ht2B : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ 1 - vB12 1 :=
    le_trans (headCap_div_p_le_one_sub_budget (P_tail 1) hP1_5) (by linarith [(hv12 1).1, (hv12 1).2.2])
  have hM3_expand : ∀ s : Fin 5 → ℚ, 0 < mod9M3 s →
      mod9M3 s * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0 vR12 vB12 t
      = secantBaseBox P_tail B5_M B1_M B2_M (mod9SR s) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
        + secantBaseRcutSlice P_tail B1_M B2_M (mod9SRcut s) w0 (1 - vR12 0) (1 - vR12 1) t
        + secantBaseBox P_tail B5_M B1_M B2_M (mod9SB s) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
        + mod9M3 s * secantTailUnif P_tail A_M B5_M B1_M B2_M
        + ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              max (mod9M3 s * secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 vR12 t a b5 b1 b2)
                  (mod9M3 s * secantWB P_tail A_M B5_M B1_M B2_M s v5B vB12 t a b5 b1 b2) := by
    intro s hMs
    have hMne : mod9M3 s ≠ 0 := ne_of_gt hMs
    unfold secantStage7
    have hb1 : mod9M3 s * secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
        = secantBaseBox P_tail B5_M B1_M B2_M (mod9SR s) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t := by
      unfold secantBaseBox mod9QR; field_simp [hMne]
    have hb2 : mod9M3 s * secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - vR12 0) (1 - vR12 1) t
        = secantBaseRcutSlice P_tail B1_M B2_M (mod9SRcut s) w0 (1 - vR12 0) (1 - vR12 1) t := by
      unfold secantBaseRcutSlice mod9QRcut; field_simp [hMne]
    have hb3 : mod9M3 s * secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
        = secantBaseBox P_tail B5_M B1_M B2_M (mod9SB s) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t := by
      unfold secantBaseBox mod9QB; field_simp [hMne]
    have hms : mod9M3 s * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 vR12 t a b5 b1 b2)
                (secantWB P_tail A_M B5_M B1_M B2_M s v5B vB12 t a b5 b1 b2))
        = ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              max (mod9M3 s * secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 vR12 t a b5 b1 b2)
                  (mod9M3 s * secantWB P_tail A_M B5_M B1_M B2_M s v5B vB12 t a b5 b1 b2) := by
      simp_rw [Finset.mul_sum, mul_max_of_nonneg _ _ (le_of_lt hMs)]
    linarith
  rw [hM3_expand sM hMM_pos, hM3_expand s₁ hM1_pos, hM3_expand s₂ hM2_pos]
  have hlin_M3 : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
    unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
  have hlin_SR : mod9SR sM = (1 - lam) * mod9SR s₁ + lam * mod9SR s₂ := by
    unfold mod9SR; dsimp only [sM]; ring
  have hlin_SRcut : mod9SRcut sM = (1 - lam) * mod9SRcut s₁ + lam * mod9SRcut s₂ := by
    unfold mod9SRcut; dsimp only [sM]; ring
  have hlin_SB : mod9SB sM = (1 - lam) * mod9SB s₁ + lam * mod9SB s₂ := by
    unfold mod9SB; dsimp only [sM]; ring
  have hbase_lin :
      secantBaseBox P_tail B5_M B1_M B2_M (mod9SR sM) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
        + secantBaseRcutSlice P_tail B1_M B2_M (mod9SRcut sM) w0 (1 - vR12 0) (1 - vR12 1) t
        + secantBaseBox P_tail B5_M B1_M B2_M (mod9SB sM) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
        + mod9M3 sM * secantTailUnif P_tail A_M B5_M B1_M B2_M
      = (1 - lam) * (secantBaseBox P_tail B5_M B1_M B2_M (mod9SR s₁) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
          + secantBaseRcutSlice P_tail B1_M B2_M (mod9SRcut s₁) w0 (1 - vR12 0) (1 - vR12 1) t
          + secantBaseBox P_tail B5_M B1_M B2_M (mod9SB s₁) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
          + mod9M3 s₁ * secantTailUnif P_tail A_M B5_M B1_M B2_M)
        + lam * (secantBaseBox P_tail B5_M B1_M B2_M (mod9SR s₂) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
          + secantBaseRcutSlice P_tail B1_M B2_M (mod9SRcut s₂) w0 (1 - vR12 0) (1 - vR12 1) t
          + secantBaseBox P_tail B5_M B1_M B2_M (mod9SB s₂) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
          + mod9M3 s₂ * secantTailUnif P_tail A_M B5_M B1_M B2_M) := by
    unfold secantBaseBox secantBaseRcutSlice
    rw [hlin_M3, hlin_SR, hlin_SRcut, hlin_SB]; ring
  have hsum_c :
      (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
        ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
          max (mod9M3 sM * secantWR P_tail A_M B5_M B1_M B2_M sM v5R w0 vR12 t a b5 b1 b2)
              (mod9M3 sM * secantWB P_tail A_M B5_M B1_M B2_M sM v5B vB12 t a b5 b1 b2))
      ≤ (1 - lam) * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (mod9M3 s₁ * secantWR P_tail A_M B5_M B1_M B2_M s₁ v5R w0 vR12 t a b5 b1 b2)
                (mod9M3 s₁ * secantWB P_tail A_M B5_M B1_M B2_M s₁ v5B vB12 t a b5 b1 b2))
        + lam * (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
            max (mod9M3 s₂ * secantWR P_tail A_M B5_M B1_M B2_M s₂ v5R w0 vR12 t a b5 b1 b2)
                (mod9M3 s₂ * secantWB P_tail A_M B5_M B1_M B2_M s₂ v5B vB12 t a b5 b1 b2)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b5 _ =>
      Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hWR_c : mod9M3 sM * secantWR P_tail A_M B5_M B1_M B2_M sM v5R w0 vR12 t a b5 b1 b2
        ≤ (1 - lam) * (mod9M3 s₁ * secantWR P_tail A_M B5_M B1_M B2_M s₁ v5R w0 vR12 t a b5 b1 b2)
          + lam * (mod9M3 s₂ * secantWR P_tail A_M B5_M B1_M B2_M s₂ v5R w0 vR12 t a b5 b1 b2) := by
      unfold secantWR
      have h1 := secantWBox_M3_convex_s P_tail A_M B5_M B1_M B2_M (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
        a b5 b1 b2 hP0_5 hP1_5 hA_M hB5 hB1 hB2 ha1 ht5R ht1R ht2R mod9SR s₁ s₂ lam hs1 hs2 hl0 hl1 hlin_SR
      have h2 := secantWRcutSlice_M3_convex_s P_tail A_M B1_M B2_M w0 (1 - vR12 0) (1 - vR12 1) t
        a b5 b1 b2 hP0_5 hP1_5 hA_M hB1 hB2 ha1 hw0 ht1R ht2R s₁ s₂ lam hs1 hs2 hl0 hl1
      dsimp only at h1 h2; linarith
    have hWB_c : mod9M3 sM * secantWB P_tail A_M B5_M B1_M B2_M sM v5B vB12 t a b5 b1 b2
        ≤ (1 - lam) * (mod9M3 s₁ * secantWB P_tail A_M B5_M B1_M B2_M s₁ v5B vB12 t a b5 b1 b2)
          + lam * (mod9M3 s₂ * secantWB P_tail A_M B5_M B1_M B2_M s₂ v5B vB12 t a b5 b1 b2) := by
      unfold secantWB
      exact secantWBox_M3_convex_s P_tail A_M B5_M B1_M B2_M (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
        a b5 b1 b2 hP0_5 hP1_5 hA_M hB5 hB1 hB2 ha1 ht5B ht1B ht2B mod9SB s₁ s₂ lam hs1 hs2 hl0 hl1 hlin_SB
    exact le_trans (max_le_max hWR_c hWB_c) (max2_convex _ _ _ _ lam hl0 hl1)
  linarith

private lemma secantStage7_perm_invariance (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (t : ℚ) (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ)
    (hbr : ∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) :
    (σ 0 = 0 →
      secantStage7 P_tail A_M B5_M B1_M B2_M (s ∘ σ) v5R v5B w0 vR12 vB12 t
        = secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0 vR12 vB12 t) ∧
    (secantStage7 P_tail A_M B5_M B1_M B2_M (s ∘ σ) v5R v5B 0 vR12 vB12 t
        = secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B 0 vR12 vB12 t) := by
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
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hbr i).2 hi
    · intro a _ b _ hab; exact σ.injective hab
    · intro j hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hbr (σ.symm j)).1 (by simpa using hj)
    · intro _ _; rfl
  have hSB : mod9SB (s ∘ σ) = mod9SB s := by
    have h1 : mod9SR (s ∘ σ) + mod9SB (s ∘ σ) = mod9M3 (s ∘ σ) := by
      unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
    have h2 : mod9SR s + mod9SB s = mod9M3 s := by
      unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
    linarith
  have hQR : mod9QR (s ∘ σ) = mod9QR s := by unfold mod9QR; rw [hSR, hM3]
  have hQB : mod9QB (s ∘ σ) = mod9QB s := by unfold mod9QB; rw [hSB, hM3]
  constructor
  · intro hσ0
    have hSRcut : mod9SRcut (s ∘ σ) = mod9SRcut s := by
      have h0 : (s ∘ σ) 0 = s 0 := by simp [hσ0]
      unfold mod9SR at hSR; unfold mod9SRcut; linarith
    have hQRcut : mod9QRcut (s ∘ σ) = mod9QRcut s := by unfold mod9QRcut; rw [hSRcut, hM3]
    unfold secantStage7 secantWR secantWB secantWBox secantWRcutSlice mod3LevelWt
    simp only [hM3, hmax, hSR, hSRcut, hSB, hQR, hQRcut, hQB]
  · unfold secantStage7 secantWR secantWB secantWBox secantWRcutSlice secantBaseRcutSlice mod3LevelWt
    simp only [mul_zero, zero_mul, ite_self, hM3, hmax, hSR, hSB, hQR, hQB]

private theorem clause3_secant7_convexity : Secant7ConvexityAndQuasiconvexityProp := by
  intro P_tail A_M B5_M B1_M B2_M t hP0 hP1 hA_M hB5 hB1 hB2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s vR12 vB12 p₁ p₂ lam _ hl0 hl1
    exact secantStage7_convex_v5w P_tail A_M B5_M B1_M B2_M s vR12 vB12 t p₁ p₂ lam hl0 hl1
  · intro s v5R v5B w0 vR12 vB12 j₀ p₁ p₂ lam _ hl0 hl1
    exact secantStage7_convex_v12 P_tail A_M B5_M B1_M B2_M s v5R v5B w0 vR12 vB12 j₀ t p₁ p₂ lam hl0 hl1
  · intro v5R v5B w0 vR12 vB12 s₁ s₂ lam hv5R hv5B hv5sum hw0 hw0_le hv12 hs1 hs2 hl0 hl1
    exact secantStage7_M3_convex_s P_tail A_M B5_M B1_M B2_M v5R v5B w0 vR12 vB12 t
      hP0 hP1 hA_M hB5 hB1 hB2 hv5R hv5B hv5sum hw0 hw0_le hv12 s₁ s₂ lam hs1 hs2 hl0 hl1
  · intro σ s v5R v5B w0 vR12 vB12 hbr
    exact secantStage7_perm_invariance P_tail A_M B5_M B1_M B2_M t σ s v5R v5B w0 vR12 vB12 hbr

-- ============================================================================
-- Part 5 (Partial): Clause 4a (Rescaling), 4b (216 SubB), 4c (81 SubA), 4e (Constants)
-- ============================================================================

private lemma clause4a_rescaling {ι : Type} [Fintype ι] (L_v Sec_7 M_br J_base c7 : ℚ)
    (c E : ι → ℚ) (hJ : J_base ≠ 1) :
    L_v + (1 - L_v) * J_base + c7 * Sec_7 + (∑ k : ι, c k * E k) - M_br * J_base
      = (1 - J_base) * (L_v + (c7 / (1 - J_base)) * Sec_7
          + (∑ k : ι, (c k / (1 - J_base)) * E k) - M_br * (J_base / (1 - J_base))) + J_base := by
  have h1J : 1 - J_base ≠ 0 := sub_ne_zero.mpr (Ne.symm hJ)
  have hsum : (1 - J_base) * (∑ k : ι, (c k / (1 - J_base)) * E k) = ∑ k : ι, c k * E k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by field_simp [h1J]
  calc L_v + (1 - L_v) * J_base + c7 * Sec_7 + (∑ k : ι, c k * E k) - M_br * J_base
      = (1 - J_base) * (L_v + (c7 / (1 - J_base)) * Sec_7 - M_br * (J_base / (1 - J_base)))
        + (1 - J_base) * (∑ k : ι, (c k / (1 - J_base)) * E k) + J_base := by
          rw [hsum]; field_simp [h1J]; ring
    _ = _ := by ring

private lemma thm14FullObjSubB_symm_s (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ)
    {ι : Type} [Fintype ι] (c7 K7 : ℚ) (c t : ι → ℚ) (J_base : ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) :
    thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 3) v5R v5B w0 vR12 vB12
      = thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 2) v5R v5B w0 vR12 vB12 ∧
    thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 5) v5R v5B w0 vR12 vB12
      = thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 4) v5R v5B w0 vR12 vB12 := by
  have hsym : ∀ (σ : Equiv.Perm (Fin 5)) (s₁ s₂ : Fin 5 → ℚ),
      s₁ = s₂ ∘ σ → σ 0 = 0 → (∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) →
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s₁ v5R v5B w0 vR12 vB12
        = thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s₂ v5R v5B w0 vR12 vB12 := by
    intro σ s₁ s₂ hsEq hσ0 hbr
    subst hsEq
    have hM3 : mod9M3 (s₂ ∘ σ) = mod9M3 s₂ := Equiv.sum_comp σ s₂
    have hmax : max5 (s₂ ∘ σ) = max5 s₂ := by
      apply le_antisymm
      · exact max5_le (fun i => max5_ge s₂ (σ i))
      · exact max5_le (fun i => by have h := max5_ge (s₂ ∘ σ) (σ.symm i); simpa using h)
    have hSR : mod9SR (s₂ ∘ σ) = mod9SR s₂ := by
      have hfilt : ∀ f : Fin 5 → ℚ, mod9SR f = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), f i := by
        intro f; unfold mod9SR
        have hset : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
        rw [hset]; simp [add_assoc]
      rw [hfilt, hfilt]
      refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hbr i).2 hi
      · intro a _ b _ hab; exact σ.injective hab
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hbr (σ.symm j)).1 (by simpa using hj)
      · intro _ _; rfl
    have hSRcut : mod9SRcut (s₂ ∘ σ) = mod9SRcut s₂ := by
      have h0 : (s₂ ∘ σ) 0 = s₂ 0 := by simp [hσ0]
      unfold mod9SR at hSR; unfold mod9SRcut; linarith
    have hSB : mod9SB (s₂ ∘ σ) = mod9SB s₂ := by
      have h1 : mod9SR (s₂ ∘ σ) + mod9SB (s₂ ∘ σ) = mod9M3 (s₂ ∘ σ) := by
        unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
      have h2 : mod9SR s₂ + mod9SB s₂ = mod9M3 s₂ := by
        unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
      linarith
    have hLH : cell45LHSubB P_tail (s₂ ∘ σ) v5R v5B w0 vR12 vB12
        = cell45LHSubB P_tail s₂ v5R v5B w0 vR12 vB12 := by
      unfold cell45LHSubB
      have hσsym0 : σ.symm 0 = 0 := by apply σ.injective; simp [hσ0]
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun cfg _ => ?_)
        have heq := cell45_perm_invariance σ hbr P_tail s₂ v5R v5B w0 vR12 vB12 0 (σ cfg.1) (σ cfg.2.1) (σ cfg.2.2)
        simp only [hσsym0, σ.symm_apply_apply] at heq
        rw [heq]
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => cell45LHAtom P_tail s₂ v5R v5B w0 vR12 vB12 0 cfg.1 cfg.2.1 cfg.2.2)
          (Finset.mem_univ (σ cfg.1, σ cfg.2.1, σ cfg.2.2))
      · refine Finset.sup'_le _ _ (fun cfg _ => ?_)
        have heq := cell45_perm_invariance σ hbr P_tail s₂ v5R v5B w0 vR12 vB12 0 cfg.1 cfg.2.1 cfg.2.2
        rw [hσsym0] at heq; rw [← heq]
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Fin 5 × Fin 5 × Fin 5 => cell45LHAtom P_tail (s₂ ∘ σ) v5R v5B w0 vR12 vB12 0 cfg.1 cfg.2.1 cfg.2.2)
          (Finset.mem_univ (σ.symm cfg.1, σ.symm cfg.2.1, σ.symm cfg.2.2))
    have hSec := (secantStage7_perm_invariance P_tail A_M B5_M B1_M B2_M K7 σ s₂ v5R v5B w0 vR12 vB12 hbr).1 hσ0
    have hExp : ∀ tk, cell45Exp P_tail A B (s₂ ∘ σ) v5R v5B w0 vR12 vB12 tk
        = cell45Exp P_tail A B s₂ v5R v5B w0 vR12 vB12 tk := by
      intro tk
      unfold cell45Exp cell45Term cell45Zone5 cellPairFin cellPhiFin
      simp only [hM3, hmax, hSR, hSRcut, hSB]
    have hMass : cell45TotalMass (s₂ ∘ σ) v5R v5B w0 vR12 vB12
        = cell45TotalMass s₂ v5R v5B w0 vR12 vB12 := by
      have h0 : (s₂ ∘ σ) 0 = s₂ 0 := by simp [hσ0]
      unfold cell45TotalMass mod9QR mod9QB
      simp only [hM3, hSR, hSB, h0]
    unfold thm14FullObjSubBRescaled
    simp only [hLH, hSec, hExp, hMass]
  constructor
  · refine hsym (Equiv.swap (1 : Fin 5) (2 : Fin 5)) (sVert6 3) (sVert6 2) ?_ (by decide) ?_
    · ext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
    · intro i; fin_cases i <;> decide
  · refine hsym (Equiv.swap (3 : Fin 5) (4 : Fin 5)) (sVert6 5) (sVert6 4) ?_ (by decide) ?_
    · ext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
    · intro i; fin_cases i <;> decide

private lemma thm14FullObjSubA_symm_s (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ)
    {ι : Type} [Fintype ι] (c7 K7 : ℚ) (c t : ι → ℚ) (J_base : ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) :
    thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 2) v5R v5B vR12 vB12
      = thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 1) v5R v5B vR12 vB12 ∧
    thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 3) v5R v5B vR12 vB12
      = thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 1) v5R v5B vR12 vB12 ∧
    thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 5) v5R v5B vR12 vB12
      = thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base (sVert6 4) v5R v5B vR12 vB12 := by
  have hsym : ∀ (σ : Equiv.Perm (Fin 5)) (s₁ s₂ : Fin 5 → ℚ),
      s₁ = s₂ ∘ σ → (∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) →
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s₁ v5R v5B vR12 vB12
        = thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s₂ v5R v5B vR12 vB12 := by
    intro σ s₁ s₂ hsEq hbr
    subst hsEq
    have hM3 : mod9M3 (s₂ ∘ σ) = mod9M3 s₂ := Equiv.sum_comp σ s₂
    have hmax : max5 (s₂ ∘ σ) = max5 s₂ := by
      apply le_antisymm
      · exact max5_le (fun i => max5_ge s₂ (σ i))
      · exact max5_le (fun i => by have h := max5_ge (s₂ ∘ σ) (σ.symm i); simpa using h)
    have hSR : mod9SR (s₂ ∘ σ) = mod9SR s₂ := by
      have hfilt : ∀ f : Fin 5 → ℚ, mod9SR f = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < 3), f i := by
        intro f; unfold mod9SR
        have hset : Finset.univ.filter (fun i : Fin 5 => i.val < 3) = {0, 1, 2} := by decide
        rw [hset]; simp [add_assoc]
      rw [hfilt, hfilt]
      refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact (hbr i).2 hi
      · intro a _ b _ hab; exact σ.injective hab
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hbr (σ.symm j)).1 (by simpa using hj)
      · intro _ _; rfl
    have hSB : mod9SB (s₂ ∘ σ) = mod9SB s₂ := by
      have h1 : mod9SR (s₂ ∘ σ) + mod9SB (s₂ ∘ σ) = mod9M3 (s₂ ∘ σ) := by
        unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
      have h2 : mod9SR s₂ + mod9SB s₂ = mod9M3 s₂ := by
        unfold mod9SR mod9SB mod9M3; simp [Fin.sum_univ_five]; ring
      linarith
    have h34_map : ∀ b : Bool, ∃ b' : Bool, σ (if b then (3 : Fin 5) else (4 : Fin 5)) = if b' then (3 : Fin 5) else (4 : Fin 5) := by
      intro b
      have hnot : ¬((if b then (3 : Fin 5) else (4 : Fin 5)).val < 3) := by cases b <;> decide
      have hnot' : ¬((σ (if b then (3 : Fin 5) else (4 : Fin 5))).val < 3) := fun h => hnot ((hbr _).1 h)
      have h34 : σ (if b then (3 : Fin 5) else (4 : Fin 5)) = 3 ∨ σ (if b then (3 : Fin 5) else (4 : Fin 5)) = 4 := by
        generalize σ (if b then (3 : Fin 5) else (4 : Fin 5)) = x at hnot'
        fin_cases x <;> simp_all
      rcases h34 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have h34_symm : ∀ b : Bool, ∃ b' : Bool, σ.symm (if b then (3 : Fin 5) else (4 : Fin 5)) = if b' then (3 : Fin 5) else (4 : Fin 5) := by
      intro b
      have hnot : ¬((if b then (3 : Fin 5) else (4 : Fin 5)).val < 3) := by cases b <;> decide
      have hnot' : ¬((σ.symm (if b then (3 : Fin 5) else (4 : Fin 5))).val < 3) := fun h =>
        hnot (by simpa using (hbr _).2 h)
      have h34 : σ.symm (if b then (3 : Fin 5) else (4 : Fin 5)) = 3 ∨ σ.symm (if b then (3 : Fin 5) else (4 : Fin 5)) = 4 := by
        generalize σ.symm (if b then (3 : Fin 5) else (4 : Fin 5)) = x at hnot'
        fin_cases x <;> simp_all
      rcases h34 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have hLH : cell45LHSubA P_tail (s₂ ∘ σ) v5R v5B vR12 vB12
        = cell45LHSubA P_tail s₂ v5R v5B vR12 vB12 := by
      unfold cell45LHSubA
      apply le_antisymm
      · refine Finset.sup'_le _ _ (fun cfg _ => ?_)
        obtain ⟨b', hb'⟩ := h34_map cfg.1
        have heq := cell45_perm_invariance σ hbr P_tail s₂ v5R v5B (4 / 15) vR12 vB12
          (if b' then 3 else 4) (σ cfg.2.1) (σ cfg.2.2.1) (σ cfg.2.2.2)
        have hinv : σ.symm (if b' then (3 : Fin 5) else (4 : Fin 5)) = if cfg.1 then 3 else 4 := by
          rw [← hb', σ.symm_apply_apply]
        simp only [hinv, σ.symm_apply_apply] at heq; rw [heq]
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Bool × Fin 5 × Fin 5 × Fin 5 =>
            cell45LHAtom P_tail s₂ v5R v5B (4 / 15) vR12 vB12
              (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2)
          (Finset.mem_univ (b', σ cfg.2.1, σ cfg.2.2.1, σ cfg.2.2.2))
      · refine Finset.sup'_le _ _ (fun cfg _ => ?_)
        obtain ⟨b', hb'⟩ := h34_symm cfg.1
        have heq := cell45_perm_invariance σ hbr P_tail s₂ v5R v5B (4 / 15) vR12 vB12
          (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2
        rw [hb'] at heq; rw [← heq]
        exact Finset.le_sup' (s := Finset.univ)
          (f := fun cfg : Bool × Fin 5 × Fin 5 × Fin 5 =>
            cell45LHAtom P_tail (s₂ ∘ σ) v5R v5B (4 / 15) vR12 vB12
              (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2)
          (Finset.mem_univ (b', σ.symm cfg.2.1, σ.symm cfg.2.2.1, σ.symm cfg.2.2.2))
    have hSec := (secantStage7_perm_invariance P_tail A_M B5_M B1_M B2_M K7 σ s₂ v5R v5B 0 vR12 vB12 hbr).2
    have hB0 : zoneLenB v5R v5B 0 = 0 := by
      unfold zoneLenB tRcut tRtop tBtop; rw [sub_zero]
      exact max_eq_left (by linarith [min_le_left (1 - v5R) (1 - v5B)])
    have hD0 : zoneLenD v5R v5B 0 = 0 := by
      unfold zoneLenD tRcut tRtop; rw [sub_zero]
      exact max_eq_left (by linarith [le_max_right (tBtop v5B) (1 - v5R)])
    have hExp : ∀ tk, cell45Exp P_tail A B (s₂ ∘ σ) v5R v5B 0 vR12 vB12 tk
        = cell45Exp P_tail A B s₂ v5R v5B 0 vR12 vB12 tk := by
      intro tk
      unfold cell45Exp cell45Term cell45Zone5 cellPairFin cellPhiFin
      simp only [hB0, hD0, zero_mul, add_zero, hM3, hmax, hSR, hSB]
    have hMass : cell45TotalMass (s₂ ∘ σ) v5R v5B 0 vR12 vB12
        = cell45TotalMass s₂ v5R v5B 0 vR12 vB12 := by
      unfold cell45TotalMass mod9QR mod9QB
      simp only [mul_zero, sub_zero, hM3, hSR, hSB]
    unfold thm14FullObjSubARescaled
    simp only [hLH, hSec, hExp, hMass]
  refine ⟨?_, ?_, ?_⟩
  · refine hsym (Equiv.swap (0 : Fin 5) (1 : Fin 5)) (sVert6 2) (sVert6 1) ?_ ?_
    · ext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
    · intro i; fin_cases i <;> decide
  · refine hsym (Equiv.swap (0 : Fin 5) (2 : Fin 5)) (sVert6 3) (sVert6 1) ?_ ?_
    · ext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
    · intro i; fin_cases i <;> decide
  · refine hsym (Equiv.swap (3 : Fin 5) (4 : Fin 5)) (sVert6 5) (sVert6 4) ?_ ?_
    · ext i; fin_cases i <;> norm_num [sVert6, Equiv.swap_apply_def]
    · intro i; fin_cases i <;> decide

private lemma cell45Exp_convex_v5w (P_tail : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P_tail j)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j))
    (p₁ p₂ : ℚ × ℚ × ℚ) (lam : ℚ)
    (h1w : 0 ≤ p₁.2.2) (h2w : 0 ≤ p₂.2.2) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45Exp P_tail A B s
        ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
        ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 t
      ≤ (1 - lam) * cell45Exp P_tail A B s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 t
        + lam * cell45Exp P_tail A B s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 t := by
  unfold cell45Exp
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b12 _ =>
    cell45Term_convex_v5w P_tail A B s vR12 vB12 b12 t hs hA hB hP hv12 p₁ p₂ lam hl0 hl1 h1w h2w

private lemma cell45Exp_convex_v12 (P_tail : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2) (t : ℚ)
    (hs : Mod9CellWeights s) (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P_tail j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv_other : ∀ j, j ≠ j₀ → 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j))
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ)
    (_hp1 : 0 ≤ p₁.1 ∧ 0 ≤ p₁.2 ∧ p₁.1 + p₁.2 ≤ headBudget (P_tail j₀))
    (_hp2 : 0 ≤ p₂.1 ∧ 0 ≤ p₂.2 ∧ p₂.1 + p₂.2 ≤ headBudget (P_tail j₀))
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45Exp P_tail A B s v5R v5B w0
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) t
      ≤ (1 - lam) * cell45Exp P_tail A B s v5R v5B w0
          (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) t
        + lam * cell45Exp P_tail A B s v5R v5B w0
          (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) t := by
  unfold cell45Exp
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b12 _ =>
    cell45Term_convex_v12 P_tail A B s v5R v5B w0 vR12 vB12 j₀ b12 t hs hA hB hP
      hv5R hv5B hv5sum hw0 hw0_le hv_other p₁ p₂ lam hl0 hl1

private lemma cell45Exp_M3_convex_s (P_tail : Fin 2 → ℕ) (A B : ℕ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (hA : 3 ≤ A) (hB : 1 ≤ B) (hP : ∀ j, 5 ≤ P_tail j)
    (hv5R : 0 ≤ v5R) (hv5B : 0 ≤ v5B) (hv5sum : v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0) (hw0_le : w0 ≤ 4 / 15)
    (hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j))
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cell45Exp P_tail A B sM v5R v5B w0 vR12 vB12 t
      ≤ (1 - lam) * (mod9M3 s₁ * cell45Exp P_tail A B s₁ v5R v5B w0 vR12 vB12 t)
        + lam * (mod9M3 s₂ * cell45Exp P_tail A B s₂ v5R v5B w0 vR12 vB12 t) := by
  intro sM
  unfold cell45Exp
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b12 _ => by
    have h := cell45Term_M3_convex_s P_tail A B v5R v5B w0 vR12 vB12 b12 t
      hA hB hP hv5R hv5B hv5sum hw0 hw0_le hv12 s₁ s₂ lam hs1 hs2 hl0 hl1
    dsimp only at h; linarith

private lemma cell45LHSubB_convex_v5w (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (hP0 : 3 ≤ P_tail 0) (hP1 : 3 ≤ P_tail 1)
    (p₁ p₂ : ℚ × ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45LHSubB P_tail s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
        ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12
      ≤ (1 - lam) * cell45LHSubB P_tail s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12
        + lam * cell45LHSubB P_tail s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 := by
  unfold cell45LHSubB
  refine Finset.sup'_le _ _ fun cfg _ => ?_
  have hc := cell45LHAtom_convex_v5w P_tail s vR12 vB12 0 cfg.1 cfg.2.1 cfg.2.2 hP0 hP1 p₁ p₂ lam hl0 hl1
  have h1 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 0 c.1 c.2.1 c.2.2)
    (Finset.mem_univ cfg)
  have h2 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 0 c.1 c.2.1 c.2.2)
    (Finset.mem_univ cfg)
  nlinarith

private lemma cell45LHSubB_convex_v12 (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2)
    (hP0 : 3 ≤ P_tail 0) (hP1 : 3 ≤ P_tail 1)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45LHSubB P_tail s v5R v5B w0
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
      ≤ (1 - lam) * cell45LHSubB P_tail s v5R v5B w0 (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2)
        + lam * cell45LHSubB P_tail s v5R v5B w0 (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) := by
  unfold cell45LHSubB
  refine Finset.sup'_le _ _ fun cfg _ => ?_
  have hc := cell45LHAtom_convex_v12 P_tail s v5R v5B w0 vR12 vB12 j₀ 0 cfg.1 cfg.2.1 cfg.2.2 hP0 hP1 p₁ p₂ lam hl0 hl1
  have h1 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s v5R v5B w0 (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) 0 c.1 c.2.1 c.2.2)
    (Finset.mem_univ cfg)
  have h2 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s v5R v5B w0 (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) 0 c.1 c.2.1 c.2.2)
    (Finset.mem_univ cfg)
  nlinarith

private lemma cell45LHSubB_M3_convex_s (P_tail : Fin 2 → ℕ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (hP0 : 3 ≤ P_tail 0) (hP1 : 3 ≤ P_tail 1)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cell45LHSubB P_tail sM v5R v5B w0 vR12 vB12
      ≤ (1 - lam) * (mod9M3 s₁ * cell45LHSubB P_tail s₁ v5R v5B w0 vR12 vB12)
        + lam * (mod9M3 s₂ * cell45LHSubB P_tail s₂ v5R v5B w0 vR12 vB12) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM1 : 0 ≤ mod9M3 s₁ := by linarith [(clause2a_mod9_ordering s₁ hs1).1]
  have hM2 : 0 ≤ mod9M3 s₂ := by linarith [(clause2a_mod9_ordering s₂ hs2).1]
  have hMM : 0 < mod9M3 sM := by linarith [(clause2a_mod9_ordering sM hsM).1]
  rw [← le_div_iff₀' hMM]
  unfold cell45LHSubB
  refine Finset.sup'_le _ _ fun cfg _ => ?_
  rw [le_div_iff₀' hMM]
  have hc := cell45LHAtom_M3_convex_s P_tail v5R v5B w0 vR12 vB12 0 cfg.1 cfg.2.1 cfg.2.2
    hP0 hP1 s₁ s₂ lam hs1 hs2 hl0 hl1
  dsimp only at hc
  have h1 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Fin 5 × Fin 5 × Fin 5 => cell45LHAtom P_tail s₁ v5R v5B w0 vR12 vB12 0 c.1 c.2.1 c.2.2)
    (Finset.mem_univ cfg)
  have h2 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Fin 5 × Fin 5 × Fin 5 => cell45LHAtom P_tail s₂ v5R v5B w0 vR12 vB12 0 c.1 c.2.1 c.2.2)
    (Finset.mem_univ cfg)
  have hm1 := mul_le_mul_of_nonneg_left h1 hM1
  have hm2 := mul_le_mul_of_nonneg_left h2 hM2
  nlinarith

private lemma cell45LHSubA_convex_v5 (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (hP0 : 3 ≤ P_tail 0) (hP1 : 3 ≤ P_tail 1)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45LHSubA P_tail s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12
      ≤ (1 - lam) * cell45LHSubA P_tail s p₁.1 p₁.2 vR12 vB12
        + lam * cell45LHSubA P_tail s p₂.1 p₂.2 vR12 vB12 := by
  unfold cell45LHSubA
  refine Finset.sup'_le _ _ fun cfg _ => ?_
  have hc := cell45LHAtom_convex_v5w P_tail s vR12 vB12
    (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2 hP0 hP1
    (p₁.1, p₁.2, (4 / 15 : ℚ)) (p₂.1, p₂.2, (4 / 15 : ℚ)) lam hl0 hl1
  have h415 : (1 - lam) * (4 / 15 : ℚ) + lam * (4 / 15 : ℚ) = 4 / 15 := by ring
  rw [h415] at hc
  have h1 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Bool × Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s p₁.1 p₁.2 (4 / 15) vR12 vB12 (if c.1 then 3 else 4) c.2.1 c.2.2.1 c.2.2.2)
    (Finset.mem_univ cfg)
  have h2 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Bool × Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s p₂.1 p₂.2 (4 / 15) vR12 vB12 (if c.1 then 3 else 4) c.2.1 c.2.2.1 c.2.2.2)
    (Finset.mem_univ cfg)
  nlinarith

private lemma cell45LHSubA_convex_v12 (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2)
    (hP0 : 3 ≤ P_tail 0) (hP1 : 3 ≤ P_tail 1)
    (p₁ p₂ : ℚ × ℚ) (lam : ℚ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    cell45LHSubA P_tail s v5R v5B
        (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
        (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
      ≤ (1 - lam) * cell45LHSubA P_tail s v5R v5B (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2)
        + lam * cell45LHSubA P_tail s v5R v5B (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) := by
  unfold cell45LHSubA
  refine Finset.sup'_le _ _ fun cfg _ => ?_
  have hc := cell45LHAtom_convex_v12 P_tail s v5R v5B (4 / 15) vR12 vB12 j₀
    (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2 hP0 hP1 p₁ p₂ lam hl0 hl1
  have h1 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Bool × Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s v5R v5B (4 / 15) (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2)
        (if c.1 then 3 else 4) c.2.1 c.2.2.1 c.2.2.2)
    (Finset.mem_univ cfg)
  have h2 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Bool × Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s v5R v5B (4 / 15) (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2)
        (if c.1 then 3 else 4) c.2.1 c.2.2.1 c.2.2.2)
    (Finset.mem_univ cfg)
  nlinarith

private lemma cell45LHSubA_M3_convex_s (P_tail : Fin 2 → ℕ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (hP0 : 3 ≤ P_tail 0) (hP1 : 3 ≤ P_tail 1)
    (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ)
    (hs1 : Mod9CellWeights s₁) (hs2 : Mod9CellWeights s₂) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
    mod9M3 sM * cell45LHSubA P_tail sM v5R v5B vR12 vB12
      ≤ (1 - lam) * (mod9M3 s₁ * cell45LHSubA P_tail s₁ v5R v5B vR12 vB12)
        + lam * (mod9M3 s₂ * cell45LHSubA P_tail s₂ v5R v5B vR12 vB12) := by
  intro sM
  have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
  have hM1 : 0 ≤ mod9M3 s₁ := by linarith [(clause2a_mod9_ordering s₁ hs1).1]
  have hM2 : 0 ≤ mod9M3 s₂ := by linarith [(clause2a_mod9_ordering s₂ hs2).1]
  have hMM : 0 < mod9M3 sM := by linarith [(clause2a_mod9_ordering sM hsM).1]
  rw [← le_div_iff₀' hMM]
  unfold cell45LHSubA
  refine Finset.sup'_le _ _ fun cfg _ => ?_
  rw [le_div_iff₀' hMM]
  have hc := cell45LHAtom_M3_convex_s P_tail v5R v5B (4 / 15) vR12 vB12
    (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2 hP0 hP1 s₁ s₂ lam hs1 hs2 hl0 hl1
  dsimp only at hc
  have h1 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Bool × Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s₁ v5R v5B (4 / 15) vR12 vB12 (if c.1 then 3 else 4) c.2.1 c.2.2.1 c.2.2.2)
    (Finset.mem_univ cfg)
  have h2 := Finset.le_sup' (s := Finset.univ)
    (f := fun c : Bool × Fin 5 × Fin 5 × Fin 5 =>
      cell45LHAtom P_tail s₂ v5R v5B (4 / 15) vR12 vB12 (if c.1 then 3 else 4) c.2.1 c.2.2.1 c.2.2.2)
    (Finset.mem_univ cfg)
  have hm1 := mul_le_mul_of_nonneg_left h1 hM1
  have hm2 := mul_le_mul_of_nonneg_left h2 hM2
  nlinarith

private lemma clause4b_subB_216_reduction (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ)
    {ι : Type} [Fintype ι] (c7 K7 : ℚ) (c t : ι → ℚ) (J_base K_bd : ℚ)
    (hA : 3 ≤ A) (hB : 1 ≤ B) (hA_M : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M)
    (hP0 : 11 ≤ P_tail 0) (hP1 : 13 ≤ P_tail 1)
    (hc7 : 0 ≤ c7) (hc : ∀ k, 0 ≤ c k) (_hJ0 : 0 ≤ J_base) (hJ1 : J_base < 1)
    (hend : ∀ (sk : Fin 4) (k5 k1 k2 : Fin 3) (kw : Fin 2),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
      let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
      let w0 : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        (sVert4 sk) p5.1 p5.2 w0
        (fun j => if j = 0 then p1.1 else p2.1)
        (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) :
    ∀ (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ),
      Mod9CellWeights s →
      0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 → 0 ≤ w0 → w0 ≤ 4 / 15 →
      (∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j)) →
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s v5R v5B w0 vR12 vB12 ≤ K_bd := by
  have hP5 : ∀ j : Fin 2, 5 ≤ P_tail j := fun j => by
    fin_cases j
    · exact le_trans (by decide) hP0
    · exact le_trans (by decide) hP1
  have hP0_3 : 3 ≤ P_tail 0 := by omega
  have hP1_3 : 3 ≤ P_tail 1 := by omega
  have h1J_nn : 0 ≤ 1 - J_base := by linarith
  -- Step 1: extend from sVert4 to sVert6 at corners
  have h6_corners : ∀ (sk : Fin 6) (k5 k1 k2 : Fin 3) (kw : Fin 2),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
      let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
      let w0 : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        (sVert6 sk) p5.1 p5.2 w0
        (fun j => if j = 0 then p1.1 else p2.1)
        (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd := by
    intro sk k5 k1 k2 kw
    have hsym := thm14FullObjSubB_symm_s P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
      (simplexCorner3 (1 / 3) k5).1 (simplexCorner3 (1 / 3) k5).2
      (if kw.val = 0 then 0 else (4 / 15 : ℚ))
      (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).1 else (simplexCorner3 (headBudget (P_tail 1)) k2).1)
      (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).2 else (simplexCorner3 (headBudget (P_tail 1)) k2).2)
    fin_cases sk
    · exact hend 0 k5 k1 k2 kw
    · exact hend 1 k5 k1 k2 kw
    · exact hend 2 k5 k1 k2 kw
    · exact le_of_eq_of_le hsym.1 (hend 2 k5 k1 k2 kw)
    · exact hend 3 k5 k1 k2 kw
    · exact le_of_eq_of_le hsym.2 (hend 3 k5 k1 k2 kw)
  -- Step 2: fix arbitrary s ∈ Mod9CellWeights; reduce (v5R, v5B, w0), then v12 0, then v12 1, then s!
  -- Actually reduce s FIRST at corners (k5, k1, k2, kw), then v12 1, then v12 0, then (v5R, v5B, w0)!
  have hs_at_corners : ∀ (s : Fin 5 → ℚ), Mod9CellWeights s →
      ∀ (k5 k1 k2 : Fin 3) (kw : Fin 2),
        let p5 := simplexCorner3 (1 / 3) k5
        let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
        let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
        let w0 : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
        thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
          s p5.1 p5.2 w0
          (fun j => if j = 0 then p1.1 else p2.1)
          (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd := by
    intro s hs k5 k1 k2 kw
    set p5 := simplexCorner3 (1 / 3) k5
    set p1 := simplexCorner3 (headBudget (P_tail 0)) k1
    set p2 := simplexCorner3 (headBudget (P_tail 1)) k2
    set w0 : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
    set vR12 : Fin 2 → ℚ := fun j => if j = 0 then p1.1 else p2.1
    set vB12 : Fin 2 → ℚ := fun j => if j = 0 then p1.2 else p2.2
    have hv5R : 0 ≤ p5.1 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hv5B : 0 ≤ p5.2 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hv5sum : p5.1 + p5.2 ≤ 1 / 3 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hw0_nn : 0 ≤ w0 := by fin_cases kw <;> norm_num [w0]
    have hw0_le : w0 ≤ 4 / 15 := by fin_cases kw <;> norm_num [w0]
    have hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j) := by
      intro j; fin_cases j
      · have hb := headBudget_nonneg hP0_3
        fin_cases k1 <;> simp [vR12, vB12, p1, simplexCorner3, hb]
      · have hb := headBudget_nonneg hP1_3
        fin_cases k2 <;> simp [vR12, vB12, p2, simplexCorner3, hb]
    let g : (Fin 5 → ℚ) → ℚ := fun s' =>
      mod9M3 s' * (thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s' p5.1 p5.2 w0 vR12 vB12 - K_bd)
    have hg_nonpos : g s ≤ 0 := by
      refine sVert6_convex_nonpos g ?_ ?_ s hs
      · intro s₁ s₂ lam hs1 hs2 hl0 hl1
        set sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
        have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
        have hM1 : mod9M3 s₁ ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering s₁ hs1).1])
        have hM2 : mod9M3 s₂ ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering s₂ hs2).1])
        have hMM : mod9M3 sM ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering sM hsM).1])
        have hLH_c := cell45LHSubB_M3_convex_s P_tail p5.1 p5.2 w0 vR12 vB12 hP0_3 hP1_3 s₁ s₂ lam hs1 hs2 hl0 hl1
        have hSec_c := secantStage7_M3_convex_s P_tail A_M B5_M B1_M B2_M p5.1 p5.2 w0 vR12 vB12 K7
          hP0 hP1 hA_M hB5 hB1 hB2 hv5R hv5B hv5sum hw0_nn hw0_le hv12 s₁ s₂ lam hs1 hs2 hl0 hl1
        have hExp_c : ∀ k : ι,
            mod9M3 sM * cell45Exp P_tail A B sM p5.1 p5.2 w0 vR12 vB12 (t k)
              ≤ (1 - lam) * (mod9M3 s₁ * cell45Exp P_tail A B s₁ p5.1 p5.2 w0 vR12 vB12 (t k))
                + lam * (mod9M3 s₂ * cell45Exp P_tail A B s₂ p5.1 p5.2 w0 vR12 vB12 (t k)) := fun k =>
          cell45Exp_M3_convex_s P_tail A B p5.1 p5.2 w0 vR12 vB12 (t k)
            hA hB hP5 hv5R hv5B hv5sum hw0_nn hw0_le hv12 s₁ s₂ lam hs1 hs2 hl0 hl1
        have hSumExp_c :
            mod9M3 sM * (∑ k : ι, c k * cell45Exp P_tail A B sM p5.1 p5.2 w0 vR12 vB12 (t k))
              ≤ (1 - lam) * (mod9M3 s₁ * (∑ k : ι, c k * cell45Exp P_tail A B s₁ p5.1 p5.2 w0 vR12 vB12 (t k)))
                + lam * (mod9M3 s₂ * (∑ k : ι, c k * cell45Exp P_tail A B s₂ p5.1 p5.2 w0 vR12 vB12 (t k))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => by
            have hk := mul_le_mul_of_nonneg_left (hExp_c k) (hc k); linarith
        have hMass_lin : mod9M3 sM * cell45TotalMass sM p5.1 p5.2 w0 vR12 vB12
            = (1 - lam) * (mod9M3 s₁ * cell45TotalMass s₁ p5.1 p5.2 w0 vR12 vB12)
              + lam * (mod9M3 s₂ * cell45TotalMass s₂ p5.1 p5.2 w0 vR12 vB12) := by
          have hMF : ∀ s' : Fin 5 → ℚ, mod9M3 s' ≠ 0 →
              mod9M3 s' * cell45TotalMass s' p5.1 p5.2 w0 vR12 vB12
              = (mod9SR s' * (1 - p5.1) - s' 0 * w0) * (1 - vR12 0) * (1 - vR12 1)
                + mod9SB s' * (1 - p5.2) * (1 - vB12 0) * (1 - vB12 1) := by
            intro s' hM'; unfold cell45TotalMass mod9QR mod9QB; field_simp [hM']
          rw [hMF sM hMM, hMF s₁ hM1, hMF s₂ hM2]
          unfold mod9SR mod9SB; dsimp only [sM]; ring
        have hM3_lin : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
          unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
        dsimp only [g, thm14FullObjSubBRescaled]
        dsimp only at hLH_c hSec_c
        have hrew : ∀ M L S E T : ℚ,
            M * (L + (1 - L) * J_base + c7 * S + E - T * J_base - K_bd)
              = (1 - J_base) * (M * L) + c7 * (M * S) + M * E - J_base * (M * T) + (J_base - K_bd) * M := by
          intros; ring
        rw [hrew, hrew, hrew]
        have h1 := mul_le_mul_of_nonneg_left hLH_c h1J_nn
        have h2 := mul_le_mul_of_nonneg_left hSec_c hc7
        dsimp only [sM] at h1 h2 hSumExp_c hMass_lin hM3_lin ⊢
        have hcomb : (1 - J_base) * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * cell45LHSubB P_tail (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 w0 vR12 vB12)
            + c7 * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * secantStage7 P_tail A_M B5_M B1_M B2_M (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 w0 vR12 vB12 K7)
            + mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * (∑ k : ι, c k * cell45Exp P_tail A B (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 w0 vR12 vB12 (t k))
            - J_base * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * cell45TotalMass (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 w0 vR12 vB12)
            + (J_base - K_bd) * mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i)
            ≤ (1 - J_base) * ((1 - lam) * (mod9M3 s₁ * cell45LHSubB P_tail s₁ p5.1 p5.2 w0 vR12 vB12)
                + lam * (mod9M3 s₂ * cell45LHSubB P_tail s₂ p5.1 p5.2 w0 vR12 vB12))
              + c7 * ((1 - lam) * (mod9M3 s₁ * secantStage7 P_tail A_M B5_M B1_M B2_M s₁ p5.1 p5.2 w0 vR12 vB12 K7)
                + lam * (mod9M3 s₂ * secantStage7 P_tail A_M B5_M B1_M B2_M s₂ p5.1 p5.2 w0 vR12 vB12 K7))
              + ((1 - lam) * (mod9M3 s₁ * (∑ k : ι, c k * cell45Exp P_tail A B s₁ p5.1 p5.2 w0 vR12 vB12 (t k)))
                + lam * (mod9M3 s₂ * (∑ k : ι, c k * cell45Exp P_tail A B s₂ p5.1 p5.2 w0 vR12 vB12 (t k))))
              - J_base * ((1 - lam) * (mod9M3 s₁ * cell45TotalMass s₁ p5.1 p5.2 w0 vR12 vB12)
                + lam * (mod9M3 s₂ * cell45TotalMass s₂ p5.1 p5.2 w0 vR12 vB12))
              + (J_base - K_bd) * ((1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂) := by
          have h3 : J_base * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * cell45TotalMass (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 w0 vR12 vB12)
              = J_base * ((1 - lam) * (mod9M3 s₁ * cell45TotalMass s₁ p5.1 p5.2 w0 vR12 vB12)
                + lam * (mod9M3 s₂ * cell45TotalMass s₂ p5.1 p5.2 w0 vR12 vB12)) := by rw [hMass_lin]
          have h4 : (J_base - K_bd) * mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i)
              = (J_base - K_bd) * ((1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂) := by rw [hM3_lin]
          linarith
        exact le_trans hcomb (le_of_eq (by ring))
      · intro sk
        have hMpos : 0 ≤ mod9M3 (sVert6 sk) := by
          linarith [(clause2a_mod9_ordering (sVert6 sk) (sVert6_mem sk)).1]
        have hle := h6_corners sk k5 k1 k2 kw
        dsimp only [g]
        exact mul_nonpos_of_nonneg_of_nonpos hMpos (sub_nonpos.2 hle)
    have hMpos : 0 < mod9M3 s := by linarith [(clause2a_mod9_ordering s hs).1]
    dsimp only [g] at hg_nonpos
    nlinarith
  -- Step 3: Now for fixed s ∈ Mod9CellWeights, reduce (v5R, v5B, w0), then v12 0, then v12 1!
  intro s v5R v5B w0 vR12 vB12 hs hv5R hv5B hv5sum hw0 hw0_le hv12
  -- First eliminate (v5R, v5B, w0) -> corners (k5, kw) for ANY valid (vR12, vB12):
  suffices h_at_v5_corners : ∀ (k5 : Fin 3) (kw : Fin 2),
      let p5 := simplexCorner3 (1 / 3) k5
      let w0' : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s p5.1 p5.2 w0' vR12 vB12 ≤ K_bd by
    let g5 : ℚ × ℚ × ℚ → ℚ := fun p =>
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p.1 p.2.1 p.2.2 vR12 vB12
    have h := prism3_max_bound g5 (1 / 3) (4 / 15) K_bd (by norm_num) (by norm_num) ?_ ?_
      v5R v5B w0 hv5R hv5B hv5sum hw0 hw0_le
    · exact h
    · intro p₁ p₂ lam hl0 hl1 _ _ _ h1w0 _ _ _ _ h2w0 _
      dsimp only [g5, thm14FullObjSubBRescaled]
      have hLH := cell45LHSubB_convex_v5w P_tail s vR12 vB12 hP0_3 hP1_3 p₁ p₂ lam hl0 hl1
      have hSec := secantStage7_convex_v5w P_tail A_M B5_M B1_M B2_M s vR12 vB12 K7 p₁ p₂ lam hl0 hl1
      have hExp : (∑ k : ι, c k * cell45Exp P_tail A B s ((1 - lam) * p₁.1 + lam * p₂.1)
            ((1 - lam) * p₁.2.1 + lam * p₂.2.1) ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 (t k))
          ≤ (1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 (t k))
            + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 (t k)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => by
          have hk := mul_le_mul_of_nonneg_left
            (cell45Exp_convex_v5w P_tail A B s vR12 vB12 (t k) hs hA hB hP5 hv12 p₁ p₂ lam
              h1w0 h2w0 hl0 hl1) (hc k)
          linarith
      have hMass : cell45TotalMass s ((1 - lam) * p₁.1 + lam * p₂.1)
            ((1 - lam) * p₁.2.1 + lam * p₂.2.1) ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12
          = (1 - lam) * cell45TotalMass s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12
            + lam * cell45TotalMass s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 := by
        unfold cell45TotalMass; ring
      have hrew : ∀ L S E T : ℚ,
          L + (1 - L) * J_base + c7 * S + E - T * J_base
            = (1 - J_base) * L + c7 * S + E - J_base * T + J_base := by intros; ring
      rw [hrew, hrew, hrew]
      have h1 := mul_le_mul_of_nonneg_left hLH h1J_nn
      have h2 := mul_le_mul_of_nonneg_left hSec hc7
      have hcomb : (1 - J_base) * cell45LHSubB P_tail s ((1 - lam) * p₁.1 + lam * p₂.1)
            ((1 - lam) * p₁.2.1 + lam * p₂.2.1) ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12
          + c7 * secantStage7 P_tail A_M B5_M B1_M B2_M s ((1 - lam) * p₁.1 + lam * p₂.1)
            ((1 - lam) * p₁.2.1 + lam * p₂.2.1) ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 K7
          + (∑ k : ι, c k * cell45Exp P_tail A B s ((1 - lam) * p₁.1 + lam * p₂.1)
            ((1 - lam) * p₁.2.1 + lam * p₂.2.1) ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 (t k))
          - J_base * cell45TotalMass s ((1 - lam) * p₁.1 + lam * p₂.1)
            ((1 - lam) * p₁.2.1 + lam * p₂.2.1) ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12
          + J_base
          ≤ (1 - J_base) * ((1 - lam) * cell45LHSubB P_tail s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12
              + lam * cell45LHSubB P_tail s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12)
            + c7 * ((1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 K7
              + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 K7)
            + ((1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 (t k))
              + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 (t k)))
            - J_base * ((1 - lam) * cell45TotalMass s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12
              + lam * cell45TotalMass s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12)
            + J_base := by
        rw [hMass]; linarith
      exact le_trans hcomb (le_of_eq (by ring))
    · intro k5 kw
      have := h_at_v5_corners k5 kw
      fin_cases kw <;> simpa [g5] using this
  -- Now fix (k5, kw), reduce v12 0 -> k1, then v12 1 -> k2:
  intro k5 kw
  set p5 := simplexCorner3 (1 / 3) k5
  set w0' : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
  have hv5R' : 0 ≤ p5.1 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
  have hv5B' : 0 ≤ p5.2 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
  have hv5sum' : p5.1 + p5.2 ≤ 1 / 3 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
  have hw0_nn' : 0 ≤ w0' := by fin_cases kw <;> norm_num [w0']
  have hw0_le' : w0' ≤ 4 / 15 := by fin_cases kw <;> norm_num [w0']
  -- Helper: convexity of thm14FullObjSubBRescaled in (vR12 j₀, vB12 j₀)
  have hconv_j : ∀ (j₀ : Fin 2) (vR vB : Fin 2 → ℚ),
      (∀ j, j ≠ j₀ → 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P_tail j)) →
      ∀ (p₁ p₂ : ℚ × ℚ) (lam : ℚ),
        (0 ≤ p₁.1 ∧ 0 ≤ p₁.2 ∧ p₁.1 + p₁.2 ≤ headBudget (P_tail j₀)) →
        (0 ≤ p₂.1 ∧ 0 ≤ p₂.2 ∧ p₂.1 + p₂.2 ≤ headBudget (P_tail j₀)) →
        0 ≤ lam → lam ≤ 1 →
        thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2 w0'
            (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
            (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
          ≤ (1 - lam) * thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2 w0'
              (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
            + lam * thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2 w0'
              (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) := by
    intro j₀ vR vB hv_other p₁ p₂ lam hp1 hp2 hl0 hl1
    unfold thm14FullObjSubBRescaled
    have hLH := cell45LHSubB_convex_v12 P_tail s p5.1 p5.2 w0' vR vB j₀ hP0_3 hP1_3 p₁ p₂ lam hl0 hl1
    have hSec := secantStage7_convex_v12 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 w0' vR vB j₀ K7 p₁ p₂ lam hl0 hl1
    have hExp : (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 w0'
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) (t k))
        ≤ (1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 w0'
            (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2) (t k))
          + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 w0'
            (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) (t k)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => by
        have hk := mul_le_mul_of_nonneg_left
          (cell45Exp_convex_v12 P_tail A B s p5.1 p5.2 w0' vR vB j₀ (t k) hs hA hB hP5
            hv5R' hv5B' hv5sum' hw0_nn' hw0_le' hv_other p₁ p₂ lam hp1 hp2 hl0 hl1) (hc k)
        linarith
    have hMass : cell45TotalMass s p5.1 p5.2 w0'
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        = (1 - lam) * cell45TotalMass s p5.1 p5.2 w0' (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
          + lam * cell45TotalMass s p5.1 p5.2 w0' (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) := by
      unfold cell45TotalMass
      fin_cases j₀ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] <;> ring
    have hrew : ∀ L S E T : ℚ,
        L + (1 - L) * J_base + c7 * S + E - T * J_base
          = (1 - J_base) * L + c7 * S + E - J_base * T + J_base := by intros; ring
    rw [hrew, hrew, hrew]
    have h1 := mul_le_mul_of_nonneg_left hLH h1J_nn
    have h2 := mul_le_mul_of_nonneg_left hSec hc7
    have hcomb : (1 - J_base) * cell45LHSubB P_tail s p5.1 p5.2 w0'
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        + c7 * secantStage7 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 w0'
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) K7
        + (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 w0'
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) (t k))
        - J_base * cell45TotalMass s p5.1 p5.2 w0'
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        + J_base
        ≤ (1 - J_base) * ((1 - lam) * cell45LHSubB P_tail s p5.1 p5.2 w0' (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
            + lam * cell45LHSubB P_tail s p5.1 p5.2 w0' (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2))
          + c7 * ((1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 w0' (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2) K7
            + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 w0' (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) K7)
          + ((1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 w0' (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2) (t k))
            + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 w0' (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) (t k)))
          - J_base * ((1 - lam) * cell45TotalMass s p5.1 p5.2 w0' (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
            + lam * cell45TotalMass s p5.1 p5.2 w0' (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2))
          + J_base := by
      rw [hMass]; linarith
    exact le_trans hcomb (le_of_eq (by ring))
  have h_eq0 : vR12 = Function.update vR12 0 (vR12 0) ∧ vB12 = Function.update vB12 0 (vB12 0) :=
    ⟨(Function.update_eq_self 0 vR12).symm, (Function.update_eq_self 0 vB12).symm⟩
  rw [h_eq0.1, h_eq0.2]
  refine simplex3_max_bound
    (fun p => thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2 w0'
      (Function.update vR12 0 p.1) (Function.update vB12 0 p.2))
    (headBudget (P_tail 0)) K_bd (headBudget_nonneg hP0_3)
    (fun p₁ p₂ lam hl0 hl1 h11 h12 h1s h21 h22 h2s =>
      hconv_j 0 vR12 vB12 (fun j _ => hv12 j) p₁ p₂ lam ⟨h11, h12, h1s⟩ ⟨h21, h22, h2s⟩ hl0 hl1)
    ?_ (vR12 0) (vB12 0) (hv12 0).1 (hv12 0).2.1 (hv12 0).2.2
  intro k1
  set vR' := Function.update vR12 0 (simplexCorner3 (headBudget (P_tail 0)) k1).1
  set vB' := Function.update vB12 0 (simplexCorner3 (headBudget (P_tail 0)) k1).2
  have hv_other1 : ∀ j : Fin 2, j ≠ 1 → 0 ≤ vR' j ∧ 0 ≤ vB' j ∧ vR' j + vB' j ≤ headBudget (P_tail j) := by
    intro j hj
    have hj0 : j = 0 := by fin_cases j; rfl; exact (hj rfl).elim
    subst hj0
    have hb := headBudget_nonneg hP0_3
    fin_cases k1 <;> simp [vR', vB', simplexCorner3, hb]
  have h_eq1 : vR' = Function.update vR' 1 (vR12 1) ∧ vB' = Function.update vB' 1 (vB12 1) := by
    constructor <;> (ext j; fin_cases j <;> simp [vR', vB'])
  rw [h_eq1.1, h_eq1.2]
  refine simplex3_max_bound
    (fun p => thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2 w0'
      (Function.update vR' 1 p.1) (Function.update vB' 1 p.2))
    (headBudget (P_tail 1)) K_bd (headBudget_nonneg hP1_3)
    (fun p₁ p₂ lam hl0 hl1 h11 h12 h1s h21 h22 h2s =>
      hconv_j 1 vR' vB' hv_other1 p₁ p₂ lam ⟨h11, h12, h1s⟩ ⟨h21, h22, h2s⟩ hl0 hl1)
    ?_ (vR12 1) (vB12 1) (hv12 1).1 (hv12 1).2.1 (hv12 1).2.2
  intro k2
  have hR_eq : Function.update vR' 1 (simplexCorner3 (headBudget (P_tail 1)) k2).1
      = (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).1
                  else (simplexCorner3 (headBudget (P_tail 1)) k2).1) := by
    ext j; fin_cases j <;> simp [vR']
  have hB_eq : Function.update vB' 1 (simplexCorner3 (headBudget (P_tail 1)) k2).2
      = (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).2
                  else (simplexCorner3 (headBudget (P_tail 1)) k2).2) := by
    ext j; fin_cases j <;> simp [vB']
  rw [hR_eq, hB_eq]
  exact hs_at_corners s hs k5 k1 k2 kw

private lemma clause4c_subA_81_reduction (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ)
    {ι : Type} [Fintype ι] (c7 K7 : ℚ) (c t : ι → ℚ) (J_base K_bd : ℚ)
    (hA : 3 ≤ A) (hB : 1 ≤ B) (hA_M : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M)
    (hP0 : 11 ≤ P_tail 0) (hP1 : 13 ≤ P_tail 1)
    (hc7 : 0 ≤ c7) (hc : ∀ k, 0 ≤ c k) (_hJ0 : 0 ≤ J_base) (hJ1 : J_base < 1)
    (hend : ∀ (sk : Fin 3) (k5 k1 k2 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
      let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        (sVert3 sk) p5.1 p5.2
        (fun j => if j = 0 then p1.1 else p2.1)
        (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) :
    ∀ (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ),
      Mod9CellWeights s →
      0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
      (∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j)) →
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s v5R v5B vR12 vB12 ≤ K_bd := by
  have hP5 : ∀ j : Fin 2, 5 ≤ P_tail j := fun j => by
    fin_cases j
    · exact le_trans (by decide) hP0
    · exact le_trans (by decide) hP1
  have hP0_3 : 3 ≤ P_tail 0 := by omega
  have hP1_3 : 3 ≤ P_tail 1 := by omega
  have h1J_nn : 0 ≤ 1 - J_base := by linarith
  have h6_corners : ∀ (sk : Fin 6) (k5 k1 k2 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
      let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        (sVert6 sk) p5.1 p5.2
        (fun j => if j = 0 then p1.1 else p2.1)
        (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd := by
    intro sk k5 k1 k2
    have hsym := thm14FullObjSubA_symm_s P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
      (simplexCorner3 (1 / 3) k5).1 (simplexCorner3 (1 / 3) k5).2
      (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).1 else (simplexCorner3 (headBudget (P_tail 1)) k2).1)
      (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).2 else (simplexCorner3 (headBudget (P_tail 1)) k2).2)
    fin_cases sk
    · exact hend 0 k5 k1 k2
    · exact hend 1 k5 k1 k2
    · exact le_of_eq_of_le hsym.1 (hend 1 k5 k1 k2)
    · exact le_of_eq_of_le hsym.2.1 (hend 1 k5 k1 k2)
    · exact hend 2 k5 k1 k2
    · exact le_of_eq_of_le hsym.2.2 (hend 2 k5 k1 k2)
  have hs_at_corners : ∀ (s : Fin 5 → ℚ), Mod9CellWeights s →
      ∀ (k5 k1 k2 : Fin 3),
        let p5 := simplexCorner3 (1 / 3) k5
        let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
        let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
        thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
          s p5.1 p5.2
          (fun j => if j = 0 then p1.1 else p2.1)
          (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd := by
    intro s hs k5 k1 k2
    set p5 := simplexCorner3 (1 / 3) k5
    set p1 := simplexCorner3 (headBudget (P_tail 0)) k1
    set p2 := simplexCorner3 (headBudget (P_tail 1)) k2
    set vR12 : Fin 2 → ℚ := fun j => if j = 0 then p1.1 else p2.1
    set vB12 : Fin 2 → ℚ := fun j => if j = 0 then p1.2 else p2.2
    have hv5R : 0 ≤ p5.1 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hv5B : 0 ≤ p5.2 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hv5sum : p5.1 + p5.2 ≤ 1 / 3 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
    have hv12 : ∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j) := by
      intro j; fin_cases j
      · have hb := headBudget_nonneg hP0_3
        fin_cases k1 <;> simp [vR12, vB12, p1, simplexCorner3, hb]
      · have hb := headBudget_nonneg hP1_3
        fin_cases k2 <;> simp [vR12, vB12, p2, simplexCorner3, hb]
    let g : (Fin 5 → ℚ) → ℚ := fun s' =>
      mod9M3 s' * (thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s' p5.1 p5.2 vR12 vB12 - K_bd)
    have hg_nonpos : g s ≤ 0 := by
      refine sVert6_convex_nonpos g ?_ ?_ s hs
      · intro s₁ s₂ lam hs1 hs2 hl0 hl1
        set sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
        have hsM := Mod9CellWeights_conv hs1 hs2 hl0 hl1
        have hM1 : mod9M3 s₁ ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering s₁ hs1).1])
        have hM2 : mod9M3 s₂ ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering s₂ hs2).1])
        have hMM : mod9M3 sM ≠ 0 := ne_of_gt (by linarith [(clause2a_mod9_ordering sM hsM).1])
        have hLH_c := cell45LHSubA_M3_convex_s P_tail p5.1 p5.2 vR12 vB12 hP0_3 hP1_3 s₁ s₂ lam hs1 hs2 hl0 hl1
        have hSec_c := secantStage7_M3_convex_s P_tail A_M B5_M B1_M B2_M p5.1 p5.2 0 vR12 vB12 K7
          hP0 hP1 hA_M hB5 hB1 hB2 hv5R hv5B hv5sum le_rfl (by norm_num) hv12 s₁ s₂ lam hs1 hs2 hl0 hl1
        have hSumExp_c :
            mod9M3 sM * (∑ k : ι, c k * cell45Exp P_tail A B sM p5.1 p5.2 0 vR12 vB12 (t k))
              ≤ (1 - lam) * (mod9M3 s₁ * (∑ k : ι, c k * cell45Exp P_tail A B s₁ p5.1 p5.2 0 vR12 vB12 (t k)))
                + lam * (mod9M3 s₂ * (∑ k : ι, c k * cell45Exp P_tail A B s₂ p5.1 p5.2 0 vR12 vB12 (t k))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => by
            have hk := mul_le_mul_of_nonneg_left
              (cell45Exp_M3_convex_s P_tail A B p5.1 p5.2 0 vR12 vB12 (t k)
                hA hB hP5 hv5R hv5B hv5sum le_rfl (by norm_num) hv12 s₁ s₂ lam hs1 hs2 hl0 hl1) (hc k)
            linarith
        have hMass_lin : mod9M3 sM * cell45TotalMass sM p5.1 p5.2 0 vR12 vB12
            = (1 - lam) * (mod9M3 s₁ * cell45TotalMass s₁ p5.1 p5.2 0 vR12 vB12)
              + lam * (mod9M3 s₂ * cell45TotalMass s₂ p5.1 p5.2 0 vR12 vB12) := by
          have hMF : ∀ s' : Fin 5 → ℚ, mod9M3 s' ≠ 0 →
              mod9M3 s' * cell45TotalMass s' p5.1 p5.2 0 vR12 vB12
              = mod9SR s' * (1 - p5.1) * (1 - vR12 0) * (1 - vR12 1)
                + mod9SB s' * (1 - p5.2) * (1 - vB12 0) * (1 - vB12 1) := by
            intro s' hM'; unfold cell45TotalMass mod9QR mod9QB; field_simp [hM']; ring
          rw [hMF sM hMM, hMF s₁ hM1, hMF s₂ hM2]
          unfold mod9SR mod9SB; dsimp only [sM]; ring
        have hM3_lin : mod9M3 sM = (1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂ := by
          unfold mod9M3; simp only [sM, Fin.sum_univ_five]; ring
        dsimp only [g, thm14FullObjSubARescaled]
        dsimp only at hLH_c hSec_c
        have hrew : ∀ M L S E T : ℚ,
            M * (L + (1 - L) * J_base + c7 * S + E - T * J_base - K_bd)
              = (1 - J_base) * (M * L) + c7 * (M * S) + M * E - J_base * (M * T) + (J_base - K_bd) * M := by
          intros; ring
        rw [hrew, hrew, hrew]
        have h1 := mul_le_mul_of_nonneg_left hLH_c h1J_nn
        have h2 := mul_le_mul_of_nonneg_left hSec_c hc7
        dsimp only [sM] at h1 h2 hSumExp_c hMass_lin hM3_lin ⊢
        have hcomb : (1 - J_base) * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * cell45LHSubA P_tail (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 vR12 vB12)
            + c7 * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * secantStage7 P_tail A_M B5_M B1_M B2_M (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 0 vR12 vB12 K7)
            + mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * (∑ k : ι, c k * cell45Exp P_tail A B (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 0 vR12 vB12 (t k))
            - J_base * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * cell45TotalMass (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 0 vR12 vB12)
            + (J_base - K_bd) * mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i)
            ≤ (1 - J_base) * ((1 - lam) * (mod9M3 s₁ * cell45LHSubA P_tail s₁ p5.1 p5.2 vR12 vB12)
                + lam * (mod9M3 s₂ * cell45LHSubA P_tail s₂ p5.1 p5.2 vR12 vB12))
              + c7 * ((1 - lam) * (mod9M3 s₁ * secantStage7 P_tail A_M B5_M B1_M B2_M s₁ p5.1 p5.2 0 vR12 vB12 K7)
                + lam * (mod9M3 s₂ * secantStage7 P_tail A_M B5_M B1_M B2_M s₂ p5.1 p5.2 0 vR12 vB12 K7))
              + ((1 - lam) * (mod9M3 s₁ * (∑ k : ι, c k * cell45Exp P_tail A B s₁ p5.1 p5.2 0 vR12 vB12 (t k)))
                + lam * (mod9M3 s₂ * (∑ k : ι, c k * cell45Exp P_tail A B s₂ p5.1 p5.2 0 vR12 vB12 (t k))))
              - J_base * ((1 - lam) * (mod9M3 s₁ * cell45TotalMass s₁ p5.1 p5.2 0 vR12 vB12)
                + lam * (mod9M3 s₂ * cell45TotalMass s₂ p5.1 p5.2 0 vR12 vB12))
              + (J_base - K_bd) * ((1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂) := by
          have h3 : J_base * (mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i) * cell45TotalMass (fun i => (1 - lam) * s₁ i + lam * s₂ i) p5.1 p5.2 0 vR12 vB12)
              = J_base * ((1 - lam) * (mod9M3 s₁ * cell45TotalMass s₁ p5.1 p5.2 0 vR12 vB12)
                + lam * (mod9M3 s₂ * cell45TotalMass s₂ p5.1 p5.2 0 vR12 vB12)) := by rw [hMass_lin]
          have h4 : (J_base - K_bd) * mod9M3 (fun i => (1 - lam) * s₁ i + lam * s₂ i)
              = (J_base - K_bd) * ((1 - lam) * mod9M3 s₁ + lam * mod9M3 s₂) := by rw [hM3_lin]
          linarith
        exact le_trans hcomb (le_of_eq (by ring))
      · intro sk
        have hMpos : 0 ≤ mod9M3 (sVert6 sk) := by
          linarith [(clause2a_mod9_ordering (sVert6 sk) (sVert6_mem sk)).1]
        have hle := h6_corners sk k5 k1 k2
        dsimp only [g]
        exact mul_nonpos_of_nonneg_of_nonpos hMpos (sub_nonpos.2 hle)
    have hMpos : 0 < mod9M3 s := by linarith [(clause2a_mod9_ordering s hs).1]
    dsimp only [g] at hg_nonpos
    nlinarith
  intro s v5R v5B vR12 vB12 hs hv5R hv5B hv5sum hv12
  suffices h_at_v5_corners : ∀ (k5 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s p5.1 p5.2 vR12 vB12 ≤ K_bd by
    refine simplex3_max_bound
      (fun p => thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p.1 p.2 vR12 vB12)
      (1 / 3) K_bd (by norm_num) ?_ h_at_v5_corners v5R v5B hv5R hv5B hv5sum
    intro p₁ p₂ lam hl0 hl1 _ _ _ _ _ _
    unfold thm14FullObjSubARescaled
    have hLH := cell45LHSubA_convex_v5 P_tail s vR12 vB12 hP0_3 hP1_3 p₁ p₂ lam hl0 hl1
    have hSec := secantStage7_convex_v5w P_tail A_M B5_M B1_M B2_M s vR12 vB12 K7
      (p₁.1, p₁.2, 0) (p₂.1, p₂.2, 0) lam hl0 hl1
    simp only [mul_zero, add_zero] at hSec
    have hExp : (∑ k : ι, c k * cell45Exp P_tail A B s ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2 + lam * p₂.2) 0 vR12 vB12 (t k))
        ≤ (1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p₁.1 p₁.2 0 vR12 vB12 (t k))
          + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p₂.1 p₂.2 0 vR12 vB12 (t k)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => by
        have hk := cell45Exp_convex_v5w P_tail A B s vR12 vB12 (t k) hs hA hB hP5 hv12
          (p₁.1, p₁.2, 0) (p₂.1, p₂.2, 0) lam le_rfl le_rfl hl0 hl1
        simp only [mul_zero, add_zero] at hk
        have hm := mul_le_mul_of_nonneg_left hk (hc k); linarith
    have hMass : cell45TotalMass s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) 0 vR12 vB12
        = (1 - lam) * cell45TotalMass s p₁.1 p₁.2 0 vR12 vB12
          + lam * cell45TotalMass s p₂.1 p₂.2 0 vR12 vB12 := by
      unfold cell45TotalMass; ring
    have hrew : ∀ L S E T : ℚ,
        L + (1 - L) * J_base + c7 * S + E - T * J_base
          = (1 - J_base) * L + c7 * S + E - J_base * T + J_base := by intros; ring
    rw [hrew, hrew, hrew]
    have h1 := mul_le_mul_of_nonneg_left hLH h1J_nn
    have h2 := mul_le_mul_of_nonneg_left hSec hc7
    have hcomb : (1 - J_base) * cell45LHSubA P_tail s ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2 + lam * p₂.2) vR12 vB12
        + c7 * secantStage7 P_tail A_M B5_M B1_M B2_M s ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2 + lam * p₂.2) 0 vR12 vB12 K7
        + (∑ k : ι, c k * cell45Exp P_tail A B s ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2 + lam * p₂.2) 0 vR12 vB12 (t k))
        - J_base * cell45TotalMass s ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2 + lam * p₂.2) 0 vR12 vB12
        + J_base
        ≤ (1 - J_base) * ((1 - lam) * cell45LHSubA P_tail s p₁.1 p₁.2 vR12 vB12
            + lam * cell45LHSubA P_tail s p₂.1 p₂.2 vR12 vB12)
          + c7 * ((1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s p₁.1 p₁.2 0 vR12 vB12 K7
            + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s p₂.1 p₂.2 0 vR12 vB12 K7)
          + ((1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p₁.1 p₁.2 0 vR12 vB12 (t k))
            + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p₂.1 p₂.2 0 vR12 vB12 (t k)))
          - J_base * ((1 - lam) * cell45TotalMass s p₁.1 p₁.2 0 vR12 vB12
            + lam * cell45TotalMass s p₂.1 p₂.2 0 vR12 vB12)
          + J_base := by
      rw [hMass]; linarith
    exact le_trans hcomb (le_of_eq (by ring))
  intro k5
  set p5 := simplexCorner3 (1 / 3) k5
  have hv5R' : 0 ≤ p5.1 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
  have hv5B' : 0 ≤ p5.2 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
  have hv5sum' : p5.1 + p5.2 ≤ 1 / 3 := by fin_cases k5 <;> norm_num [p5, simplexCorner3]
  have hconv_j : ∀ (j₀ : Fin 2) (vR vB : Fin 2 → ℚ),
      (∀ j, j ≠ j₀ → 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P_tail j)) →
      ∀ (p₁ p₂ : ℚ × ℚ) (lam : ℚ),
        (0 ≤ p₁.1 ∧ 0 ≤ p₁.2 ∧ p₁.1 + p₁.2 ≤ headBudget (P_tail j₀)) →
        (0 ≤ p₂.1 ∧ 0 ≤ p₂.2 ∧ p₂.1 + p₂.2 ≤ headBudget (P_tail j₀)) →
        0 ≤ lam → lam ≤ 1 →
        thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2
            (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
            (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
          ≤ (1 - lam) * thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2
              (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
            + lam * thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2
              (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) := by
    intro j₀ vR vB hv_other p₁ p₂ lam hp1 hp2 hl0 hl1
    unfold thm14FullObjSubARescaled
    have hLH := cell45LHSubA_convex_v12 P_tail s p5.1 p5.2 vR vB j₀ hP0_3 hP1_3 p₁ p₂ lam hl0 hl1
    have hSec := secantStage7_convex_v12 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 0 vR vB j₀ K7 p₁ p₂ lam hl0 hl1
    have hExp : (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 0
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) (t k))
        ≤ (1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 0
            (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2) (t k))
          + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 0
            (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) (t k)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => by
        have hk := mul_le_mul_of_nonneg_left
          (cell45Exp_convex_v12 P_tail A B s p5.1 p5.2 0 vR vB j₀ (t k) hs hA hB hP5
            hv5R' hv5B' hv5sum' le_rfl (by norm_num) hv_other p₁ p₂ lam hp1 hp2 hl0 hl1) (hc k)
        linarith
    have hMass : cell45TotalMass s p5.1 p5.2 0
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        = (1 - lam) * cell45TotalMass s p5.1 p5.2 0 (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
          + lam * cell45TotalMass s p5.1 p5.2 0 (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) := by
      unfold cell45TotalMass
      fin_cases j₀ <;>
        simp only [Fin.zero_eta, Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] <;> ring
    have hrew : ∀ L S E T : ℚ,
        L + (1 - L) * J_base + c7 * S + E - T * J_base
          = (1 - J_base) * L + c7 * S + E - J_base * T + J_base := by intros; ring
    rw [hrew, hrew, hrew]
    have h1 := mul_le_mul_of_nonneg_left hLH h1J_nn
    have h2 := mul_le_mul_of_nonneg_left hSec hc7
    have hcomb : (1 - J_base) * cell45LHSubA P_tail s p5.1 p5.2
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        + c7 * secantStage7 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 0
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) K7
        + (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 0
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) (t k))
        - J_base * cell45TotalMass s p5.1 p5.2 0
          (Function.update vR j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB j₀ ((1 - lam) * p₁.2 + lam * p₂.2))
        + J_base
        ≤ (1 - J_base) * ((1 - lam) * cell45LHSubA P_tail s p5.1 p5.2 (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
            + lam * cell45LHSubA P_tail s p5.1 p5.2 (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2))
          + c7 * ((1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 0 (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2) K7
            + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s p5.1 p5.2 0 (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) K7)
          + ((1 - lam) * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 0 (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2) (t k))
            + lam * (∑ k : ι, c k * cell45Exp P_tail A B s p5.1 p5.2 0 (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2) (t k)))
          - J_base * ((1 - lam) * cell45TotalMass s p5.1 p5.2 0 (Function.update vR j₀ p₁.1) (Function.update vB j₀ p₁.2)
            + lam * cell45TotalMass s p5.1 p5.2 0 (Function.update vR j₀ p₂.1) (Function.update vB j₀ p₂.2))
          + J_base := by
      rw [hMass]; linarith
    exact le_trans hcomb (le_of_eq (by ring))
  have h_eq0 : vR12 = Function.update vR12 0 (vR12 0) ∧ vB12 = Function.update vB12 0 (vB12 0) :=
    ⟨(Function.update_eq_self 0 vR12).symm, (Function.update_eq_self 0 vB12).symm⟩
  rw [h_eq0.1, h_eq0.2]
  refine simplex3_max_bound
    (fun p => thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2
      (Function.update vR12 0 p.1) (Function.update vB12 0 p.2))
    (headBudget (P_tail 0)) K_bd (headBudget_nonneg hP0_3)
    (fun p₁ p₂ lam hl0 hl1 h11 h12 h1s h21 h22 h2s =>
      hconv_j 0 vR12 vB12 (fun j _ => hv12 j) p₁ p₂ lam ⟨h11, h12, h1s⟩ ⟨h21, h22, h2s⟩ hl0 hl1)
    ?_ (vR12 0) (vB12 0) (hv12 0).1 (hv12 0).2.1 (hv12 0).2.2
  intro k1
  set vR' := Function.update vR12 0 (simplexCorner3 (headBudget (P_tail 0)) k1).1
  set vB' := Function.update vB12 0 (simplexCorner3 (headBudget (P_tail 0)) k1).2
  have hv_other1 : ∀ j : Fin 2, j ≠ 1 → 0 ≤ vR' j ∧ 0 ≤ vB' j ∧ vR' j + vB' j ≤ headBudget (P_tail j) := by
    intro j hj
    have hj0 : j = 0 := by fin_cases j; rfl; exact (hj rfl).elim
    subst hj0
    have hb := headBudget_nonneg hP0_3
    fin_cases k1 <;> simp [vR', vB', simplexCorner3, hb]
  have h_eq1 : vR' = Function.update vR' 1 (vR12 1) ∧ vB' = Function.update vB' 1 (vB12 1) := by
    constructor <;> (ext j; fin_cases j <;> simp [vR', vB'])
  rw [h_eq1.1, h_eq1.2]
  refine simplex3_max_bound
    (fun p => thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base s p5.1 p5.2
      (Function.update vR' 1 p.1) (Function.update vB' 1 p.2))
    (headBudget (P_tail 1)) K_bd (headBudget_nonneg hP1_3)
    (fun p₁ p₂ lam hl0 hl1 h11 h12 h1s h21 h22 h2s =>
      hconv_j 1 vR' vB' hv_other1 p₁ p₂ lam ⟨h11, h12, h1s⟩ ⟨h21, h22, h2s⟩ hl0 hl1)
    ?_ (vR12 1) (vB12 1) (hv12 1).1 (hv12 1).2.1 (hv12 1).2.2
  intro k2
  have hR_eq : Function.update vR' 1 (simplexCorner3 (headBudget (P_tail 1)) k2).1
      = (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).1
                  else (simplexCorner3 (headBudget (P_tail 1)) k2).1) := by
    ext j; fin_cases j <;> simp [vR']
  have hB_eq : Function.update vB' 1 (simplexCorner3 (headBudget (P_tail 1)) k2).2
      = (fun j => if j = 0 then (simplexCorner3 (headBudget (P_tail 0)) k1).2
                  else (simplexCorner3 (headBudget (P_tail 1)) k2).2) := by
    ext j; fin_cases j <;> simp [vB']
  rw [hR_eq, hB_eq]
  exact hs_at_corners s hs k5 k1 k2

private lemma clause4e_constants :
    case0HeadBound 11 13 = 223 / 495 ∧
    case1HeadBound 11 13 = 637 / 1089 ∧
    secantTailUnif (tailPair 11 13) 16 10 6 6 < 6 / 10000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [case0HeadBound, case1HeadBound, secantTailUnif,
    tailPair, headBudget, headCap]


-- ============================================================================
-- Part 6: Concrete `PrimeSurv` / `FinProb` / Sub-Probability Alignment Helpers
--         and Clause 1 (`ConcreteCase012ExtractionProp`)
-- ============================================================================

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


private lemma primeSurvProb_cylinder_cap_le (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (p h : ℕ) (hp : p.Prime) (hodd : Odd p) (hne : (PrimeSurv p h S).Nonempty)
    (e : ℕ) (he1 : 1 ≤ e) (heh : e ≤ h) (r : ℤ) :
    (primeSurvProb p h S hne).prob (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
      ≤ headCap p / (p : ℚ) ^ e := by
  have hc := primeSurvProb_cylinder_le S hS p h hp hodd hne e heh r
  simp only [show e ≠ 0 by omega, ↓reduceIte] at hc
  exact le_trans hc (min_le_right _ _)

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


private lemma finprob_prob_eq_sum_indQ {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] :
    μ.prob P = ∑ x : α, μ.pmf x * indQ (P x) := by
  unfold FinProb.prob indQ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h1 : ∑ x ∈ Finset.univ.filter P, μ.pmf x * (if P x then 1 else 0) =
      ∑ x ∈ Finset.univ.filter P, μ.pmf x :=
    Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ P x), μ.pmf x * (if P x then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
  rw [h1, h2, add_zero]

private lemma finprob_prob_union_le {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  rw [finprob_prob_eq_sum_indQ, finprob_prob_eq_sum_indQ, finprob_prob_eq_sum_indQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hle : indQ (P x ∨ Q x) ≤ indQ (P x) + indQ (Q x) := by
    unfold indQ; by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]
  have hm := mul_le_mul_of_nonneg_left hle (μ.nonneg x)
  linarith

private lemma finprob_prob_compl {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] :
    μ.prob (fun x => ¬ P x) = 1 - μ.prob P := by
  unfold FinProb.prob
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) P μ.pmf
  rw [μ.sum_one] at h
  linarith

private lemma finprob_prob_disj_union {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    μ.prob (fun x => P x ∨ Q x) = μ.prob P + μ.prob Q := by
  rw [finprob_prob_eq_sum_indQ, finprob_prob_eq_sum_indQ, finprob_prob_eq_sum_indQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : indQ (P x ∨ Q x) = indQ (P x) + indQ (Q x) := by
    unfold indQ
    by_cases hP : P x <;> by_cases hQ : Q x
    · exact (hdisj x ⟨hP, hQ⟩).elim
    · simp [hP, hQ]
    · simp [hP, hQ]
    · simp [hP, hQ]
  rw [heq]; ring

private lemma finprob_prob_le_sum_of_cover {α ι : Type*} [Fintype α] (μ : FinProb α)
    (Q : α → Prop) [DecidablePred Q] (s : Finset ι) (P : ι → α → Prop) [∀ i, DecidablePred (P i)]
    (hcover : ∀ x, Q x → ∃ i ∈ s, P i x) :
    μ.prob Q ≤ ∑ i ∈ s, μ.prob (P i) := by
  rw [finprob_prob_eq_sum_indQ]
  simp_rw [finprob_prob_eq_sum_indQ]
  have h1 : ∀ x : α, indQ (Q x) ≤ ∑ i ∈ s, indQ (P i x) := fun x => by
    unfold indQ
    by_cases hQ : Q x
    · simp only [hQ, ↓reduceIte]
      rcases hcover x hQ with ⟨i, his, hPi⟩
      have hle := Finset.single_le_sum (f := fun j => if P j x then (1 : ℚ) else 0)
        (fun j _ => by split_ifs <;> norm_num) his
      simp only [hPi, ↓reduceIte] at hle
      exact hle
    · simp only [hQ, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  calc ∑ x : α, μ.pmf x * indQ (Q x)
      ≤ ∑ x : α, μ.pmf x * (∑ i ∈ s, indQ (P i x)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (μ.nonneg x)
    _ = ∑ x : α, ∑ i ∈ s, μ.pmf x * indQ (P i x) :=
        Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ s, ∑ x : α, μ.pmf x * indQ (P i x) := Finset.sum_comm

private lemma sum3_factor {α0 α1 α2 : Type*} (s0 : Finset α0) (s1 : Finset α1) (s2 : Finset α2)
    (f0 : α0 → ℚ) (f1 : α1 → ℚ) (f2 : α2 → ℚ) :
    (∑ a0 ∈ s0, f0 a0) * (∑ a1 ∈ s1, f1 a1) * (∑ a2 ∈ s2, f2 a2)
      = ∑ a0 ∈ s0, ∑ a1 ∈ s1, ∑ a2 ∈ s2, f0 a0 * f1 a1 * f2 a2 := by
  calc (∑ a0 ∈ s0, f0 a0) * (∑ a1 ∈ s1, f1 a1) * (∑ a2 ∈ s2, f2 a2)
      = (∑ a0 ∈ s0, ∑ a1 ∈ s1, f0 a0 * f1 a1) * (∑ a2 ∈ s2, f2 a2) := by rw [Finset.sum_mul_sum]
    _ = ∑ a0 ∈ s0, ∑ a1 ∈ s1, ∑ a2 ∈ s2, f0 a0 * f1 a1 * f2 a2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]

private lemma sum4_factor {α0 α1 α2 α3 : Type*} (s0 : Finset α0) (s1 : Finset α1) (s2 : Finset α2) (s3 : Finset α3)
    (f0 : α0 → ℚ) (f1 : α1 → ℚ) (f2 : α2 → ℚ) (f3 : α3 → ℚ) :
    (∑ a0 ∈ s0, f0 a0) * (∑ a1 ∈ s1, f1 a1) * (∑ a2 ∈ s2, f2 a2) * (∑ a3 ∈ s3, f3 a3)
      = ∑ a0 ∈ s0, ∑ a1 ∈ s1, ∑ a2 ∈ s2, ∑ a3 ∈ s3, f0 a0 * f1 a1 * f2 a2 * f3 a3 := by
  calc (∑ a0 ∈ s0, f0 a0) * (∑ a1 ∈ s1, f1 a1) * (∑ a2 ∈ s2, f2 a2) * (∑ a3 ∈ s3, f3 a3)
      = (∑ a0 ∈ s0, ∑ a1 ∈ s1, f0 a0 * f1 a1) * (∑ a2 ∈ s2, f2 a2) * (∑ a3 ∈ s3, f3 a3) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ a0 ∈ s0, ∑ a1 ∈ s1, ∑ a2 ∈ s2, f0 a0 * f1 a1 * f2 a2) * (∑ a3 ∈ s3, f3 a3) := by
        congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a0 ∈ s0, ∑ a1 ∈ s1, ∑ a2 ∈ s2, ∑ a3 ∈ s3, f0 a0 * f1 a1 * f2 a2 * f3 a3 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a2 _ => ?_
        rw [Finset.mul_sum]

private lemma finprob_prob_congr {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q x) :
    μ.prob P = μ.prob Q := by
  unfold FinProb.prob
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h x

private lemma finprob_prob_diff_eq {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob (fun x => P x ∨ Q x) = μ.prob P + μ.prob (fun x => Q x ∧ ¬ P x) := by
  have heq : ∀ x, (P x ∨ Q x) ↔ (P x ∨ (Q x ∧ ¬ P x)) := fun x => by tauto
  rw [finprob_prob_congr μ _ _ heq]
  exact finprob_prob_disj_union μ P (fun x => Q x ∧ ¬ P x) (fun x ⟨h1, _, h2⟩ => h2 h1)

private lemma indQ_nonneg (P : Prop) [Decidable P] : 0 ≤ indQ P := by
  unfold indQ; split_ifs <;> norm_num

private lemma indQ_le_one (P : Prop) [Decidable P] : indQ P ≤ 1 := by
  unfold indQ; split_ifs <;> norm_num

-- Generalized sub-probability 1D hinge alignment on any `IntervalGrid Q`:
private lemma intervalGrid_min_sum {Q : ℚ} (G : IntervalGrid Q) (m : ℚ) (hm0 : 0 ≤ m) :
    ∀ i : Fin (G.m + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin G.m => j.val < i.val),
        min (max 0 (m - G.b j.castSucc)) (G.len j)
      = min m (G.b i) := by
  intro i
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    simp [G.b_zero, min_eq_right hm0]
  | succ r ih =>
    have hr : r < G.m := Nat.lt_of_succ_lt_succ hn
    have hsplit : Finset.univ.filter (fun j : Fin G.m => j.val < r + 1)
        = insert ⟨r, hr⟩ (Finset.univ.filter (fun j : Fin G.m => j.val < r)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnm : (⟨r, hr⟩ : Fin G.m) ∉ Finset.univ.filter (fun j : Fin G.m => j.val < r) := by simp
    rw [hsplit, Finset.sum_insert hnm, ih (Nat.lt_of_succ_lt hn)]
    unfold IntervalGrid.len
    have hmono := G.mono ⟨r, hr⟩
    have hc : (⟨r, hr⟩ : Fin G.m).castSucc = ⟨r, Nat.lt_of_succ_lt hn⟩ := rfl
    have hs : (⟨r, hr⟩ : Fin G.m).succ = ⟨r + 1, hn⟩ := rfl
    rw [hc, hs] at hmono ⊢
    rcases le_total m (G.b ⟨r, Nat.lt_of_succ_lt hn⟩) with h1 | h1
    · have h2 : m ≤ G.b ⟨r + 1, hn⟩ := le_trans h1 hmono
      rw [min_eq_left h1, min_eq_left h2, max_eq_left (by linarith),
        min_eq_left (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_right (by linarith)]
      rcases le_total m (G.b ⟨r + 1, hn⟩) with h2 | h2
      · rw [min_eq_left (by linarith), min_eq_left h2]; ring
      · rw [min_eq_right (by linarith), min_eq_right h2]; ring

private lemma subprob_hinge_alignment {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : FinProb α) (E : α → Prop) [DecidablePred E]
    (I : ι → α → Prop) [∀ k, DecidablePred (I k)]
    (w : ι → ℚ) (cap : ι → ℚ) (Q : ℚ) (G : IntervalGrid Q) (t : ℚ)
    (hQ : μ.prob E = Q) (hw : ∀ k, 0 ≤ w k)
    (hcap_le : ∀ k, μ.prob (fun x => E x ∧ I k x) ≤ cap k)
    (hcap_cov : ∀ k, G.covers (cap k)) :
    ∑ x ∈ Finset.univ.filter E, μ.pmf x * hinge ((∑ k : ι, w k * indQ (I k x)) - t)
      ≤ ∑ j : Fin G.m, G.len j * hinge ((∑ k : ι, w k * indQ (G.b j.succ ≤ cap k)) - t) := by
  let X : α → ℚ := fun x => ∑ k : ι, w k * indQ (I k x)
  let S_pos : Finset α := Finset.univ.filter (fun x => E x ∧ t < X x)
  let m : ℚ := ∑ x ∈ S_pos, μ.pmf x
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ => μ.nonneg x
  have hmQ : m ≤ Q := by
    rw [← hQ]; unfold FinProb.prob
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => μ.nonneg x)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
  have hstep1 : ∑ x ∈ Finset.univ.filter E, μ.pmf x * hinge (X x - t)
      = ∑ x ∈ S_pos, μ.pmf x * (X x - t) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ.filter E)
      (fun x => t < X x) (fun x => μ.pmf x * hinge (X x - t))).symm
    rw [hsplit]
    have hfilt : (Finset.univ.filter E).filter (fun x => t < X x) = S_pos := by
      ext x; simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos_eq : ∑ x ∈ S_pos, μ.pmf x * hinge (X x - t) = ∑ x ∈ S_pos, μ.pmf x * (X x - t) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hgt : t < X x := (Finset.mem_filter.mp hx).2.2
      rw [hinge_eq_self (by linarith)]
    have hzero : ∑ x ∈ (Finset.univ.filter E).filter (fun x => ¬ t < X x),
        μ.pmf x * hinge (X x - t) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hle : X x ≤ t := not_lt.mp (Finset.mem_filter.mp hx).2
      have : hinge (X x - t) = 0 := max_eq_left (by linarith)
      rw [this, mul_zero]
    rw [hfilt, hpos_eq, hzero, add_zero]
  have hstep2 : ∑ x ∈ S_pos, μ.pmf x * (X x - t)
      = (∑ k : ι, w k * ∑ x ∈ S_pos, μ.pmf x * indQ (I k x)) - t * m := by
    have h1 : ∑ x ∈ S_pos, μ.pmf x * (X x - t)
        = (∑ x ∈ S_pos, ∑ k : ι, w k * (μ.pmf x * indQ (I k x))) - t * m := by
      have hsub : ∑ x ∈ S_pos, μ.pmf x * (X x - t)
          = (∑ x ∈ S_pos, μ.pmf x * X x) - (∑ x ∈ S_pos, μ.pmf x * t) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsub]
      have htm : ∑ x ∈ S_pos, μ.pmf x * t = t * m := by
        dsimp only [m]; rw [← Finset.sum_mul, mul_comm]
      rw [htm]; congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [X]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
  have hmin_le : ∀ k : ι, ∑ x ∈ S_pos, μ.pmf x * indQ (I k x) ≤ min m (cap k) := by
    intro k
    refine le_min ?_ ?_
    · refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_left (indQ_le_one (I k x)) (μ.nonneg x); linarith
    · refine le_trans ?_ (hcap_le k)
      unfold FinProb.prob
      have hsplit_k : ∑ x ∈ S_pos, μ.pmf x * indQ (I k x)
          = ∑ x ∈ S_pos.filter (I k), μ.pmf x := by
        have h := (Finset.sum_filter_add_sum_filter_not S_pos (I k) (fun x => μ.pmf x * indQ (I k x))).symm
        rw [h]
        have h1 : ∑ x ∈ S_pos.filter (I k), μ.pmf x * indQ (I k x) = ∑ x ∈ S_pos.filter (I k), μ.pmf x :=
          Finset.sum_congr rfl fun x hx => by simp [indQ, (Finset.mem_filter.mp hx).2]
        have h2 : ∑ x ∈ S_pos.filter (fun x => ¬ I k x), μ.pmf x * indQ (I k x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [indQ, (Finset.mem_filter.mp hx).2]
        rw [h1, h2, add_zero]
      rw [hsplit_k]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => μ.nonneg x)
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxI⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxS).2.1, hxI⟩
  let δ : Fin G.m → ℚ := fun j => min (max 0 (m - G.b j.castSucc)) (G.len j)
  have hδ_nn : ∀ j, 0 ≤ δ j := fun j => le_min (le_max_left _ _) (intervalGrid_len_nonneg G j)
  have hδ_le : ∀ j, δ j ≤ G.len j := fun j => min_le_right _ _
  have hδ_tot : ∑ j : Fin G.m, δ j = m := by
    have h := intervalGrid_min_sum G m hm0 ⟨G.m, Nat.lt_succ_self G.m⟩
    have hall : Finset.univ.filter (fun j : Fin G.m => j.val < G.m) = Finset.univ := by
      ext j; simp
    rw [hall, G.b_last, min_eq_left hmQ] at h
    exact h
  have hδ_cap : ∀ k : ι, ∑ j : Fin G.m, δ j * indQ (G.b j.succ ≤ cap k) = min m (cap k) := by
    intro k
    obtain ⟨i0, hi0⟩ := hcap_cov k
    have hpref := intervalGrid_min_sum G m hm0 i0
    rw [hi0] at hpref; rw [← hpref]
    have hrew : ∑ j : Fin G.m, δ j * indQ (G.b j.succ ≤ cap k)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin G.m => G.b j.succ ≤ cap k), δ j := by
      have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin G.m => G.b j.succ ≤ cap k) (fun j => δ j * indQ (G.b j.succ ≤ cap k))).symm
      rw [h]
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin G.m => G.b j.succ ≤ cap k),
          δ j * indQ (G.b j.succ ≤ cap k)
          = ∑ j ∈ Finset.univ.filter (fun j : Fin G.m => G.b j.succ ≤ cap k), δ j :=
        Finset.sum_congr rfl fun j hj => by simp [indQ, (Finset.mem_filter.mp hj).2]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin G.m => ¬ G.b j.succ ≤ cap k),
          δ j * indQ (G.b j.succ ≤ cap k) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [indQ, (Finset.mem_filter.mp hj).2]
      rw [h1, h2, add_zero]
    rw [hrew]
    set S1 := Finset.univ.filter (fun j : Fin G.m => G.b j.succ ≤ cap k)
    set S2 := Finset.univ.filter (fun j : Fin G.m => j.val < i0.val)
    have hS2_sub : S2 ⊆ S1 := by
      intro j hj
      have hlt : j.val < i0.val := (Finset.mem_filter.mp hj).2
      have hle : j.succ ≤ i0 := by change j.val + 1 ≤ i0.val; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_trans (intervalGrid_mono_le G hle) (le_of_eq hi0)⟩
    have hsplit_u : S1 = S2 ∪ (S1 \ S2) := (Finset.union_sdiff_of_subset hS2_sub).symm
    rw [hsplit_u, Finset.sum_union Finset.disjoint_sdiff]
    have hzero : ∑ j ∈ S1 \ S2, δ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rcases Finset.mem_sdiff.mp hj with ⟨h1, h2⟩
      have hle1 : G.b j.succ ≤ cap k := (Finset.mem_filter.mp h1).2
      have hge : i0 ≤ j.castSucc := by
        have hnot : ¬ j.val < i0.val := fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        change i0.val ≤ j.val; omega
      have hle2 : cap k ≤ G.b j.castSucc := by rw [← hi0]; exact intervalGrid_mono_le G hge
      have hlen0 : G.len j = 0 := by unfold IntervalGrid.len; linarith [G.mono j]
      dsimp only [δ]; rw [hlen0]; exact le_antisymm (min_le_right _ _) (le_min (le_max_left _ _) le_rfl)
    rw [hzero, add_zero]
  have hstep3 : (∑ k : ι, w k * ∑ x ∈ S_pos, μ.pmf x * indQ (I k x)) - t * m
      ≤ ∑ j : Fin G.m, δ j * ((∑ k : ι, w k * indQ (G.b j.succ ≤ cap k)) - t) := by
    have h1 : (∑ k : ι, w k * ∑ x ∈ S_pos, μ.pmf x * indQ (I k x))
        ≤ ∑ k : ι, w k * min m (cap k) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmin_le k) (hw k)
    have h2 : (∑ k : ι, w k * min m (cap k)) - t * m
        = ∑ j : Fin G.m, δ j * ((∑ k : ι, w k * indQ (G.b j.succ ≤ cap k)) - t) := by
      simp_rw [← hδ_cap, ← hδ_tot]
      have ha : ∑ k : ι, w k * ∑ j : Fin G.m, δ j * indQ (G.b j.succ ≤ cap k)
          = ∑ j : Fin G.m, δ j * ∑ k : ι, w k * indQ (G.b j.succ ≤ cap k) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [ha, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hstep4 : ∑ j : Fin G.m, δ j * ((∑ k : ι, w k * indQ (G.b j.succ ≤ cap k)) - t)
      ≤ ∑ j : Fin G.m, G.len j * hinge ((∑ k : ι, w k * indQ (G.b j.succ ≤ cap k)) - t) := by
    refine Finset.sum_le_sum fun j _ => ?_
    set z := (∑ k : ι, w k * indQ (G.b j.succ ≤ cap k)) - t
    calc δ j * z ≤ δ j * hinge z := mul_le_mul_of_nonneg_left (le_max_right 0 z) (hδ_nn j)
      _ ≤ G.len j * hinge z := mul_le_mul_of_nonneg_right (hδ_le j) (hinge_nonneg z)
  calc ∑ x ∈ Finset.univ.filter E, μ.pmf x * hinge (X x - t)
      = (∑ k : ι, w k * ∑ x ∈ S_pos, μ.pmf x * indQ (I k x)) - t * m := by rw [hstep1, hstep2]
    _ ≤ _ := le_trans hstep3 hstep4

-- Reusable 2D & 4D product sub-probability hinge alignment:
private lemma prod2_subprob_hinge_alignment
    {α0 α1 ι : Type*} [Fintype α0] [Fintype α1] [Fintype ι]
    (μ0 : FinProb α0) (μ1 : FinProb α1)
    (E0 : α0 → Prop) [DecidablePred E0] (E1 : α1 → Prop) [DecidablePred E1]
    (Q0 Q1 : ℚ) (G0 : IntervalGrid Q0) (G1 : IntervalGrid Q1)
    (hQ0 : μ0.prob E0 = Q0) (hQ1 : μ1.prob E1 = Q1)
    (w : ι → ℚ) (hw : ∀ k, 0 ≤ w k)
    (I0 : ι → α0 → Prop) [∀ k, DecidablePred (I0 k)]
    (I1 : ι → α1 → Prop) [∀ k, DecidablePred (I1 k)]
    (c0 c1 : ι → ℚ)
    (hc0 : ∀ k, μ0.prob (fun x => E0 x ∧ I0 k x) ≤ c0 k) (hcov0 : ∀ k, G0.covers (c0 k))
    (hc1 : ∀ k, μ1.prob (fun x => E1 x ∧ I1 k x) ≤ c1 k) (hcov1 : ∀ k, G1.covers (c1 k))
    (t : ℚ) :
    ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
      ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
        hinge ((∑ k : ι, w k * indQ (I0 k x0) * indQ (I1 k x1)) - t)
      ≤ ∑ j0 : Fin G0.m, G0.len j0 *
          ∑ j1 : Fin G1.m, G1.len j1 *
            hinge ((∑ k : ι, w k * indQ (G0.b j0.succ ≤ c0 k) * indQ (G1.b j1.succ ≤ c1 k)) - t) := by
  calc _ ≤ ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
            ∑ j1 : Fin G1.m, G1.len j1 *
              hinge ((∑ k : ι, (w k * indQ (I0 k x0)) * indQ (G1.b j1.succ ≤ c1 k)) - t) :=
        Finset.sum_le_sum fun x0 _ => mul_le_mul_of_nonneg_left
          (subprob_hinge_alignment μ1 E1 I1 (fun k => w k * indQ (I0 k x0)) c1 Q1 G1 t
            hQ1 (fun k => mul_nonneg (hw k) (indQ_nonneg _)) hc1 hcov1) (μ0.nonneg x0)
    _ = ∑ j1 : Fin G1.m, G1.len j1 *
          ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
            hinge ((∑ k : ι, (w k * indQ (G1.b j1.succ ≤ c1 k)) * indQ (I0 k x0)) - t) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun x0 _ => ?_
        have hsw : ∀ k, w k * indQ (I0 k x0) * indQ (G1.b j1.succ ≤ c1 k)
            = w k * indQ (G1.b j1.succ ≤ c1 k) * indQ (I0 k x0) := fun _ => by ring
        simp_rw [hsw]; ring
    _ ≤ ∑ j1 : Fin G1.m, G1.len j1 *
          ∑ j0 : Fin G0.m, G0.len j0 *
            hinge ((∑ k : ι, (w k * indQ (G1.b j1.succ ≤ c1 k)) * indQ (G0.b j0.succ ≤ c0 k)) - t) :=
        Finset.sum_le_sum fun j1 _ => mul_le_mul_of_nonneg_left
          (subprob_hinge_alignment μ0 E0 I0 (fun k => w k * indQ (G1.b j1.succ ≤ c1 k)) c0 Q0 G0 t
            hQ0 (fun k => mul_nonneg (hw k) (indQ_nonneg _)) hc0 hcov0) (intervalGrid_len_nonneg G1 j1)
    _ = _ := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ => ?_
        have hsw : ∀ k, w k * indQ (G1.b j1.succ ≤ c1 k) * indQ (G0.b j0.succ ≤ c0 k)
            = w k * indQ (G0.b j0.succ ≤ c0 k) * indQ (G1.b j1.succ ≤ c1 k) := fun _ => by ring
        simp_rw [hsw]; ring

private lemma prod4_subprob_hinge_alignment
    {α0 α1 α2 α3 ι : Type*} [Fintype α0] [Fintype α1] [Fintype α2] [Fintype α3] [Fintype ι]
    (μ0 : FinProb α0) (μ1 : FinProb α1) (μ2 : FinProb α2) (μ3 : FinProb α3)
    (E0 : α0 → Prop) [DecidablePred E0] (E1 : α1 → Prop) [DecidablePred E1]
    (E2 : α2 → Prop) [DecidablePred E2] (E3 : α3 → Prop) [DecidablePred E3]
    (Q0 Q1 Q2 Q3 : ℚ) (G0 : IntervalGrid Q0) (G1 : IntervalGrid Q1)
    (G2 : IntervalGrid Q2) (G3 : IntervalGrid Q3)
    (hQ0 : μ0.prob E0 = Q0) (hQ1 : μ1.prob E1 = Q1)
    (hQ2 : μ2.prob E2 = Q2) (hQ3 : μ3.prob E3 = Q3)
    (w : ι → ℚ) (hw : ∀ k, 0 ≤ w k)
    (I0 : ι → α0 → Prop) [∀ k, DecidablePred (I0 k)]
    (I1 : ι → α1 → Prop) [∀ k, DecidablePred (I1 k)]
    (I2 : ι → α2 → Prop) [∀ k, DecidablePred (I2 k)]
    (I3 : ι → α3 → Prop) [∀ k, DecidablePred (I3 k)]
    (c0 c1 c2 c3 : ι → ℚ)
    (hc0 : ∀ k, μ0.prob (fun x => E0 x ∧ I0 k x) ≤ c0 k) (hcov0 : ∀ k, G0.covers (c0 k))
    (hc1 : ∀ k, μ1.prob (fun x => E1 x ∧ I1 k x) ≤ c1 k) (hcov1 : ∀ k, G1.covers (c1 k))
    (hc2 : ∀ k, μ2.prob (fun x => E2 x ∧ I2 k x) ≤ c2 k) (hcov2 : ∀ k, G2.covers (c2 k))
    (hc3 : ∀ k, μ3.prob (fun x => E3 x ∧ I3 k x) ≤ c3 k) (hcov3 : ∀ k, G3.covers (c3 k))
    (t : ℚ) :
    ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
      ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
        ∑ x2 ∈ Finset.univ.filter E2, μ2.pmf x2 *
          ∑ x3 ∈ Finset.univ.filter E3, μ3.pmf x3 *
            hinge ((∑ k : ι, w k * indQ (I0 k x0) * indQ (I1 k x1) * indQ (I2 k x2) * indQ (I3 k x3)) - t)
      ≤ ∑ j0 : Fin G0.m, G0.len j0 *
          ∑ j1 : Fin G1.m, G1.len j1 *
            ∑ j2 : Fin G2.m, G2.len j2 *
              ∑ j3 : Fin G3.m, G3.len j3 *
                hinge ((∑ k : ι, w k * indQ (G0.b j0.succ ≤ c0 k) * indQ (G1.b j1.succ ≤ c1 k)
                  * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t) := by
  -- Step 1: align (x2, x3) -> (j2, j3) via prod2:
  have h23 :
      ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
        ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
          ∑ x2 ∈ Finset.univ.filter E2, μ2.pmf x2 *
            ∑ x3 ∈ Finset.univ.filter E3, μ3.pmf x3 *
              hinge ((∑ k : ι, w k * indQ (I0 k x0) * indQ (I1 k x1) * indQ (I2 k x2) * indQ (I3 k x3)) - t)
      ≤ ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
          ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
            ∑ j2 : Fin G2.m, G2.len j2 *
              ∑ j3 : Fin G3.m, G3.len j3 *
                hinge ((∑ k : ι, w k * indQ (I0 k x0) * indQ (I1 k x1)
                  * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t) :=
    Finset.sum_le_sum fun x0 _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x1 _ => mul_le_mul_of_nonneg_left
        (prod2_subprob_hinge_alignment μ2 μ3 E2 E3 Q2 Q3 G2 G3 hQ2 hQ3
          (fun k => w k * indQ (I0 k x0) * indQ (I1 k x1))
          (fun k => mul_nonneg (mul_nonneg (hw k) (indQ_nonneg _)) (indQ_nonneg _))
          I2 I3 c2 c3 hc2 hcov2 hc3 hcov3 t) (μ1.nonneg x1)) (μ0.nonneg x0)
  -- Step 2: swap (j2, j3) outside (x0, x1), align (x0, x1) -> (j0, j1) via prod2, swap back:
  have hswap1 :
      (∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
        ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
          ∑ j2 : Fin G2.m, G2.len j2 *
            ∑ j3 : Fin G3.m, G3.len j3 *
              hinge ((∑ k : ι, w k * indQ (I0 k x0) * indQ (I1 k x1)
                * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t))
      = ∑ j2 : Fin G2.m, G2.len j2 *
          ∑ j3 : Fin G3.m, G3.len j3 *
            ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
              ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
                hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k))
                  * indQ (I0 k x0) * indQ (I1 k x1)) - t) := by
    have hprod_lhs : ∀ (F : α0 → α1 → Fin G2.m → Fin G3.m → ℚ),
        (∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
          ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
            ∑ j2 : Fin G2.m, G2.len j2 *
              ∑ j3 : Fin G3.m, G3.len j3 * F x0 x1 j2 j3)
        = ∑ j2 : Fin G2.m, G2.len j2 *
            ∑ j3 : Fin G3.m, G3.len j3 *
              ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
                ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 * F x0 x1 j2 j3 := by
      intro F
      calc _ = ∑ p ∈ (Finset.univ.filter E0) ×ˢ (Finset.univ.filter E1),
                ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
                  μ0.pmf p.1 * μ1.pmf p.2 * G2.len q.1 * G3.len q.2 * F p.1 p.2 q.1 q.2 := by
              simp only [Finset.sum_product, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
                Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => by ring
        _ = ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
              ∑ p ∈ (Finset.univ.filter E0) ×ˢ (Finset.univ.filter E1),
                μ0.pmf p.1 * μ1.pmf p.2 * G2.len q.1 * G3.len q.2 * F p.1 p.2 q.1 q.2 := Finset.sum_comm
        _ = _ := by
              simp only [Finset.sum_product, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ =>
                Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ => by ring
    rw [hprod_lhs]
    refine Finset.sum_congr rfl fun j2 _ => congrArg _ (Finset.sum_congr rfl fun j3 _ =>
      congrArg _ (Finset.sum_congr rfl fun x0 _ => congrArg _ (Finset.sum_congr rfl fun x1 _ =>
        congrArg _ (congrArg hinge (congrArg (· - t) (Finset.sum_congr rfl fun k _ => by ring))))))
  have h01 :
      (∑ j2 : Fin G2.m, G2.len j2 *
        ∑ j3 : Fin G3.m, G3.len j3 *
          ∑ x0 ∈ Finset.univ.filter E0, μ0.pmf x0 *
            ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
              hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k))
                * indQ (I0 k x0) * indQ (I1 k x1)) - t))
      ≤ ∑ j2 : Fin G2.m, G2.len j2 *
          ∑ j3 : Fin G3.m, G3.len j3 *
            ∑ j0 : Fin G0.m, G0.len j0 *
              ∑ j1 : Fin G1.m, G1.len j1 *
                hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k))
                  * indQ (G0.b j0.succ ≤ c0 k) * indQ (G1.b j1.succ ≤ c1 k)) - t) :=
    Finset.sum_le_sum fun j2 _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j3 _ => mul_le_mul_of_nonneg_left
        (prod2_subprob_hinge_alignment μ0 μ1 E0 E1 Q0 Q1 G0 G1 hQ0 hQ1
          (fun k => w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k))
          (fun k => mul_nonneg (mul_nonneg (hw k) (indQ_nonneg _)) (indQ_nonneg _))
          I0 I1 c0 c1 hc0 hcov0 hc1 hcov1 t) (intervalGrid_len_nonneg G3 j3)) (intervalGrid_len_nonneg G2 j2)
  have hswap2 :
      (∑ j2 : Fin G2.m, G2.len j2 *
        ∑ j3 : Fin G3.m, G3.len j3 *
          ∑ j0 : Fin G0.m, G0.len j0 *
            ∑ j1 : Fin G1.m, G1.len j1 *
              hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k))
                * indQ (G0.b j0.succ ≤ c0 k) * indQ (G1.b j1.succ ≤ c1 k)) - t))
      = ∑ j0 : Fin G0.m, G0.len j0 *
          ∑ j1 : Fin G1.m, G1.len j1 *
            ∑ j2 : Fin G2.m, G2.len j2 *
              ∑ j3 : Fin G3.m, G3.len j3 *
                hinge ((∑ k : ι, w k * indQ (G0.b j0.succ ≤ c0 k) * indQ (G1.b j1.succ ≤ c1 k)
                  * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t) := by
    have hF : ∀ (F : Fin G0.m → Fin G1.m → Fin G2.m → Fin G3.m → ℚ),
        (∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
          ∑ j0 : Fin G0.m, G0.len j0 * ∑ j1 : Fin G1.m, G1.len j1 * F j0 j1 j2 j3)
        = ∑ j0 : Fin G0.m, G0.len j0 * ∑ j1 : Fin G1.m, G1.len j1 *
          ∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 * F j0 j1 j2 j3 := by
      intro F
      calc _ = ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
                ∑ p ∈ (Finset.univ : Finset (Fin G0.m)) ×ˢ (Finset.univ : Finset (Fin G1.m)),
                  G0.len p.1 * G1.len p.2 * G2.len q.1 * G3.len q.2 * F p.1 p.2 q.1 q.2 := by
              simp only [Finset.sum_product, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ =>
                Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ => by ring
        _ = ∑ p ∈ (Finset.univ : Finset (Fin G0.m)) ×ˢ (Finset.univ : Finset (Fin G1.m)),
              ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
                G0.len p.1 * G1.len p.2 * G2.len q.1 * G3.len q.2 * F p.1 p.2 q.1 q.2 := Finset.sum_comm
        _ = _ := by
              simp only [Finset.sum_product, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
                Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => by ring
    rw [hF]
    refine Finset.sum_congr rfl fun j0 _ => congrArg _ (Finset.sum_congr rfl fun j1 _ =>
      congrArg _ (Finset.sum_congr rfl fun j2 _ => congrArg _ (Finset.sum_congr rfl fun j3 _ =>
        congrArg _ (congrArg hinge (congrArg (· - t) (Finset.sum_congr rfl fun k _ => by ring))))))
  linarith

-- Concrete `IntervalGrid` constructors:
private def unshrunkPrimeGrid (p A : ℕ) (cp : ℚ) (hp : 2 ≤ p) (hA : 1 ≤ A)
    (hcp0 : 0 ≤ cp) (hcp1 : cp / (p : ℚ) ≤ 1) : IntervalGrid 1 where
  m := A + 1
  b k := if k.val = 0 then 0 else if k.val ≤ A then cp / (p : ℚ) ^ (A + 1 - k.val) else 1
  b_zero := by simp
  b_last := by simp [show ¬ (A + 1 ≤ A) by omega]
  mono k := by
    have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ A by omega]
      exact div_nonneg hcp0 (pow_nonneg (le_of_lt hp_pos) _)
    · by_cases hkA : k.val + 1 ≤ A
      · have hle : k.val ≤ A := by omega
        simp only [hk0, hle, hkA, show ¬ (k.val + 1 = 0) by omega, ↓reduceIte]
        have hsub : A + 1 - k.val = (A + 1 - (k.val + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        have hpow : (p : ℚ) ^ (A + 1 - (k.val + 1)) ≤ (p : ℚ) ^ (A + 1 - (k.val + 1)) * (p : ℚ) := by
          nlinarith [pow_pos hp_pos (A + 1 - (k.val + 1))]
        exact div_le_div_of_nonneg_left hcp0 (pow_pos hp_pos _) hpow
      · have hk_eq : k.val = A := by have := k.isLt; omega
        simp only [hk_eq, show ¬ (A = 0) by omega, le_rfl, show ¬ (A + 1 = 0) by omega,
          show ¬ (A + 1 ≤ A) by omega, ↓reduceIte]
        have hsub : A + 1 - A = 1 := by omega
        rw [hsub, pow_one]; exact hcp1

private lemma unshrunkPrimeGrid_covers (p A : ℕ) (cp : ℚ) (hp : 2 ≤ p) (hA : 1 ≤ A)
    (hcp0 : 0 ≤ cp) (hcp1 : cp / (p : ℚ) ≤ 1) :
    (unshrunkPrimeGrid p A cp hp hA hcp0 hcp1).covers 1 ∧
    ∀ a : ℕ, 1 ≤ a → a ≤ A →
      (unshrunkPrimeGrid p A cp hp hA hcp0 hcp1).covers (cp / (p : ℚ) ^ a) := by
  constructor
  · exact ⟨⟨A + 1, Nat.lt_succ_self _⟩, (unshrunkPrimeGrid p A cp hp hA hcp0 hcp1).b_last⟩
  · intro a ha1 haA
    refine ⟨⟨A + 1 - a, by dsimp [unshrunkPrimeGrid]; omega⟩, ?_⟩
    dsimp only [unshrunkPrimeGrid]
    simp only [show ¬ (A + 1 - a = 0) by omega, show A + 1 - a ≤ A by omega, ↓reduceIte]
    have hsub : A + 1 - (A + 1 - a) = a := by omega
    rw [hsub]

private lemma unshrunkPrimeGrid_len (p A : ℕ) (cp : ℚ) (hp : 2 ≤ p) (hA : 1 ≤ A)
    (hcp0 : 0 ≤ cp) (hcp1 : cp / (p : ℚ) ≤ 1) (k : Fin (A + 1)) :
    (unshrunkPrimeGrid p A cp hp hA hcp0 hcp1).len k
      = primeUnshrunkAtom p cp A (A - k.val) := by
  unfold IntervalGrid.len unshrunkPrimeGrid primeUnshrunkAtom
  dsimp only [Fin.val_castSucc, Fin.val_succ]
  have hk_lt : k.val < A + 1 := k.isLt
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ A by omega,
      Nat.sub_zero, show ¬ (A = 0) by omega, lt_irrefl, sub_zero]
    have hsub : A + 1 - (0 + 1) = A := by omega
    rw [hsub]
  · by_cases hkA : k.val = A
    · simp only [hkA, show ¬ (A = 0) by omega, le_rfl, show ¬ (A + 1 = 0) by omega,
        show ¬ (A + 1 ≤ A) by omega, Nat.sub_self, ↓reduceIte]
      have hsub : A + 1 - A = 1 := by omega
      rw [hsub, pow_one]
    · have hlt : k.val + 1 ≤ A := by omega
      simp only [hk0, show k.val ≤ A by omega, show ¬ (k.val + 1 = 0) by omega, hlt,
        show ¬ (A - k.val = 0) by omega, show A - k.val < A by omega, ↓reduceIte]
      have h1 : A + 1 - (k.val + 1) = A - k.val := by omega
      have h2 : A + 1 - k.val = A - k.val + 1 := by omega
      rw [h1, h2]; ring

private lemma unshrunkPrimeGrid_level_sum (p A H : ℕ) (cp : ℚ) (hp : 2 ≤ p) (hA : 1 ≤ A)
    (_hHA : H ≤ A) (hcp_pos : 0 < cp) (hcp1 : cp / (p : ℚ) < 1) (k : Fin (A + 1)) :
    (∑ e : Fin (H + 1), indQ ((unshrunkPrimeGrid p A cp hp hA (le_of_lt hcp_pos) (le_of_lt hcp1)).b k.succ
        ≤ if e.val = 0 then 1 else cp / (p : ℚ) ^ e.val))
      ≤ ((A - k.val + 1 : ℕ) : ℚ) := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by linarith
  have hk_lt : k.val < A + 1 := k.isLt
  have hle_ind : ∀ e : Fin (H + 1),
      indQ ((unshrunkPrimeGrid p A cp hp hA (le_of_lt hcp_pos) (le_of_lt hcp1)).b k.succ
        ≤ if e.val = 0 then 1 else cp / (p : ℚ) ^ e.val)
      ≤ indQ (e.val ≤ A - k.val) := by
    intro e
    unfold indQ
    by_cases h2 : e.val ≤ A - k.val
    · simp only [h2, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [h2, ↓reduceIte]
      have hnot1 : ¬ ((unshrunkPrimeGrid p A cp hp hA (le_of_lt hcp_pos) (le_of_lt hcp1)).b k.succ
          ≤ if e.val = 0 then 1 else cp / (p : ℚ) ^ e.val) := by
        intro h1
        have he_gt : A - k.val < e.val := Nat.lt_of_not_le h2
        have he_ne0 : e.val ≠ 0 := by omega
        simp only [he_ne0, ↓reduceIte] at h1
        dsimp only [unshrunkPrimeGrid, Fin.val_succ] at h1
        by_cases hkA : k.val = A
        · simp only [hkA, show ¬ (A + 1 = 0) by omega, show ¬ (A + 1 ≤ A) by omega, ↓reduceIte] at h1
          have hpow : (p : ℚ) ≤ (p : ℚ) ^ e.val := by
            have : 1 ≤ e.val := by omega
            calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
              _ ≤ (p : ℚ) ^ e.val := pow_le_pow_right₀ (le_of_lt hp_gt1) this
          have hdiv : cp / (p : ℚ) ^ e.val ≤ cp / (p : ℚ) :=
            div_le_div_of_nonneg_left (le_of_lt hcp_pos) (by linarith) hpow
          linarith
        · have hleA : k.val + 1 ≤ A := by omega
          simp only [show ¬ (k.val + 1 = 0) by omega, hleA, ↓reduceIte] at h1
          have hsub : A + 1 - (k.val + 1) = A - k.val := by omega
          rw [hsub] at h1
          have hpow : (p : ℚ) ^ (A - k.val) < (p : ℚ) ^ e.val :=
            pow_lt_pow_right₀ hp_gt1 he_gt
          have hdiv : cp / (p : ℚ) ^ e.val < cp / (p : ℚ) ^ (A - k.val) :=
            div_lt_div_of_pos_left hcp_pos (by positivity) hpow
          linarith
      simp only [hnot1, ↓reduceIte]; exact le_rfl
  calc ∑ e : Fin (H + 1), indQ ((unshrunkPrimeGrid p A cp hp hA (le_of_lt hcp_pos) (le_of_lt hcp1)).b k.succ
        ≤ if e.val = 0 then 1 else cp / (p : ℚ) ^ e.val)
      ≤ ∑ e : Fin (H + 1), indQ (e.val ≤ A - k.val) := Finset.sum_le_sum fun e _ => hle_ind e
    _ = ((Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ A - k.val)).card : ℚ) := by
        unfold indQ
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin (H + 1) => e.val ≤ A - k.val)]
        have h1 : ∑ e ∈ Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ A - k.val),
            (if e.val ≤ A - k.val then (1 : ℚ) else 0)
            = ((Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ A - k.val)).card : ℚ) := by
          have hc : ∑ e ∈ Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ A - k.val),
              (if e.val ≤ A - k.val then (1 : ℚ) else 0)
              = ∑ _e ∈ Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ A - k.val), (1 : ℚ) :=
            Finset.sum_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ e ∈ Finset.univ.filter (fun e : Fin (H + 1) => ¬ e.val ≤ A - k.val),
            (if e.val ≤ A - k.val then (1 : ℚ) else 0) = 0 :=
          Finset.sum_eq_zero fun e he => by simp [(Finset.mem_filter.mp he).2]
        rw [h1, h2, add_zero]
    _ ≤ ((A - k.val + 1 : ℕ) : ℚ) := by
        have hcard : (Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ A - k.val)).card ≤ A - k.val + 1 := by
          have hinj : Function.Injective (fun e : Fin (H + 1) => e.val) := Fin.val_injective
          rw [← Finset.card_image_of_injective _ hinj]
          refine (Finset.card_le_card (s := (Finset.univ.filter _).image Fin.val)
            (t := Finset.range (A - k.val + 1)) ?_).trans (by simp)
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨e, he, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp he).2)
        exact_mod_cast hcard

private def branchPrimeGrid (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B)
    (hv : headCap p / (p : ℚ) ≤ 1 - v) : IntervalGrid (1 - v) where
  m := B + 1
  b k := if k.val = 0 then 0 else if k.val ≤ B then headCap p / (p : ℚ) ^ (B + 1 - k.val) else 1 - v
  b_zero := by simp
  b_last := by simp [show ¬ (B + 1 ≤ B) by omega]
  mono k := by
    have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hcp0 : 0 ≤ headCap p := le_of_lt (headCap_gt_zero p hp)
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ B by omega]
      exact div_nonneg hcp0 (pow_nonneg (le_of_lt hp_pos) _)
    · by_cases hkB : k.val + 1 ≤ B
      · simp only [hk0, show k.val ≤ B by omega, hkB, show ¬ (k.val + 1 = 0) by omega, ↓reduceIte]
        have hsub : B + 1 - k.val = (B + 1 - (k.val + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        have hpow : (p : ℚ) ^ (B + 1 - (k.val + 1)) ≤ (p : ℚ) ^ (B + 1 - (k.val + 1)) * (p : ℚ) := by
          nlinarith [pow_pos hp_pos (B + 1 - (k.val + 1))]
        exact div_le_div_of_nonneg_left hcp0 (pow_pos hp_pos _) hpow
      · have hk_eq : k.val = B := by have := k.isLt; omega
        simp only [hk_eq, show ¬ (B = 0) by omega, le_rfl, show ¬ (B + 1 = 0) by omega,
          show ¬ (B + 1 ≤ B) by omega, ↓reduceIte]
        have hsub : B + 1 - B = 1 := by omega
        rw [hsub, pow_one]; exact hv

private lemma branchPrimeGrid_covers (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B)
    (hv : headCap p / (p : ℚ) ≤ 1 - v) :
    (branchPrimeGrid p B v hp hB hv).covers (1 - v) ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ B →
      (branchPrimeGrid p B v hp hB hv).covers (headCap p / (p : ℚ) ^ b) := by
  constructor
  · exact ⟨⟨B + 1, Nat.lt_succ_self _⟩, (branchPrimeGrid p B v hp hB hv).b_last⟩
  · intro b hb1 hbB
    refine ⟨⟨B + 1 - b, by dsimp [branchPrimeGrid]; omega⟩, ?_⟩
    dsimp only [branchPrimeGrid]
    simp only [show ¬ (B + 1 - b = 0) by omega, show B + 1 - b ≤ B by omega, ↓reduceIte]
    have hsub : B + 1 - (B + 1 - b) = b := by omega
    rw [hsub]

private lemma branchPrimeGrid_len (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B)
    (hv : headCap p / (p : ℚ) ≤ 1 - v) (k : Fin (B + 1)) :
    (branchPrimeGrid p B v hp hB hv).len k = primeBranchAtom p B v (B - k.val) := by
  unfold IntervalGrid.len branchPrimeGrid primeBranchAtom
  dsimp only [Fin.val_castSucc, Fin.val_succ]
  have hk_lt : k.val < B + 1 := k.isLt
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ B by omega,
      Nat.sub_zero, show ¬ (B = 0) by omega, lt_irrefl, sub_zero]
    have hsub : B + 1 - (0 + 1) = B := by omega
    rw [hsub]
  · by_cases hkB : k.val = B
    · simp only [hkB, show ¬ (B = 0) by omega, le_rfl, show ¬ (B + 1 = 0) by omega,
        show ¬ (B + 1 ≤ B) by omega, Nat.sub_self, ↓reduceIte]
      have hsub : B + 1 - B = 1 := by omega
      rw [hsub, pow_one]; ring
    · have hlt : k.val + 1 ≤ B := by omega
      simp only [hk0, show k.val ≤ B by omega, show ¬ (k.val + 1 = 0) by omega, hlt,
        show ¬ (B - k.val = 0) by omega, show B - k.val < B by omega, ↓reduceIte]
      have h1 : B + 1 - (k.val + 1) = B - k.val := by omega
      have h2 : B + 1 - k.val = B - k.val + 1 := by omega
      rw [h1, h2]; ring

private def mod3BranchGrid (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) :
    IntervalGrid (s_br / mod9M3 s) where
  m := A
  b k :=
    if k.val = 0 then 0
    else if k.val ≤ A - 2 then (1 / mod9M3 s) / (3 : ℚ) ^ (A + 1 - k.val)
    else if k.val = A - 1 then max5 s / mod9M3 s
    else s_br / mod9M3 s
  b_zero := by simp
  b_last := by
    simp [show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega, show ¬ (A = A - 1) by omega]
  mono k := by
    have hord := clause2a_mod9_ordering s hs
    have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
    have hc3_pos : 0 < 1 / mod9M3 s := by positivity
    have hk_lt : k.val < A := k.isLt
    dsimp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ A - 2 by omega]
      positivity
    · by_cases hk1 : k.val + 1 ≤ A - 2
      · simp only [hk0, show k.val ≤ A - 2 by omega, show ¬ (k.val + 1 = 0) by omega, hk1, ↓reduceIte]
        have hsub : A + 1 - k.val = (A + 1 - (k.val + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        have hpow : (3 : ℚ) ^ (A + 1 - (k.val + 1)) ≤ (3 : ℚ) ^ (A + 1 - (k.val + 1)) * 3 := by
          nlinarith [pow_pos (by norm_num : (0 : ℚ) < 3) (A + 1 - (k.val + 1))]
        exact div_le_div_of_nonneg_left (le_of_lt hc3_pos) (by positivity) hpow
      · by_cases hk2 : k.val = A - 2
        · simp only [hk2, show ¬ (A - 2 = 0) by omega, le_rfl,
            show A - 2 + 1 = A - 1 by omega,
            show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega, ↓reduceIte]
          have hsub : A + 1 - (A - 2) = 3 := by omega
          rw [hsub]
          have h27 : (1 / mod9M3 s) / (3 : ℚ) ^ 3 = 1 / (27 * mod9M3 s) := by ring
          rw [h27]; exact le_of_lt hord.2.2.2.2.2.2
        · have hk3 : k.val = A - 1 := by omega
          simp only [hk3, show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega,
            show ¬ (A - 1 + 1 = 0) by omega, show ¬ (A - 1 + 1 ≤ A - 2) by omega,
            show ¬ (A - 1 + 1 = A - 1) by omega, ↓reduceIte]
          exact div_le_div_of_nonneg_right hbr (le_of_lt hM3_pos)

private lemma mod3BranchGrid_covers (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) :
    (mod3BranchGrid s s_br A hs hbr hA).covers (s_br / mod9M3 s) ∧
    (mod3BranchGrid s s_br A hs hbr hA).covers (max5 s / mod9M3 s) ∧
    ∀ a : ℕ, 3 ≤ a → a ≤ A →
      (mod3BranchGrid s s_br A hs hbr hA).covers ((1 / mod9M3 s) / (3 : ℚ) ^ a) := by
  refine ⟨⟨⟨A, Nat.lt_succ_self _⟩, (mod3BranchGrid s s_br A hs hbr hA).b_last⟩, ?_, ?_⟩
  · refine ⟨⟨A - 1, by dsimp [mod3BranchGrid]; omega⟩, ?_⟩
    dsimp only [mod3BranchGrid]
    simp [show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega]
  · intro a ha3 haA
    refine ⟨⟨A + 1 - a, by dsimp [mod3BranchGrid]; omega⟩, ?_⟩
    dsimp only [mod3BranchGrid]
    simp only [show ¬ (A + 1 - a = 0) by omega, show A + 1 - a ≤ A - 2 by omega, ↓reduceIte]
    have hsub : A + 1 - (A + 1 - a) = a := by omega
    rw [hsub]

private lemma mod3BranchGrid_len (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) (k : Fin A) :
    (mod3BranchGrid s s_br A hs hbr hA).len k = mod3LevelWt s s_br A (A - k.val) := by
  unfold IntervalGrid.len mod3BranchGrid mod3LevelWt
  dsimp only [Fin.val_castSucc, Fin.val_succ]
  have hk_lt : k.val < A := k.isLt
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ A - 2 by omega,
      Nat.sub_zero, show ¬ (A = 1) by omega, show ¬ (A = 2) by omega,
      show ¬ (3 ≤ A ∧ A < A) by omega, sub_zero]
    have hsub : A + 1 - (0 + 1) = A := by omega
    rw [hsub]
  · by_cases hk1 : k.val + 1 ≤ A - 2
    · simp only [hk0, show k.val ≤ A - 2 by omega, show ¬ (k.val + 1 = 0) by omega, hk1,
        show ¬ (A - k.val = 1) by omega, show ¬ (A - k.val = 2) by omega,
        show 3 ≤ A - k.val by omega, show A - k.val < A by omega, and_self, ↓reduceIte]
      have h1 : A + 1 - (k.val + 1) = A - k.val := by omega
      have h2 : A + 1 - k.val = A - k.val + 1 := by omega
      rw [h1, h2]
    · by_cases hk2 : k.val = A - 2
      · simp only [hk2, show ¬ (A - 2 = 0) by omega, le_rfl,
          show A - 2 + 1 = A - 1 by omega,
          show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega,
          show A - (A - 2) = 2 by omega,
          show ¬ (2 = 1) by decide, ↓reduceIte]
        have hsub : A + 1 - (A - 2) = 3 := by omega
        rw [hsub]; ring
      · have hk3 : k.val = A - 1 := by omega
        simp only [hk3, show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega,
          show ¬ (A - 1 + 1 = 0) by omega, show ¬ (A - 1 + 1 ≤ A - 2) by omega,
          show ¬ (A - 1 + 1 = A - 1) by omega, show A - (A - 1) = 1 by omega, ↓reduceIte]

-- ============================================================================
-- HeadSpace4 Equiv, Product Measure Factorization, & Prime Factorization Helpers
-- ============================================================================

private def headSpace4Equiv (P H : Fin 4 → ℕ) (S : Finset Row) :
    HeadSpace4 P H S ≃
      {u : Fin ((P 0) ^ (H 0)) // u ∈ PrimeSurv (P 0) (H 0) S} ×
      {u : Fin ((P 1) ^ (H 1)) // u ∈ PrimeSurv (P 1) (H 1) S} ×
      {u : Fin ((P 2) ^ (H 2)) // u ∈ PrimeSurv (P 2) (H 2) S} ×
      {u : Fin ((P 3) ^ (H 3)) // u ∈ PrimeSurv (P 3) (H 3) S} where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p i :=
    match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

private lemma crtFibreMeasure4_pmf_eq (P H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty) (x : HeadSpace4 P H S) :
    (crtFibreMeasure4 P H S hne).pmf x
      = (primeSurvProb (P 0) (H 0) S (hne 0)).pmf (x 0)
        * (primeSurvProb (P 1) (H 1) S (hne 1)).pmf (x 1)
        * (primeSurvProb (P 2) (H 2) S (hne 2)).pmf (x 2)
        * (primeSurvProb (P 3) (H 3) S (hne 3)).pmf (x 3) := by
  unfold crtFibreMeasure4 finProbPi
  simp only [Fin.prod_univ_four]

private lemma crtFibreMeasure4_sum_fubini (P H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty)
    (F : HeadSpace4 P H S → ℚ) :
    ∑ x : HeadSpace4 P H S, (crtFibreMeasure4 P H S hne).pmf x * F x
      = ∑ x0 : {u : Fin ((P 0) ^ (H 0)) // u ∈ PrimeSurv (P 0) (H 0) S},
          (primeSurvProb (P 0) (H 0) S (hne 0)).pmf x0 *
          ∑ x1 : {u : Fin ((P 1) ^ (H 1)) // u ∈ PrimeSurv (P 1) (H 1) S},
            (primeSurvProb (P 1) (H 1) S (hne 1)).pmf x1 *
            ∑ x2 : {u : Fin ((P 2) ^ (H 2)) // u ∈ PrimeSurv (P 2) (H 2) S},
              (primeSurvProb (P 2) (H 2) S (hne 2)).pmf x2 *
              ∑ x3 : {u : Fin ((P 3) ^ (H 3)) // u ∈ PrimeSurv (P 3) (H 3) S},
                (primeSurvProb (P 3) (H 3) S (hne 3)).pmf x3 *
                F ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) := by
  have heq : ∑ x : HeadSpace4 P H S, (crtFibreMeasure4 P H S hne).pmf x * F x
      = ∑ p : {u : Fin ((P 0) ^ (H 0)) // u ∈ PrimeSurv (P 0) (H 0) S} ×
              {u : Fin ((P 1) ^ (H 1)) // u ∈ PrimeSurv (P 1) (H 1) S} ×
              {u : Fin ((P 2) ^ (H 2)) // u ∈ PrimeSurv (P 2) (H 2) S} ×
              {u : Fin ((P 3) ^ (H 3)) // u ∈ PrimeSurv (P 3) (H 3) S},
          (crtFibreMeasure4 P H S hne).pmf ((headSpace4Equiv P H S).symm p)
            * F ((headSpace4Equiv P H S).symm p) := by
    refine Fintype.sum_equiv (headSpace4Equiv P H S) _ _ fun x => ?_
    simp only [Equiv.symm_apply_apply]
  rw [heq]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x3 _ => ?_
  rw [crtFibreMeasure4_pmf_eq]
  have h0 : ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 0 = x0 := rfl
  have h1 : ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 1 = x1 := rfl
  have h2 : ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 2 = x2 := rfl
  have h3 : ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 3 = x3 := rfl
  rw [h0, h1, h2, h3]
  ring

private lemma crtFibreMeasure4_prob_prod4 (P H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty)
    (A0 : {u : Fin ((P 0) ^ (H 0)) // u ∈ PrimeSurv (P 0) (H 0) S} → Prop) [DecidablePred A0]
    (A1 : {u : Fin ((P 1) ^ (H 1)) // u ∈ PrimeSurv (P 1) (H 1) S} → Prop) [DecidablePred A1]
    (A2 : {u : Fin ((P 2) ^ (H 2)) // u ∈ PrimeSurv (P 2) (H 2) S} → Prop) [DecidablePred A2]
    (A3 : {u : Fin ((P 3) ^ (H 3)) // u ∈ PrimeSurv (P 3) (H 3) S} → Prop) [DecidablePred A3] :
    (crtFibreMeasure4 P H S hne).prob (fun x => A0 (x 0) ∧ A1 (x 1) ∧ A2 (x 2) ∧ A3 (x 3))
      = (primeSurvProb (P 0) (H 0) S (hne 0)).prob A0
        * (primeSurvProb (P 1) (H 1) S (hne 1)).prob A1
        * (primeSurvProb (P 2) (H 2) S (hne 2)).prob A2
        * (primeSurvProb (P 3) (H 3) S (hne 3)).prob A3 := by
  have hind : ∀ {α : Type} [Fintype α] (μ : FinProb α) (Q : α → Prop) [DecidablePred Q],
      μ.prob Q = ∑ x : α, μ.pmf x * indQ (Q x) := by
    intro α _ μ Q _
    unfold FinProb.prob indQ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
    have h1 : ∑ x ∈ Finset.univ.filter Q, μ.pmf x * (if Q x then 1 else 0) =
        ∑ x ∈ Finset.univ.filter Q, μ.pmf x :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ Q x), μ.pmf x * (if Q x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [h1, h2, add_zero]
  rw [hind, crtFibreMeasure4_sum_fubini, hind, hind, hind, hind]
  have hmul_ind : ∀ (p0 p1 p2 p3 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3],
      indQ (p0 ∧ p1 ∧ p2 ∧ p3) = indQ p0 * indQ p1 * indQ p2 * indQ p3 := by
    intro p0 p1 p2 p3 _ _ _ _
    unfold indQ; by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;>
      simp [h0, h1, h2, h3]
  have hpt : ∀ x0 x1 x2 x3,
      indQ (A0 (((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 0)
        ∧ A1 (((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 1)
        ∧ A2 (((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 2)
        ∧ A3 (((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) 3))
      = indQ (A0 x0) * indQ (A1 x1) * indQ (A2 x2) * indQ (A3 x3) := fun x0 x1 x2 x3 =>
    hmul_ind (A0 x0) (A1 x1) (A2 x2) (A3 x3)
  simp_rw [hpt]
  rw [sum4_factor]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
    Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by ring

private lemma crtFibreMeasure4_prob_prod4_head (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (A0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} → Prop) [d0 : DecidablePred A0]
    (A1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} → Prop) [d1 : DecidablePred A1]
    (A2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S} → Prop) [d2 : DecidablePred A2]
    (A3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S} → Prop) [d3 : DecidablePred A3]
    (E : HeadSpace4 (headTuple4 p₁ p₂) H S → Prop) [DecidablePred E]
    (hE : ∀ x, E x ↔ A0 (x 0) ∧ A1 (x 1) ∧ A2 (x 2) ∧ A3 (x 3)) :
    (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).prob E
      = (primeSurvProb 3 (H 0) S (hne 0)).prob A0
        * (primeSurvProb 5 (H 1) S (hne 1)).prob A1
        * (primeSurvProb p₁ (H 2) S (hne 2)).prob A2
        * (primeSurvProb p₂ (H 3) S (hne 3)).prob A3 := by
  have h1 : (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).prob E =
      @FinProb.prob _ _ (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne)
        (fun x => A0 (x 0) ∧ A1 (x 1) ∧ A2 (x 2) ∧ A3 (x 3))
        (fun x => @instDecidableAnd _ _ (d0 (x 0)) (@instDecidableAnd _ _ (d1 (x 1)) (@instDecidableAnd _ _ (d2 (x 2)) (d3 (x 3))))) := by
    unfold FinProb.prob
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE]
  exact h1.trans (@crtFibreMeasure4_prob_prod4 (headTuple4 p₁ p₂) H S hne A0 d0 A1 d1 A2 d2 A3 d3)

private lemma crtFibreMeasure4_prob_prod_l (P H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty)
    (l : Fin 3)
    (A0 : {u : Fin ((P 0) ^ (H 0)) // u ∈ PrimeSurv (P 0) (H 0) S} → Prop) [DecidablePred A0]
    (Al : {u : Fin ((P l.succ) ^ (H l.succ)) // u ∈ PrimeSurv (P l.succ) (H l.succ) S} → Prop) [DecidablePred Al]
    (Aj1 : {u : Fin ((P (if l = 0 then (1 : Fin 3) else 0).succ) ^ (H (if l = 0 then (1 : Fin 3) else 0).succ)) //
        u ∈ PrimeSurv (P (if l = 0 then (1 : Fin 3) else 0).succ) (H (if l = 0 then (1 : Fin 3) else 0).succ) S} → Prop) [DecidablePred Aj1]
    (Aj2 : {u : Fin ((P (if l = 2 then (1 : Fin 3) else 2).succ) ^ (H (if l = 2 then (1 : Fin 3) else 2).succ)) //
        u ∈ PrimeSurv (P (if l = 2 then (1 : Fin 3) else 2).succ) (H (if l = 2 then (1 : Fin 3) else 2).succ) S} → Prop) [DecidablePred Aj2] :
    (crtFibreMeasure4 P H S hne).prob
      (fun x => A0 (x 0) ∧ Al (x l.succ)
        ∧ Aj1 (x (if l = 0 then (1 : Fin 3) else 0).succ)
        ∧ Aj2 (x (if l = 2 then (1 : Fin 3) else 2).succ))
      = (primeSurvProb (P 0) (H 0) S (hne 0)).prob A0
        * (primeSurvProb (P l.succ) (H l.succ) S (hne l.succ)).prob Al
        * (primeSurvProb (P (if l = 0 then (1 : Fin 3) else 0).succ) (H (if l = 0 then (1 : Fin 3) else 0).succ) S (hne _)).prob Aj1
        * (primeSurvProb (P (if l = 2 then (1 : Fin 3) else 2).succ) (H (if l = 2 then (1 : Fin 3) else 2).succ) S (hne _)).prob Aj2 := by
  fin_cases l
  · exact (finprob_prob_congr _ _ _ (fun _ => Iff.rfl)).trans (crtFibreMeasure4_prob_prod4 P H S hne A0 Al Aj1 Aj2)
  · have hc1 : ∀ a b c d : ℚ, a * b * c * d = a * c * b * d := by intros; ring
    exact (finprob_prob_congr _ _ _ (fun x =>
      ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h1, h3⟩,
       fun ⟨h0, h2, h1, h3⟩ => ⟨h0, h1, h2, h3⟩⟩)).trans
      ((crtFibreMeasure4_prob_prod4 P H S hne A0 Aj1 Al Aj2).trans (hc1 _ _ _ _))
  · have hc2 : ∀ a b c d : ℚ, a * b * c * d = a * d * b * c := by intros; ring
    exact (finprob_prob_congr _ _ _ (fun x =>
      ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, h2, h3, h1⟩,
       fun ⟨h0, h2, h3, h1⟩ => ⟨h0, h1, h2, h3⟩⟩)).trans
      ((crtFibreMeasure4_prob_prod4 P H S hne A0 Aj1 Aj2 Al).trans (hc2 _ _ _ _))

private lemma headTuple4_prime {p₁ p₂ : ℕ} (hP : ValidTailPair p₁ p₂) (i : Fin 4) :
    (headTuple4 p₁ p₂ i).Prime ∧ Odd (headTuple4 p₁ p₂ i) := by
  fin_cases i
  · exact ⟨by norm_num [headTuple4], ⟨1, by norm_num [headTuple4]⟩⟩
  · exact ⟨by norm_num [headTuple4], ⟨2, by norm_num [headTuple4]⟩⟩
  · exact ⟨hP.1, hP.1.odd_of_ne_two (by have := hP.2.2.1; omega)⟩
  · exact ⟨hP.2.1, hP.2.1.odd_of_ne_two (by have := hP.2.2.2.1; omega)⟩

private lemma headTuple4_inj {p₁ p₂ : ℕ} (hP : ValidTailPair p₁ p₂) :
    Function.Injective (headTuple4 p₁ p₂) := by
  intro i j hij
  have h1 := hP.2.2.1; have h2 := hP.2.2.2.1; have hne := hP.2.2.2.2
  fin_cases i <;> fin_cases j <;> simp [headTuple4] at hij ⊢ <;> omega

private lemma headTuple4_0 (p₁ p₂ : ℕ) : headTuple4 p₁ p₂ 0 = 3 := rfl
private lemma headTuple4_1 (p₁ p₂ : ℕ) : headTuple4 p₁ p₂ 1 = 5 := rfl
private lemma headTuple4_2 (p₁ p₂ : ℕ) : headTuple4 p₁ p₂ 2 = p₁ := rfl
private lemma headTuple4_3 (p₁ p₂ : ℕ) : headTuple4 p₁ p₂ 3 = p₂ := rfl

private lemma dvd_headMod4_factorization {p₁ p₂ : ℕ} (hP : ValidTailPair p₁ p₂)
    (H : Fin 4 → ℕ) {m : ℕ} (hm0 : m ≠ 0) (hdvd : m ∣ headMod4 (headTuple4 p₁ p₂) H) :
    m = 3 ^ (m.factorization 3) * 5 ^ (m.factorization 5)
        * p₁ ^ (m.factorization p₁) * p₂ ^ (m.factorization p₂) ∧
    ∀ i : Fin 4, m.factorization (headTuple4 p₁ p₂ i) ≤ H i := by
  set P := headTuple4 p₁ p₂
  have hM0 : headMod4 P H ≠ 0 := by
    unfold headMod4
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (headTuple4_prime hP i).1.ne_zero
  have hfac_M : ∀ q : ℕ, (headMod4 P H).factorization q =
      ∑ i : Fin 4, if P i = q then H i else 0 := by
    intro q
    unfold headMod4
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (headTuple4_prime hP i).1.ne_zero)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(headTuple4_prime hP i).1.factorization_pow, Finsupp.single_apply]
  have hfac_le : ∀ q : ℕ, m.factorization q ≤ (headMod4 P H).factorization q :=
    Nat.factorization_le_iff_dvd hm0 hM0 |>.mpr hdvd
  have hsupp : ∀ q ∈ m.factorization.support, q ∈ ({3, 5, p₁, p₂} : Finset ℕ) := by
    intro q hq
    have hpos : 0 < m.factorization q := Finsupp.mem_support_iff.mp hq |> Nat.pos_of_ne_zero
    have hMpos : 0 < (headMod4 P H).factorization q := lt_of_lt_of_le hpos (hfac_le q)
    rw [hfac_M] at hMpos
    by_contra hnot
    have h0 : (∑ i : Fin 4, if P i = q then H i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : P i ≠ q := by
        intro heq; subst heq; apply hnot
        fin_cases i <;> simp [P, headTuple4]
      simp [hne]
    omega
  have hprod : m = ∏ q ∈ ({3, 5, p₁, p₂} : Finset ℕ), q ^ (m.factorization q) := by
    have h1 := (Nat.prod_factorization_pow_eq_self hm0).symm
    rw [Finsupp.prod] at h1
    conv_lhs => rw [h1]
    refine Finset.prod_subset (f := fun q => q ^ (m.factorization q)) hsupp fun q _ hq => ?_
    have hz : m.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
    rw [hz, pow_zero]
  have h1 := hP.2.2.1; have h2 := hP.2.2.2.1; have hne := hP.2.2.2.2
  have h35 : (3 : ℕ) ∉ ({5, p₁, p₂} : Finset ℕ) := by simp; omega
  have h5p : (5 : ℕ) ∉ ({p₁, p₂} : Finset ℕ) := by simp; omega
  have hp12 : p₁ ∉ ({p₂} : Finset ℕ) := by simp [hne]
  rw [Finset.prod_insert h35, Finset.prod_insert h5p, Finset.prod_insert hp12,
    Finset.prod_singleton] at hprod
  constructor
  · linarith
  · intro i
    have hle := hfac_le (P i)
    rw [hfac_M] at hle
    have hsum : (∑ j : Fin 4, if P j = P i then H j else 0) = H i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp only [show P j ≠ P i from fun h => hji (headTuple4_inj hP h), ↓reduceIte]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum] at hle
    exact hle

private lemma extPart4_eq_pow_decomp {p₁ p₂ : ℕ} (hP : ValidTailPair p₁ p₂)
    (H : Fin 4 → ℕ) (S : Finset Row) (_hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    {q e : ℕ} (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    {c : Row} (_hcS : c ∈ S) (hc0 : c.2 ≠ 0) (hext : extPart4 (headTuple4 p₁ p₂) H c.2 = q ^ e) :
    c.2 = 3 ^ (c.2.factorization 3) * 5 ^ (c.2.factorization 5)
          * p₁ ^ (c.2.factorization p₁) * p₂ ^ (c.2.factorization p₂) * q ^ e := by
  set P := headTuple4 p₁ p₂
  set g := headPart4 P H c.2
  have hg_dvd_c : g ∣ c.2 := Nat.gcd_dvd_left c.2 (headMod4 P H)
  have hg_dvd_M : g ∣ headMod4 P H := Nat.gcd_dvd_right c.2 (headMod4 P H)
  have hg0 : g ≠ 0 := fun h0 => hc0 (by rw [h0, zero_dvd_iff] at hg_dvd_c; exact hg_dvd_c)
  have hc_eq : c.2 = g * q ^ e := by
    have h1 := Nat.mul_div_cancel' hg_dvd_c
    change g * extPart4 P H c.2 = c.2 at h1
    rw [hext] at h1; exact h1.symm
  have hg_fac := (dvd_headMod4_factorization hP H hg0 hg_dvd_M).1
  have hfac_eq : ∀ i : Fin 4, g.factorization (P i) = c.2.factorization (P i) := by
    intro i
    have hPi_ne_q : P i ≠ q := by
      intro heq; apply hq_not; rw [← heq]
      fin_cases i <;> simp [P, headTuple4]
    rw [hc_eq, Nat.factorization_mul hg0 (pow_ne_zero e hq.ne_zero), Finsupp.add_apply,
      hq.factorization_pow, Finsupp.single_eq_of_ne hPi_ne_q, add_zero]
  have hf0 : g.factorization 3 = c.2.factorization 3 := hfac_eq 0
  have hf1 : g.factorization 5 = c.2.factorization 5 := hfac_eq 1
  have hf2 : g.factorization p₁ = c.2.factorization p₁ := hfac_eq 2
  have hf3 : g.factorization p₂ = c.2.factorization p₂ := hfac_eq 3
  conv_lhs => rw [hc_eq, hg_fac]
  rw [hf0, hf1, hf2, hf3]

private lemma pureStageCount4_eq_sum_indQ {p₁ p₂ : ℕ} (hP : ValidTailPair p₁ p₂)
    (H : Fin 4 → ℕ) (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    {q e : ℕ} (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (x : HeadSpace4 (headTuple4 p₁ p₂) H S) :
    (pureStageCount4 (headTuple4 p₁ p₂) H q S x e : ℚ)
      = ∑ a ∈ Finset.range (H 0 + 1),
          ∑ b5 ∈ Finset.range (H 1 + 1),
            ∑ b1 ∈ Finset.range (H 2 + 1),
              ∑ b2 ∈ Finset.range (H 3 + 1),
                indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e
                      ∧ ActiveOnHead4 (headTuple4 p₁ p₂) H S x c) := by
  let P := headTuple4 p₁ p₂
  set F := S.filter (fun c => ActiveOnHead4 P H S x c ∧ extPart4 P H c.2 = q ^ e)
  set idxSet : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1) ×ˢ Finset.range (H 2 + 1) ×ˢ Finset.range (H 3 + 1)
  have hsum_prod :
      (∑ a ∈ Finset.range (H 0 + 1), ∑ b5 ∈ Finset.range (H 1 + 1),
        ∑ b1 ∈ Finset.range (H 2 + 1), ∑ b2 ∈ Finset.range (H 3 + 1),
          indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ ActiveOnHead4 P H S x c))
      = ∑ t ∈ idxSet,
          indQ (∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 * q ^ e
                ∧ ActiveOnHead4 P H S x c) := by
    simp only [idxSet, Finset.sum_product]
  rw [hsum_prod]
  let φ : Row → ℕ × ℕ × ℕ × ℕ := fun c =>
    (c.2.factorization 3, c.2.factorization 5, c.2.factorization p₁, c.2.factorization p₂)
  have hmem : ∀ c ∈ F, φ c ∈ idxSet ∧
      c.2 = 3 ^ (φ c).1 * 5 ^ (φ c).2.1 * p₁ ^ (φ c).2.2.1 * p₂ ^ (φ c).2.2.2 * q ^ e := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, _, hext⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hde := extPart4_eq_pow_decomp hP H S hH hq hq_not hcS hc0 hext
    have h0 := hH.2.2.2.2 c hcS 0
    have h1 := hH.2.2.2.2 c hcS 1
    have h2 := hH.2.2.2.2 c hcS 2
    have h3 := hH.2.2.2.2 c hcS 3
    simp only [headTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    refine ⟨?_, hde⟩
    simp only [idxSet, φ, Finset.mem_product, Finset.mem_range]; omega
  have hinj : Set.InjOn φ F := by
    intro c1 hc1 c2 hc2 heq
    by_contra hne
    have h1 := (hmem c1 hc1).2
    have h2 := (hmem c2 hc2).2
    exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
      (by rw [h1, h2, heq])
  have himg_eq : idxSet.filter (fun t =>
      ∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 * q ^ e
        ∧ ActiveOnHead4 P H S x c) = F.image φ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ht_idx, c, hcS, hc_eq, hact⟩
      have hM_eq : headPart4 P H c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 := by
        unfold headPart4
        have ht_lt : t.1 ≤ H 0 ∧ t.2.1 ≤ H 1 ∧ t.2.2.1 ≤ H 2 ∧ t.2.2.2 ≤ H 3 := by
          simp only [idxSet, Finset.mem_product, Finset.mem_range] at ht_idx; omega
        have hdvd_M : 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 ∣ headMod4 P H := by
          unfold headMod4; rw [Fin.prod_univ_four]
          simp only [P, headTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (Nat.pow_dvd_pow 3 ht_lt.1)
            (Nat.pow_dvd_pow 5 ht_lt.2.1)) (Nat.pow_dvd_pow p₁ ht_lt.2.2.1))
            (Nat.pow_dvd_pow p₂ ht_lt.2.2.2)
        have hcop : Nat.Coprime (q ^ e) (headMod4 P H) := by
          refine Nat.Coprime.pow_left e ?_
          unfold headMod4
          refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.pow_right (H i) ?_
          refine (hq.coprime_iff_not_dvd).mpr fun hd => ?_
          have heq := (Nat.prime_dvd_prime_iff_eq hq (headTuple4_prime hP i).1).mp hd
          apply hq_not; rw [heq]; fin_cases i <;> simp [headTuple4]
        rw [hc_eq, Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel_right _ hcop, Nat.gcd_comm, Nat.gcd_eq_left hdvd_M]
      have hext : extPart4 P H c.2 = q ^ e := by
        unfold extPart4; rw [hM_eq, hc_eq]
        have hpos : 0 < 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 := by
          have := hP.2.2.1; have := hP.2.2.2.1; positivity
        exact Nat.mul_div_cancel_left (q ^ e) hpos
      have hcF : c ∈ F := Finset.mem_filter.mpr ⟨hcS, hact, hext⟩
      refine ⟨c, hcF, ?_⟩
      have hfac_of : ∀ (r : ℕ), r.Prime → ∀ (e0 e1 e2 e3 : ℕ),
          (3 ^ e0 * 5 ^ e1 * p₁ ^ e2 * p₂ ^ e3 * q ^ e).factorization r
            = (if 3 = r then e0 else 0) + (if 5 = r then e1 else 0)
              + (if p₁ = r then e2 else 0) + (if p₂ = r then e3 else 0)
              + (if q = r then e else 0) := by
        intro r _ e0 e1 e2 e3
        have hp1_ne : p₁ ≠ 0 := hP.1.ne_zero
        have hp2_ne : p₂ ≠ 0 := hP.2.1.ne_zero
        have hq_ne : q ≠ 0 := hq.ne_zero
        rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hq_ne),
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hp2_ne),
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hp1_ne),
          Nat.factorization_mul (by positivity) (by positivity)]
        simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
          (by norm_num : Nat.Prime 5).factorization_pow, hP.1.factorization_pow,
          hP.2.1.factorization_pow, hq.factorization_pow, Finsupp.single_apply]
      have h1 := hP.2.2.1; have h2 := hP.2.2.2.1; have hne := hP.2.2.2.2
      have hq3 : q ≠ 3 := fun h => hq_not (by simp [h])
      have hq5 : q ≠ 5 := fun h => hq_not (by simp [h])
      have hqp1 : q ≠ p₁ := fun h => hq_not (by simp [h])
      have hqp2 : q ≠ p₂ := fun h => hq_not (by simp [h])
      have hf3 := hfac_of 3 (by norm_num) t.1 t.2.1 t.2.2.1 t.2.2.2
      have hf5 := hfac_of 5 (by norm_num) t.1 t.2.1 t.2.2.1 t.2.2.2
      have hfp1 := hfac_of p₁ hP.1 t.1 t.2.1 t.2.2.1 t.2.2.2
      have hfp2 := hfac_of p₂ hP.2.1 t.1 t.2.1 t.2.2.1 t.2.2.2
      dsimp only [φ]; rw [hc_eq, hf3, hf5, hfp1, hfp2]
      ext <;> simp [hq3, hq5, hqp1, hqp2, hne, show p₁ ≠ 3 by omega, show p₂ ≠ 3 by omega,
        show p₁ ≠ 5 by omega, show p₂ ≠ 5 by omega, show p₂ ≠ p₁ by omega,
        show (3 : ℕ) ≠ p₁ by omega, show (3 : ℕ) ≠ p₂ by omega,
        show (5 : ℕ) ≠ p₁ by omega, show (5 : ℕ) ≠ p₂ by omega]
    · rintro ⟨c, hcF, rfl⟩
      rcases Finset.mem_filter.mp hcF with ⟨hcS, hact, _⟩
      exact ⟨(hmem c hcF).1, c, hcS, (hmem c hcF).2, hact⟩
  have hsum_ind :
      ∑ t ∈ idxSet, indQ (∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 * q ^ e
          ∧ ActiveOnHead4 P H S x c)
      = ((idxSet.filter (fun t => ∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 * q ^ e
          ∧ ActiveOnHead4 P H S x c)).card : ℚ) := by
    have hgen : ∀ (P0 : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P0],
        ∑ t ∈ idxSet, indQ (P0 t) = ((idxSet.filter P0).card : ℚ) := by
      intro P0 _
      unfold indQ
      rw [← Finset.sum_filter_add_sum_filter_not idxSet P0]
      have h1 : ∑ t ∈ idxSet.filter P0, (if P0 t then (1 : ℚ) else 0) = ((idxSet.filter P0).card : ℚ) := by
        have hc : ∑ t ∈ idxSet.filter P0, (if P0 t then (1 : ℚ) else 0) = ∑ _t ∈ idxSet.filter P0, (1 : ℚ) :=
          Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ t ∈ idxSet.filter (fun t => ¬ P0 t), (if P0 t then (1 : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by simp [(Finset.mem_filter.mp ht).2]
      rw [h1, h2, add_zero]
    exact hgen _
  rw [hsum_ind, himg_eq, Finset.card_image_of_injOn hinj]
  rfl

-- ============================================================================
-- PrimeSurv 3 Case 0 & Case 1 Extraction + Unified Bounds
-- ============================================================================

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
      · simp only [pow_one] at hceq
        apply hno3; exact ⟨c.1, by rwa [← hceq]⟩
    have hfac : c.2.factorization 3 = e := by
      rw [hceq, (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same]
    refine ⟨Finset.mem_Icc.mpr ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega⟩, ?_⟩
    dsimp only [φ]; rw [hfac, Nat.sub_add_cancel (by omega : 1 ≤ e), hceq]
  have hinj : Set.InjOn φ S3 := by
    intro c1 hc1 c2 hc2 heq
    by_contra hne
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
  have hle_univ : (PrimeSurv 3 h S).card ≤ 3 ^ h := by
    calc (PrimeSurv 3 h S).card ≤ (Finset.univ : Finset (Fin (3 ^ h))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 3 ^ h := by simp
  have hlow : 5 * 3 ^ h + 3 ≤ 6 * (PrimeSurv 3 h S).card := by
    have h2 := Nat.mul_le_mul_left 2 hkill
    omega
  have hcard_pos : 0 < (PrimeSurv 3 h S).card := by
    have : 0 < 3 ^ h := by positivity
    omega
  have hne : (PrimeSurv 3 h S).Nonempty := Finset.card_pos.mp hcard_pos
  refine ⟨hne, fun a ha1 hah r => ?_⟩
  have hfilt_le : (Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ 3 ^ (h - a) := by
    rw [← card_fin_inClass_prime_pow 3 h a (by decide) hah r]
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
  unfold FinProb.prob primeSurvProb
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  have hlowQ : (5 : ℚ) * (3 : ℚ) ^ h + 3 ≤ 6 * ((PrimeSurv 3 h S).card : ℚ) := by
    exact_mod_cast hlow
  have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (3 : ℚ) ^ (h - a) := by
    exact_mod_cast hfilt_le
  have hcard_posQ : (0 : ℚ) < ((PrimeSurv 3 h S).card : ℚ) := by exact_mod_cast hcard_pos
  have hpow_eq : (3 : ℚ) ^ (h - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hah]
  calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv 3 h S).card : ℚ))
      ≤ (3 : ℚ) ^ (h - a) / ((PrimeSurv 3 h S).card : ℚ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hfiltQ (by positivity)
    _ ≤ (6 / 5 : ℚ) / (3 : ℚ) ^ a := by
        rw [div_le_div_iff₀ hcard_posQ (by positivity)]
        have hmul : (3 : ℚ) ^ (h - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ h := hpow_eq
        nlinarith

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
    · have hceq : c = (r3, 3) := by
        by_contra hne; exact hS.2 c hcS (r3, 3) hr3 hne hc3
      subst hceq
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩)
      simpa [InClass] using hin
    · by_cases hc9 : c.2 = 9
      · have hd3 : (3 : ℤ) ∣ c.1 - r3 := hred9 c.1 (by rwa [← hc9])
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩)
        unfold InClass at hin; rw [hc9] at hin
        have h3u : (3 : ℤ) ∣ (u.val : ℤ) - c.1 := dvd_trans (by norm_num) hin
        have hsum := dvd_add h3u hd3
        simpa [sub_add_sub_cancel] using hsum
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
    intro c1 hc1 c2 hc2 heq
    by_contra hne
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
            rw [heq, card_fin_inClass_prime_pow 3 h (φ c + 2) (by decide) hle c.1]
            congr 1; omega
        _ = ∑ k ∈ S_hi.image φ, 3 ^ (h - 2 - k) :=
            (Finset.sum_image (f := fun k => 3 ^ (h - 2 - k)) (g := φ) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (h - 2), 3 ^ (h - 2 - k) :=
            Finset.sum_le_sum_of_subset fun k hk => by
              rcases Finset.mem_image.mp hk with ⟨c, hc, rfl⟩; exact (hmem c hc).1
    omega
  have hgeom := geom_sum_nat 3 (h - 2) (by decide)
  have h3pow1 : 3 * 3 ^ (h - 1) = 3 ^ h := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have h3pow2 : 9 * 3 ^ (h - 2) = 3 ^ h := by
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this, mul_comm, ← pow_add, Nat.sub_add_cancel hh]
  have hle_univ : (PrimeSurv 3 h S).card ≤ 3 ^ h := by
    calc (PrimeSurv 3 h S).card ≤ (Finset.univ : Finset (Fin (3 ^ h))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 3 ^ h := by simp
  have hlow : 11 * 3 ^ h + 9 ≤ 18 * (PrimeSurv 3 h S).card := by
    have h2 := Nat.mul_le_mul_left 2 hkill
    omega
  have hcard_pos : 0 < (PrimeSurv 3 h S).card := by
    have : 0 < 3 ^ h := by positivity
    omega
  have hne : (PrimeSurv 3 h S).Nonempty := Finset.card_pos.mp hcard_pos
  refine ⟨hne, fun a ha1 hah r => ?_⟩
  have hfilt_le : (Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ 3 ^ (h - a) := by
    rw [← card_fin_inClass_prime_pow 3 h a (by decide) hah r]
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
  unfold FinProb.prob primeSurvProb
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  have hlowQ : (11 : ℚ) * (3 : ℚ) ^ h + 9 ≤ 18 * ((PrimeSurv 3 h S).card : ℚ) := by
    exact_mod_cast hlow
  have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (3 ^ h) // u ∈ PrimeSurv 3 h S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (3 : ℚ) ^ (h - a) := by
    exact_mod_cast hfilt_le
  have hcard_posQ : (0 : ℚ) < ((PrimeSurv 3 h S).card : ℚ) := by exact_mod_cast hcard_pos
  have hpow_eq : (3 : ℚ) ^ (h - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hah]
  calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv 3 h S).card : ℚ))
      ≤ (3 : ℚ) ^ (h - a) / ((PrimeSurv 3 h S).card : ℚ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]; exact mul_le_mul_of_nonneg_right hfiltQ (by positivity)
    _ ≤ (18 / 11 : ℚ) / (3 : ℚ) ^ a := by
        rw [div_le_div_iff₀ hcard_posQ (by positivity)]
        have hmul : (3 : ℚ) ^ (h - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ h := hpow_eq
        nlinarith

private lemma headBudget_geom_le (p h : ℕ) (hp5 : 5 ≤ p) :
    ∑ b ∈ Finset.Icc 1 h, headCap p / (p : ℚ) ^ b ≤ headBudget p := by
  have hg := geom_sum_rat_le p (by omega) 1 h le_rfl
  have heq : ∑ b ∈ Finset.Icc 1 h, headCap p / (p : ℚ) ^ b
      = headCap p * ∑ b ∈ Finset.Icc 1 h, (1 : ℚ) / (p : ℚ) ^ b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  have hcap_nn : 0 ≤ headCap p := le_of_lt (headCap_gt_zero p hp5)
  have hmul := mul_le_mul_of_nonneg_left hg hcap_nn
  have hident : headCap p * (1 / (((p : ℚ) - 1) * (p : ℚ) ^ (1 - 1))) = headBudget p := by
    unfold headCap headBudget
    have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
    have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℚ) - 2 ≠ 0 := by linarith
    simp only [Nat.sub_self, pow_zero, mul_one]; field_simp [h1, h2]
  linarith

private lemma case01_hitHeadMixed4_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (c3 : ℚ) (hc3_nn : 0 ≤ c3)
    (hcap3 : ∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ c3 / ((3 : ℚ) ^ a)) :
    let s0 : ℚ := 1 / 3
    let s1 : ℚ := headBudget p₁
    let s2 : ℚ := headBudget p₂
    (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).prob (hitHeadMixed4 (headTuple4 p₁ p₂) H S)
      ≤ (c3 / 2) * (s0 + s1 + s2) + (1 + c3 / 2) * (s0 * s1 + s0 * s2 + s1 * s2 + s0 * s1 * s2) := by
  set P := headTuple4 p₁ p₂
  set μ := crtFibreMeasure4 P H S hne
  set S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
  have h1 : μ.prob (hitHeadMixed4 P H S) ≤ ∑ c ∈ S_mix, μ.prob (fun x => ActiveOnHead4 P H S x c) := by
    have heq : μ.prob (hitHeadMixed4 P H S) = μ.prob (fun x => ∃ c ∈ S_mix, ActiveOnHead4 P H S x c) := by
      refine finprob_prob_congr μ _ _ fun x => ?_
      unfold hitHeadMixed4; simp only [S_mix, Finset.mem_filter]; tauto
    rw [heq]; exact finprob_prob_exists_le_sum μ S_mix (fun c x => ActiveOnHead4 P H S x c)
  have hcap_p : ∀ (i : Fin 4) (e : ℕ) (he : e ≤ H i) (r : ℤ),
      (primeSurvProb (P i) (H i) S (hne i)).prob
        (fun u => (((P i) ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
      ≤ if e = 0 then 1
        else (if i = 0 then c3 else headCap (P i)) / ((P i : ℚ) ^ e) := by
    intro i e he r
    by_cases he0 : e = 0
    · subst he0; simp only [↓reduceIte]; exact finprob_prob_le_one _ _
    · simp only [he0, ↓reduceIte]
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte]
        exact hcap3 e (Nat.pos_of_ne_zero he0) he r
      · exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) e (Nat.pos_of_ne_zero he0) he r
      · exact primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1
          (headTuple4_prime hP 2).2 (hne 2) e (Nat.pos_of_ne_zero he0) he r
      · exact primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1
          (headTuple4_prime hP 3).2 (hne 3) e (Nat.pos_of_ne_zero he0) he r
  let φ : Row → ℕ × ℕ × ℕ × ℕ := fun c =>
    (c.2.factorization 3, c.2.factorization 5, c.2.factorization p₁, c.2.factorization p₂)
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1) ×ˢ Finset.range (H 2 + 1) ×ˢ Finset.range (H 3 + 1)).filter
      (fun t => ¬ (t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0) ∧
                ¬ (t.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0) ∧
                ¬ (t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.2 = 0) ∧
                ¬ (t.1 = 0 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0))
  have hmem : ∀ c ∈ S_mix, φ c ∈ B ∧
      c.2 = 3 ^ (φ c).1 * 5 ^ (φ c).2.1 * p₁ ^ (φ c).2.2.1 * p₂ ^ (φ c).2.2.2 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd, hnp⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hf := dvd_headMod4_factorization hP H hc0 hdvd
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, hf.1⟩
    · have h0 := hf.2 0; have h1' := hf.2 1; have h2 := hf.2 2; have h3 := hf.2 3
      simp only [headTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2 h3
      simp only [φ, Finset.mem_product, Finset.mem_range]; omega
    · rintro ⟨h5, hp1, hp2⟩; apply hnp 0
      dsimp only [φ] at h5 hp1 hp2
      have h0 := hf.2 0; simp only [P, headTuple4, Matrix.cons_val_zero] at h0 ⊢
      rw [hf.1, h5, hp1, hp2]; simp [Nat.pow_dvd_pow 3 h0]
    · rintro ⟨h3, hp1, hp2⟩; apply hnp 1
      dsimp only [φ] at h3 hp1 hp2
      have h1' : c.2.factorization 5 ≤ H 1 := hf.2 1
      change c.2 ∣ 5 ^ H 1
      rw [hf.1, h3, hp1, hp2]; simp [Nat.pow_dvd_pow 5 h1']
    · rintro ⟨h3, h5, hp2⟩; apply hnp 2
      dsimp only [φ] at h3 h5 hp2
      have h2 := hf.2 2; simp only [P, headTuple4, Matrix.cons_val] at h2 ⊢
      rw [hf.1, h3, h5, hp2]; simp [Nat.pow_dvd_pow p₁ h2]
    · rintro ⟨h3, h5, hp1⟩; apply hnp 3
      dsimp only [φ] at h3 h5 hp1
      have h3' := hf.2 3; simp only [P, headTuple4, Matrix.cons_val] at h3' ⊢
      rw [hf.1, h3, h5, hp1]; simp [Nat.pow_dvd_pow p₂ h3']
  have hinj : Set.InjOn φ S_mix := by
    intro c1 hc1 c2 hc2 heq
    by_contra hne
    exact hS.2 c1 (Finset.mem_filter.mp hc1).1 c2 (Finset.mem_filter.mp hc2).1 hne
      (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
  let term : ℕ × ℕ × ℕ × ℕ → ℚ := fun t =>
    (if t.1 = 0 then 1 else c3 / (3 : ℚ) ^ t.1) *
    (if t.2.1 = 0 then 1 else headCap 5 / (5 : ℚ) ^ t.2.1) *
    (if t.2.2.1 = 0 then 1 else headCap p₁ / (p₁ : ℚ) ^ t.2.2.1) *
    (if t.2.2.2 = 0 then 1 else headCap p₂ / (p₂ : ℚ) ^ t.2.2.2)
  have hterm_nn : ∀ t, 0 ≤ term t := fun t => by
    have h1 := headCap_gt_zero 5 (by decide)
    have h2 := headCap_gt_zero p₁ (by have := hP.2.2.1; omega)
    have h3 := headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega)
    dsimp only [term]
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> (split_ifs <;> positivity)
  have hc_le : ∀ c ∈ S_mix, μ.prob (fun x => ActiveOnHead4 P H S x c) ≤ term (φ c) := by
    intro c hc
    have hact_eq : μ.prob (fun x => ActiveOnHead4 P H S x c) =
        (primeSurvProb (P 0) (H 0) S (hne 0)).prob (fun u => (((P 0) ^ (c.2.factorization (P 0)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 1) (H 1) S (hne 1)).prob (fun u => (((P 1) ^ (c.2.factorization (P 1)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 2) (H 2) S (hne 2)).prob (fun u => (((P 2) ^ (c.2.factorization (P 2)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 3) (H 3) S (hne 3)).prob (fun u => (((P 3) ^ (c.2.factorization (P 3)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
      rw [← crtFibreMeasure4_prob_prod4 P H S hne]
      refine finprob_prob_congr μ _ _ fun x => ?_
      unfold ActiveOnHead4
      constructor
      · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
      · rintro ⟨h0, h1', h2, h3⟩ i; fin_cases i <;> assumption
    rw [hact_eq]
    have hcS := (Finset.mem_filter.mp hc).1
    have h0 := hcap_p 0 (c.2.factorization (P 0)) (hH.2.2.2.2 c hcS 0) c.1
    have h1' := hcap_p 1 (c.2.factorization (P 1)) (hH.2.2.2.2 c hcS 1) c.1
    have h2 := hcap_p 2 (c.2.factorization (P 2)) (hH.2.2.2.2 c hcS 2) c.1
    have h3 := hcap_p 3 (c.2.factorization (P 3)) (hH.2.2.2.2 c hcS 3) c.1
    have hn0 := finprob_prob_nonneg (primeSurvProb (P 0) (H 0) S (hne 0)) (fun u => (((P 0) ^ (c.2.factorization (P 0)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn1 := finprob_prob_nonneg (primeSurvProb (P 1) (H 1) S (hne 1)) (fun u => (((P 1) ^ (c.2.factorization (P 1)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn2 := finprob_prob_nonneg (primeSurvProb (P 2) (H 2) S (hne 2)) (fun u => (((P 2) ^ (c.2.factorization (P 2)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn3 := finprob_prob_nonneg (primeSurvProb (P 3) (H 3) S (hne 3)) (fun u => (((P 3) ^ (c.2.factorization (P 3)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hprod_le := mul_le_mul (mul_le_mul (mul_le_mul h0 h1' hn1 (le_trans hn0 h0)) h2 hn2
      (mul_nonneg (le_trans hn0 h0) (le_trans hn1 h1'))) h3 hn3
      (mul_nonneg (mul_nonneg (le_trans hn0 h0) (le_trans hn1 h1')) (le_trans hn2 h2))
    simpa [term, φ, P, headTuple4] using hprod_le
  set A3 : ℚ := ∑ a ∈ Finset.Icc 1 (H 0), c3 / (3 : ℚ) ^ a
  set A5 : ℚ := ∑ b5 ∈ Finset.Icc 1 (H 1), headCap 5 / (5 : ℚ) ^ b5
  set A1 : ℚ := ∑ b1 ∈ Finset.Icc 1 (H 2), headCap p₁ / (p₁ : ℚ) ^ b1
  set A2 : ℚ := ∑ b2 ∈ Finset.Icc 1 (H 3), headCap p₂ / (p₂ : ℚ) ^ b2
  have hA3_nn : 0 ≤ A3 := Finset.sum_nonneg fun _ _ => by positivity
  have hA5_nn : 0 ≤ A5 := Finset.sum_nonneg fun _ _ =>
    div_nonneg (le_of_lt (headCap_gt_zero 5 (by decide))) (by positivity)
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ =>
    div_nonneg (le_of_lt (headCap_gt_zero p₁ (by have := hP.2.2.1; omega))) (by positivity)
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ =>
    div_nonneg (le_of_lt (headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega))) (by positivity)
  have hA3_le : A3 ≤ c3 / 2 := by
    have hg := geom_sum_rat_le 3 (by decide) 1 (H 0) le_rfl
    have heq : A3 = c3 * ∑ a ∈ Finset.Icc 1 (H 0), (1 : ℚ) / (3 : ℚ) ^ a := by
      dsimp only [A3]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    have hg' : ∑ e ∈ Finset.Icc 1 (H 0), (1 : ℚ) / (3 : ℚ) ^ e ≤ 1 / 2 := by
      refine le_trans hg (le_of_eq (by norm_num))
    rw [heq]; nlinarith
  have hA5_le : A5 ≤ 1 / 3 := by
    have := headBudget_geom_le 5 (H 1) (by decide)
    simpa [headBudget, show (1 : ℚ) / ((5 : ℚ) - 2) = 1 / 3 by norm_num] using this
  have hA1_le : A1 ≤ headBudget p₁ := headBudget_geom_le p₁ (H 2) (by have := hP.2.2.1; omega)
  have hA2_le : A2 ≤ headBudget p₂ := headBudget_geom_le p₂ (H 3) (by have := hP.2.2.2.1; omega)
  have hsum_range : ∀ (h : ℕ) (f : ℕ → ℚ),
      ∑ k ∈ Finset.range (h + 1), (if k = 0 then (1 : ℚ) else f k) = 1 + ∑ k ∈ Finset.Icc 1 h, f k := by
    intro h f
    have hsp : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun k hk => by
      have : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [this]
  have hB_eq : ∑ t ∈ B, term t = A3 * (A5 + A1 + A2) + (1 + A3) * (A5 * A1 + A5 * A2 + A1 * A2 + A5 * A1 * A2) := by
    set R := Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1) ×ˢ Finset.range (H 2 + 1) ×ˢ Finset.range (H 3 + 1)
    have htot : ∑ t ∈ R, term t = (1 + A3) * (1 + A5) * (1 + A1) * (1 + A2) := by
      simp only [R, Finset.sum_product, term]
      rw [← sum4_factor, hsum_range, hsum_range, hsum_range, hsum_range]
    set C0 : Finset (ℕ × ℕ × ℕ × ℕ) := {(0, 0, 0, 0)}
    set C3 : Finset (ℕ × ℕ × ℕ × ℕ) := (Finset.Icc 1 (H 0)).image (fun a => (a, 0, 0, 0))
    set C5 : Finset (ℕ × ℕ × ℕ × ℕ) := (Finset.Icc 1 (H 1)).image (fun b => (0, b, 0, 0))
    set C1 : Finset (ℕ × ℕ × ℕ × ℕ) := (Finset.Icc 1 (H 2)).image (fun b => (0, 0, b, 0))
    set C2 : Finset (ℕ × ℕ × ℕ × ℕ) := (Finset.Icc 1 (H 3)).image (fun b => (0, 0, 0, b))
    have hcomp : R \ B = C0 ∪ C3 ∪ C5 ∪ C1 ∪ C2 := by
      ext ⟨a, b5, b1, b2⟩
      simp only [Finset.mem_sdiff, B, R, C0, C3, C5, C1, C2, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb5, hb1, hb2⟩, hnot⟩
        by_cases h0 : a = 0 ∧ b5 = 0 ∧ b1 = 0 ∧ b2 = 0
        · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
        · by_cases h3' : b5 = 0 ∧ b1 = 0 ∧ b2 = 0
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨by omega, by omega⟩, rfl, h3'.1.symm, h3'.2.1.symm, h3'.2.2.symm⟩)))
          · by_cases h5' : a = 0 ∧ b1 = 0 ∧ b2 = 0
            · exact Or.inl (Or.inl (Or.inr ⟨b5, ⟨by omega, by omega⟩, h5'.1.symm, rfl, h5'.2.1.symm, h5'.2.2.symm⟩))
            · by_cases h1' : a = 0 ∧ b5 = 0 ∧ b2 = 0
              · exact Or.inl (Or.inr ⟨b1, ⟨by omega, by omega⟩, h1'.1.symm, h1'.2.1.symm, rfl, h1'.2.2.symm⟩)
              · have h2' : a = 0 ∧ b5 = 0 ∧ b1 = 0 := by
                  by_contra h2n
                  exact hnot ⟨⟨ha, hb5, hb1, hb2⟩, h3', h5', h1', h2n⟩
                exact Or.inr ⟨b2, ⟨by omega, by omega⟩, h2'.1.symm, h2'.2.1.symm, h2'.2.2.symm, rfl⟩
      · intro h
        rcases h with ((((⟨rfl, rfl, rfl, rfl⟩ | ⟨x, hx, rfl, rfl, rfl, rfl⟩)
            | ⟨x, hx, rfl, rfl, rfl, rfl⟩) | ⟨x, hx, rfl, rfl, rfl, rfl⟩)
            | ⟨x, hx, rfl, rfl, rfl, rfl⟩) <;>
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun h => ?_⟩ <;> simp at h
    have hB_sub : B ⊆ R := Finset.filter_subset _ _
    have hsplit_R : ∑ t ∈ B, term t + ∑ t ∈ R \ B, term t = ∑ t ∈ R, term t := by
      rw [Finset.sum_sdiff_eq_sub hB_sub]; ring
    have hd_all :
        ∑ t ∈ C0 ∪ C3 ∪ C5 ∪ C1 ∪ C2, term t = 1 + A3 + A5 + A1 + A2 := by
      have hd1 : Disjoint C0 C3 := Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [C0, C3, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at h1 h2
        rcases h2 with ⟨x, hx, hEq⟩; rw [h1] at hEq; simp at hEq; omega
      have hd2 : Disjoint (C0 ∪ C3) C5 := Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [C0, C3, C5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at h1 h2
        rcases h2 with ⟨x, hx, rfl⟩; rcases h1 with h1 | ⟨y, _, h1⟩ <;> (simp at h1; omega)
      have hd3 : Disjoint (C0 ∪ C3 ∪ C5) C1 := Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [C0, C3, C5, C1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at h1 h2
        rcases h2 with ⟨x, hx, rfl⟩; rcases h1 with (h1 | ⟨y, _, h1⟩) | ⟨y, _, h1⟩ <;> (simp at h1; omega)
      have hd4 : Disjoint (C0 ∪ C3 ∪ C5 ∪ C1) C2 := Finset.disjoint_left.mpr fun t h1 h2 => by
        simp only [C0, C3, C5, C1, C2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc] at h1 h2
        rcases h2 with ⟨x, hx, rfl⟩; rcases h1 with ((h1 | ⟨y, _, h1⟩) | ⟨y, _, h1⟩) | ⟨y, _, h1⟩ <;> (simp at h1; omega)
      rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
      have s0 : ∑ t ∈ C0, term t = 1 := by simp [C0, term]
      have s3 : ∑ t ∈ C3, term t = A3 := by
        dsimp only [C3, A3]
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
        refine Finset.sum_congr rfl fun a ha => by
          have : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
          simp [term, this]
      have s5 : ∑ t ∈ C5, term t = A5 := by
        dsimp only [C5, A5]
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
        refine Finset.sum_congr rfl fun a ha => by
          have : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
          simp [term, this]
      have s1 : ∑ t ∈ C1, term t = A1 := by
        dsimp only [C1, A1]
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
        refine Finset.sum_congr rfl fun a ha => by
          have : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
          simp [term, this]
      have s2 : ∑ t ∈ C2, term t = A2 := by
        dsimp only [C2, A2]
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
        refine Finset.sum_congr rfl fun a ha => by
          have : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
          simp [term, this]
      rw [s0, s3, s5, s1, s2]
    rw [hcomp, hd_all, htot] at hsplit_R
    linarith
  have hsum_le : ∑ c ∈ S_mix, μ.prob (fun x => ActiveOnHead4 P H S x c) ≤ ∑ t ∈ B, term t := by
    calc ∑ c ∈ S_mix, μ.prob (fun x => ActiveOnHead4 P H S x c)
        ≤ ∑ c ∈ S_mix, term (φ c) := Finset.sum_le_sum hc_le
      _ = ∑ t ∈ S_mix.image φ, term t := (Finset.sum_image (f := term) (g := φ) hinj).symm
      _ ≤ ∑ t ∈ B, term t := Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => by rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
            (fun t _ _ => hterm_nn t)
  dsimp only
  have hmono : A3 * (A5 + A1 + A2) + (1 + A3) * (A5 * A1 + A5 * A2 + A1 * A2 + A5 * A1 * A2)
      ≤ (c3 / 2) * (1 / 3 + headBudget p₁ + headBudget p₂)
        + (1 + c3 / 2) * (1 / 3 * headBudget p₁ + 1 / 3 * headBudget p₂
            + headBudget p₁ * headBudget p₂ + 1 / 3 * headBudget p₁ * headBudget p₂) := by
    have h1' : A5 * A1 ≤ (1 / 3 : ℚ) * headBudget p₁ := mul_le_mul hA5_le hA1_le hA1_nn (by norm_num)
    have h2' : A5 * A2 ≤ (1 / 3 : ℚ) * headBudget p₂ := mul_le_mul hA5_le hA2_le hA2_nn (by norm_num)
    have h3' : A1 * A2 ≤ headBudget p₁ * headBudget p₂ :=
      mul_le_mul hA1_le hA2_le hA2_nn (le_trans hA1_nn hA1_le)
    have h4' : A5 * A1 * A2 ≤ (1 / 3 : ℚ) * headBudget p₁ * headBudget p₂ :=
      mul_le_mul h1' hA2_le hA2_nn (mul_nonneg (by norm_num) (headBudget_nonneg (by have := hP.2.2.1; omega)))
    have hp1 : A3 * (A5 + A1 + A2) ≤ (c3 / 2) * (1 / 3 + headBudget p₁ + headBudget p₂) :=
      mul_le_mul hA3_le (by linarith) (by linarith) (by linarith)
    have hp2 : (1 + A3) * (A5 * A1 + A5 * A2 + A1 * A2 + A5 * A1 * A2)
        ≤ (1 + c3 / 2) * (1 / 3 * headBudget p₁ + 1 / 3 * headBudget p₂
            + headBudget p₁ * headBudget p₂ + 1 / 3 * headBudget p₁ * headBudget p₂) :=
      mul_le_mul (by linarith) (by linarith)
        (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hA5_nn hA1_nn) (mul_nonneg hA5_nn hA2_nn))
          (mul_nonneg hA1_nn hA2_nn)) (mul_nonneg (mul_nonneg hA5_nn hA1_nn) hA2_nn))
        (by linarith)
    linarith
  linarith

private lemma case01_unshrunk_full_exp_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (c3 : ℚ) (hc3_pos : 0 < c3) (hc3_lt3 : c3 / 3 < 1)
    (hcap3 : ∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ c3 / ((3 : ℚ) ^ a))
    (q e A B : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hHA : H 0 ≤ A) (hHB : max (H 1) (max (H 2) (H 3)) ≤ B) :
    ∑ x : HeadSpace4 (headTuple4 p₁ p₂) H S,
        (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).pmf x
          * hinge ((pureStageCount4 (headTuple4 p₁ p₂) H q S x e : ℚ) - t)
      ≤ unshrunkHeadExp (tailPair p₁ p₂) c3 A B t := by
  set P := headTuple4 p₁ p₂
  have hA1 : 1 ≤ A := by have := hH.1; omega
  have hB1 : 1 ≤ B := by have := hH.2.1; omega
  have hH1B : H 1 ≤ B := le_trans (le_max_left _ _) hHB
  have hH2B : H 2 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hHB
  have hH3B : H 3 ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hHB
  have hcp5_pos : 0 < headCap 5 := headCap_gt_zero 5 (by decide)
  have hcp1_pos : 0 < headCap p₁ := headCap_gt_zero p₁ (by have := hP.2.2.1; omega)
  have hcp2_pos : 0 < headCap p₂ := headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega)
  have hcp5_lt1 : headCap 5 / 5 < 1 := by norm_num [headCap]
  have hcp1_lt1 : headCap p₁ / (p₁ : ℚ) < 1 := by
    have h1 := headCap_div_p_le_one_sub_budget p₁ (by have := hP.2.2.1; omega)
    have h2 : 0 < headBudget p₁ := by
      unfold headBudget; have : (11 : ℚ) ≤ (p₁ : ℚ) := by exact_mod_cast hP.2.2.1
      exact div_pos zero_lt_one (by linarith)
    linarith
  have hcp2_lt1 : headCap p₂ / (p₂ : ℚ) < 1 := by
    have h1 := headCap_div_p_le_one_sub_budget p₂ (by have := hP.2.2.2.1; omega)
    have h2 : 0 < headBudget p₂ := by
      unfold headBudget; have : (13 : ℚ) ≤ (p₂ : ℚ) := by exact_mod_cast hP.2.2.2.1
      exact div_pos zero_lt_one (by linarith)
    linarith
  let G0 := unshrunkPrimeGrid 3 A c3 (by decide) hA1 (le_of_lt hc3_pos) (le_of_lt hc3_lt3)
  let G1 := unshrunkPrimeGrid 5 B (headCap 5) (by decide) hB1 (le_of_lt hcp5_pos) (le_of_lt hcp5_lt1)
  let G2 := unshrunkPrimeGrid p₁ B (headCap p₁) (by have := hP.2.2.1; omega) hB1 (le_of_lt hcp1_pos) (le_of_lt hcp1_lt1)
  let G3 := unshrunkPrimeGrid p₂ B (headCap p₂) (by have := hP.2.2.2.1; omega) hB1 (le_of_lt hcp2_pos) (le_of_lt hcp2_lt1)
  let Idx := Fin (H 0 + 1) × Fin (H 1 + 1) × Fin (H 2 + 1) × Fin (H 3 + 1)
  let modOf (idx : Idx) : ℕ := 3 ^ idx.1.val * 5 ^ idx.2.1.val * p₁ ^ idx.2.2.1.val * p₂ ^ idx.2.2.2.val * q ^ e
  let hasRow (idx : Idx) : Prop := ∃ c ∈ S, c.2 = modOf idx
  have : ∀ idx, Decidable (hasRow idx) := fun idx => Classical.propDecidable _
  let resOf (idx : Idx) : ℤ :=
    if h : hasRow idx then (Classical.choose h).1 else 0
  have hrow_spec : ∀ idx, ∀ c ∈ S, c.2 = modOf idx → c.1 = resOf idx := by
    intro idx c hcS hcm
    have hex : hasRow idx := ⟨c, hcS, hcm⟩
    have hch := Classical.choose_spec hex
    have hceq : c = Classical.choose hex := by
      by_contra hne; exact hS.2 c hcS _ hch.1 hne (hcm.trans hch.2.symm)
    simp only [resOf, hex, ↓reduceDIte, hceq]
  let I0 (idx : Idx) (u : {u : Fin ((P 0) ^ (H 0)) // u ∈ PrimeSurv (P 0) (H 0) S}) : Prop :=
    hasRow idx ∧ (((3 ^ idx.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - resOf idx)
  let I1 (idx : Idx) (u : {u : Fin ((P 1) ^ (H 1)) // u ∈ PrimeSurv (P 1) (H 1) S}) : Prop :=
    hasRow idx ∧ (((5 ^ idx.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - resOf idx)
  let I2 (idx : Idx) (u : {u : Fin ((P 2) ^ (H 2)) // u ∈ PrimeSurv (P 2) (H 2) S}) : Prop :=
    hasRow idx ∧ (((p₁ ^ idx.2.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - resOf idx)
  let I3 (idx : Idx) (u : {u : Fin ((P 3) ^ (H 3)) // u ∈ PrimeSurv (P 3) (H 3) S}) : Prop :=
    hasRow idx ∧ (((p₂ ^ idx.2.2.2.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - resOf idx)
  have : ∀ idx, DecidablePred (I0 idx) := fun idx u => Classical.propDecidable _
  have : ∀ idx, DecidablePred (I1 idx) := fun idx u => Classical.propDecidable _
  have : ∀ idx, DecidablePred (I2 idx) := fun idx u => Classical.propDecidable _
  have : ∀ idx, DecidablePred (I3 idx) := fun idx u => Classical.propDecidable _
  have hcount_le : ∀ x : HeadSpace4 P H S,
      (pureStageCount4 P H q S x e : ℚ) ≤
        ∑ idx : Idx, (1 : ℚ) * indQ (I0 idx (x 0)) * indQ (I1 idx (x 1)) * indQ (I2 idx (x 2)) * indQ (I3 idx (x 3)) := by
    intro x
    rw [pureStageCount4_eq_sum_indQ hP H S hS hH hq hq_not x]
    have hfin : (∑ a ∈ Finset.range (H 0 + 1), ∑ b5 ∈ Finset.range (H 1 + 1),
          ∑ b1 ∈ Finset.range (H 2 + 1), ∑ b2 ∈ Finset.range (H 3 + 1),
            indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ ActiveOnHead4 P H S x c))
        = ∑ idx : Idx, indQ (∃ c ∈ S, c.2 = modOf idx ∧ ActiveOnHead4 P H S x c) := by
      symm
      dsimp only [Idx]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [modOf]
      rw [Fin.sum_univ_eq_sum_range (fun a =>
        ∑ b5 : Fin (H 1 + 1), ∑ b1 : Fin (H 2 + 1), ∑ b2 : Fin (H 3 + 1),
          indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5.val * p₁ ^ b1.val * p₂ ^ b2.val * q ^ e ∧ ActiveOnHead4 P H S x c))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun b5 =>
        ∑ b1 : Fin (H 2 + 1), ∑ b2 : Fin (H 3 + 1),
          indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1.val * p₂ ^ b2.val * q ^ e ∧ ActiveOnHead4 P H S x c))]
      refine Finset.sum_congr rfl fun b5 _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun b1 =>
        ∑ b2 : Fin (H 3 + 1),
          indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2.val * q ^ e ∧ ActiveOnHead4 P H S x c))]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun b2 =>
        indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ ActiveOnHead4 P H S x c)) (H 3 + 1)
    change (∑ a ∈ Finset.range (H 0 + 1), ∑ b5 ∈ Finset.range (H 1 + 1),
          ∑ b1 ∈ Finset.range (H 2 + 1), ∑ b2 ∈ Finset.range (H 3 + 1),
            indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ ActiveOnHead4 P H S x c)) ≤ _
    rw [hfin]
    refine Finset.sum_le_sum fun idx _ => ?_
    by_cases hex : ∃ c ∈ S, c.2 = modOf idx ∧ ActiveOnHead4 P H S x c
    · rcases hex with ⟨c, hcS, hcm, hact⟩
      have hhas : hasRow idx := ⟨c, hcS, hcm⟩
      have hres := hrow_spec idx c hcS hcm
      have hfac : ∀ (r : ℕ), r.Prime →
          (modOf idx).factorization r
            = (if 3 = r then idx.1.val else 0) + (if 5 = r then idx.2.1.val else 0)
              + (if p₁ = r then idx.2.2.1.val else 0) + (if p₂ = r then idx.2.2.2.val else 0)
              + (if q = r then e else 0) := by
        intro r _
        have hp1_ne : p₁ ≠ 0 := hP.1.ne_zero
        have hp2_ne : p₂ ≠ 0 := hP.2.1.ne_zero
        have hq_ne : q ≠ 0 := hq.ne_zero
        dsimp only [modOf]
        rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hq_ne),
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hp2_ne),
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hp1_ne),
          Nat.factorization_mul (by positivity) (by positivity)]
        simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
          (by norm_num : Nat.Prime 5).factorization_pow, hP.1.factorization_pow,
          hP.2.1.factorization_pow, hq.factorization_pow, Finsupp.single_apply]
      have h1 := hP.2.2.1; have h2 := hP.2.2.2.1; have hne12 := hP.2.2.2.2
      have hq3 : q ≠ 3 := fun h => hq_not (by simp [h])
      have hq5 : q ≠ 5 := fun h => hq_not (by simp [h])
      have hqp1 : q ≠ p₁ := fun h => hq_not (by simp [h])
      have hqp2 : q ≠ p₂ := fun h => hq_not (by simp [h])
      have ha0 := hact 0; have ha1 := hact 1; have ha2 := hact 2; have ha3 := hact 3
      simp only [P, headTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hcm] at ha0 ha1 ha2 ha3
      rw [hfac 3 (by norm_num)] at ha0; rw [hfac 5 (by norm_num)] at ha1
      rw [hfac p₁ hP.1] at ha2; rw [hfac p₂ hP.2.1] at ha3
      simp only [↓reduceIte, hq3, hq5, hqp1, hqp2, hne12, show p₁ ≠ 3 by omega, show p₂ ≠ 3 by omega,
        show p₁ ≠ 5 by omega, show p₂ ≠ 5 by omega, show p₂ ≠ p₁ by omega,
        show (3 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (3 : ℕ) ≠ p₁ by omega, show (5 : ℕ) ≠ p₁ by omega,
        show (3 : ℕ) ≠ p₂ by omega, show (5 : ℕ) ≠ p₂ by omega, add_zero, zero_add] at ha0 ha1 ha2 ha3
      have hi0 : I0 idx (x 0) := ⟨hhas, by rwa [← hres]⟩
      have hi1 : I1 idx (x 1) := ⟨hhas, by rwa [← hres]⟩
      have hi2 : I2 idx (x 2) := ⟨hhas, by rwa [← hres]⟩
      have hi3 : I3 idx (x 3) := ⟨hhas, by rwa [← hres]⟩
      have hex' : ∃ c ∈ S, c.2 = modOf idx ∧ ActiveOnHead4 P H S x c := ⟨c, hcS, hcm, hact⟩
      simp [indQ, hex', hi0, hi1, hi2, hi3]
    · simp only [indQ, hex, ↓reduceIte, one_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (indQ_nonneg _) (indQ_nonneg _)) (indQ_nonneg _)) (indQ_nonneg _)
  let cap0 (idx : Idx) : ℚ := if idx.1.val = 0 then 1 else c3 / (3 : ℚ) ^ idx.1.val
  let cap1 (idx : Idx) : ℚ := if idx.2.1.val = 0 then 1 else headCap 5 / (5 : ℚ) ^ idx.2.1.val
  let cap2 (idx : Idx) : ℚ := if idx.2.2.1.val = 0 then 1 else headCap p₁ / (p₁ : ℚ) ^ idx.2.2.1.val
  let cap3 (idx : Idx) : ℚ := if idx.2.2.2.val = 0 then 1 else headCap p₂ / (p₂ : ℚ) ^ idx.2.2.2.val
  have hcap0_le : ∀ idx, (primeSurvProb (P 0) (H 0) S (hne 0)).prob (fun u => True ∧ I0 idx u) ≤ cap0 idx := by
    intro idx; dsimp only [cap0, I0]
    by_cases h0 : idx.1.val = 0
    · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
    · simp only [h0, ↓reduceIte]
      exact le_trans (finprob_prob_mono _ _ _ fun u hu => hu.2.2)
        (hcap3 idx.1.val (Nat.pos_of_ne_zero h0) (Nat.lt_succ_iff.mp idx.1.isLt) (resOf idx))
  have hcap1_le : ∀ idx, (primeSurvProb (P 1) (H 1) S (hne 1)).prob (fun u => True ∧ I1 idx u) ≤ cap1 idx := by
    intro idx; dsimp only [cap1, I1]
    by_cases h0 : idx.2.1.val = 0
    · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
    · simp only [h0, ↓reduceIte]
      refine le_trans (finprob_prob_mono _ _ _ fun u hu => hu.2.2) ?_
      exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1)
        idx.2.1.val (Nat.pos_of_ne_zero h0) (Nat.lt_succ_iff.mp idx.2.1.isLt) (resOf idx)
  have hcap2_le : ∀ idx, (primeSurvProb (P 2) (H 2) S (hne 2)).prob (fun u => True ∧ I2 idx u) ≤ cap2 idx := by
    intro idx; dsimp only [cap2, I2]
    by_cases h0 : idx.2.2.1.val = 0
    · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
    · simp only [h0, ↓reduceIte]
      refine le_trans (finprob_prob_mono _ _ _ fun u hu => hu.2.2) ?_
      exact primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1 (headTuple4_prime hP 2).2 (hne 2)
        idx.2.2.1.val (Nat.pos_of_ne_zero h0) (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (resOf idx)
  have hcap3_le : ∀ idx, (primeSurvProb (P 3) (H 3) S (hne 3)).prob (fun u => True ∧ I3 idx u) ≤ cap3 idx := by
    intro idx; dsimp only [cap3, I3]
    by_cases h0 : idx.2.2.2.val = 0
    · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
    · simp only [h0, ↓reduceIte]
      refine le_trans (finprob_prob_mono _ _ _ fun u hu => hu.2.2) ?_
      exact primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1 (headTuple4_prime hP 3).2 (hne 3)
        idx.2.2.2.val (Nat.pos_of_ne_zero h0) (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (resOf idx)
  have hcov0 : ∀ idx, G0.covers (cap0 idx) := fun idx => by
    dsimp only [cap0]; by_cases h0 : idx.1.val = 0
    · simp only [h0, ↓reduceIte]; exact (unshrunkPrimeGrid_covers 3 A c3 (by decide) hA1 _ _).1
    · simp only [h0, ↓reduceIte]
      exact (unshrunkPrimeGrid_covers 3 A c3 (by decide) hA1 _ _).2 idx.1.val
        (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.1.isLt) hHA)
  have hcov1 : ∀ idx, G1.covers (cap1 idx) := fun idx => by
    dsimp only [cap1]; by_cases h0 : idx.2.1.val = 0
    · simp only [h0, ↓reduceIte]; exact (unshrunkPrimeGrid_covers 5 B (headCap 5) (by decide) hB1 _ _).1
    · simp only [h0, ↓reduceIte]
      exact (unshrunkPrimeGrid_covers 5 B (headCap 5) (by decide) hB1 _ _).2 idx.2.1.val
        (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) hH1B)
  have hcov2 : ∀ idx, G2.covers (cap2 idx) := fun idx => by
    dsimp only [cap2]; by_cases h0 : idx.2.2.1.val = 0
    · simp only [h0, ↓reduceIte]; exact (unshrunkPrimeGrid_covers p₁ B (headCap p₁) (by have := hP.2.2.1; omega) hB1 _ _).1
    · simp only [h0, ↓reduceIte]
      exact (unshrunkPrimeGrid_covers p₁ B (headCap p₁) (by have := hP.2.2.1; omega) hB1 _ _).2 idx.2.2.1.val
        (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) hH2B)
  have hcov3 : ∀ idx, G3.covers (cap3 idx) := fun idx => by
    dsimp only [cap3]; by_cases h0 : idx.2.2.2.val = 0
    · simp only [h0, ↓reduceIte]; exact (unshrunkPrimeGrid_covers p₂ B (headCap p₂) (by have := hP.2.2.2.1; omega) hB1 _ _).1
    · simp only [h0, ↓reduceIte]
      exact (unshrunkPrimeGrid_covers p₂ B (headCap p₂) (by have := hP.2.2.2.1; omega) hB1 _ _).2 idx.2.2.2.val
        (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) hH3B)
  have htrue_prob : ∀ i : Fin 4, (primeSurvProb (P i) (H i) S (hne i)).prob (fun _ => True) = 1 := fun i => by
    unfold FinProb.prob
    rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
    exact (primeSurvProb (P i) (H i) S (hne i)).sum_one
  have hstep1 :
      ∑ x : HeadSpace4 P H S, (crtFibreMeasure4 P H S hne).pmf x
          * hinge ((pureStageCount4 P H q S x e : ℚ) - t)
      ≤ ∑ j0 : Fin G0.m, G0.len j0 *
          ∑ j1 : Fin G1.m, G1.len j1 *
            ∑ j2 : Fin G2.m, G2.len j2 *
              ∑ j3 : Fin G3.m, G3.len j3 *
                hinge ((∑ idx : Idx, (1 : ℚ) * indQ (G0.b j0.succ ≤ cap0 idx) * indQ (G1.b j1.succ ≤ cap1 idx)
                  * indQ (G2.b j2.succ ≤ cap2 idx) * indQ (G3.b j3.succ ≤ cap3 idx)) - t) := by
    have h0 :
        ∑ x : HeadSpace4 P H S, (crtFibreMeasure4 P H S hne).pmf x
            * hinge ((pureStageCount4 P H q S x e : ℚ) - t)
        ≤ ∑ x : HeadSpace4 P H S, (crtFibreMeasure4 P H S hne).pmf x
            * hinge ((∑ idx : Idx, (1 : ℚ) * indQ (I0 idx (x 0)) * indQ (I1 idx (x 1))
                * indQ (I2 idx (x 2)) * indQ (I3 idx (x 3))) - t) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (hinge_le_hinge (by linarith [hcount_le x])) ((crtFibreMeasure4 P H S hne).nonneg x)
    refine le_trans h0 ?_
    rw [crtFibreMeasure4_sum_fubini]
    have halign := prod4_subprob_hinge_alignment
      (primeSurvProb (P 0) (H 0) S (hne 0)) (primeSurvProb (P 1) (H 1) S (hne 1))
      (primeSurvProb (P 2) (H 2) S (hne 2)) (primeSurvProb (P 3) (H 3) S (hne 3))
      (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)
      1 1 1 1 G0 G1 G2 G3
      (htrue_prob 0) (htrue_prob 1) (htrue_prob 2) (htrue_prob 3)
      (fun _ => 1) (fun _ => zero_le_one)
      I0 I1 I2 I3 cap0 cap1 cap2 cap3
      hcap0_le hcov0 hcap1_le hcov1 hcap2_le hcov2 hcap3_le hcov3 t
    have hft : ∀ {α : Type} [Fintype α], Finset.univ.filter (fun _ : α => True) = Finset.univ := fun {α} _ =>
      Finset.filter_true_of_mem (fun _ _ => trivial)
    rw [hft, hft, hft, hft] at halign
    exact le_trans (le_of_eq (by
      refine Finset.sum_congr rfl fun x0 _ => congrArg _ (Finset.sum_congr rfl fun x1 _ =>
        congrArg _ (Finset.sum_congr rfl fun x2 _ => congrArg _ (Finset.sum_congr rfl fun x3 _ => rfl))))) halign
  refine le_trans hstep1 ?_
  -- Bound the aligned product sum by `((A - j0 + 1) * (B - j1 + 1) * (B - j2 + 1) * (B - j3 + 1))` and re-index:
  have hprod_bound : ∀ (j0 : Fin G0.m) (j1 : Fin G1.m) (j2 : Fin G2.m) (j3 : Fin G3.m),
      (∑ idx : Idx, (1 : ℚ) * indQ (G0.b j0.succ ≤ cap0 idx) * indQ (G1.b j1.succ ≤ cap1 idx)
        * indQ (G2.b j2.succ ≤ cap2 idx) * indQ (G3.b j3.succ ≤ cap3 idx))
      ≤ ((A - j0.val + 1 : ℕ) : ℚ) * ((B - j1.val + 1 : ℕ) : ℚ)
          * ((B - j2.val + 1 : ℕ) : ℚ) * ((B - j3.val + 1 : ℕ) : ℚ) := by
    intro j0 j1 j2 j3
    have hfac : (∑ idx : Idx, (1 : ℚ) * indQ (G0.b j0.succ ≤ cap0 idx) * indQ (G1.b j1.succ ≤ cap1 idx)
          * indQ (G2.b j2.succ ≤ cap2 idx) * indQ (G3.b j3.succ ≤ cap3 idx))
        = (∑ e0 : Fin (H 0 + 1), indQ (G0.b j0.succ ≤ if e0.val = 0 then 1 else c3 / (3 : ℚ) ^ e0.val))
          * (∑ e1 : Fin (H 1 + 1), indQ (G1.b j1.succ ≤ if e1.val = 0 then 1 else headCap 5 / (5 : ℚ) ^ e1.val))
          * (∑ e2 : Fin (H 2 + 1), indQ (G2.b j2.succ ≤ if e2.val = 0 then 1 else headCap p₁ / (p₁ : ℚ) ^ e2.val))
          * (∑ e3 : Fin (H 3 + 1), indQ (G3.b j3.succ ≤ if e3.val = 0 then 1 else headCap p₂ / (p₂ : ℚ) ^ e3.val)) := by
      dsimp only [Idx]
      simp_rw [Fintype.sum_prod_type, one_mul]
      dsimp only [cap0, cap1, cap2, cap3]
      exact (sum4_factor (Finset.univ : Finset (Fin (H 0 + 1))) (Finset.univ : Finset (Fin (H 1 + 1)))
        (Finset.univ : Finset (Fin (H 2 + 1))) (Finset.univ : Finset (Fin (H 3 + 1)))
        (fun e0 => indQ (G0.b j0.succ ≤ if e0.val = 0 then 1 else c3 / (3 : ℚ) ^ e0.val))
        (fun e1 => indQ (G1.b j1.succ ≤ if e1.val = 0 then 1 else headCap 5 / (5 : ℚ) ^ e1.val))
        (fun e2 => indQ (G2.b j2.succ ≤ if e2.val = 0 then 1 else headCap p₁ / (p₁ : ℚ) ^ e2.val))
        (fun e3 => indQ (G3.b j3.succ ≤ if e3.val = 0 then 1 else headCap p₂ / (p₂ : ℚ) ^ e3.val))).symm
    rw [hfac]
    have h0 := unshrunkPrimeGrid_level_sum 3 A (H 0) c3 (by decide) hA1 hHA hc3_pos hc3_lt3 j0
    have h1 := unshrunkPrimeGrid_level_sum 5 B (H 1) (headCap 5) (by decide) hB1 hH1B hcp5_pos hcp5_lt1 j1
    have h2 := unshrunkPrimeGrid_level_sum p₁ B (H 2) (headCap p₁) (by have := hP.2.2.1; omega) hB1 hH2B hcp1_pos hcp1_lt1 j2
    have h3 := unshrunkPrimeGrid_level_sum p₂ B (H 3) (headCap p₂) (by have := hP.2.2.2.1; omega) hB1 hH3B hcp2_pos hcp2_lt1 j3
    exact mul_le_mul (mul_le_mul (mul_le_mul h0 h1 (Finset.sum_nonneg fun _ _ => indQ_nonneg _) (by positivity))
      h2 (Finset.sum_nonneg fun _ _ => indQ_nonneg _) (by positivity))
      h3 (Finset.sum_nonneg fun _ _ => indQ_nonneg _) (by positivity)
  have hstep2 :
      (∑ j0 : Fin G0.m, G0.len j0 * ∑ j1 : Fin G1.m, G1.len j1 *
        ∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
          hinge ((∑ idx : Idx, (1 : ℚ) * indQ (G0.b j0.succ ≤ cap0 idx) * indQ (G1.b j1.succ ≤ cap1 idx)
            * indQ (G2.b j2.succ ≤ cap2 idx) * indQ (G3.b j3.succ ≤ cap3 idx)) - t))
      ≤ ∑ j0 : Fin (A + 1), primeUnshrunkAtom 3 c3 A (A - j0.val) *
          ∑ j1 : Fin (B + 1), primeUnshrunkAtom 5 (headCap 5) B (B - j1.val) *
            ∑ j2 : Fin (B + 1), primeUnshrunkAtom p₁ (headCap p₁) B (B - j2.val) *
              ∑ j3 : Fin (B + 1), primeUnshrunkAtom p₂ (headCap p₂) B (B - j3.val) *
                hinge ((((A - j0.val + 1 : ℕ) : ℚ) * ((B - j1.val + 1 : ℕ) : ℚ)
                  * ((B - j2.val + 1 : ℕ) : ℚ) * ((B - j3.val + 1 : ℕ) : ℚ)) - t) := by
    refine Finset.sum_le_sum fun j0 _ => ?_
    have hl0 : 0 ≤ G0.len j0 := intervalGrid_len_nonneg G0 j0
    have hl0_eq : G0.len j0 = primeUnshrunkAtom 3 c3 A (A - j0.val) :=
      unshrunkPrimeGrid_len 3 A c3 (by decide) hA1 _ _ j0
    rw [hl0_eq] at hl0 ⊢
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j1 _ => ?_) hl0
    have hl1 : 0 ≤ G1.len j1 := intervalGrid_len_nonneg G1 j1
    have hl1_eq : G1.len j1 = primeUnshrunkAtom 5 (headCap 5) B (B - j1.val) :=
      unshrunkPrimeGrid_len 5 B (headCap 5) (by decide) hB1 _ _ j1
    rw [hl1_eq] at hl1 ⊢
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j2 _ => ?_) hl1
    have hl2 : 0 ≤ G2.len j2 := intervalGrid_len_nonneg G2 j2
    have hl2_eq : G2.len j2 = primeUnshrunkAtom p₁ (headCap p₁) B (B - j2.val) :=
      unshrunkPrimeGrid_len p₁ B (headCap p₁) (by have := hP.2.2.1; omega) hB1 _ _ j2
    rw [hl2_eq] at hl2 ⊢
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j3 _ => ?_) hl2
    have hl3 : 0 ≤ G3.len j3 := intervalGrid_len_nonneg G3 j3
    have hl3_eq : G3.len j3 = primeUnshrunkAtom p₂ (headCap p₂) B (B - j3.val) :=
      unshrunkPrimeGrid_len p₂ B (headCap p₂) (by have := hP.2.2.2.1; omega) hB1 _ _ j3
    rw [hl3_eq] at hl3 ⊢
    exact mul_le_mul_of_nonneg_left (hinge_le_hinge (by linarith [hprod_bound j0 j1 j2 j3])) hl3
  refine le_trans hstep2 ?_
  have hrev : ∀ (N : ℕ) (f : ℕ → ℚ), ∑ j : Fin (N + 1), f (N - j.val) = ∑ a ∈ Finset.range (N + 1), f a := by
    intro N f
    refine Finset.sum_bij (fun (j : Fin (N + 1)) _ => N - j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (by omega)
    · intro j1 _ j2 _ h; exact Fin.ext (by have := j1.isLt; have := j2.isLt; omega)
    · intro a ha; have ha' : a < N + 1 := Finset.mem_range.mp ha
      refine ⟨⟨N - a, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  have hrew : (∑ j0 : Fin (A + 1), primeUnshrunkAtom 3 c3 A (A - j0.val) *
        ∑ j1 : Fin (B + 1), primeUnshrunkAtom 5 (headCap 5) B (B - j1.val) *
          ∑ j2 : Fin (B + 1), primeUnshrunkAtom p₁ (headCap p₁) B (B - j2.val) *
            ∑ j3 : Fin (B + 1), primeUnshrunkAtom p₂ (headCap p₂) B (B - j3.val) *
              hinge ((((A - j0.val + 1 : ℕ) : ℚ) * ((B - j1.val + 1 : ℕ) : ℚ)
                * ((B - j2.val + 1 : ℕ) : ℚ) * ((B - j3.val + 1 : ℕ) : ℚ)) - t))
      = ∑ a ∈ Finset.range (A + 1), primeUnshrunkAtom 3 c3 A a *
          ∑ b5 ∈ Finset.range (B + 1), primeUnshrunkAtom 5 (headCap 5) B b5 *
            ∑ b1 ∈ Finset.range (B + 1), primeUnshrunkAtom p₁ (headCap p₁) B b1 *
              ∑ b2 ∈ Finset.range (B + 1), primeUnshrunkAtom p₂ (headCap p₂) B b2 *
                hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)
                  * ((b1 + 1 : ℕ) : ℚ) * ((b2 + 1 : ℕ) : ℚ)) - t) := by
    refine (hrev A (fun a => primeUnshrunkAtom 3 c3 A a *
        ∑ j1 : Fin (B + 1), primeUnshrunkAtom 5 (headCap 5) B (B - j1.val) *
          ∑ j2 : Fin (B + 1), primeUnshrunkAtom p₁ (headCap p₁) B (B - j2.val) *
            ∑ j3 : Fin (B + 1), primeUnshrunkAtom p₂ (headCap p₂) B (B - j3.val) *
              hinge ((((a + 1 : ℕ) : ℚ) * ((B - j1.val + 1 : ℕ) : ℚ)
                * ((B - j2.val + 1 : ℕ) : ℚ) * ((B - j3.val + 1 : ℕ) : ℚ)) - t))).trans ?_
    refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
    refine (hrev B (fun b5 => primeUnshrunkAtom 5 (headCap 5) B b5 *
          ∑ j2 : Fin (B + 1), primeUnshrunkAtom p₁ (headCap p₁) B (B - j2.val) *
            ∑ j3 : Fin (B + 1), primeUnshrunkAtom p₂ (headCap p₂) B (B - j3.val) *
              hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)
                * ((B - j2.val + 1 : ℕ) : ℚ) * ((B - j3.val + 1 : ℕ) : ℚ)) - t))).trans ?_
    refine Finset.sum_congr rfl fun b5 _ => congrArg _ ?_
    refine (hrev B (fun b1 => primeUnshrunkAtom p₁ (headCap p₁) B b1 *
            ∑ j3 : Fin (B + 1), primeUnshrunkAtom p₂ (headCap p₂) B (B - j3.val) *
              hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)
                * ((b1 + 1 : ℕ) : ℚ) * ((B - j3.val + 1 : ℕ) : ℚ)) - t))).trans ?_
    refine Finset.sum_congr rfl fun b1 _ => congrArg _ ?_
    exact hrev B (fun b2 => primeUnshrunkAtom p₂ (headCap p₂) B b2 *
              hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)
                * ((b1 + 1 : ℕ) : ℚ) * ((b2 + 1 : ℕ) : ℚ)) - t))
  rw [hrew]
  unfold unshrunkHeadExp tailPair
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b5 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring)

-- ============================================================================
-- Case 2 Concrete Extraction: Mod-9 5-Cells, `branchRemovalEvent`, `cell45RemovalEvent`,
-- `ConcreteCase2Data`, Exact Mass `M_br0`, and `hitHeadMixed4` Bounds (`V4_LB`, `SubA`, `SubB`)
-- ============================================================================

private lemma primeSurv3_case2_cells (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h : ℕ) (hh : 2 ≤ h) (r3 r9 : ℤ) (hr3 : (r3, 3) ∈ S) (hr9 : (r9, 9) ∈ S)
    (hne3 : ¬ ((3 : ℤ) ∣ r9 - r3)) :
    ∃ (rCell : Fin 5 → Fin 9) (rR rB : ℕ),
      Function.Injective rCell ∧ rR < 3 ∧ rB < 3 ∧ rR ≠ rB ∧
      (∀ i : Fin 5, (rCell i).val % 3 = if i.val < 3 then rR else rB) ∧
      (∀ c ∈ S, (c.2 = 3 ∨ c.2 = 9) → ∀ i : Fin 5, ¬ InClass c ((rCell i).val : ℤ)) ∧
      (∀ u ∈ PrimeSurv 3 h S, ∃ i : Fin 5, u.val % 9 = (rCell i).val) ∧
      ((∀ c ∈ S, c.2 = 45 → ∀ i : Fin 3, ¬ ((9 : ℤ) ∣ ((rCell ⟨i.val, by omega⟩).val : ℤ) - c.1)) ∨
       (∃ c ∈ S, c.2 = 45 ∧ (9 : ℤ) ∣ ((rCell 0).val : ℤ) - c.1)) := by
  let b3 : ℕ := (r3 % 3).toNat
  let c9 : ℕ := (r9 % 9).toNat
  have hb3_lt : b3 < 3 := by dsimp only [b3]; omega
  have hc9_lt : c9 < 9 := by dsimp only [c9]; omega
  have hb3_eq : (b3 : ℤ) = r3 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg r3 (by decide))
  have hc9_eq : (c9 : ℤ) = r9 % 9 := Int.toNat_of_nonneg (Int.emod_nonneg r9 (by decide))
  let rB : ℕ := c9 % 3
  have hrB_lt : rB < 3 := Nat.mod_lt c9 (by decide)
  have hrB_ne_b3 : rB ≠ b3 := by
    intro heq; apply hne3
    have h1 : (rB : ℤ) = r9 % 3 := by omega
    omega
  let rR : ℕ := 3 - b3 - rB
  have hrR_lt : rR < 3 := by omega
  have hrR_ne_b3 : rR ≠ b3 := by omega
  have hrR_ne_rB : rR ≠ rB := by omega
  have h45_dec : Decidable (∃ c ∈ S, c.2 = 45 ∧ (3 : ℤ) ∣ (rR : ℤ) - c.1) := by infer_instance
  let c0 : ℕ :=
    if h45 : ∃ c ∈ S, c.2 = 45 ∧ (3 : ℤ) ∣ (rR : ℤ) - c.1
    then ((Classical.choose h45).1 % 9).toNat
    else rR
  have hc0_lt : c0 < 9 := by
    dsimp only [c0]; split_ifs <;> omega
  have hc0_mod3 : c0 % 3 = rR := by
    dsimp only [c0]; split_ifs with h45
    · have hch := Classical.choose_spec h45
      have h1 : ((((Classical.choose h45).1 % 9).toNat : ℕ) : ℤ) = (Classical.choose h45).1 % 9 :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      omega
    · omega
  let rCell : Fin 5 → Fin 9 := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨c0, hc0_lt⟩
    | ⟨1, _⟩ => ⟨(c0 + 3) % 9, Nat.mod_lt _ (by decide)⟩
    | ⟨2, _⟩ => ⟨(c0 + 6) % 9, Nat.mod_lt _ (by decide)⟩
    | ⟨3, _⟩ => ⟨(c9 + 3) % 9, Nat.mod_lt _ (by decide)⟩
    | ⟨4, _⟩ => ⟨(c9 + 6) % 9, Nat.mod_lt _ (by decide)⟩
  refine ⟨rCell, rR, rB, ?_, hrR_lt, hrB_lt, hrR_ne_rB, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hval := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp [rCell] at hval ⊢ <;> omega
  · intro i; fin_cases i <;> simp [rCell] <;> omega
  · intro c hcS hc39 i hin
    unfold InClass at hin
    rcases hc39 with hc3 | hc9
    · have hceq : c = (r3, 3) := by by_contra hne; exact hS.2 c hcS (r3, 3) hr3 hne hc3
      subst hceq; simp only at hin
      fin_cases i <;> simp [rCell] at hin <;> omega
    · have hceq : c = (r9, 9) := by by_contra hne; exact hS.2 c hcS (r9, 9) hr9 hne hc9
      subst hceq; simp only at hin
      fin_cases i <;> simp [rCell] at hin <;> omega
  · intro u hu
    have hnot3 : ¬ InClass (r3, 3) (u.val : ℤ) :=
      (Finset.mem_filter.mp hu).2 (r3, 3) hr3 (by
        have h1 : 3 = 3 ^ 1 := by norm_num
        rw [h1]; exact Nat.pow_dvd_pow 3 (by omega))
    have hnot9 : ¬ InClass (r9, 9) (u.val : ℤ) :=
      (Finset.mem_filter.mp hu).2 (r9, 9) hr9 (by
        have h2 : 9 = 3 ^ 2 := by norm_num
        rw [h2]; exact Nat.pow_dvd_pow 3 hh)
    unfold InClass at hnot3 hnot9; simp only at hnot3 hnot9
    by_cases hR : u.val % 3 = rR
    · by_cases h0 : u.val % 9 = c0
      · exact ⟨0, h0⟩
      · by_cases h1 : u.val % 9 = (c0 + 3) % 9
        · exact ⟨1, h1⟩
        · exact ⟨2, by simp [rCell]; omega⟩
    · have hB : u.val % 3 = rB := by omega
      have hne_c9 : u.val % 9 ≠ c9 := by
        intro heq; apply hnot9; omega
      by_cases h3' : u.val % 9 = (c9 + 3) % 9
      · exact ⟨3, h3'⟩
      · exact ⟨4, by simp [rCell]; omega⟩
  · by_cases h45 : ∃ c ∈ S, c.2 = 45 ∧ (3 : ℤ) ∣ (rR : ℤ) - c.1
    · right
      have hch := Classical.choose_spec h45
      refine ⟨Classical.choose h45, hch.1, hch.2.1, ?_⟩
      have h1 : (c0 : ℤ) = (Classical.choose h45).1 % 9 := by
        simp only [c0, dite_eq_left h45]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      change (9 : ℤ) ∣ (c0 : ℤ) - (Classical.choose h45).1
      omega
    · left
      intro c hcS hc45 i hdvd
      apply h45
      refine ⟨c, hcS, hc45, ?_⟩
      have hbr : (rCell ⟨i.val, by omega⟩).val % 3 = rR := by
        fin_cases i <;> simp [rCell] <;> omega
      omega

private lemma branchRemovalEvent_prob_sum_le (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (p h : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hne : (PrimeSurv p h S).Nonempty)
    (rR rB : ℕ) (hrR : rR < 3) (hrB : rB < 3) (hrne : rR ≠ rB) :
    (primeSurvProb p h S hne).prob (branchRemovalEvent p h S rR)
      + (primeSurvProb p h S hne).prob (branchRemovalEvent p h S rB)
      ≤ headBudget p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hne3 : p ≠ 3 := by omega
  let S_R := S.filter (fun c => c.2 ∣ 3 * p ^ h ∧ 3 ∣ c.2 ∧ p ∣ c.2 ∧ (3 : ℤ) ∣ (rR : ℤ) - c.1)
  let S_B := S.filter (fun c => c.2 ∣ 3 * p ^ h ∧ 3 ∣ c.2 ∧ p ∣ c.2 ∧ (3 : ℤ) ∣ (rB : ℤ) - c.1)
  have hdisj : Disjoint S_R S_B := by
    rw [Finset.disjoint_left]
    intro c hcR hcB
    have h1 := (Finset.mem_filter.mp hcR).2.2.2.2
    have h2 := (Finset.mem_filter.mp hcB).2.2.2.2
    omega
  have hprob_le : ∀ (rBr : ℕ) (S_br : Finset Row),
      S_br = S.filter (fun c => c.2 ∣ 3 * p ^ h ∧ 3 ∣ c.2 ∧ p ∣ c.2 ∧ (3 : ℤ) ∣ (rBr : ℤ) - c.1) →
      (primeSurvProb p h S hne).prob (branchRemovalEvent p h S rBr)
        ≤ ∑ c ∈ S_br, headCap p / (p : ℚ) ^ (c.2.factorization p) := by
    intro rBr S_br hSbr
    have heq : (primeSurvProb p h S hne).prob (branchRemovalEvent p h S rBr)
        = (primeSurvProb p h S hne).prob (fun u => ∃ c ∈ S_br,
            (((p ^ (c.2.factorization p)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
      refine finprob_prob_congr _ _ _ fun u => ?_
      unfold branchRemovalEvent; rw [hSbr]; simp only [Finset.mem_filter]; tauto
    rw [heq]
    refine le_trans (finprob_prob_exists_le_sum _ S_br _) (Finset.sum_le_sum fun c hc => ?_)
    rw [hSbr] at hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hdvd, hd3, hdp, _⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hfac_pos : 1 ≤ c.2.factorization p := by
      have : 0 < c.2.factorization p := hp.factorization_pos_of_dvd hc0 hdp
      omega
    have hfac_le : c.2.factorization p ≤ h := by
      have hM0 : 3 * p ^ h ≠ 0 := by positivity
      have hle := (Nat.factorization_le_iff_dvd hc0 hM0).mpr hdvd p
      rw [Nat.factorization_mul (by decide) (pow_ne_zero h hp.ne_zero), Finsupp.add_apply,
        (by norm_num : Nat.Prime 3).factorization, Finsupp.single_eq_of_ne hne3,
        hp.factorization_pow, Finsupp.single_eq_same, zero_add] at hle
      exact hle
    exact primeSurvProb_cylinder_cap_le S hS p h hp hodd hne (c.2.factorization p) hfac_pos hfac_le c.1
  have h1 := hprob_le rR S_R rfl
  have h2 := hprob_le rB S_B rfl
  let φ : Row → ℕ := fun c => c.2.factorization p
  have hmem : ∀ c ∈ S_R ∪ S_B, φ c ∈ Finset.Icc 1 h ∧ c.2 = 3 * p ^ (φ c) := by
    intro c hc
    have hbase : c ∈ S ∧ c.2 ∣ 3 * p ^ h ∧ 3 ∣ c.2 ∧ p ∣ c.2 := by
      rcases Finset.mem_union.mp hc with hR | hB
      · rcases Finset.mem_filter.mp hR with ⟨a, b, d, e, _⟩; exact ⟨a, b, d, e⟩
      · rcases Finset.mem_filter.mp hB with ⟨a, b, d, e, _⟩; exact ⟨a, b, d, e⟩
    rcases hbase with ⟨hcS, hdvd, hd3, hdp⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    rcases hd3 with ⟨k, hck⟩
    have hk_dvd : k ∣ p ^ h := by
      rw [hck] at hdvd; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd
    rcases (Nat.dvd_prime_pow hp).mp hk_dvd with ⟨b, hbh, hkb⟩
    have hcb : c.2 = 3 * p ^ b := by rw [hck, hkb]
    have hb1 : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, mul_one] at hcb; rw [hcb] at hdp
      exact hne3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdp)
    have hfac : φ c = b := by
      dsimp only [φ]; rw [hcb, Nat.factorization_mul (by decide) (pow_ne_zero b hp.ne_zero),
        Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization,
        Finsupp.single_eq_of_ne hne3, hp.factorization_pow, Finsupp.single_eq_same, zero_add]
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hfac, hcb]⟩
  have hinj : Set.InjOn φ (↑(S_R ∪ S_B) : Set Row) := by
    intro c1 hc1 c2 hc2 heq
    have hc1' : c1 ∈ S_R ∪ S_B := Finset.mem_coe.mp hc1
    have hc2' : c2 ∈ S_R ∪ S_B := Finset.mem_coe.mp hc2
    by_contra hne
    have hs1 : c1 ∈ S := by rcases Finset.mem_union.mp hc1' with h | h <;> exact (Finset.mem_filter.mp h).1
    have hs2 : c2 ∈ S := by rcases Finset.mem_union.mp hc2' with h | h <;> exact (Finset.mem_filter.mp h).1
    exact hS.2 c1 hs1 c2 hs2 hne (by rw [(hmem c1 hc1').2, (hmem c2 hc2').2, heq])
  calc (primeSurvProb p h S hne).prob (branchRemovalEvent p h S rR)
        + (primeSurvProb p h S hne).prob (branchRemovalEvent p h S rB)
      ≤ (∑ c ∈ S_R, headCap p / (p : ℚ) ^ (φ c)) + (∑ c ∈ S_B, headCap p / (p : ℚ) ^ (φ c)) := by linarith
    _ = ∑ c ∈ S_R ∪ S_B, headCap p / (p : ℚ) ^ (φ c) := (Finset.sum_union hdisj).symm
    _ = ∑ b ∈ (S_R ∪ S_B).image φ, headCap p / (p : ℚ) ^ b :=
          (Finset.sum_image (f := fun b => headCap p / (p : ℚ) ^ b) (g := φ) hinj).symm
    _ ≤ ∑ b ∈ Finset.Icc 1 h, headCap p / (p : ℚ) ^ b :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
            (fun b _ _ => div_nonneg (le_of_lt (headCap_gt_zero p hp5)) (by positivity))
    _ ≤ headBudget p := headBudget_geom_le p h hp5

private lemma cell45RemovalEvent_prob_le (S : Finset Row) (hS : DistinctOddModuliGtOne S)
    (h5 : ℕ) (hh5 : 1 ≤ h5) (hne5 : (PrimeSurv 5 h5 S).Nonempty) (r0 : Fin 9) :
    (primeSurvProb 5 h5 S hne5).prob (cell45RemovalEvent h5 S r0) ≤ 4 / 15 := by
  by_cases hex : ∃ c ∈ S, c.2 = 45 ∧ (9 : ℤ) ∣ (r0.val : ℤ) - c.1
  · rcases hex with ⟨c0, hc0S, hc045, _⟩
    have hsub : ∀ u, cell45RemovalEvent h5 S r0 u → ((5 ^ 1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1 := by
      rintro u ⟨c, hcS, hc45, _, h5u⟩
      have hceq : c = c0 := by by_contra hne; exact hS.2 c hcS c0 hc0S hne (hc45.trans hc045.symm)
      subst hceq; simpa using h5u
    refine le_trans (finprob_prob_mono _ _ _ hsub) ?_
    have hcyl := primeSurvProb_cylinder_cap_le S hS 5 h5 (by norm_num) ⟨2, by norm_num⟩ hne5 1 le_rfl hh5 c0.1
    have h415 : headCap 5 / (5 : ℚ) ^ 1 = 4 / 15 := by norm_num [headCap]
    linarith
  · have hzero : (primeSurvProb 5 h5 S hne5).prob (cell45RemovalEvent h5 S r0) = 0 := by
      unfold FinProb.prob
      refine Finset.sum_eq_zero fun u hu => ?_
      exfalso; rcases (Finset.mem_filter.mp hu).2 with ⟨c, hcS, hc45, h9, _⟩
      exact hex ⟨c, hcS, hc45, h9⟩
    linarith

private lemma case2_prob_G45_eq {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) :
    (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).prob D.G45
      = cell45TotalMass D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 := by
  set P := headTuple4 p₁ p₂
  set μ := crtFibreMeasure4 P H S hne
  have hM3_pos : 0 < mod9M3 D.s := by linarith [(clause2a_mod9_ordering D.s D.s_valid).1]
  have hcell_prob : ∀ i : Fin 5,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i).val)
        = mod9Q D.s i := by
    intro i
    have hcard_tot : ((PrimeSurv 3 (H 0) S).card : ℚ) / (3 : ℚ) ^ (H 0) = mod9M3 D.s := by
      unfold mod9M3
      simp_rw [D.s_eq]
      rw [← Finset.sum_div]
      congr 1
      have hpart : PrimeSurv 3 (H 0) S =
          Finset.univ.biUnion (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
        ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun hu => by rcases D.rCell_exhaust u hu with ⟨j, hj⟩; exact ⟨j, hu, hj⟩,
               fun ⟨_, hu, _⟩ => hu⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)))
          (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro u hua hub
        exact hab (D.rCell_inj (Fin.ext ((Finset.mem_filter.mp hua).2.symm.trans (Finset.mem_filter.mp hub).2)))
      have hcard_eq : (PrimeSurv 3 (H 0) S).card =
          ∑ i : Fin 5, ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_biUnion hdisj
      exact_mod_cast hcard_eq
    have hfilt_card : (Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
        u.1.val % 9 = (D.rCell i).val)).card
        = ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      congr 1; ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨v, hv, hmod, hveq⟩ => hveq ▸ ⟨hv, hmod⟩, fun ⟨hu, hmod⟩ => ⟨u, hu, hmod, rfl⟩⟩
    unfold FinProb.prob primeSurvProb mod9Q
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hfilt_card, D.s_eq i, ← hcard_tot]
    have h3pos : (3 : ℚ) ^ (H 0) ≠ 0 := by positivity
    have hcard_ne : ((PrimeSurv 3 (H 0) S).card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hne 0).card_pos)
    field_simp [h3pos, hcard_ne]
  -- Decompose D.G45 into 3 pairwise disjoint product events: Cell 0, Cells 1-2, Cells 3-4!
  let E0 (x : HeadSpace4 P H S) : Prop :=
    (x 0).1.val % 9 = (D.rCell 0).val
      ∧ (¬ branchRemovalEvent 5 (H 1) S D.rR (x 1) ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) (x 1))
      ∧ ¬ branchRemovalEvent p₁ (H 2) S D.rR (x 2)
      ∧ ¬ branchRemovalEvent p₂ (H 3) S D.rR (x 3)
  let E12 (x : HeadSpace4 P H S) : Prop :=
    ((x 0).1.val % 9 = (D.rCell 1).val ∨ (x 0).1.val % 9 = (D.rCell 2).val)
      ∧ ¬ branchRemovalEvent 5 (H 1) S D.rR (x 1)
      ∧ ¬ branchRemovalEvent p₁ (H 2) S D.rR (x 2)
      ∧ ¬ branchRemovalEvent p₂ (H 3) S D.rR (x 3)
  let E34 (x : HeadSpace4 P H S) : Prop :=
    ((x 0).1.val % 9 = (D.rCell 3).val ∨ (x 0).1.val % 9 = (D.rCell 4).val)
      ∧ ¬ branchRemovalEvent 5 (H 1) S D.rB (x 1)
      ∧ ¬ branchRemovalEvent p₁ (H 2) S D.rB (x 2)
      ∧ ¬ branchRemovalEvent p₂ (H 3) S D.rB (x 3)
  have : DecidablePred E0 := fun _ => Classical.propDecidable _
  have : DecidablePred E12 := fun _ => Classical.propDecidable _
  have : DecidablePred E34 := fun _ => Classical.propDecidable _
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  have hG45_iff : ∀ x, D.G45 x ↔ (E0 x ∨ E12 x) ∨ E34 x := by
    intro x
    have h01 := hcell_ne 0 1 (by decide); have h02 := hcell_ne 0 2 (by decide)
    constructor
    · rintro (⟨h0 | h12, h5, hp1, hp2, h45⟩ | hB)
      · exact Or.inl (Or.inl ⟨h0, ⟨h5, fun hc => h45 ⟨h0, hc⟩⟩, hp1, hp2⟩)
      · exact Or.inl (Or.inr ⟨h12, h5, hp1, hp2⟩)
      · exact Or.inr hB
    · rintro ((⟨h0, ⟨h5, h45⟩, hp1, hp2⟩ | ⟨h12, h5, hp1, hp2⟩) | hB)
      · exact Or.inl ⟨Or.inl h0, h5, hp1, hp2, fun ⟨_, hc⟩ => h45 hc⟩
      · exact Or.inl ⟨Or.inr h12, h5, hp1, hp2, fun ⟨h0, _⟩ => by
          rcases h12 with h1 | h2
          · exact h01 (h0.symm.trans h1)
          · exact h02 (h0.symm.trans h2)⟩
      · exact Or.inr hB
  rw [finprob_prob_congr μ _ _ hG45_iff]
  rw [finprob_prob_disj_union μ (fun x => E0 x ∨ E12 x) E34 (by
    rintro x ⟨h1 | h1, h2⟩
    · rcases h2.1 with h | h <;> [exact hcell_ne 0 3 (by decide) (h1.1.symm.trans h);
                                   exact hcell_ne 0 4 (by decide) (h1.1.symm.trans h)]
    · rcases h1.1 with ha | ha <;> rcases h2.1 with hb | hb
      · exact hcell_ne 1 3 (by decide) (ha.symm.trans hb)
      · exact hcell_ne 1 4 (by decide) (ha.symm.trans hb)
      · exact hcell_ne 2 3 (by decide) (ha.symm.trans hb)
      · exact hcell_ne 2 4 (by decide) (ha.symm.trans hb))]
  rw [finprob_prob_disj_union μ E0 E12 (by
    rintro x ⟨h1, h2⟩
    rcases h2.1 with h | h <;> [exact hcell_ne 0 1 (by decide) (h1.1.symm.trans h);
                                exact hcell_ne 0 2 (by decide) (h1.1.symm.trans h)])]
  have h5_R0 : (primeSurvProb 5 (H 1) S (hne 1)).prob
      (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) u)
      = 1 - D.v5R - D.w0 := by
    have heq : ∀ u, (¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) u)
        ↔ ¬ (branchRemovalEvent 5 (H 1) S D.rR u ∨ cell45RemovalEvent (H 1) S (D.rCell 0) u) := by
      intro u; tauto
    rw [finprob_prob_congr _ _ _ heq, finprob_prob_compl, finprob_prob_diff_eq, ← D.v5R_eq, ← D.w0_eq]
    ring
  have hE0 : μ.prob E0 = mod9Q D.s 0 * (1 - D.v5R - D.w0) * (1 - D.vR12 0) * (1 - D.vR12 1) := by
    rw [crtFibreMeasure4_prob_prod4_head p₁ p₂ H S hne
      (fun u => u.1.val % 9 = (D.rCell 0).val)
      (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) u)
      (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u)
      (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u) E0 (fun _ => Iff.rfl),
      hcell_prob 0, h5_R0, finprob_prob_compl, finprob_prob_compl, ← D.vR12_0_eq, ← D.vR12_1_eq]
  have hE12 : μ.prob E12 = (mod9Q D.s 1 + mod9Q D.s 2) * (1 - D.v5R) * (1 - D.vR12 0) * (1 - D.vR12 1) := by
    have h12 : (primeSurvProb 3 (H 0) S (hne 0)).prob
        (fun u => u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val)
        = mod9Q D.s 1 + mod9Q D.s 2 := by
      rw [finprob_prob_disj_union _ _ _ (fun u ⟨h1, h2⟩ => hcell_ne 1 2 (by decide) (h1.symm.trans h2)),
        hcell_prob 1, hcell_prob 2]
    rw [crtFibreMeasure4_prob_prod4_head p₁ p₂ H S hne
      (fun u => u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val)
      (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u)
      (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u)
      (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u) E12 (fun _ => Iff.rfl),
      h12, finprob_prob_compl, finprob_prob_compl, finprob_prob_compl,
      ← D.v5R_eq, ← D.vR12_0_eq, ← D.vR12_1_eq]
  have hE34 : μ.prob E34 = (mod9Q D.s 3 + mod9Q D.s 4) * (1 - D.v5B) * (1 - D.vB12 0) * (1 - D.vB12 1) := by
    have h34 : (primeSurvProb 3 (H 0) S (hne 0)).prob
        (fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val)
        = mod9Q D.s 3 + mod9Q D.s 4 := by
      rw [finprob_prob_disj_union _ _ _ (fun u ⟨h1, h2⟩ => hcell_ne 3 4 (by decide) (h1.symm.trans h2)),
        hcell_prob 3, hcell_prob 4]
    rw [crtFibreMeasure4_prob_prod4_head p₁ p₂ H S hne
      (fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val)
      (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rB u)
      (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rB u)
      (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rB u) E34 (fun _ => Iff.rfl),
      h34, finprob_prob_compl, finprob_prob_compl, finprob_prob_compl,
      ← D.v5B_eq, ← D.vB12_0_eq, ← D.vB12_1_eq]
  rw [hE0, hE12, hE34]
  unfold cell45TotalMass mod9QR mod9QB mod9SR mod9SB mod9Q
  ring

private def case2BrRes {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (i : Fin 5) : ℕ :=
  if i.val < 3 then D.rR else D.rB

private def case2A2Event (p h : ℕ) (S : Finset Row) (r0 : Fin 9)
    (u : {v : Fin (p ^ h) // v ∈ PrimeSurv p h S}) : Prop :=
  ∃ c ∈ S, c.2 ∣ 9 * p ^ h ∧ 9 ∣ c.2 ∧ p ∣ c.2 ∧
    (9 : ℤ) ∣ (r0.val : ℤ) - c.1 ∧ (((p ^ (c.2.factorization p)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1

instance (p h : ℕ) (S : Finset Row) (r0 : Fin 9)
    (u : {v : Fin (p ^ h) // v ∈ PrimeSurv p h S}) :
    Decidable (case2A2Event p h S r0 u) := by
  unfold case2A2Event; infer_instance

private def case2FCell {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (i : Fin 5) (j : Fin 3)
    (u : {v : Fin ((headTuple4 p₁ p₂ j.succ) ^ (H j.succ)) // v ∈ PrimeSurv (headTuple4 p₁ p₂ j.succ) (H j.succ) S}) : Prop :=
  branchRemovalEvent (headTuple4 p₁ p₂ j.succ) (H j.succ) S (case2BrRes D i) u
    ∨ case2A2Event (headTuple4 p₁ p₂ j.succ) (H j.succ) S (D.rCell i) u

instance {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (i : Fin 5) (j : Fin 3) :
    DecidablePred (case2FCell D i j) := fun u => by
  unfold case2FCell branchRemovalEvent case2A2Event; infer_instance

private def case2CovAct {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (i : Fin 5) (j : Fin 3) : ℚ :=
  (primeSurvProb (headTuple4 p₁ p₂ j.succ) (H j.succ) S (hne j.succ)).prob (case2FCell D i j)

private def case2EvGrp1 {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (x : HeadSpace4 (headTuple4 p₁ p₂) H S) : Prop :=
  ∃ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val ∧
    (case2FCell D i 0 (x 1) ∨ case2FCell D i 1 (x 2) ∨ case2FCell D i 2 (x 3))

instance {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) : DecidablePred (case2EvGrp1 D) := fun x => by
  unfold case2EvGrp1 case2FCell branchRemovalEvent case2A2Event; infer_instance

private lemma case2_cell_prob {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (i : Fin 5) :
    (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i).val) = mod9Q D.s i := by
  have hM3_pos : 0 < mod9M3 D.s := by linarith [(clause2a_mod9_ordering D.s D.s_valid).1]
  have hcard_tot : ((PrimeSurv 3 (H 0) S).card : ℚ) / (3 : ℚ) ^ (H 0) = mod9M3 D.s := by
    unfold mod9M3; simp_rw [D.s_eq]; rw [← Finset.sum_div]; congr 1
    have hpart : PrimeSurv 3 (H 0) S =
        Finset.univ.biUnion (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hu => by rcases D.rCell_exhaust u hu with ⟨j, hj⟩; exact ⟨j, hu, hj⟩, fun ⟨_, hu, _⟩ => hu⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)))
        (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
      intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro u hua hub
      exact hab (D.rCell_inj (Fin.ext ((Finset.mem_filter.mp hua).2.symm.trans (Finset.mem_filter.mp hub).2)))
    have hcard_eq : (PrimeSurv 3 (H 0) S).card =
        ∑ i : Fin 5, ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
      conv_lhs => rw [hpart]; exact Finset.card_biUnion hdisj
    exact_mod_cast hcard_eq
  have hfilt_card : (Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
      u.1.val % 9 = (D.rCell i).val)).card
      = ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1; ext u
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨v, hv, hmod, hveq⟩ => hveq ▸ ⟨hv, hmod⟩, fun ⟨hu, hmod⟩ => ⟨u, hu, hmod, rfl⟩⟩
  unfold FinProb.prob primeSurvProb mod9Q; dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, hfilt_card, D.s_eq i, ← hcard_tot]
  have h3pos : (3 : ℚ) ^ (H 0) ≠ 0 := by positivity
  have hcard_ne : ((PrimeSurv 3 (H 0) S).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hne 0).card_pos)
  field_simp [h3pos, hcard_ne]

private lemma case2_cyl3_hi {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (a : ℕ) (ha : a ≤ H 0) (r : ℤ) :
    (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
      ≤ (1 / mod9M3 D.s) / (3 : ℚ) ^ a := by
  have hM3_pos : 0 < mod9M3 D.s := by linarith [(clause2a_mod9_ordering D.s D.s_valid).1]
  have hah : a ≤ H 0 := ha
  have hcard_tot : ((PrimeSurv 3 (H 0) S).card : ℚ) / (3 : ℚ) ^ (H 0) = mod9M3 D.s := by
    unfold mod9M3; simp_rw [D.s_eq]; rw [← Finset.sum_div]; congr 1
    have hpart : PrimeSurv 3 (H 0) S =
        Finset.univ.biUnion (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hu => by rcases D.rCell_exhaust u hu with ⟨j, hj⟩; exact ⟨j, hu, hj⟩, fun ⟨_, hu, _⟩ => hu⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)))
        (fun i : Fin 5 => (PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)) := by
      intro a' _ b' _ hab; rw [Function.onFun, Finset.disjoint_left]; intro u hua hub
      exact hab (D.rCell_inj (Fin.ext ((Finset.mem_filter.mp hua).2.symm.trans (Finset.mem_filter.mp hub).2)))
    have hcard_eq : (PrimeSurv 3 (H 0) S).card =
        ∑ i : Fin 5, ((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (D.rCell i).val)).card := by
      conv_lhs => rw [hpart]; exact Finset.card_biUnion hdisj
    exact_mod_cast hcard_eq
  have hfilt_le : (Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card ≤ 3 ^ (H 0 - a) := by
    rw [← card_fin_inClass_prime_pow 3 (H 0) a (by decide) hah r,
      ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun v hv => ?_
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, (Finset.mem_filter.mp hu).2⟩
  unfold FinProb.prob primeSurvProb; dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]
  have hfiltQ : ((Finset.univ.filter (fun u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} =>
      ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)).card : ℚ) ≤ (3 : ℚ) ^ (H 0 - a) := by exact_mod_cast hfilt_le
  have hcard_ne : ((PrimeSurv 3 (H 0) S).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hne 0).card_pos)
  have hpow_eq : (3 : ℚ) ^ (H 0 - a) * (3 : ℚ) ^ a = (3 : ℚ) ^ (H 0) := by
    rw [← pow_add, Nat.sub_add_cancel hah]
  calc ((Finset.univ.filter _).card : ℚ) * (1 / ((PrimeSurv 3 (H 0) S).card : ℚ))
      ≤ (3 : ℚ) ^ (H 0 - a) * (1 / ((PrimeSurv 3 (H 0) S).card : ℚ)) :=
        mul_le_mul_of_nonneg_right hfiltQ (by positivity)
    _ = (1 / mod9M3 D.s) / (3 : ℚ) ^ a := by
        rw [← hcard_tot]
        have h3a : (3 : ℚ) ^ a ≠ 0 := by positivity
        have h3h : (3 : ℚ) ^ (H 0) ≠ 0 := by positivity
        field_simp [hcard_ne, h3a, h3h]; linarith

private lemma case2_hit_GrpIII_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne) :
    let P := headTuple4 p₁ p₂
    let μ := crtFibreMeasure4 P H S hne
    let S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
    let S_III := S_mix.filter (fun c => 3 ≤ c.2.factorization 3 ∧
      ¬ (1 ≤ c.2.factorization 5 ∧ 1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂))
    μ.prob (fun x => ∃ c ∈ S_III, ActiveOnHead4 P H S x c)
      ≤ mod9A3 D.s * (1 / 3 + headBudget p₁ + headBudget p₂)
        + mod9A3 D.s * (1 / 3 * headBudget p₁ + 1 / 3 * headBudget p₂ + headBudget p₁ * headBudget p₂) := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  let S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
  let S_III := S_mix.filter (fun c => 3 ≤ c.2.factorization 3 ∧
    ¬ (1 ≤ c.2.factorization 5 ∧ 1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂))
  have hM3_pos : 0 < mod9M3 D.s := by linarith [(clause2a_mod9_ordering D.s D.s_valid).1]
  have hcyl3_hi : ∀ (a : ℕ), 3 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ (1 / mod9M3 D.s) / (3 : ℚ) ^ a := fun a _ ha r => case2_cyl3_hi D a ha r
  refine le_trans (finprob_prob_exists_le_sum μ S_III _) ?_
  let φ : Row → ℕ × ℕ × ℕ × ℕ := fun c =>
    (c.2.factorization 3, c.2.factorization 5, c.2.factorization p₁, c.2.factorization p₂)
  let dom3 := (Finset.Icc 3 (H 0) ×ˢ Finset.range (H 1 + 1) ×ˢ Finset.range (H 2 + 1) ×ˢ Finset.range (H 3 + 1)).filter
    (fun t => ¬ (t.2.1 = 0 ∧ t.2.2.1 = 0 ∧ t.2.2.2 = 0) ∧ ¬ (1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧ 1 ≤ t.2.2.2))
  have hmem : ∀ c ∈ S_III, φ c ∈ dom3 ∧
      c.2 = 3 ^ (φ c).1 * 5 ^ (φ c).2.1 * p₁ ^ (φ c).2.2.1 * p₂ ^ (φ c).2.2.2 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcM, ha3, hnotall⟩
    rcases Finset.mem_filter.mp hcM with ⟨hcS, hdvd, hnp⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hf := dvd_headMod4_factorization hP H hc0 hdvd
    have h0 := hf.2 0; have h1' := hf.2 1; have h2 := hf.2 2; have h3 := hf.2 3
    simp only [headTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2 h3
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, hnotall⟩, hf.1⟩
    · simp only [φ, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; omega
    · rintro ⟨h5, h1'', h2''⟩; apply hnp 0
      dsimp only [φ] at h5 h1'' h2''
      simp only [P, headTuple4, Matrix.cons_val_zero]
      rw [hf.1, h5, h1'', h2'']; simp [Nat.pow_dvd_pow 3 h0]
  have hinj : Set.InjOn φ S_III := by
    intro c1 hc1 c2 hc2 heq; by_contra hne
    exact hS.2 c1 (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).1
      c2 (Finset.mem_filter.mp (Finset.mem_filter.mp hc2).1).1 hne
      (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
  let term3 (t : ℕ × ℕ × ℕ × ℕ) : ℚ :=
    ((1 / mod9M3 D.s) / (3 : ℚ) ^ t.1) *
    (if t.2.1 = 0 then 1 else headCap 5 / (5 : ℚ) ^ t.2.1) *
    (if t.2.2.1 = 0 then 1 else headCap p₁ / (p₁ : ℚ) ^ t.2.2.1) *
    (if t.2.2.2 = 0 then 1 else headCap p₂ / (p₂ : ℚ) ^ t.2.2.2)
  have hterm3_nn : ∀ t, 0 ≤ term3 t := fun t => by
    have h1 := headCap_gt_zero 5 (by decide)
    have h2 := headCap_gt_zero p₁ (by have := hP.2.2.1; omega)
    have h3 := headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega)
    dsimp only [term3]
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) ?_) ?_ <;> (split_ifs <;> positivity)
  have hrow_le : ∀ c ∈ S_III, μ.prob (fun x => ActiveOnHead4 P H S x c) ≤ term3 (φ c) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcM, ha3, _⟩
    have hcS := (Finset.mem_filter.mp hcM).1
    have hact_eq : μ.prob (fun x => ActiveOnHead4 P H S x c) =
        (primeSurvProb (P 0) (H 0) S (hne 0)).prob (fun u => (((P 0) ^ (c.2.factorization (P 0)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 1) (H 1) S (hne 1)).prob (fun u => (((P 1) ^ (c.2.factorization (P 1)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 2) (H 2) S (hne 2)).prob (fun u => (((P 2) ^ (c.2.factorization (P 2)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 3) (H 3) S (hne 3)).prob (fun u => (((P 3) ^ (c.2.factorization (P 3)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
      rw [← crtFibreMeasure4_prob_prod4 P H S hne]
      refine finprob_prob_congr μ _ _ fun x => ?_
      unfold ActiveOnHead4
      exact ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1', h2, h3⟩ i => by fin_cases i <;> assumption⟩
    rw [hact_eq]
    have h0 := hcyl3_hi (c.2.factorization 3) ha3 (hH.2.2.2.2 c hcS 0) c.1
    have hb1 : (primeSurvProb 5 (H 1) S (hne 1)).prob (fun u => ((5 ^ (c.2.factorization 5) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        ≤ if c.2.factorization 5 = 0 then 1 else headCap 5 / (5 : ℚ) ^ (c.2.factorization 5) := by
      by_cases h : c.2.factorization 5 = 0
      · simp only [h, ↓reduceIte]; exact finprob_prob_le_one _ _
      · simp only [h, ↓reduceIte]; exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) _ (Nat.pos_of_ne_zero h) (hH.2.2.2.2 c hcS 1) c.1
    have hb2 : (primeSurvProb p₁ (H 2) S (hne 2)).prob (fun u => ((p₁ ^ (c.2.factorization p₁) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        ≤ if c.2.factorization p₁ = 0 then 1 else headCap p₁ / (p₁ : ℚ) ^ (c.2.factorization p₁) := by
      by_cases h : c.2.factorization p₁ = 0
      · simp only [h, ↓reduceIte]; exact finprob_prob_le_one _ _
      · simp only [h, ↓reduceIte]; exact primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1 (headTuple4_prime hP 2).2 (hne 2) _ (Nat.pos_of_ne_zero h) (hH.2.2.2.2 c hcS 2) c.1
    have hb3 : (primeSurvProb p₂ (H 3) S (hne 3)).prob (fun u => ((p₂ ^ (c.2.factorization p₂) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        ≤ if c.2.factorization p₂ = 0 then 1 else headCap p₂ / (p₂ : ℚ) ^ (c.2.factorization p₂) := by
      by_cases h : c.2.factorization p₂ = 0
      · simp only [h, ↓reduceIte]; exact finprob_prob_le_one _ _
      · simp only [h, ↓reduceIte]; exact primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1 (headTuple4_prime hP 3).2 (hne 3) _ (Nat.pos_of_ne_zero h) (hH.2.2.2.2 c hcS 3) c.1
    have hn0 := finprob_prob_nonneg (primeSurvProb 3 (H 0) S (hne 0)) (fun u => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn1 := finprob_prob_nonneg (primeSurvProb 5 (H 1) S (hne 1)) (fun u => ((5 ^ (c.2.factorization 5) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn2 := finprob_prob_nonneg (primeSurvProb p₁ (H 2) S (hne 2)) (fun u => ((p₁ ^ (c.2.factorization p₁) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn3 := finprob_prob_nonneg (primeSurvProb p₂ (H 3) S (hne 3)) (fun u => ((p₂ ^ (c.2.factorization p₂) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hm := mul_le_mul (mul_le_mul (mul_le_mul h0 hb1 hn1 (le_trans hn0 h0)) hb2 hn2
      (mul_nonneg (le_trans hn0 h0) (le_trans hn1 hb1))) hb3 hn3
      (mul_nonneg (mul_nonneg (le_trans hn0 h0) (le_trans hn1 hb1)) (le_trans hn2 hb2))
    exact hm
  set A3hi : ℚ := ∑ a ∈ Finset.Icc 3 (H 0), (1 / mod9M3 D.s) / (3 : ℚ) ^ a
  set A5 : ℚ := ∑ b5 ∈ Finset.Icc 1 (H 1), headCap 5 / (5 : ℚ) ^ b5
  set A1 : ℚ := ∑ b1 ∈ Finset.Icc 1 (H 2), headCap p₁ / (p₁ : ℚ) ^ b1
  set A2 : ℚ := ∑ b2 ∈ Finset.Icc 1 (H 3), headCap p₂ / (p₂ : ℚ) ^ b2
  have hA3hi_le : A3hi ≤ mod9A3 D.s := by
    have hg := geom_sum_rat_le 3 (by decide) 3 (H 0) (by decide)
    have heq : A3hi = (1 / mod9M3 D.s) * ∑ a ∈ Finset.Icc 3 (H 0), (1 : ℚ) / (3 : ℚ) ^ a := by
      dsimp only [A3hi]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [heq]; unfold mod9A3
    have hg' : ∑ a ∈ Finset.Icc 3 (H 0), (1 : ℚ) / (3 : ℚ) ^ a ≤ 1 / 18 :=
      le_trans hg (le_of_eq (by norm_num))
    have hm := mul_le_mul_of_nonneg_left hg' (by positivity : (0 : ℚ) ≤ 1 / mod9M3 D.s)
    exact le_trans hm (le_of_eq (by ring))
  have hA5_le : A5 ≤ 1 / 3 := by
    have := headBudget_geom_le 5 (H 1) (by decide)
    simpa [headBudget, show (1 : ℚ) / ((5 : ℚ) - 2) = 1 / 3 by norm_num] using this
  have hA1_le : A1 ≤ headBudget p₁ := headBudget_geom_le p₁ (H 2) (by have := hP.2.2.1; omega)
  have hA2_le : A2 ≤ headBudget p₂ := headBudget_geom_le p₂ (H 3) (by have := hP.2.2.2.1; omega)
  have hA3_nn : 0 ≤ A3hi := Finset.sum_nonneg fun _ _ => by positivity
  have hA5_nn : 0 ≤ A5 := Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero 5 (by decide))) (by positivity)
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero p₁ (by have := hP.2.2.1; omega))) (by positivity)
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega))) (by positivity)
  have hdom3_eq : ∑ t ∈ dom3, term3 t = A3hi * (A5 + A1 + A2 + A5 * A1 + A5 * A2 + A1 * A2) := by
    set R3 := Finset.Icc 3 (H 0) ×ˢ Finset.range (H 1 + 1) ×ˢ Finset.range (H 2 + 1) ×ˢ Finset.range (H 3 + 1)
    have hsum_range : ∀ (h : ℕ) (f : ℕ → ℚ),
        ∑ k ∈ Finset.range (h + 1), (if k = 0 then (1 : ℚ) else f k) = 1 + ∑ k ∈ Finset.Icc 1 h, f k := by
      intro h f
      have hsp : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp)]; simp only [↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]
    have htot : ∑ t ∈ R3, term3 t = A3hi * (1 + A5) * (1 + A1) * (1 + A2) := by
      simp only [R3, Finset.sum_product, term3]
      rw [← sum4_factor, hsum_range, hsum_range, hsum_range]
    set Z0 := (Finset.Icc 3 (H 0)).image (fun a => (a, 0, 0, 0))
    set Z3 := Finset.Icc 3 (H 0) ×ˢ Finset.Icc 1 (H 1) ×ˢ Finset.Icc 1 (H 2) ×ˢ Finset.Icc 1 (H 3)
    have hcomp : R3 \ dom3 = Z0 ∪ Z3 := by
      ext ⟨a, b5, b1, b2⟩
      simp only [Finset.mem_sdiff, dom3, R3, Z0, Z3, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_range, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb5, hb1, hb2⟩, hnot⟩
        by_cases h0 : b5 = 0 ∧ b1 = 0 ∧ b2 = 0
        · exact Or.inl ⟨a, ha, rfl, h0.1.symm, h0.2.1.symm, h0.2.2.symm⟩
        · exact Or.inr ⟨ha, by omega, by omega, by omega⟩
      · rintro (⟨x, hx, rfl, rfl, rfl, rfl⟩ | ⟨ha, hb5, hb1, hb2⟩)
        · exact ⟨⟨hx, by omega, by omega, by omega⟩, fun h => h.2.1 ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨⟨ha, by omega, by omega, by omega⟩, fun h => h.2.2 ⟨hb5.1, hb1.1, hb2.1⟩⟩
    have hdisj : Disjoint Z0 Z3 := Finset.disjoint_left.mpr fun t h1 h2 => by
      simp only [Z0, Z3, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at h1 h2
      rcases h1 with ⟨a, _, rfl⟩; exact absurd h2.2.1.1 (by norm_num)
    have hZ0 : ∑ t ∈ Z0, term3 t = A3hi := by
      dsimp only [Z0, A3hi]
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_congr rfl fun a _ => by simp [term3]
    have hZ3 : ∑ t ∈ Z3, term3 t = A3hi * A5 * A1 * A2 := by
      simp only [Z3, Finset.sum_product, term3]
      have hnz : ∀ (h : ℕ) (f : ℕ → ℚ),
          ∑ k ∈ Finset.Icc 1 h, (if k = 0 then (1 : ℚ) else f k) = ∑ k ∈ Finset.Icc 1 h, f k :=
        fun h f => Finset.sum_congr rfl fun k hk => by simp [show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]
      rw [← sum4_factor, hnz, hnz, hnz]
    have hsp : ∑ t ∈ dom3, term3 t + ∑ t ∈ R3 \ dom3, term3 t = ∑ t ∈ R3, term3 t := by
      rw [Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)]; ring
    rw [hcomp, Finset.sum_union hdisj, hZ0, hZ3, htot] at hsp
    linarith
  calc ∑ c ∈ S_III, μ.prob (fun x => ActiveOnHead4 P H S x c)
      ≤ ∑ c ∈ S_III, term3 (φ c) := Finset.sum_le_sum hrow_le
    _ = ∑ t ∈ S_III.image φ, term3 t := (Finset.sum_image (f := term3) (g := φ) hinj).symm
    _ ≤ ∑ t ∈ dom3, term3 t := Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => by rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
          (fun t _ _ => hterm3_nn t)
    _ = A3hi * (A5 + A1 + A2 + A5 * A1 + A5 * A2 + A1 * A2) := hdom3_eq
    _ ≤ mod9A3 D.s * (1 / 3 + headBudget p₁ + headBudget p₂
          + (1 / 3 * headBudget p₁ + 1 / 3 * headBudget p₂ + headBudget p₁ * headBudget p₂)) := by
        have h1' : A5 * A1 ≤ (1 / 3 : ℚ) * headBudget p₁ := mul_le_mul hA5_le hA1_le hA1_nn (by norm_num)
        have h2' : A5 * A2 ≤ (1 / 3 : ℚ) * headBudget p₂ := mul_le_mul hA5_le hA2_le hA2_nn (by norm_num)
        have h3' : A1 * A2 ≤ headBudget p₁ * headBudget p₂ := mul_le_mul hA1_le hA2_le hA2_nn (le_trans hA1_nn hA1_le)
        refine mul_le_mul hA3hi_le (by linarith) ?_ (by linarith)
        exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hA5_nn hA1_nn) hA2_nn)
          (mul_nonneg hA5_nn hA1_nn)) (mul_nonneg hA5_nn hA2_nn)) (mul_nonneg hA1_nn hA2_nn)
    _ = _ := by ring
-- Bound Group IV (`S_IV`: all three b5, b1, b2 ≥ 1, any a):

private lemma case2_hit_GrpIV_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne) :
    let P := headTuple4 p₁ p₂
    let μ := crtFibreMeasure4 P H S hne
    let S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
    let S_IV := S_mix.filter (fun c =>
      1 ≤ c.2.factorization 5 ∧ 1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂)
    μ.prob (fun x => ∃ c ∈ S_IV, ActiveOnHead4 P H S x c)
      ≤ (1 / 3 * headBudget p₁ * headBudget p₂) * (1 + mod9M3Tot D.s) := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  let S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
  let S_IV := S_mix.filter (fun c =>
    1 ≤ c.2.factorization 5 ∧ 1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂)
  have hord := clause2a_mod9_ordering D.s D.s_valid
  have hM3_pos : 0 < mod9M3 D.s := by linarith [hord.1]
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  have hcell_prob := case2_cell_prob D
  have hcyl3_hi : ∀ (a : ℕ), 3 ≤ a → a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
        ≤ (1 / mod9M3 D.s) / (3 : ℚ) ^ a := fun a _ ha r => case2_cyl3_hi D a ha r
  have hq_nn : ∀ i : Fin 5, 0 ≤ mod9Q D.s i := fun i => by
    unfold mod9Q
    have hsi : (0 : ℚ) ≤ D.s i := by
      have hle := Finset.single_le_sum (f := fun j : Fin 5 => (1 / 9 : ℚ) - D.s j)
        (fun j _ => sub_nonneg.2 (D.s_valid.1 j)) (Finset.mem_univ i)
      linarith [D.s_valid.2]
    exact div_nonneg hsi (le_of_lt hM3_pos)
  refine le_trans (finprob_prob_exists_le_sum μ S_IV _) ?_
  let φ : Row → ℕ × ℕ × ℕ × ℕ := fun c =>
    (c.2.factorization 3, c.2.factorization 5, c.2.factorization p₁, c.2.factorization p₂)
  let dom4 := Finset.range (H 0 + 1) ×ˢ Finset.Icc 1 (H 1) ×ˢ Finset.Icc 1 (H 2) ×ˢ Finset.Icc 1 (H 3)
  have hmem : ∀ c ∈ S_IV, φ c ∈ dom4 ∧
      c.2 = 3 ^ (φ c).1 * 5 ^ (φ c).2.1 * p₁ ^ (φ c).2.2.1 * p₂ ^ (φ c).2.2.2 := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcM, hb5, hb1, hb2⟩
    rcases Finset.mem_filter.mp hcM with ⟨hcS, hdvd, _⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hf := dvd_headMod4_factorization hP H hc0 hdvd
    have h0 := hf.2 0; have h1' := hf.2 1; have h2 := hf.2 2; have h3 := hf.2 3
    simp only [headTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2 h3
    refine ⟨?_, hf.1⟩
    simp only [dom4, φ, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]; omega
  have hinj : Set.InjOn φ S_IV := by
    intro c1 hc1 c2 hc2 heq; by_contra hne
    exact hS.2 c1 (Finset.mem_filter.mp (Finset.mem_filter.mp hc1).1).1
      c2 (Finset.mem_filter.mp (Finset.mem_filter.mp hc2).1).1 hne
      (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
  let w3_iv (a : ℕ) : ℚ :=
    if a = 0 then 1
    else if a = 1 then max (mod9QR D.s) (mod9QB D.s)
    else if a = 2 then max5 (mod9Q D.s)
    else (1 / mod9M3 D.s) / (3 : ℚ) ^ a
  have hw3_iv_nn : ∀ a, 0 ≤ w3_iv a := fun a => by
    dsimp only [w3_iv]; split_ifs
    · exact zero_le_one
    · exact le_trans (div_nonneg (by linarith [hord.2.2.1, hord.2.2.2.2.1]) (le_of_lt hM3_pos)) (le_max_right _ _)
    · exact le_trans (hq_nn 0) (max5_ge _ 0)
    · positivity
  have hcyl3_iv : ∀ (a : ℕ), a ≤ H 0 → ∀ r : ℤ,
      (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) ≤ w3_iv a := by
    intro a ha r
    dsimp only [w3_iv]
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte]; exact finprob_prob_le_one _ _
    · by_cases ha1 : a = 1
      · subst ha1; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        by_cases hR : (3 : ℤ) ∣ (D.rR : ℤ) - r
        · refine le_trans ?_ (le_max_left _ _)
          have hsub : ∀ u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S},
              ((3 ^ 1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r →
              ∃ i ∈ ({0, 1, 2} : Finset (Fin 5)), u.1.val % 9 = (D.rCell i).val := by
            intro u hu; rcases D.rCell_exhaust u.1 u.2 with ⟨i, hi⟩
            have hbr := D.rCell_branch i
            have hiR : i.val < 3 := by
              by_contra hge; simp only [hge, ↓reduceIte] at hbr
              rw [pow_one] at hu; have := D.rR_lt3; have := D.rB_lt3; have := D.rR_ne_rB; omega
            exact ⟨i, by fin_cases i <;> simp_all, hi⟩
          refine le_trans (finprob_prob_le_sum_of_cover (primeSurvProb 3 (H 0) S (hne 0)) _ ({0, 1, 2} : Finset (Fin 5))
            (fun i u => u.1.val % 9 = (D.rCell i).val) hsub) ?_
          simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
            Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
            Finset.sum_singleton, hcell_prob]
          unfold mod9QR mod9SR mod9Q; ring_nf; exact le_rfl
        · by_cases hB : (3 : ℤ) ∣ (D.rB : ℤ) - r
          · refine le_trans ?_ (le_max_right _ _)
            have hsub : ∀ u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S},
                ((3 ^ 1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r →
                ∃ i ∈ ({3, 4} : Finset (Fin 5)), u.1.val % 9 = (D.rCell i).val := by
              intro u hu; rcases D.rCell_exhaust u.1 u.2 with ⟨i, hi⟩
              have hbr := D.rCell_branch i
              have hiB : ¬ i.val < 3 := by
                intro hlt; simp only [hlt, ↓reduceIte] at hbr; apply hR; rw [pow_one] at hu; omega
              exact ⟨i, by fin_cases i <;> simp_all, hi⟩
            refine le_trans (finprob_prob_le_sum_of_cover (primeSurvProb 3 (H 0) S (hne 0)) _ ({3, 4} : Finset (Fin 5))
              (fun i u => u.1.val % 9 = (D.rCell i).val) hsub) ?_
            simp only [Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
              Finset.sum_singleton, hcell_prob]
            unfold mod9QB mod9SB mod9Q; ring_nf; exact le_rfl
          · have hz : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) = 0 := by
              unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
              exfalso; have hd3 := (Finset.mem_filter.mp hu).2; rcases D.rCell_exhaust u.1 u.2 with ⟨i, hi⟩
              have hbr := D.rCell_branch i; rw [pow_one] at hd3
              by_cases hlt : i.val < 3 <;> [simp only [hlt, ↓reduceIte] at hbr; simp only [hlt, ↓reduceIte] at hbr] <;>
                [apply hR; apply hB] <;> omega
            rw [hz]
            exact le_trans (div_nonneg (by linarith [hord.2.2.1, hord.2.2.2.2.1]) (le_of_lt hM3_pos)) (le_max_right _ _)
      · by_cases ha2 : a = 2
        · subst ha2; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          by_cases hex : ∃ i : Fin 5, (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - r
          · rcases hex with ⟨i0, hi0⟩
            refine le_trans ?_ (max5_ge (mod9Q D.s) i0)
            rw [← hcell_prob i0]
            refine finprob_prob_mono _ _ _ fun u hu => ?_
            have hlt := (D.rCell i0).isLt; norm_num at hu; omega
          · have hz : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) = 0 := by
              unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
              exfalso; have hd9 := (Finset.mem_filter.mp hu).2; rcases D.rCell_exhaust u.1 u.2 with ⟨i, hi⟩
              apply hex; refine ⟨i, ?_⟩; norm_num at hd9; omega
            rw [hz]; exact le_trans (hq_nn 0) (max5_ge _ 0)
        · simp only [ha0, ha1, ha2, ↓reduceIte]
          exact hcyl3_hi a (by omega) ha r
  let term4 (t : ℕ × ℕ × ℕ × ℕ) : ℚ :=
    w3_iv t.1 * (headCap 5 / (5 : ℚ) ^ t.2.1) * (headCap p₁ / (p₁ : ℚ) ^ t.2.2.1) * (headCap p₂ / (p₂ : ℚ) ^ t.2.2.2)
  have hterm4_nn : ∀ t, 0 ≤ term4 t := fun t => by
    have h1 := headCap_gt_zero 5 (by decide)
    have h2 := headCap_gt_zero p₁ (by have := hP.2.2.1; omega)
    have h3 := headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega)
    dsimp only [term4]; exact mul_nonneg (mul_nonneg (mul_nonneg (hw3_iv_nn t.1) (by positivity)) (by positivity)) (by positivity)
  have hrow_le : ∀ c ∈ S_IV, μ.prob (fun x => ActiveOnHead4 P H S x c) ≤ term4 (φ c) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcM, hb5, hb1, hb2⟩
    have hcS := (Finset.mem_filter.mp hcM).1
    have hact_eq : μ.prob (fun x => ActiveOnHead4 P H S x c) =
        (primeSurvProb (P 0) (H 0) S (hne 0)).prob (fun u => (((P 0) ^ (c.2.factorization (P 0)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 1) (H 1) S (hne 1)).prob (fun u => (((P 1) ^ (c.2.factorization (P 1)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 2) (H 2) S (hne 2)).prob (fun u => (((P 2) ^ (c.2.factorization (P 2)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        * (primeSurvProb (P 3) (H 3) S (hne 3)).prob (fun u => (((P 3) ^ (c.2.factorization (P 3)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
      rw [← crtFibreMeasure4_prob_prod4 P H S hne]
      refine finprob_prob_congr μ _ _ fun x => ?_
      unfold ActiveOnHead4
      exact ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1', h2, h3⟩ i => by fin_cases i <;> assumption⟩
    rw [hact_eq]
    have h0 := hcyl3_iv (c.2.factorization 3) (hH.2.2.2.2 c hcS 0) c.1
    have hc1 := primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) (c.2.factorization 5) hb5 (hH.2.2.2.2 c hcS 1) c.1
    have hc2 := primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1 (headTuple4_prime hP 2).2 (hne 2) (c.2.factorization p₁) hb1 (hH.2.2.2.2 c hcS 2) c.1
    have hc3 := primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1 (headTuple4_prime hP 3).2 (hne 3) (c.2.factorization p₂) hb2 (hH.2.2.2.2 c hcS 3) c.1
    have hn0 := finprob_prob_nonneg (primeSurvProb 3 (H 0) S (hne 0)) (fun u => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn1 := finprob_prob_nonneg (primeSurvProb 5 (H 1) S (hne 1)) (fun u => ((5 ^ (c.2.factorization 5) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn2 := finprob_prob_nonneg (primeSurvProb p₁ (H 2) S (hne 2)) (fun u => ((p₁ ^ (c.2.factorization p₁) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hn3 := finprob_prob_nonneg (primeSurvProb p₂ (H 3) S (hne 3)) (fun u => ((p₂ ^ (c.2.factorization p₂) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
    have hm := mul_le_mul (mul_le_mul (mul_le_mul h0 hc1 hn1 (le_trans hn0 h0)) hc2 hn2
      (mul_nonneg (le_trans hn0 h0) (le_trans hn1 hc1))) hc3 hn3
      (mul_nonneg (mul_nonneg (le_trans hn0 h0) (le_trans hn1 hc1)) (le_trans hn2 hc2))
    exact hm
  have hsum_w3 : ∑ a ∈ Finset.range (H 0 + 1), w3_iv a ≤ 1 + mod9M3Tot D.s := by
    have hh0 : 2 ≤ H 0 := hH.1
    have hsp : Finset.range (H 0 + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 (H 0)))) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have htail : ∑ a ∈ Finset.Icc 3 (H 0), w3_iv a ≤ mod9A3 D.s := by
      have heq : ∑ a ∈ Finset.Icc 3 (H 0), w3_iv a
          = (1 / mod9M3 D.s) * ∑ a ∈ Finset.Icc 3 (H 0), (1 : ℚ) / (3 : ℚ) ^ a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => by
          have ha3 : 3 ≤ a := (Finset.mem_Icc.mp ha).1
          simp only [w3_iv, show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, ↓reduceIte]; ring
      rw [heq]; unfold mod9A3
      have hg := geom_sum_rat_le 3 (by decide) 3 (H 0) (by decide)
      have hg' : ∑ a ∈ Finset.Icc 3 (H 0), (1 : ℚ) / (3 : ℚ) ^ a ≤ 1 / 18 :=
        le_trans hg (le_of_eq (by norm_num))
      have hm := mul_le_mul_of_nonneg_left hg' (by positivity : (0 : ℚ) ≤ 1 / mod9M3 D.s)
      exact le_trans hm (le_of_eq (by ring))
    have h0 : w3_iv 0 = 1 := rfl
    have h1 : w3_iv 1 = max (mod9QR D.s) (mod9QB D.s) := rfl
    have h2 : w3_iv 2 = max5 (mod9Q D.s) := rfl
    rw [h0, h1, h2]; unfold mod9M3Tot; linarith
  calc ∑ c ∈ S_IV, μ.prob (fun x => ActiveOnHead4 P H S x c)
      ≤ ∑ c ∈ S_IV, term4 (φ c) := Finset.sum_le_sum hrow_le
    _ = ∑ t ∈ S_IV.image φ, term4 t := (Finset.sum_image (f := term4) (g := φ) hinj).symm
    _ ≤ ∑ t ∈ dom4, term4 t := Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => by rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
          (fun t _ _ => hterm4_nn t)
    _ = (∑ a ∈ Finset.range (H 0 + 1), w3_iv a)
          * (∑ b5 ∈ Finset.Icc 1 (H 1), headCap 5 / (5 : ℚ) ^ b5)
          * (∑ b1 ∈ Finset.Icc 1 (H 2), headCap p₁ / (p₁ : ℚ) ^ b1)
          * (∑ b2 ∈ Finset.Icc 1 (H 3), headCap p₂ / (p₂ : ℚ) ^ b2) := by
        simp only [dom4, Finset.sum_product, term4]
        exact (sum4_factor (Finset.range (H 0 + 1)) (Finset.Icc 1 (H 1)) (Finset.Icc 1 (H 2)) (Finset.Icc 1 (H 3))
          w3_iv (fun b5 => headCap 5 / (5 : ℚ) ^ b5)
          (fun b1 => headCap p₁ / (p₁ : ℚ) ^ b1)
          (fun b2 => headCap p₂ / (p₂ : ℚ) ^ b2)).symm
    _ ≤ (1 + mod9M3Tot D.s) * (1 / 3) * headBudget p₁ * headBudget p₂ := by
        have hA5_le : ∑ b5 ∈ Finset.Icc 1 (H 1), headCap 5 / (5 : ℚ) ^ b5 ≤ 1 / 3 := by
          have := headBudget_geom_le 5 (H 1) (by decide)
          simpa [headBudget, show (1 : ℚ) / ((5 : ℚ) - 2) = 1 / 3 by norm_num] using this
        have hA1_le := headBudget_geom_le p₁ (H 2) (by have := hP.2.2.1; omega)
        have hA2_le := headBudget_geom_le p₂ (H 3) (by have := hP.2.2.2.1; omega)
        have hn0 : 0 ≤ ∑ a ∈ Finset.range (H 0 + 1), w3_iv a := Finset.sum_nonneg fun a _ => hw3_iv_nn a
        have hn5 : 0 ≤ ∑ b5 ∈ Finset.Icc 1 (H 1), headCap 5 / (5 : ℚ) ^ b5 :=
          Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero 5 (by decide))) (by positivity)
        have hn1 : 0 ≤ ∑ b1 ∈ Finset.Icc 1 (H 2), headCap p₁ / (p₁ : ℚ) ^ b1 :=
          Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero p₁ (by have := hP.2.2.1; omega))) (by positivity)
        have hn2 : 0 ≤ ∑ b2 ∈ Finset.Icc 1 (H 3), headCap p₂ / (p₂ : ℚ) ^ b2 :=
          Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero p₂ (by have := hP.2.2.2.1; omega))) (by positivity)
        exact mul_le_mul (mul_le_mul (mul_le_mul hsum_w3 hA5_le hn5 (le_trans hn0 hsum_w3)) hA1_le hn1
          (mul_nonneg (le_trans hn0 hsum_w3) (by norm_num))) hA2_le hn2
          (mul_nonneg (mul_nonneg (le_trans hn0 hsum_w3) (by norm_num)) (le_trans hn1 hA1_le))
    _ = (1 / 3 * headBudget p₁ * headBudget p₂) * (1 + mod9M3Tot D.s) := by ring

private lemma case2_hit_pair_group_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (l : Fin 3) (S_grp : Finset Row)
    (hSgrp : ∀ c ∈ S_grp,
      c ∈ S.filter (fun c => c.2 ∣ headMod4 (headTuple4 p₁ p₂) H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (headTuple4 p₁ p₂ i) ^ (H i)) ∧
      c.2.factorization 3 ≤ 2 ∧
      c.2.factorization (headTuple4 p₁ p₂ l.succ) = 0 ∧
      ∀ j : Fin 3, j ≠ l → 1 ≤ c.2.factorization (headTuple4 p₁ p₂ j.succ)) :
    let P := headTuple4 p₁ p₂
    let μ := crtFibreMeasure4 P H S hne
    let covAct := case2CovAct D
    let discL : ℚ :=
      (∑ i : Fin 5, mod9Q D.s i * (1 - covAct i l))
        + max (mod9Q D.s 0 * (1 - covAct 0 l) + mod9Q D.s 1 * (1 - covAct 1 l) + mod9Q D.s 2 * (1 - covAct 2 l))
              (mod9Q D.s 3 * (1 - covAct 3 l) + mod9Q D.s 4 * (1 - covAct 4 l))
        + max5 (fun i => mod9Q D.s i * (1 - covAct i l))
    μ.prob (fun x => ∃ c ∈ S_grp, ActiveOnHead4 P H S x c ∧ ¬ case2EvGrp1 D x)
      ≤ (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase l, headBudget (P j.succ)) * discL := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  let F_cell := case2FCell D
  let covAct := case2CovAct D
  let EvGrp1 := case2EvGrp1 D
  let S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
  have hM3_pos : 0 < mod9M3 D.s := by linarith [(clause2a_mod9_ordering D.s D.s_valid).1]
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  have hcell_prob := case2_cell_prob D
  let discL (l' : Fin 3) : ℚ :=
    (∑ i : Fin 5, mod9Q D.s i * (1 - covAct i l'))
      + max (mod9Q D.s 0 * (1 - covAct 0 l') + mod9Q D.s 1 * (1 - covAct 1 l') + mod9Q D.s 2 * (1 - covAct 2 l'))
            (mod9Q D.s 3 * (1 - covAct 3 l') + mod9Q D.s 4 * (1 - covAct 4 l'))
      + max5 (fun i => mod9Q D.s i * (1 - covAct i l'))
  have hq_nn : ∀ i : Fin 5, 0 ≤ mod9Q D.s i := fun i => by
    unfold mod9Q
    have hsi : (0 : ℚ) ≤ D.s i := by
      have hle := Finset.single_le_sum (f := fun j : Fin 5 => (1 / 9 : ℚ) - D.s j)
        (fun j _ => sub_nonneg.2 (D.s_valid.1 j)) (Finset.mem_univ i)
      linarith [D.s_valid.2]
    exact div_nonneg hsi (le_of_lt hM3_pos)
  have h1sub_nn : ∀ i j, 0 ≤ 1 - covAct i j := fun i j => by
    have := finprob_prob_le_one (primeSurvProb (P j.succ) (H j.succ) S (hne j.succ)) (F_cell i j)
    dsimp only [covAct, case2CovAct]
    linarith
  have hdisc_a : ∀ (l : Fin 3) (a : ℕ) (r : ℤ),
      a ≤ 2 →
      μ.prob (fun x => ((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - r ∧
        ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
      ≤ if a = 0 then ∑ i : Fin 5, mod9Q D.s i * (1 - covAct i l)
        else if a = 1 then
          max (mod9Q D.s 0 * (1 - covAct 0 l) + mod9Q D.s 1 * (1 - covAct 1 l) + mod9Q D.s 2 * (1 - covAct 2 l))
              (mod9Q D.s 3 * (1 - covAct 3 l) + mod9Q D.s 4 * (1 - covAct 4 l))
        else max5 (fun i => mod9Q D.s i * (1 - covAct i l)) := by
    intro l a r ha2
    -- Partition by cell i : Fin 5 of x 0!
    have hcell_val : ∀ i : Fin 5,
        μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ))
          = mod9Q D.s i * (1 - covAct i l) := by
      intro i
      have hcp0 : (primeSurvProb (P 0) (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i).val) = mod9Q D.s i :=
        hcell_prob i
      have htr : ∀ k : Fin 4, (primeSurvProb (P k) (H k) S (hne k)).prob (fun _ => True) = 1 := fun k => by
        unfold FinProb.prob; rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
        exact (primeSurvProb (P k) (H k) S (hne k)).sum_one
      fin_cases l
      · have hp := crtFibreMeasure4_prob_prod4 P H S hne
          (fun u => u.1.val % 9 = (D.rCell i).val) (fun u => ¬ F_cell i 0 u) (fun _ => True) (fun _ => True)
        rw [finprob_prob_congr μ _ _ (fun x => show _ ↔ ((x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i 0 (x 1) ∧ True ∧ True) by simp),
          hp, hcp0, finprob_prob_compl, htr 2, htr 3]
        change mod9Q D.s i * (1 - covAct i 0) * 1 * 1 = mod9Q D.s i * (1 - covAct i 0); ring
      · have hp := crtFibreMeasure4_prob_prod4 P H S hne
          (fun u => u.1.val % 9 = (D.rCell i).val) (fun _ => True) (fun u => ¬ F_cell i 1 u) (fun _ => True)
        rw [finprob_prob_congr μ _ _ (fun x => show _ ↔ ((x 0).1.val % 9 = (D.rCell i).val ∧ True ∧ ¬ F_cell i 1 (x 2) ∧ True) by simp),
          hp, hcp0, finprob_prob_compl, htr 1, htr 3]
        change mod9Q D.s i * 1 * (1 - covAct i 1) * 1 = mod9Q D.s i * (1 - covAct i 1); ring
      · have hp := crtFibreMeasure4_prob_prod4 P H S hne
          (fun u => u.1.val % 9 = (D.rCell i).val) (fun _ => True) (fun _ => True) (fun u => ¬ F_cell i 2 u)
        rw [finprob_prob_congr μ _ _ (fun x => show _ ↔ ((x 0).1.val % 9 = (D.rCell i).val ∧ True ∧ True ∧ ¬ F_cell i 2 (x 3)) by simp),
          hp, hcp0, finprob_prob_compl, htr 1, htr 2]
        change mod9Q D.s i * 1 * 1 * (1 - covAct i 2) = mod9Q D.s i * (1 - covAct i 2); ring
    have hterm_nn : ∀ i : Fin 5, 0 ≤ mod9Q D.s i * (1 - covAct i l) := fun i =>
      mul_nonneg (hq_nn i) (h1sub_nn i l)
    by_cases ha0 : a = 0
    · subst ha0; simp only [↓reduceIte]
      have hsub : ∀ x : HeadSpace4 P H S, (((3 ^ 0 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - r ∧
          ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ)) →
          ∃ i ∈ (Finset.univ : Finset (Fin 5)), (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ) := by
        intro x ⟨_, hnf⟩
        rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi, hnf i hi⟩
      refine le_trans (finprob_prob_le_sum_of_cover μ _ (Finset.univ : Finset (Fin 5))
        (fun i x => (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ)) hsub) ?_
      exact le_of_eq (Finset.sum_congr rfl fun i _ => hcell_val i)
    · by_cases ha1 : a = 1
      · subst ha1; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        by_cases hR : (3 : ℤ) ∣ (D.rR : ℤ) - r
        · refine le_trans ?_ (le_max_left _ _)
          have hsub : ∀ x : HeadSpace4 P H S, (((3 ^ 1 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - r ∧
              ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ)) →
              ∃ i ∈ ({0, 1, 2} : Finset (Fin 5)), (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ) := by
            intro x ⟨hd3, hnf⟩
            rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i, hi⟩
            have hbr := D.rCell_branch i
            have hiR : i.val < 3 := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hbr
              have : (3 : ℤ) ∣ (D.rB : ℤ) - r := by rw [pow_one] at hd3; omega
              have := D.rR_lt3; have := D.rB_lt3; have := D.rR_ne_rB; omega
            have hmem : i ∈ ({0, 1, 2} : Finset (Fin 5)) := by fin_cases i <;> simp_all
            exact ⟨i, hmem, hi, hnf i hi⟩
          refine le_trans (finprob_prob_le_sum_of_cover μ _ ({0, 1, 2} : Finset (Fin 5))
            (fun i x => (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ)) hsub) ?_
          simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
            Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
            Finset.sum_singleton, hcell_val]
          linarith
        · by_cases hB : (3 : ℤ) ∣ (D.rB : ℤ) - r
          · refine le_trans ?_ (le_max_right _ _)
            have hsub : ∀ x : HeadSpace4 P H S, (((3 ^ 1 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - r ∧
                ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ)) →
                ∃ i ∈ ({3, 4} : Finset (Fin 5)), (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ) := by
              intro x ⟨hd3, hnf⟩
              rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i, hi⟩
              have hbr := D.rCell_branch i
              have hiB : ¬ i.val < 3 := by
                intro hlt
                simp only [hlt, ↓reduceIte] at hbr
                apply hR; rw [pow_one] at hd3; omega
              have hmem : i ∈ ({3, 4} : Finset (Fin 5)) := by fin_cases i <;> simp_all
              exact ⟨i, hmem, hi, hnf i hi⟩
            refine le_trans (finprob_prob_le_sum_of_cover μ _ ({3, 4} : Finset (Fin 5))
              (fun i x => (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i l (x l.succ)) hsub) ?_
            simp only [Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
              Finset.sum_singleton, hcell_val]
            linarith
          · have hzero : μ.prob (fun x => ((3 ^ 1 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - r ∧
                ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ)) = 0 := by
              unfold FinProb.prob
              refine Finset.sum_eq_zero fun x hx => ?_
              exfalso; have hd3 := (Finset.mem_filter.mp hx).2.1
              rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i, hi⟩
              have hbr := D.rCell_branch i
              rw [pow_one] at hd3
              by_cases hlt : i.val < 3
              · simp only [hlt, ↓reduceIte] at hbr; apply hR; omega
              · simp only [hlt, ↓reduceIte] at hbr; apply hB; omega
            rw [hzero]
            exact le_trans (add_nonneg (hterm_nn 3) (hterm_nn 4)) (le_max_right _ _)
      · have ha2eq : a = 2 := by omega
        subst ha2eq; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        by_cases hex : ∃ i : Fin 5, (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - r
        · rcases hex with ⟨i0, hi0⟩
          refine le_trans ?_ (max5_ge (fun i => mod9Q D.s i * (1 - covAct i l)) i0)
          rw [← hcell_val i0]
          refine finprob_prob_mono μ _ _ fun x ⟨hd9, hnf⟩ => ?_
          have hmod : (x 0).1.val % 9 = (D.rCell i0).val := by
            have hlt := (D.rCell i0).isLt; norm_num at hd9; omega
          exact ⟨hmod, hnf i0 hmod⟩
        · have hzero : μ.prob (fun x => ((3 ^ 2 : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - r ∧
              ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ)) = 0 := by
            unfold FinProb.prob
            refine Finset.sum_eq_zero fun x hx => ?_
            exfalso; have hd9 := (Finset.mem_filter.mp hx).2.1
            rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i, hi⟩
            apply hex; refine ⟨i, ?_⟩; norm_num at hd9; omega
          rw [hzero]; exact le_trans (hterm_nn 0) (max5_ge _ 0)
  -- Helper: product factorization of `ActiveOnHead4 ∧ ¬ EvGrp1` for a row with omitted coord `l`:
  have hpair_group_le : ∀ (l : Fin 3) (S_grp : Finset Row),
      (∀ c ∈ S_grp, c ∈ S_mix ∧ c.2.factorization 3 ≤ 2 ∧
        c.2.factorization (P l.succ) = 0 ∧
        ∀ j : Fin 3, j ≠ l → 1 ≤ c.2.factorization (P j.succ)) →
      μ.prob (fun x => ∃ c ∈ S_grp, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x)
        ≤ (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase l, headBudget (P j.succ)) * discL l := by
    intro l S_grp hSgrp
    refine le_trans (finprob_prob_exists_le_sum μ S_grp _) ?_
    -- Split S_grp by (a, b_j1, b_j2) injectively!
    let j1 : Fin 3 := if l = 0 then 1 else 0
    let j2 : Fin 3 := if l = 2 then 1 else 2
    have hj_props : j1 ≠ l ∧ j2 ≠ l ∧ j1 ≠ j2 ∧
        (Finset.univ : Finset (Fin 3)).erase l = {j1, j2} := by
      fin_cases l <;> decide
    have hprod_eq : (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase l, headBudget (P j.succ))
        = headBudget (P j1.succ) * headBudget (P j2.succ) := by
      rw [hj_props.2.2.2, Finset.prod_pair hj_props.2.2.1]
    rw [hprod_eq]
    let φ : Row → ℕ × ℕ × ℕ := fun c =>
      (c.2.factorization 3, c.2.factorization (P j1.succ), c.2.factorization (P j2.succ))
    let dom := Finset.range 3 ×ˢ Finset.Icc 1 (H j1.succ) ×ˢ Finset.Icc 1 (H j2.succ)
    have hmem : ∀ c ∈ S_grp, φ c ∈ dom ∧
        c.2 = 3 ^ (φ c).1 * (P j1.succ) ^ (φ c).2.1 * (P j2.succ) ^ (φ c).2.2 := by
      intro c hc
      rcases hSgrp c hc with ⟨hcM, ha2, hl0, hpos⟩
      rcases Finset.mem_filter.mp hcM with ⟨hcS, hdvd, _⟩
      have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
      have hf := dvd_headMod4_factorization hP H hc0 hdvd
      have hpos1 := hpos j1 hj_props.1
      have hpos2 := hpos j2 hj_props.2.1
      have hle1 := hf.2 j1.succ
      have hle2 := hf.2 j2.succ
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only [φ]; omega),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpos1, hle1⟩, Finset.mem_Icc.mpr ⟨hpos2, hle2⟩⟩⟩, ?_⟩
      dsimp only [φ]
      fin_cases l
      · change c.2.factorization 5 = 0 at hl0
        change c.2 = 3 ^ c.2.factorization 3 * p₁ ^ c.2.factorization p₁ * p₂ ^ c.2.factorization p₂
        conv_lhs => rw [hf.1]
        rw [hl0, pow_zero, mul_one]
      · change c.2.factorization p₁ = 0 at hl0
        change c.2 = 3 ^ c.2.factorization 3 * 5 ^ c.2.factorization 5 * p₂ ^ c.2.factorization p₂
        conv_lhs => rw [hf.1]
        rw [hl0, pow_zero, mul_one]
      · change c.2.factorization p₂ = 0 at hl0
        change c.2 = 3 ^ c.2.factorization 3 * 5 ^ c.2.factorization 5 * p₁ ^ c.2.factorization p₁
        conv_lhs => rw [hf.1]
        rw [hl0, pow_zero, mul_one]
    have hinj : Set.InjOn φ S_grp := by
      intro c1 hc1 c2 hc2 heq
      by_contra hne
      have hs1 := (Finset.mem_filter.mp (hSgrp c1 hc1).1).1
      have hs2 := (Finset.mem_filter.mp (hSgrp c2 hc2).1).1
      exact hS.2 c1 hs1 c2 hs2 hne (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
    let w3 (a : ℕ) : ℚ :=
      if a = 0 then ∑ i : Fin 5, mod9Q D.s i * (1 - covAct i l)
      else if a = 1 then
        max (mod9Q D.s 0 * (1 - covAct 0 l) + mod9Q D.s 1 * (1 - covAct 1 l) + mod9Q D.s 2 * (1 - covAct 2 l))
            (mod9Q D.s 3 * (1 - covAct 3 l) + mod9Q D.s 4 * (1 - covAct 4 l))
      else max5 (fun i => mod9Q D.s i * (1 - covAct i l))
    let tval (t : ℕ × ℕ × ℕ) : ℚ :=
      w3 t.1 * (headCap (P j1.succ) / (P j1.succ : ℚ) ^ t.2.1)
        * (headCap (P j2.succ) / (P j2.succ : ℚ) ^ t.2.2)
    have hw3_nn : ∀ a, 0 ≤ w3 a := fun a => by
      dsimp only [w3]; split_ifs
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hq_nn i) (h1sub_nn i l)
      · exact le_trans (add_nonneg (mul_nonneg (hq_nn 3) (h1sub_nn 3 l)) (mul_nonneg (hq_nn 4) (h1sub_nn 4 l))) (le_max_right _ _)
      · exact le_trans (mul_nonneg (hq_nn 0) (h1sub_nn 0 l)) (max5_ge _ 0)
    have hPj_ge5 : ∀ j : Fin 3, 5 ≤ P j.succ := fun j => by
      have := hP.2.2.1; have := hP.2.2.2.1; fin_cases j <;> simp [P, headTuple4] <;> omega
    have htval_nn : ∀ t, 0 ≤ tval t := fun t =>
      mul_nonneg (mul_nonneg (hw3_nn t.1) (div_nonneg (le_of_lt (headCap_gt_zero _ (hPj_ge5 j1))) (by positivity)))
        (div_nonneg (le_of_lt (headCap_gt_zero _ (hPj_ge5 j2))) (by positivity))
    -- Bound each single row `c ∈ S_grp` by `tval (φ c)` using independence of `(x 0, x l.succ)` from `(x j1.succ, x j2.succ)`:
    have hrow_le : ∀ c ∈ S_grp,
        μ.prob (fun x => ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x) ≤ tval (φ c) := by
      intro c hc
      rcases hSgrp c hc with ⟨hcM, ha2, _, hpos⟩
      have hcS := (Finset.mem_filter.mp hcM).1
      -- Key: `(ActiveOnHead4 c ∧ ¬ EvGrp1)` implies `(x 0, x l.succ)` satisfies `3^a ∣ x 0 - c.1 ∧ ∀ i, cell i → ¬ F_cell i l (x l.succ)`
      -- AND `x j1.succ` matches `P j1.succ ^ b1` AND `x j2.succ` matches `P j2.succ ^ b2`!
      have hsub_ev : ∀ x : HeadSpace4 P H S, (ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x) →
          ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
            ∧ (∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
            ∧ (((P j1.succ) ^ (c.2.factorization (P j1.succ)) : ℕ) : ℤ) ∣ ((x j1.succ).1.val : ℤ) - c.1
            ∧ (((P j2.succ) ^ (c.2.factorization (P j2.succ)) : ℕ) : ℤ) ∣ ((x j2.succ).1.val : ℤ) - c.1 := by
        intro x ⟨hact, hne1⟩
        refine ⟨hact 0, fun i hi hF => hne1 ⟨i, hi, ?_⟩, hact j1.succ, hact j2.succ⟩
        fin_cases l
        · exact Or.inl hF
        · exact Or.inr (Or.inl hF)
        · exact Or.inr (Or.inr hF)
      refine le_trans (finprob_prob_mono μ _ _ hsub_ev) ?_
      -- Factor out the 2 independent coordinates `j1.succ`, `j2.succ` via Fubini!
      have hfac_p :
          μ.prob (fun x => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
            ∧ (∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
            ∧ (((P j1.succ) ^ (c.2.factorization (P j1.succ)) : ℕ) : ℤ) ∣ ((x j1.succ).1.val : ℤ) - c.1
            ∧ (((P j2.succ) ^ (c.2.factorization (P j2.succ)) : ℕ) : ℤ) ∣ ((x j2.succ).1.val : ℤ) - c.1)
          = μ.prob (fun x => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
              ∧ ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
            * (primeSurvProb (P j1.succ) (H j1.succ) S (hne j1.succ)).prob
                (fun u => (((P j1.succ) ^ (c.2.factorization (P j1.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
            * (primeSurvProb (P j2.succ) (H j2.succ) S (hne j2.succ)).prob
                (fun u => (((P j2.succ) ^ (c.2.factorization (P j2.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
        -- Decompose `μ.prob` by summing over the 5 cells `i : Fin 5` of `x 0`!
        have hcell_decomp : ∀ (Q1 : {u : Fin ((P j1.succ) ^ (H j1.succ)) // u ∈ PrimeSurv (P j1.succ) (H j1.succ) S} → Prop)
            [DecidablePred Q1]
            (Q2 : {u : Fin ((P j2.succ) ^ (H j2.succ)) // u ∈ PrimeSurv (P j2.succ) (H j2.succ) S} → Prop)
            [DecidablePred Q2],
            μ.prob (fun x => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
              ∧ (∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
              ∧ Q1 (x j1.succ) ∧ Q2 (x j2.succ))
            = ∑ i : Fin 5,
                (primeSurvProb 3 (H 0) S (hne 0)).prob
                  (fun u => u.1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
                * (primeSurvProb (P l.succ) (H l.succ) S (hne l.succ)).prob (fun u => ¬ F_cell i l u)
                * (primeSurvProb (P j1.succ) (H j1.succ) S (hne j1.succ)).prob Q1
                * (primeSurvProb (P j2.succ) (H j2.succ) S (hne j2.succ)).prob Q2 := by
          intro Q1 _ Q2 _
          have hpart : ∀ x : HeadSpace4 P H S,
              (((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
                ∧ (∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
                ∧ Q1 (x j1.succ) ∧ Q2 (x j2.succ))
              ↔ ∃ i : Fin 5,
                  ((x 0).1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1)
                  ∧ ¬ F_cell i l (x l.succ) ∧ Q1 (x j1.succ) ∧ Q2 (x j2.succ) := by
            intro x; constructor
            · intro ⟨h3, hnf, hq1, hq2⟩
              rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i, hi⟩
              exact ⟨i, ⟨hi, h3⟩, hnf i hi, hq1, hq2⟩
            · rintro ⟨i, ⟨hi, h3⟩, hnf, hq1, hq2⟩
              refine ⟨h3, fun i' hi' => ?_, hq1, hq2⟩
              have heq : i' = i := D.rCell_inj (Fin.ext (hi'.symm.trans hi))
              rwa [heq]
          rw [finprob_prob_congr μ _ _ hpart]
          unfold FinProb.prob
          have heq : Finset.univ.filter (fun x : HeadSpace4 P H S => ∃ i : Fin 5,
              ((x 0).1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1)
              ∧ ¬ F_cell i l (x l.succ) ∧ Q1 (x j1.succ) ∧ Q2 (x j2.succ))
              = Finset.univ.biUnion (fun i : Fin 5 => Finset.univ.filter (fun x : HeadSpace4 P H S =>
                  ((x 0).1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1)
                  ∧ ¬ F_cell i l (x l.succ) ∧ Q1 (x j1.succ) ∧ Q2 (x j2.succ))) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)))
              (fun i : Fin 5 => Finset.univ.filter (fun x : HeadSpace4 P H S =>
                ((x 0).1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1)
                ∧ ¬ F_cell i l (x l.succ) ∧ Q1 (x j1.succ) ∧ Q2 (x j2.succ))) := by
            intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro x hxa hxb
            exact hcell_ne a b hab ((Finset.mem_filter.mp hxa).2.1.1.symm.trans (Finset.mem_filter.mp hxb).2.1.1)
          rw [heq, Finset.sum_biUnion hd]
          refine Finset.sum_congr rfl fun i _ => ?_
          change μ.prob _ = _
          exact (finprob_prob_congr μ _ _ (fun _ => Iff.rfl)).trans
            (crtFibreMeasure4_prob_prod_l P H S hne l
              (fun u => u.1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
              (fun u => ¬ F_cell i l u) Q1 Q2)
        have htr1 : (primeSurvProb (P j1.succ) (H j1.succ) S (hne j1.succ)).prob (fun _ => True) = 1 := by
          unfold FinProb.prob; rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
          exact (primeSurvProb _ _ _ _).sum_one
        have htr2 : (primeSurvProb (P j2.succ) (H j2.succ) S (hne j2.succ)).prob (fun _ => True) = 1 := by
          unfold FinProb.prob; rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
          exact (primeSurvProb _ _ _ _).sum_one
        have hbase := hcell_decomp (fun _ => True) (fun _ => True)
        simp only [htr1, htr2, mul_one] at hbase
        have hbase' : μ.prob (fun x => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
            ∧ ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
            = ∑ i : Fin 5,
                (primeSurvProb 3 (H 0) S (hne 0)).prob
                  (fun u => u.1.val % 9 = (D.rCell i).val ∧ ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
                * (primeSurvProb (P l.succ) (H l.succ) S (hne l.succ)).prob (fun u => ¬ F_cell i l u) := by
          rw [← hbase]; refine finprob_prob_congr μ _ _ fun x => by simp
        have hnum := hcell_decomp
          (fun u => (((P j1.succ) ^ (c.2.factorization (P j1.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
          (fun u => (((P j2.succ) ^ (c.2.factorization (P j2.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        rw [hnum, hbase', Finset.sum_mul, Finset.sum_mul]
      rw [hfac_p]
      have h0 := hdisc_a l (c.2.factorization 3) c.1 ha2
      have h1 := primeSurvProb_cylinder_cap_le S hS (P j1.succ) (H j1.succ)
        (headTuple4_prime hP j1.succ).1 (headTuple4_prime hP j1.succ).2 (hne j1.succ)
        (c.2.factorization (P j1.succ)) (hpos j1 hj_props.1) (hH.2.2.2.2 c hcS j1.succ) c.1
      have h2 := primeSurvProb_cylinder_cap_le S hS (P j2.succ) (H j2.succ)
        (headTuple4_prime hP j2.succ).1 (headTuple4_prime hP j2.succ).2 (hne j2.succ)
        (c.2.factorization (P j2.succ)) (hpos j2 hj_props.2.1) (hH.2.2.2.2 c hcS j2.succ) c.1
      have hn0 := finprob_prob_nonneg μ (fun x => ((3 ^ (c.2.factorization 3) : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1
        ∧ ∀ i : Fin 5, (x 0).1.val % 9 = (D.rCell i).val → ¬ F_cell i l (x l.succ))
      have hn1 := finprob_prob_nonneg (primeSurvProb (P j1.succ) (H j1.succ) S (hne j1.succ))
        (fun u => (((P j1.succ) ^ (c.2.factorization (P j1.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
      have hn2 := finprob_prob_nonneg (primeSurvProb (P j2.succ) (H j2.succ) S (hne j2.succ))
        (fun u => (((P j2.succ) ^ (c.2.factorization (P j2.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
      exact mul_le_mul (mul_le_mul h0 h1 hn1 (le_trans hn0 h0)) h2 hn2
        (mul_nonneg (le_trans hn0 h0) (le_trans hn1 h1))
    calc ∑ c ∈ S_grp, μ.prob (fun x => ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x)
        ≤ ∑ c ∈ S_grp, tval (φ c) := Finset.sum_le_sum hrow_le
      _ = ∑ t ∈ S_grp.image φ, tval t := (Finset.sum_image (f := tval) (g := φ) hinj).symm
      _ ≤ ∑ t ∈ dom, tval t := Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => by rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
            (fun t _ _ => htval_nn t)
      _ = (∑ a ∈ Finset.range 3, w3 a)
            * (∑ b1 ∈ Finset.Icc 1 (H j1.succ), headCap (P j1.succ) / (P j1.succ : ℚ) ^ b1)
            * (∑ b2 ∈ Finset.Icc 1 (H j2.succ), headCap (P j2.succ) / (P j2.succ : ℚ) ^ b2) := by
          simp only [dom, Finset.sum_product, tval]
          exact (sum3_factor (Finset.range 3) (Finset.Icc 1 (H j1.succ)) (Finset.Icc 1 (H j2.succ))
            w3 (fun b1 => headCap (P j1.succ) / (P j1.succ : ℚ) ^ b1)
            (fun b2 => headCap (P j2.succ) / (P j2.succ : ℚ) ^ b2)).symm
      _ ≤ discL l * headBudget (P j1.succ) * headBudget (P j2.succ) := by
          have h3eq : ∑ a ∈ Finset.range 3, w3 a = discL l := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w3, discL]
            norm_num
          rw [h3eq]
          have hb1 := headBudget_geom_le (P j1.succ) (H j1.succ) (hPj_ge5 j1)
          have hb2 := headBudget_geom_le (P j2.succ) (H j2.succ) (hPj_ge5 j2)
          have hd_nn : 0 ≤ discL l := by rw [← h3eq]; exact Finset.sum_nonneg fun a _ => hw3_nn a
          have hs1_nn : 0 ≤ ∑ b1 ∈ Finset.Icc 1 (H j1.succ), headCap (P j1.succ) / (P j1.succ : ℚ) ^ b1 :=
            Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero _ (hPj_ge5 j1))) (by positivity)
          have hs2_nn : 0 ≤ ∑ b2 ∈ Finset.Icc 1 (H j2.succ), headCap (P j2.succ) / (P j2.succ : ℚ) ^ b2 :=
            Finset.sum_nonneg fun _ _ => div_nonneg (le_of_lt (headCap_gt_zero _ (hPj_ge5 j2))) (by positivity)
          exact mul_le_mul (mul_le_mul le_rfl hb1 hs1_nn hd_nn) hb2 hs2_nn
            (mul_nonneg hd_nn (le_trans hs1_nn hb1))
      _ = headBudget (P j1.succ) * headBudget (P j2.succ) * discL l := by ring
  exact hpair_group_le l S_grp hSgrp

private lemma case2_hit_hMain_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne) :
    (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).prob (hitHeadMixed4 (headTuple4 p₁ p₂) H S)
      ≤ cellV12PlusDisc p₁ p₂ (mod9Q D.s) (case2CovAct D) + cell45LHBase (tailPair p₁ p₂) D.s := by
  let P := headTuple4 p₁ p₂
  let P_tail := tailPair p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  let brRes := case2BrRes D
  let a2Event (p h : ℕ) (r0 : Fin 9) := case2A2Event p h S r0
  let F_cell := case2FCell D
  let covAct := case2CovAct D
  let EvGrp1 := case2EvGrp1 D
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  have hcell_prob := case2_cell_prob D
  have hGrp1_eq : μ.prob EvGrp1 =
      ∑ i : Fin 5, mod9Q D.s i * (1 - (1 - covAct i 0) * (1 - covAct i 1) * (1 - covAct i 2)) := by
    have hpart : ∀ i : Fin 5,
        μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val ∧ (F_cell i 0 (x 1) ∨ F_cell i 1 (x 2) ∨ F_cell i 2 (x 3)))
        = mod9Q D.s i * (1 - (1 - covAct i 0) * (1 - covAct i 1) * (1 - covAct i 2)) := by
      intro i
      have hsub : μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val)
          = μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val ∧ (F_cell i 0 (x 1) ∨ F_cell i 1 (x 2) ∨ F_cell i 2 (x 3)))
            + μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i 0 (x 1) ∧ ¬ F_cell i 1 (x 2) ∧ ¬ F_cell i 2 (x 3)) := by
        rw [← finprob_prob_disj_union μ _ _ (by
          rintro x ⟨⟨_, h1 | h2 | h3⟩, _, hn1, hn2, hn3⟩
          · exact hn1 h1
          · exact hn2 h2
          · exact hn3 h3)]
        refine finprob_prob_congr μ _ _ fun x => ?_
        constructor
        · intro hc
          by_cases h1 : F_cell i 0 (x 1)
          · exact Or.inl ⟨hc, Or.inl h1⟩
          · by_cases h2 : F_cell i 1 (x 2)
            · exact Or.inl ⟨hc, Or.inr (Or.inl h2)⟩
            · by_cases h3 : F_cell i 2 (x 3)
              · exact Or.inl ⟨hc, Or.inr (Or.inr h3)⟩
              · exact Or.inr ⟨hc, h1, h2, h3⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have hcell_prob_P0 : (primeSurvProb (P 0) (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i).val) = mod9Q D.s i :=
        hcell_prob i
      have htot_i : μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val) = mod9Q D.s i := by
        have h := crtFibreMeasure4_prob_prod4 P H S hne
          (fun u => u.1.val % 9 = (D.rCell i).val) (fun _ => True) (fun _ => True) (fun _ => True)
        have htr : ∀ j : Fin 4, (primeSurvProb (P j) (H j) S (hne j)).prob (fun _ => True) = 1 := fun j => by
          unfold FinProb.prob; rw [Finset.filter_true_of_mem (fun _ _ => trivial)]
          exact (primeSurvProb (P j) (H j) S (hne j)).sum_one
        rw [finprob_prob_congr μ _ _ (fun x => show ((x 0).1.val % 9 = (D.rCell i).val) ↔
          ((x 0).1.val % 9 = (D.rCell i).val ∧ True ∧ True ∧ True) by simp), h, htr 1, htr 2, htr 3,
          mul_one, mul_one, mul_one]
        exact hcell_prob_P0
      have hcomp_i : μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val ∧ ¬ F_cell i 0 (x 1) ∧ ¬ F_cell i 1 (x 2) ∧ ¬ F_cell i 2 (x 3))
          = mod9Q D.s i * (1 - covAct i 0) * (1 - covAct i 1) * (1 - covAct i 2) := by
        rw [crtFibreMeasure4_prob_prod4 P H S hne
          (fun u => u.1.val % 9 = (D.rCell i).val) (fun u => ¬ F_cell i 0 u)
          (fun u => ¬ F_cell i 1 u) (fun u => ¬ F_cell i 2 u)]
        simp only [hcell_prob_P0, finprob_prob_compl]
        rfl
      linarith
    have hsum_disj : μ.prob EvGrp1 = ∑ i : Fin 5,
        μ.prob (fun x => (x 0).1.val % 9 = (D.rCell i).val ∧ (F_cell i 0 (x 1) ∨ F_cell i 1 (x 2) ∨ F_cell i 2 (x 3))) := by
      unfold FinProb.prob
      have heq : Finset.univ.filter EvGrp1 =
          Finset.univ.biUnion (fun i : Fin 5 => Finset.univ.filter (fun x : HeadSpace4 P H S =>
            (x 0).1.val % 9 = (D.rCell i).val ∧ (F_cell i 0 (x 1) ∨ F_cell i 1 (x 2) ∨ F_cell i 2 (x 3)))) := by
        ext x; simp only [EvGrp1, case2EvGrp1, F_cell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)))
          (fun i : Fin 5 => Finset.univ.filter (fun x : HeadSpace4 P H S =>
            (x 0).1.val % 9 = (D.rCell i).val ∧ (F_cell i 0 (x 1) ∨ F_cell i 1 (x 2) ∨ F_cell i 2 (x 3)))) := by
        intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro x hxa hxb
        exact hcell_ne a b hab ((Finset.mem_filter.mp hxa).2.1.symm.trans (Finset.mem_filter.mp hxb).2.1)
      rw [heq, Finset.sum_biUnion hd]
    rw [hsum_disj]; exact Finset.sum_congr rfl fun i _ => hpart i

  have hsplit : μ.prob (hitHeadMixed4 P H S) ≤ μ.prob EvGrp1 + μ.prob (fun x => hitHeadMixed4 P H S x ∧ ¬ EvGrp1 x) := by
    have := finprob_prob_union_le μ EvGrp1 (fun x => hitHeadMixed4 P H S x ∧ ¬ EvGrp1 x)
    refine le_trans (finprob_prob_mono μ _ _ fun x hx => by tauto) this
  set S_mix := S.filter (fun c => c.2 ∣ headMod4 P H ∧ ∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i))
  let S_II0 := S_mix.filter (fun c => c.2.factorization 3 ≤ 2 ∧ c.2.factorization 5 = 0 ∧
    1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂)
  let S_II1 := S_mix.filter (fun c => c.2.factorization 3 ≤ 2 ∧ 1 ≤ c.2.factorization 5 ∧
    c.2.factorization p₁ = 0 ∧ 1 ≤ c.2.factorization p₂)
  let S_II2 := S_mix.filter (fun c => c.2.factorization 3 ≤ 2 ∧ 1 ≤ c.2.factorization 5 ∧
    1 ≤ c.2.factorization p₁ ∧ c.2.factorization p₂ = 0)
  let S_III := S_mix.filter (fun c => 3 ≤ c.2.factorization 3 ∧
    ¬ (1 ≤ c.2.factorization 5 ∧ 1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂))
  let S_IV := S_mix.filter (fun c =>
    1 ≤ c.2.factorization 5 ∧ 1 ≤ c.2.factorization p₁ ∧ 1 ≤ c.2.factorization p₂)
  have hcover_rest : ∀ x, hitHeadMixed4 P H S x → ¬ EvGrp1 x →
      (∃ c ∈ S_II0, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x) ∨
      (∃ c ∈ S_II1, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x) ∨
      (∃ c ∈ S_II2, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x) ∨
      (∃ c ∈ S_III, ActiveOnHead4 P H S x c) ∨
      (∃ c ∈ S_IV, ActiveOnHead4 P H S x c) := by
    intro x hx hnot1
    rcases hx with ⟨c, hcS, hdvd, hnp, hact⟩
    have hcM : c ∈ S_mix := Finset.mem_filter.mpr ⟨hcS, hdvd, hnp⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hf := dvd_headMod4_factorization hP H hc0 hdvd
    set a := c.2.factorization 3
    set b5 := c.2.factorization 5
    set b1 := c.2.factorization p₁
    set b2 := c.2.factorization p₂
    have hnot_only3 : ¬ (b5 = 0 ∧ b1 = 0 ∧ b2 = 0) := by
      rintro ⟨h5, h1', h2'⟩; apply hnp 0
      have hle : a ≤ H 0 := hf.2 0
      change c.2 ∣ 3 ^ H 0
      rw [hf.1, h5, h1', h2']; simp [Nat.pow_dvd_pow 3 hle]
    have hnot_only5 : ¬ (a = 0 ∧ b1 = 0 ∧ b2 = 0) := by
      rintro ⟨h3, h1', h2'⟩; apply hnp 1
      have hle : b5 ≤ H 1 := hf.2 1
      change c.2 ∣ 5 ^ H 1
      rw [hf.1, h3, h1', h2']; simp [Nat.pow_dvd_pow 5 hle]
    have hnot_only1 : ¬ (a = 0 ∧ b5 = 0 ∧ b2 = 0) := by
      rintro ⟨h3, h5, h2'⟩; apply hnp 2
      have hle : b1 ≤ H 2 := hf.2 2
      change c.2 ∣ p₁ ^ H 2
      rw [hf.1, h3, h5, h2']; simp [Nat.pow_dvd_pow p₁ hle]
    have hnot_only2 : ¬ (a = 0 ∧ b5 = 0 ∧ b1 = 0) := by
      rintro ⟨h3, h5, h1'⟩; apply hnp 3
      have hle : b2 ≤ H 3 := hf.2 3
      change c.2 ∣ p₂ ^ H 3
      rw [hf.1, h3, h5, h1']; simp [Nat.pow_dvd_pow p₂ hle]
    by_cases hall : 1 ≤ b5 ∧ 1 ≤ b1 ∧ 1 ≤ b2
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, Finset.mem_filter.mpr ⟨hcM, hall⟩, hact⟩)))
    · by_cases ha3 : 3 ≤ a
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, Finset.mem_filter.mpr ⟨hcM, ha3, hall⟩, hact⟩)))
      · have ha2 : a ≤ 2 := by omega
        by_cases h0 : b5 = 0 ∧ 1 ≤ b1 ∧ 1 ≤ b2
        · exact Or.inl ⟨c, Finset.mem_filter.mpr ⟨hcM, ha2, h0⟩, hact, hnot1⟩
        · by_cases h1' : 1 ≤ b5 ∧ b1 = 0 ∧ 1 ≤ b2
          · exact Or.inr (Or.inl ⟨c, Finset.mem_filter.mpr ⟨hcM, ha2, h1'⟩, hact, hnot1⟩)
          · by_cases h2' : 1 ≤ b5 ∧ 1 ≤ b1 ∧ b2 = 0
            · exact Or.inr (Or.inr (Or.inl ⟨c, Finset.mem_filter.mpr ⟨hcM, ha2, h2'⟩, hact, hnot1⟩))
            · -- Remaining case: a ∈ {1, 2} and EXACTLY ONE of b5, b1, b2 is ≥ 1 -> contradicts ¬ EvGrp1 x!
              exfalso; apply hnot1
              rcases D.rCell_exhaust (x 0).1 (x 0).2 with ⟨i0, hi0⟩
              refine ⟨i0, hi0, ?_⟩
              have ha12 : a = 1 ∨ a = 2 := by omega
              have hsingle : (1 ≤ b5 ∧ b1 = 0 ∧ b2 = 0) ∨ (b5 = 0 ∧ 1 ≤ b1 ∧ b2 = 0) ∨ (b5 = 0 ∧ b1 = 0 ∧ 1 ≤ b2) := by
                omega
              have hact0 : ((3 ^ a : ℕ) : ℤ) ∣ ((x 0).1.val : ℤ) - c.1 := hact 0
              have hbr0 : (D.rCell i0).val % 3 = brRes i0 := D.rCell_branch i0
              have hmod3_div : a = 1 → (3 : ℤ) ∣ (brRes i0 : ℤ) - c.1 := by
                intro ha1; rw [ha1, pow_one] at hact0
                have hbr_lt : brRes i0 < 3 := by
                  dsimp only [brRes, case2BrRes]; split_ifs; exact D.rR_lt3; exact D.rB_lt3
                have hd : (3 : ℤ) ∣ (((x 0).1.val : ℤ) - c.1) - (((x 0).1.val : ℤ) - (brRes i0 : ℤ)) :=
                  dvd_sub hact0 ⟨((x 0).1.val / 3 : ℕ), by omega⟩
                simpa using hd
              have hmod9_div : a = 2 → (9 : ℤ) ∣ ((D.rCell i0).val : ℤ) - c.1 := by
                intro ha2'; rw [ha2'] at hact0; norm_num at hact0
                have hd : (9 : ℤ) ∣ (((x 0).1.val : ℤ) - c.1) - (((x 0).1.val : ℤ) - ((D.rCell i0).val : ℤ)) :=
                  dvd_sub hact0 ⟨((x 0).1.val / 9 : ℕ), by have := (D.rCell i0).isLt; omega⟩
                simpa using hd
              rcases hsingle with ⟨hb5, hb1, hb2⟩ | ⟨hb5, hb1, hb2⟩ | ⟨hb5, hb1, hb2⟩
              · left
                have hact1 : ((5 ^ b5 : ℕ) : ℤ) ∣ ((x 1).1.val : ℤ) - c.1 := hact 1
                have hle1 : b5 ≤ H 1 := hf.2 1
                rcases ha12 with ha1 | ha2'
                · left; refine ⟨c, hcS, ?_, ?_, ?_, hmod3_div ha1, hact1⟩
                  · change c.2 ∣ 3 * 5 ^ H 1
                    rw [hf.1, ha1, hb1, hb2]; simp only [pow_one, pow_zero, mul_one]
                    exact mul_dvd_mul_left 3 (Nat.pow_dvd_pow 5 hle1)
                  · rw [hf.1, ha1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simp) _) _) _
                  · rw [hf.1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _
                · right; refine ⟨c, hcS, ?_, ?_, ?_, hmod9_div ha2', hact1⟩
                  · change c.2 ∣ 9 * 5 ^ H 1
                    rw [hf.1, ha2', hb1, hb2]; simp only [pow_zero, mul_one]
                    exact mul_dvd_mul_left 9 (Nat.pow_dvd_pow 5 hle1)
                  · rw [hf.1, ha2']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) _
                  · rw [hf.1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _) _) _
              · right; left
                have hact2 : ((p₁ ^ b1 : ℕ) : ℤ) ∣ ((x 2).1.val : ℤ) - c.1 := hact 2
                have hle2 : b1 ≤ H 2 := hf.2 2
                rcases ha12 with ha1 | ha2'
                · left; refine ⟨c, hcS, ?_, ?_, ?_, hmod3_div ha1, hact2⟩
                  · change c.2 ∣ 3 * p₁ ^ H 2
                    rw [hf.1, ha1, hb5, hb2]; simp only [pow_one, pow_zero, mul_one]
                    exact mul_dvd_mul_left 3 (Nat.pow_dvd_pow p₁ hle2)
                  · rw [hf.1, ha1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simp) _) _) _
                  · rw [hf.1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p₁ (by omega)) _) _
                · right; refine ⟨c, hcS, ?_, ?_, ?_, hmod9_div ha2', hact2⟩
                  · change c.2 ∣ 9 * p₁ ^ H 2
                    rw [hf.1, ha2', hb5, hb2]; simp only [pow_zero, mul_one]
                    exact mul_dvd_mul_left 9 (Nat.pow_dvd_pow p₁ hle2)
                  · rw [hf.1, ha2']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) _
                  · rw [hf.1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p₁ (by omega)) _) _
              · right; right
                have hact3 : ((p₂ ^ b2 : ℕ) : ℤ) ∣ ((x 3).1.val : ℤ) - c.1 := hact 3
                have hle3 : b2 ≤ H 3 := hf.2 3
                rcases ha12 with ha1 | ha2'
                · left; refine ⟨c, hcS, ?_, ?_, ?_, hmod3_div ha1, hact3⟩
                  · change c.2 ∣ 3 * p₂ ^ H 3
                    rw [hf.1, ha1, hb5, hb1]; simp only [pow_one, pow_zero, mul_one]
                    exact mul_dvd_mul_left 3 (Nat.pow_dvd_pow p₂ hle3)
                  · rw [hf.1, ha1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simp) _) _) _
                  · rw [hf.1]; exact dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _
                · right; refine ⟨c, hcS, ?_, ?_, ?_, hmod9_div ha2', hact3⟩
                  · change c.2 ∣ 9 * p₂ ^ H 3
                    rw [hf.1, ha2', hb5, hb1]; simp only [pow_zero, mul_one]
                    exact mul_dvd_mul_left 9 (Nat.pow_dvd_pow p₂ hle3)
                  · rw [hf.1, ha2']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _) _
                  · rw [hf.1]; exact dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _
  let discL (l : Fin 3) : ℚ :=
    (∑ i : Fin 5, mod9Q D.s i * (1 - covAct i l))
      + max (mod9Q D.s 0 * (1 - covAct 0 l) + mod9Q D.s 1 * (1 - covAct 1 l) + mod9Q D.s 2 * (1 - covAct 2 l))
            (mod9Q D.s 3 * (1 - covAct 3 l) + mod9Q D.s 4 * (1 - covAct 4 l))
      + max5 (fun i => mod9Q D.s i * (1 - covAct i l))
  have hpair_group_le := case2_hit_pair_group_le S p₁ p₂ H hS hP hH hne D
  have hGrpIII_le := case2_hit_GrpIII_le S p₁ p₂ H hS hP hH hne D
  have hGrpIV_le := case2_hit_GrpIV_le S p₁ p₂ H hS hP hH hne D
  -- Combine all 5 pieces of `hitHeadMixed4 ∧ ¬ EvGrp1`:
  have hrest_le : μ.prob (fun x => hitHeadMixed4 P H S x ∧ ¬ EvGrp1 x)
      ≤ μ.prob (fun x => ∃ c ∈ S_II0, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x)
        + μ.prob (fun x => ∃ c ∈ S_II1, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x)
        + μ.prob (fun x => ∃ c ∈ S_II2, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x)
        + μ.prob (fun x => ∃ c ∈ S_III, ActiveOnHead4 P H S x c)
        + μ.prob (fun x => ∃ c ∈ S_IV, ActiveOnHead4 P H S x c) := by
    let Q0 (x : HeadSpace4 P H S) : Prop := ∃ c ∈ S_II0, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x
    let Q1 (x : HeadSpace4 P H S) : Prop := ∃ c ∈ S_II1, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x
    let Q2 (x : HeadSpace4 P H S) : Prop := ∃ c ∈ S_II2, ActiveOnHead4 P H S x c ∧ ¬ EvGrp1 x
    let Q3 (x : HeadSpace4 P H S) : Prop := ∃ c ∈ S_III, ActiveOnHead4 P H S x c
    let Q4 (x : HeadSpace4 P H S) : Prop := ∃ c ∈ S_IV, ActiveOnHead4 P H S x c
    have h1 := finprob_prob_mono μ (fun x => hitHeadMixed4 P H S x ∧ ¬ EvGrp1 x)
      (fun x => Q0 x ∨ Q1 x ∨ Q2 x ∨ Q3 x ∨ Q4 x) (fun x ⟨hx, hne1⟩ => hcover_rest x hx hne1)
    have h2 := finprob_prob_union_le μ Q0 (fun x => Q1 x ∨ Q2 x ∨ Q3 x ∨ Q4 x)
    have h3 := finprob_prob_union_le μ Q1 (fun x => Q2 x ∨ Q3 x ∨ Q4 x)
    have h4 := finprob_prob_union_le μ Q2 (fun x => Q3 x ∨ Q4 x)
    have h5 := finprob_prob_union_le μ Q3 Q4
    linarith
  have hII0 := hpair_group_le 0 S_II0 (fun c hc => by
    rcases Finset.mem_filter.mp hc with ⟨hcM, ha2, h5, h1', h2'⟩
    refine ⟨hcM, ha2, h5, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1'
    · exact h2')
  have hII1 := hpair_group_le 1 S_II1 (fun c hc => by
    rcases Finset.mem_filter.mp hc with ⟨hcM, ha2, h5, h1', h2'⟩
    refine ⟨hcM, ha2, h1', fun j hj => ?_⟩
    fin_cases j
    · exact h5
    · exact absurd rfl hj
    · exact h2')
  have hII2 := hpair_group_le 2 S_II2 (fun c hc => by
    rcases Finset.mem_filter.mp hc with ⟨hcM, ha2, h5, h1', h2'⟩
    refine ⟨hcM, ha2, h2', fun j hj => ?_⟩
    fin_cases j
    · exact h5
    · exact h1'
    · exact absurd rfl hj)
  have hp0 : (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, headBudget (P j.succ)) = headBudget p₁ * headBudget p₂ := by
    have : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [this, Finset.prod_pair (by decide)]; rfl
  have hp1 : (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase 1, headBudget (P j.succ)) = (1 / 3 : ℚ) * headBudget p₂ := by
    have : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [this, Finset.prod_pair (by decide)]; simp [P, headTuple4, headBudget]; norm_num
  have hp2 : (∏ j ∈ (Finset.univ : Finset (Fin 3)).erase 2, headBudget (P j.succ)) = (1 / 3 : ℚ) * headBudget p₁ := by
    have : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [this, Finset.prod_pair (by decide)]; simp [P, headTuple4, headBudget]; norm_num
  dsimp only [P] at hp0 hp1 hp2
  dsimp only at hII0 hII1 hII2
  rw [hp0] at hII0; rw [hp1] at hII1; rw [hp2] at hII2
  unfold cellV12PlusDisc cell45LHBase
  dsimp only [P_tail, tailPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, discL] at hII0 hII1 hII2 ⊢
  linarith

private lemma case2_hitHeadMixed4_le_bounds (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne) :
    let P := headTuple4 p₁ p₂
    let P_tail := tailPair p₁ p₂
    let μ := crtFibreMeasure4 P H S hne
    μ.prob (hitHeadMixed4 P H S) ≤ v4LBLHUnsplit P_tail D.s D.v5R D.v5B D.vR12 D.vB12 ∧
    ((∀ c ∈ S, c.2 = 45 → ∀ i : Fin 3, ¬ ((9 : ℤ) ∣ ((D.rCell ⟨i.val, by omega⟩).val : ℤ) - c.1)) →
      μ.prob (hitHeadMixed4 P H S) ≤ cell45LHSubA P_tail D.s D.v5R D.v5B D.vR12 D.vB12) ∧
    ((∃ c ∈ S, c.2 = 45 ∧ (9 : ℤ) ∣ ((D.rCell 0).val : ℤ) - c.1) →
      μ.prob (hitHeadMixed4 P H S) ≤ cell45LHSubB P_tail D.s D.v5R D.v5B D.w0 D.vR12 D.vB12) := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let P_tail := tailPair p₁ p₂
  let brRes := case2BrRes D
  let a2Event (p h : ℕ) (r0 : Fin 9) := case2A2Event p h S r0
  let F_cell := case2FCell D
  let covAct := case2CovAct D
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val := fun i j hij h =>
    hij (D.rCell_inj (Fin.ext h))
  have hq_nn : ∀ i : Fin 5, 0 ≤ mod9Q D.s i := fun i => by
    rw [← case2_cell_prob D i]; exact finprob_prob_nonneg _ _
  have hMain_le := case2_hit_hMain_le S p₁ p₂ H hS hP hH hne D
  -- Now bound `covAct i j` and apply `clause1c_v12_mono` + `clause1d_simplex5_concentration`!
  let uCell (i : Fin 5) (j : Fin 3) : ℚ :=
    (primeSurvProb (P j.succ) (H j.succ) S (hne j.succ)).prob
      (fun u => a2Event (P j.succ) (H j.succ) (D.rCell i) u ∧ ¬ branchRemovalEvent (P j.succ) (H j.succ) S (brRes i) u)
  have hcov_eq : ∀ i j, covAct i j =
      (if j = 0 then (if i.val < 3 then D.v5R else D.v5B)
       else if j = 1 then (if i.val < 3 then D.vR12 0 else D.vB12 0)
       else (if i.val < 3 then D.vR12 1 else D.vB12 1)) + uCell i j := by
    intro i j
    change (primeSurvProb (P j.succ) (H j.succ) S (hne j.succ)).prob
        (fun u => branchRemovalEvent (P j.succ) (H j.succ) S (brRes i) u ∨ a2Event (P j.succ) (H j.succ) (D.rCell i) u) = _
    rw [finprob_prob_diff_eq]
    congr 1
    fin_cases j
    · by_cases hi : i.val < 3
      · change (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent 5 (H 1) S (brRes i)) =
            (if i.val < 3 then D.v5R else D.v5B)
        simp only [hi, ↓reduceIte, D.v5R_eq]
        exact finprob_prob_congr _ _ _ fun u => by simp [brRes, case2BrRes, hi]
      · change (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent 5 (H 1) S (brRes i)) =
            (if i.val < 3 then D.v5R else D.v5B)
        simp only [hi, ↓reduceIte, D.v5B_eq]
        exact finprob_prob_congr _ _ _ fun u => by simp [brRes, case2BrRes, hi]
    · by_cases hi : i.val < 3
      · change (primeSurvProb p₁ (H 2) S (hne 2)).prob (branchRemovalEvent p₁ (H 2) S (brRes i)) =
            (if i.val < 3 then D.vR12 0 else D.vB12 0)
        simp only [hi, ↓reduceIte, D.vR12_0_eq]
        exact finprob_prob_congr _ _ _ fun u => by simp [brRes, case2BrRes, hi]
      · change (primeSurvProb p₁ (H 2) S (hne 2)).prob (branchRemovalEvent p₁ (H 2) S (brRes i)) =
            (if i.val < 3 then D.vR12 0 else D.vB12 0)
        simp only [hi, ↓reduceIte, D.vB12_0_eq]
        exact finprob_prob_congr _ _ _ fun u => by simp [brRes, case2BrRes, hi]
    · by_cases hi : i.val < 3
      · change (primeSurvProb p₂ (H 3) S (hne 3)).prob (branchRemovalEvent p₂ (H 3) S (brRes i)) =
            (if i.val < 3 then D.vR12 1 else D.vB12 1)
        simp only [hi, ↓reduceIte, D.vR12_1_eq]
        exact finprob_prob_congr _ _ _ fun u => by simp [brRes, case2BrRes, hi]
      · change (primeSurvProb p₂ (H 3) S (hne 3)).prob (branchRemovalEvent p₂ (H 3) S (brRes i)) =
            (if i.val < 3 then D.vR12 1 else D.vB12 1)
        simp only [hi, ↓reduceIte, D.vB12_1_eq]
        exact finprob_prob_congr _ _ _ fun u => by simp [brRes, case2BrRes, hi]
  have hu_nn : ∀ i j, 0 ≤ uCell i j := fun i j => finprob_prob_nonneg _ _
  -- Helper: sum of `a2Event` probs (for `b ≥ k0`) over all 5 cells `i : Fin 5` is `≤ ∑_{b=k0}^{H} headCap p / p^b`:
  have ha2_sum_le : ∀ (j : Fin 3) (k0 : ℕ) (hk0 : 1 ≤ k0),
      (∑ i : Fin 5, (primeSurvProb (P j.succ) (H j.succ) S (hne j.succ)).prob
        (fun u => ∃ c ∈ S, c.2 ∣ 9 * (P j.succ) ^ (H j.succ) ∧ 9 ∣ c.2 ∧ P j.succ ∣ c.2 ∧
          k0 ≤ c.2.factorization (P j.succ) ∧
          (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - c.1 ∧
          (((P j.succ) ^ (c.2.factorization (P j.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1))
      ≤ ∑ b ∈ Finset.Icc k0 (H j.succ), headCap (P j.succ) / ((P j.succ : ℚ) ^ b) := by
    intro j k0 hk0
    set p := P j.succ
    set h := H j.succ
    have hp := (headTuple4_prime hP j.succ).1
    have hodd := (headTuple4_prime hP j.succ).2
    have hp5 : 5 ≤ p := by have := hP.2.2.1; have := hP.2.2.2.1; fin_cases j <;> simp [p, P, headTuple4] <;> omega
    have hne3 : p ≠ 3 := by omega
    let S_i (i : Fin 5) : Finset Row := S.filter (fun c =>
      c.2 ∣ 9 * p ^ h ∧ 9 ∣ c.2 ∧ p ∣ c.2 ∧ k0 ≤ c.2.factorization p ∧ (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - c.1)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) S_i := by
      intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro c hca hcb
      have h1 := (Finset.mem_filter.mp hca).2.2.2.2.2
      have h2 := (Finset.mem_filter.mp hcb).2.2.2.2.2
      have ha9 := (D.rCell a).isLt; have hb9 := (D.rCell b).isLt
      exact hcell_ne a b hab (by omega)
    let φ : Row → ℕ := fun c => c.2.factorization p
    have hmem : ∀ c ∈ Finset.univ.biUnion S_i, φ c ∈ Finset.Icc k0 h ∧ c.2 = 9 * p ^ (φ c) := by
      intro c hc
      rcases Finset.mem_biUnion.mp hc with ⟨i, _, hci⟩
      rcases Finset.mem_filter.mp hci with ⟨hcS, hdvd, hd9, hdp, hge, _⟩
      rcases hd9 with ⟨k, hck⟩
      have hk_dvd : k ∣ p ^ h := by
        rw [hck] at hdvd; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp hdvd
      rcases (Nat.dvd_prime_pow hp).mp hk_dvd with ⟨b, hbh, hkb⟩
      have hcb : c.2 = 9 * p ^ b := by rw [hck, hkb]
      have hfac : φ c = b := by
        dsimp only [φ]; rw [hcb, Nat.factorization_mul (by decide) (pow_ne_zero b hp.ne_zero),
          Finsupp.add_apply, show (9 : ℕ) = 3 ^ 2 by norm_num,
          (by norm_num : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne hne3,
          hp.factorization_pow, Finsupp.single_eq_same, zero_add]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hfac, hcb]⟩
    have hinj : Set.InjOn φ (Finset.univ.biUnion S_i) := by
      intro c1 hc1 c2 hc2 heq; by_contra hne
      rcases Finset.mem_biUnion.mp hc1 with ⟨i1, _, h1⟩
      rcases Finset.mem_biUnion.mp hc2 with ⟨i2, _, h2⟩
      exact hS.2 c1 (Finset.mem_filter.mp h1).1 c2 (Finset.mem_filter.mp h2).1 hne
        (by rw [(hmem c1 hc1).2, (hmem c2 hc2).2, heq])
    have hi_le : ∀ i : Fin 5,
        (primeSurvProb p h S (hne j.succ)).prob
          (fun u => ∃ c ∈ S, c.2 ∣ 9 * p ^ h ∧ 9 ∣ c.2 ∧ p ∣ c.2 ∧ k0 ≤ c.2.factorization p ∧
            (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - c.1 ∧ (((p ^ (c.2.factorization p)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
        ≤ ∑ c ∈ S_i i, headCap p / (p : ℚ) ^ (φ c) := by
      intro i
      have heq : (primeSurvProb p h S (hne j.succ)).prob
          (fun u => ∃ c ∈ S, c.2 ∣ 9 * p ^ h ∧ 9 ∣ c.2 ∧ p ∣ c.2 ∧ k0 ≤ c.2.factorization p ∧
            (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - c.1 ∧ (((p ^ (c.2.factorization p)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
          = (primeSurvProb p h S (hne j.succ)).prob
            (fun u => ∃ c ∈ S_i i, (((p ^ (c.2.factorization p)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) :=
        finprob_prob_congr _ _ _ fun u => by simp only [S_i, Finset.mem_filter]; tauto
      rw [heq]
      refine le_trans (finprob_prob_exists_le_sum _ (S_i i) _) (Finset.sum_le_sum fun c hc => ?_)
      have hmem_c := hmem c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩)
      have hle_h : φ c ≤ h := (Finset.mem_Icc.mp hmem_c.1).2
      have hge1 : 1 ≤ φ c := le_trans hk0 (Finset.mem_Icc.mp hmem_c.1).1
      exact primeSurvProb_cylinder_cap_le S hS p h hp hodd (hne j.succ) (φ c) hge1 hle_h c.1
    calc ∑ i : Fin 5, _ ≤ ∑ i : Fin 5, ∑ c ∈ S_i i, headCap p / (p : ℚ) ^ (φ c) := Finset.sum_le_sum fun i _ => hi_le i
      _ = ∑ c ∈ Finset.univ.biUnion S_i, headCap p / (p : ℚ) ^ (φ c) := (Finset.sum_biUnion hdisj).symm
      _ = ∑ b ∈ (Finset.univ.biUnion S_i).image φ, headCap p / (p : ℚ) ^ b :=
            (Finset.sum_image (f := fun b => headCap p / (p : ℚ) ^ b) (g := φ) hinj).symm
      _ ≤ ∑ b ∈ Finset.Icc k0 h, headCap p / (p : ℚ) ^ b :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun b hb => by rcases Finset.mem_image.mp hb with ⟨c, hc, rfl⟩; exact (hmem c hc).1)
              (fun b _ _ => div_nonneg (le_of_lt (headCap_gt_zero p hp5)) (by positivity))
  have hu_sum_le : ∀ j : Fin 3, ∑ i : Fin 5, uCell i j ≤ headBudget (P j.succ) := by
    intro j
    have h1 : ∀ i : Fin 5, uCell i j ≤ (primeSurvProb (P j.succ) (H j.succ) S (hne j.succ)).prob
        (fun u => ∃ c ∈ S, c.2 ∣ 9 * (P j.succ) ^ (H j.succ) ∧ 9 ∣ c.2 ∧ P j.succ ∣ c.2 ∧
          1 ≤ c.2.factorization (P j.succ) ∧
          (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - c.1 ∧
          (((P j.succ) ^ (c.2.factorization (P j.succ)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1) := by
      intro i; refine finprob_prob_mono _ _ _ fun u ⟨⟨c, hcS, hdvd, hd9, hdp, h9, hpu⟩, _⟩ => ?_
      have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
      have hpos : 1 ≤ c.2.factorization (P j.succ) :=
        Nat.succ_le_of_lt ((headTuple4_prime hP j.succ).1.factorization_pos_of_dvd hc0 hdp)
      exact ⟨c, hcS, hdvd, hd9, hdp, hpos, h9, hpu⟩
    have hp5 : 5 ≤ P j.succ := by have := hP.2.2.1; have := hP.2.2.2.1; fin_cases j <;> simp [P, headTuple4] <;> omega
    exact le_trans (Finset.sum_le_sum fun i _ => h1 i)
      (le_trans (ha2_sum_le j 1 le_rfl) (headBudget_geom_le (P j.succ) (H j.succ) hp5))
  have hu0_sum : ∑ i : Fin 5, uCell i 0 ≤ 1 / 3 := by
    have := hu_sum_le 0; simpa [P, headTuple4, headBudget, show (1 : ℚ) / ((5 : ℚ) - 2) = 1 / 3 by norm_num] using this
  have hu1_sum : ∑ i : Fin 5, uCell i 1 ≤ headBudget p₁ := hu_sum_le 1
  have hu2_sum : ∑ i : Fin 5, uCell i 2 ≤ headBudget p₂ := hu_sum_le 2
  -- Generic 3-column monotonicity + simplex-5 concentration lemma:
  have hconc3 : ∀ (base0 : Fin 5 → ℚ) (W0 : ℚ) (a0 : Fin 5 → ℚ),
      0 ≤ W0 → (∀ i, 0 ≤ base0 i) → (∀ i, 0 ≤ a0 i) → (∑ i : Fin 5, a0 i ≤ W0) →
      (∀ i, base0 i + W0 ≤ 2 / 3) →
      (∀ i, covAct i 0 ≤ base0 i + a0 i) →
      ∃ y0 y1 y2 : Fin 5,
        cellV12PlusDisc p₁ p₂ (mod9Q D.s) covAct
          ≤ cellV12PlusDisc p₁ p₂ (mod9Q D.s) (fun i j =>
              if j = 0 then base0 i + (if i = y0 then W0 else 0)
              else if j = 1 then (if i.val < 3 then D.vR12 0 else D.vB12 0) + (if i = y1 then headBudget p₁ else 0)
              else (if i.val < 3 then D.vR12 1 else D.vB12 1) + (if i = y2 then headBudget p₂ else 0)) := by
    intro base0 W0 a0 hW0 hbase0 ha0 ha0_sum hcap0 hle0
    -- Pad a0, u1, u2 up to exact sums W0, headBudget p₁, headBudget p₂ by adding deficit to cell 0:
    let a0' : Fin 5 → ℚ := fun i => a0 i + if i = 0 then W0 - ∑ k : Fin 5, a0 k else 0
    let a1' : Fin 5 → ℚ := fun i => uCell i 1 + if i = 0 then headBudget p₁ - ∑ k : Fin 5, uCell k 1 else 0
    let a2' : Fin 5 → ℚ := fun i => uCell i 2 + if i = 0 then headBudget p₂ - ∑ k : Fin 5, uCell k 2 else 0
    have ha0'_nn : ∀ i, 0 ≤ a0' i := fun i => by dsimp only [a0']; split_ifs <;> linarith [ha0 i]
    have ha1'_nn : ∀ i, 0 ≤ a1' i := fun i => by dsimp only [a1']; split_ifs <;> linarith [hu_nn i 1]
    have ha2'_nn : ∀ i, 0 ≤ a2' i := fun i => by dsimp only [a2']; split_ifs <;> linarith [hu_nn i 2]
    have ha0'_sum : ∑ i : Fin 5, a0' i = W0 := by
      simp only [a0', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have ha1'_sum : ∑ i : Fin 5, a1' i = headBudget p₁ := by
      simp only [a1', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have ha2'_sum : ∑ i : Fin 5, a2' i = headBudget p₂ := by
      simp only [a2', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    let covPad : Fin 5 → Fin 3 → ℚ := fun i j =>
      if j = 0 then base0 i + a0' i
      else if j = 1 then (if i.val < 3 then D.vR12 0 else D.vB12 0) + a1' i
      else (if i.val < 3 then D.vR12 1 else D.vB12 1) + a2' i
    have hcov_nn : ∀ i j, 0 ≤ covAct i j := fun i j => finprob_prob_nonneg _ _
    have hs1_le : headBudget p₁ ≤ 1 / 9 := by
      have := headBudget_le_of_le (p := 11) (by omega) hP.2.2.1
      have h11 : headBudget 11 = 1 / 9 := by norm_num [headBudget]
      linarith
    have hs2_le : headBudget p₂ ≤ 1 / 11 := by
      have := headBudget_le_of_le (p := 13) (by omega) hP.2.2.2.1
      have h13 : headBudget 13 = 1 / 11 := by norm_num [headBudget]
      linarith
    have hmono : cellV12PlusDisc p₁ p₂ (mod9Q D.s) covAct ≤ cellV12PlusDisc p₁ p₂ (mod9Q D.s) covPad := by
      refine clause1c_v12_mono p₁ p₂ (mod9Q D.s) covAct covPad hP.2.2.1 hP.2.2.2.1 hq_nn ?_ ?_ ?_
      · intro i; refine ⟨hcov_nn i 0, ?_, ?_⟩
        · dsimp only [covPad, a0']; simp only [↓reduceIte]; split_ifs <;> linarith [hle0 i]
        · have hleW : a0' i ≤ W0 := by
            rw [← ha0'_sum]; exact Finset.single_le_sum (fun k _ => ha0'_nn k) (Finset.mem_univ i)
          dsimp only [covPad]; simp only [↓reduceIte]; linarith [hcap0 i]
      · intro i; refine ⟨hcov_nn i 1, ?_, ?_⟩
        · dsimp only [covPad, a1']; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
          rw [hcov_eq i 1]; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
          split_ifs <;> linarith
        · have hleW : a1' i ≤ headBudget p₁ := by
            rw [← ha1'_sum]; exact Finset.single_le_sum (fun k _ => ha1'_nn k) (Finset.mem_univ i)
          dsimp only [covPad]; simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
          have hv := D.v12_valid 0; simp only [tailPair, Matrix.cons_val_zero] at hv
          split_ifs <;> linarith
      · intro i; refine ⟨hcov_nn i 2, ?_, ?_⟩
        · dsimp only [covPad, a2']; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          rw [hcov_eq i 2]; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          split_ifs <;> linarith
        · have hleW : a2' i ≤ headBudget p₂ := by
            rw [← ha2'_sum]; exact Finset.single_le_sum (fun k _ => ha2'_nn k) (Finset.mem_univ i)
          dsimp only [covPad]; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
          have hv := D.v12_valid 1; simp only [tailPair, Matrix.cons_val_one, Matrix.cons_val] at hv
          split_ifs <;> linarith
    -- Concentrate coord 0, then coord 1, then coord 2 via `clause1d_simplex5_concentration`:
    have hc0 := clause1d_simplex5_concentration p₁ p₂ (mod9Q D.s)
      (fun i j => if j = 0 then base0 i else covPad i j) 0 W0 a0'
      hP.2.2.1 hP.2.2.2.1 hq_nn hW0 ha0'_nn ha0'_sum
    rcases hc0 with ⟨y0, hy0⟩
    have hcovPad_eq0 : covPad = (fun i j => (if j = 0 then base0 i else covPad i j) + if j = 0 then a0' i else 0) := by
      ext i j; dsimp only [covPad]; by_cases h : j = 0 <;> simp [h]
    rw [← hcovPad_eq0] at hy0
    let M1 : Fin 5 → Fin 3 → ℚ := fun i j =>
      if j = 0 then base0 i + (if i = y0 then W0 else 0)
      else if j = 1 then (if i.val < 3 then D.vR12 0 else D.vB12 0)
      else covPad i j
    have hM1_eq : (fun i j => (if j = 0 then base0 i else covPad i j) + if j = 0 ∧ i = y0 then W0 else 0)
        = (fun i j => M1 i j + if j = 1 then a1' i else 0) := by
      ext i j; dsimp only [M1, covPad]; fin_cases j <;> simp
    rw [hM1_eq] at hy0
    have hc1 := clause1d_simplex5_concentration p₁ p₂ (mod9Q D.s) M1 1 (headBudget p₁) a1'
      hP.2.2.1 hP.2.2.2.1 hq_nn (headBudget_nonneg (by have := hP.2.2.1; omega)) ha1'_nn ha1'_sum
    rcases hc1 with ⟨y1, hy1⟩
    let M2 : Fin 5 → Fin 3 → ℚ := fun i j =>
      if j = 0 then base0 i + (if i = y0 then W0 else 0)
      else if j = 1 then (if i.val < 3 then D.vR12 0 else D.vB12 0) + (if i = y1 then headBudget p₁ else 0)
      else (if i.val < 3 then D.vR12 1 else D.vB12 1)
    have hM2_eq : (fun i j => M1 i j + if j = 1 ∧ i = y1 then headBudget p₁ else 0)
        = (fun i j => M2 i j + if j = 2 then a2' i else 0) := by
      ext i j; dsimp only [M1, M2, covPad]; fin_cases j <;> simp
    rw [hM2_eq] at hy1
    have hc2 := clause1d_simplex5_concentration p₁ p₂ (mod9Q D.s) M2 2 (headBudget p₂) a2'
      hP.2.2.1 hP.2.2.2.1 hq_nn (headBudget_nonneg (by have := hP.2.2.2.1; omega)) ha2'_nn ha2'_sum
    rcases hc2 with ⟨y2, hy2⟩
    refine ⟨y0, y1, y2, le_trans hmono (le_trans hy0 (le_trans hy1 ?_))⟩
    have hfin_eq : (fun i j => M2 i j + if j = 2 ∧ i = y2 then headBudget p₂ else 0)
        = (fun i j =>
            if j = 0 then base0 i + (if i = y0 then W0 else 0)
            else if j = 1 then (if i.val < 3 then D.vR12 0 else D.vB12 0) + (if i = y1 then headBudget p₁ else 0)
            else (if i.val < 3 then D.vR12 1 else D.vB12 1) + (if i = y2 then headBudget p₂ else 0)) := by
      ext i j; dsimp only [M2]; fin_cases j <;> simp
    rwa [← hfin_eq]
  -- Helper: bound `9 * 5^b` (`b ≥ 2`) sum by `1 / 15`:
  let u5hi (i : Fin 5) : ℚ :=
    (primeSurvProb 5 (H 1) S (hne 1)).prob
      (fun u => ∃ c ∈ S, c.2 ∣ 9 * 5 ^ (H 1) ∧ 9 ∣ c.2 ∧ 5 ∣ c.2 ∧ 2 ≤ c.2.factorization 5 ∧
        (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - c.1 ∧ (((5 ^ (c.2.factorization 5)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1)
  have hu5hi_nn : ∀ i, 0 ≤ u5hi i := fun i => finprob_prob_nonneg _ _
  have hu5hi_sum : ∑ i : Fin 5, u5hi i ≤ 1 / 15 := by
    have h1 := ha2_sum_le 0 2 (by decide)
    have h2 : ∑ b ∈ Finset.Icc 2 (H 1), headCap 5 / (5 : ℚ) ^ b ≤ 1 / 15 := by
      have hg := geom_sum_rat_le 5 (by decide) 2 (H 1) (by decide)
      have heq : ∑ b ∈ Finset.Icc 2 (H 1), headCap 5 / (5 : ℚ) ^ b
          = headCap 5 * ∑ b ∈ Finset.Icc 2 (H 1), (1 : ℚ) / (5 : ℚ) ^ b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hg' : ∑ b ∈ Finset.Icc 2 (H 1), (1 : ℚ) / (5 : ℚ) ^ b ≤ 1 / 20 :=
        le_trans hg (le_of_eq (by norm_num))
      rw [heq]; have hc5 : headCap 5 = 4 / 3 := by norm_num [headCap]
      rw [hc5]; linarith
    exact le_trans h1 h2
  have hu5_split : ∀ i : Fin 5,
      uCell i 0 ≤ (primeSurvProb 5 (H 1) S (hne 1)).prob
          (fun u => cell45RemovalEvent (H 1) S (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u)
        + u5hi i := by
    intro i
    change (primeSurvProb 5 (H 1) S (hne 1)).prob
      (fun u => a2Event 5 (H 1) (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u) ≤ _
    refine le_trans (finprob_prob_mono _ _ _ (fun u ⟨⟨c, hcS, hdvd, hd9, hd5, h9, h5u⟩, hnbr⟩ => ?_))
      (finprob_prob_union_le _ _ _)
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hb_ge1 : 1 ≤ c.2.factorization 5 :=
      Nat.succ_le_of_lt ((by norm_num : Nat.Prime 5).factorization_pos_of_dvd hc0 hd5)
    by_cases hb1 : c.2.factorization 5 = 1
    · left
      refine ⟨⟨c, hcS, ?_, h9, ?_⟩, hnbr⟩
      · rcases hd9 with ⟨k, hck⟩
        have hk : k ∣ 5 ^ (H 1) := by rw [hck] at hdvd; exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp hdvd
        rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hk with ⟨b, _, hkb⟩
        have hcb : c.2 = 9 * 5 ^ b := by rw [hck, hkb]
        have hfb : c.2.factorization 5 = b := by
          rw [hcb, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            show (9 : ℕ) = 3 ^ 2 by norm_num, (by norm_num : Nat.Prime 3).factorization_pow,
            Finsupp.single_eq_of_ne (by decide : (5 : ℕ) ≠ 3),
            (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same, zero_add]
        rw [hcb, ← hfb, hb1]; norm_num
      · change ((5 ^ c.2.factorization 5 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1 at h5u
        rw [hb1, pow_one] at h5u; exact h5u
    · right; exact ⟨c, hcS, hdvd, hd9, hd5, by omega, h9, h5u⟩
  -- Deliver all three bounds (Unsplit V4_LB, Subcase A, Subcase B)!
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Unsplit `v4LBLHUnsplit`:
    rcases hconc3 (fun i => if i.val < 3 then D.v5R else D.v5B) (1 / 3) (fun i => uCell i 0)
      (by norm_num) (fun i => by split_ifs <;> linarith [D.v5_valid.1, D.v5_valid.2.1])
      (fun i => hu_nn i 0) hu0_sum
      (fun i => by split_ifs <;> linarith [D.v5_valid.1, D.v5_valid.2.1, D.v5_valid.2.2])
      (fun i => by rw [hcov_eq i 0]; simp) with ⟨y0, y1, y2, hle⟩
    refine le_trans hMain_le (le_trans (add_le_add hle le_rfl) ?_)
    unfold v4LBLHUnsplit
    have hmem := Finset.le_sup' (s := Finset.univ)
      (f := fun cfg : Fin 5 × Fin 5 × Fin 5 =>
        cellV12PlusDisc p₁ p₂ (mod9Q D.s) (v4LBLHCovMatrix P_tail D.v5R D.v5B D.vR12 D.vB12 cfg.1 cfg.2.1 cfg.2.2)
          + cell45LHBase P_tail D.s)
      (Finset.mem_univ (y0, y1, y2))
    refine le_trans (le_of_eq ?_) hmem
    congr 1
  · -- (2) Subcase A (`cell45LHSubA`):
    intro hno45R
    -- Find whether any `45`-row hits cell 3 or cell 4 (`b_sel : Bool`, true -> 3, false -> 4):
    have h45_B : ∃ b : Bool, ∀ i : Fin 5,
        (primeSurvProb 5 (H 1) S (hne 1)).prob
          (fun u => cell45RemovalEvent (H 1) S (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u)
        ≤ if i = (if b then 3 else 4) then (4 / 15 : ℚ) else 0 := by
      by_cases h4 : ∃ c ∈ S, c.2 = 45 ∧ (9 : ℤ) ∣ ((D.rCell 4).val : ℤ) - c.1
      · rcases h4 with ⟨c0, hc0S, hc045, hc09⟩
        refine ⟨false, fun i => ?_⟩
        by_cases hi4 : i = 4
        · subst hi4; simp only [Bool.false_eq_true, ↓reduceIte]
          exact le_trans (finprob_prob_mono _ _ _ fun u hu => hu.1)
            (cell45RemovalEvent_prob_le S hS (H 1) hH.2.1 (hne 1) (D.rCell 4))
        · simp only [Bool.false_eq_true, ↓reduceIte, hi4]
          have hz : (primeSurvProb 5 (H 1) S (hne 1)).prob
              (fun u => cell45RemovalEvent (H 1) S (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u) = 0 := by
            unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
            exfalso; rcases (Finset.mem_filter.mp hu).2.1 with ⟨c, hcS, hc45, h9, _⟩
            have hceq : c = c0 := by by_contra hne; exact hS.2 c hcS c0 hc0S hne (hc45.trans hc045.symm)
            subst hceq; have h1 := (D.rCell i).isLt; have h2 := (D.rCell 4).isLt
            exact hcell_ne i 4 hi4 (by omega)
          rw [hz]
      · refine ⟨true, fun i => ?_⟩
        by_cases hi3 : i = 3
        · subst hi3; simp only [↓reduceIte]
          exact le_trans (finprob_prob_mono _ _ _ fun u hu => hu.1)
            (cell45RemovalEvent_prob_le S hS (H 1) hH.2.1 (hne 1) (D.rCell 3))
        · simp only [↓reduceIte, hi3]
          have hz : (primeSurvProb 5 (H 1) S (hne 1)).prob
              (fun u => cell45RemovalEvent (H 1) S (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u) = 0 := by
            unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
            exfalso; rcases (Finset.mem_filter.mp hu).2.1 with ⟨c, hcS, hc45, h9, _⟩
            by_cases hi4 : i = 4
            · subst hi4; exact h4 ⟨c, hcS, hc45, h9⟩
            · have hiR : i.val < 3 := by
                have hlt := i.isLt
                have h3 : i.val ≠ 3 := fun h => hi3 (Fin.ext h)
                have h4' : i.val ≠ 4 := fun h => hi4 (Fin.ext h)
                omega
              exact hno45R c hcS hc45 ⟨i.val, hiR⟩ h9
          rw [hz]
    rcases h45_B with ⟨bSel, hbSel⟩
    rcases hconc3 (fun i => (if i.val < 3 then D.v5R else D.v5B) + (if i = (if bSel then 3 else 4) then (4 / 15 : ℚ) else 0))
      (1 / 15) u5hi (by norm_num)
      (fun i => by split_ifs <;> linarith [D.v5_valid.1, D.v5_valid.2.1])
      hu5hi_nn hu5hi_sum
      (fun i => by split_ifs <;> linarith [D.v5_valid.1, D.v5_valid.2.1, D.v5_valid.2.2])
      (fun i => by rw [hcov_eq i 0]; simp only [↓reduceIte]; linarith [hu5_split i, hbSel i]) with ⟨y5hi, y1, y2, hle⟩
    refine le_trans hMain_le (le_trans (add_le_add hle le_rfl) ?_)
    unfold cell45LHSubA
    have hmem := Finset.le_sup' (s := Finset.univ)
      (f := fun cfg : Bool × Fin 5 × Fin 5 × Fin 5 =>
        cell45LHAtom P_tail D.s D.v5R D.v5B (4 / 15) D.vR12 D.vB12 (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2)
      (Finset.mem_univ (bSel, y5hi, y1, y2))
    unfold cell45LHAtom at hmem
    refine le_trans (le_of_eq ?_) hmem
    congr 1
  · -- (3) Subcase B (`cell45LHSubB`):
    rintro ⟨c0, hc0S, hc045, hc09⟩
    have h45_0 : ∀ i : Fin 5,
        (primeSurvProb 5 (H 1) S (hne 1)).prob
          (fun u => cell45RemovalEvent (H 1) S (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u)
        ≤ if i = 0 then D.w0 else 0 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, brRes, D.w0_eq]; exact le_rfl
      · simp only [hi0, ↓reduceIte]
        have hz : (primeSurvProb 5 (H 1) S (hne 1)).prob
            (fun u => cell45RemovalEvent (H 1) S (D.rCell i) u ∧ ¬ branchRemovalEvent 5 (H 1) S (brRes i) u) = 0 := by
          unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
          exfalso; rcases (Finset.mem_filter.mp hu).2.1 with ⟨c, hcS, hc45, h9, _⟩
          have hceq : c = c0 := by by_contra hne; exact hS.2 c hcS c0 hc0S hne (hc45.trans hc045.symm)
          subst hceq; have h1 := (D.rCell i).isLt; have h2 := (D.rCell 0).isLt
          exact hcell_ne i 0 hi0 (by omega)
        rw [hz]
    rcases hconc3 (fun i => (if i.val < 3 then D.v5R else D.v5B) + (if i = 0 then D.w0 else 0))
      (1 / 15) u5hi (by norm_num)
      (fun i => by split_ifs <;> linarith [D.v5_valid.1, D.v5_valid.2.1, D.w0_valid.1])
      hu5hi_nn hu5hi_sum
      (fun i => by split_ifs <;> linarith [D.v5_valid.1, D.v5_valid.2.1, D.v5_valid.2.2, D.w0_valid.2])
      (fun i => by rw [hcov_eq i 0]; simp only [↓reduceIte]; linarith [hu5_split i, h45_0 i]) with ⟨y5hi, y1, y2, hle⟩
    refine le_trans hMain_le (le_trans (add_le_add hle le_rfl) ?_)
    unfold cell45LHSubB
    have hmem := Finset.le_sup' (s := Finset.univ)
      (f := fun cfg : Fin 5 × Fin 5 × Fin 5 =>
        cell45LHAtom P_tail D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 0 cfg.1 cfg.2.1 cfg.2.2)
      (Finset.mem_univ (y5hi, y1, y2))
    unfold cell45LHAtom at hmem
    refine le_trans (le_of_eq ?_) hmem
    congr 1

-- ============================================================================
-- Clause 1 Master Theorem (`ConcreteCase012ExtractionProp`)
-- ============================================================================

private theorem clause1_concrete_case012_extraction : ConcreteCase012ExtractionProp := by
  intro S p₁ p₂ H hS hP hH
  set P := headTuple4 p₁ p₂
  set P_tail := tailPair p₁ p₂
  -- Nonemptiness of PrimeSurv for coordinates 1, 2, 3 (primes ≥ 5):
  have hne_ge5 : ∀ i : Fin 4, i ≠ 0 → (PrimeSurv (P i) (H i) S).Nonempty := by
    intro i hi
    have hlow := primeSurv_card_lower_bound S hS (P i) (H i) (headTuple4_prime hP i).1 (headTuple4_prime hP i).2
    have hge5 : 5 ≤ P i := by
      have := hP.2.2.1; have := hP.2.2.2.1; fin_cases i <;> simp_all [P, headTuple4] <;> omega
    have hpos : 0 < (PrimeSurv (P i) (H i) S).card := by
      have hp_pos : 0 < (P i) ^ (H i) := pow_pos (by omega) _
      nlinarith
    exact Finset.card_pos.mp hpos
  by_cases h3 : ∃ r3 : ℤ, (r3, 3) ∈ S
  · rcases h3 with ⟨r3, hr3⟩
    by_cases h9eff : ∃ r9 : ℤ, (r9, 9) ∈ S ∧ ¬ ((3 : ℤ) ∣ r9 - r3)
    · -- CASE 2: effective `3, 9 ∈ S`
      rcases h9eff with ⟨r9, hr9, hne3⟩
      rcases primeSurv3_case2_cells S hS (H 0) hH.1 r3 r9 hr3 hr9 hne3 with
        ⟨rCell, rR, rB, hinj, hrR, hrB, hrne, hbr, hmiss, hexh, hsubAB⟩
      let s : Fin 5 → ℚ := fun i =>
        (((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (rCell i).val)).card : ℚ) / ((3 : ℚ) ^ (H 0))
      have hs_valid : Mod9CellWeights s :=
        mod9_cell_weights_from_S S hS (H 0) hH.1 rCell hinj hmiss
      have hne0 : (PrimeSurv 3 (H 0) S).Nonempty := by
        have hM3_pos : (0 : ℚ) < mod9M3 s := by linarith [(clause2a_mod9_ordering s hs_valid).1]
        by_contra hemp
        have h0 : PrimeSurv 3 (H 0) S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hs0 : ∀ i, s i = 0 := fun i => by simp [s, h0]
        have hM0 : mod9M3 s = 0 := by unfold mod9M3; simp [hs0]
        linarith
      let hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty := fun i =>
        if h : i = 0 then h ▸ hne0 else hne_ge5 i h
      have hne0_eq : hne 0 = hne0 := by simp [hne]
      let v5R := (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent 5 (H 1) S rR)
      let v5B := (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent 5 (H 1) S rB)
      let w0 := (primeSurvProb 5 (H 1) S (hne 1)).prob
        (fun u => cell45RemovalEvent (H 1) S (rCell 0) u ∧ ¬ branchRemovalEvent 5 (H 1) S rR u)
      let vR12 : Fin 2 → ℚ := fun j =>
        if j = 0 then (primeSurvProb p₁ (H 2) S (hne 2)).prob (branchRemovalEvent p₁ (H 2) S rR)
        else (primeSurvProb p₂ (H 3) S (hne 3)).prob (branchRemovalEvent p₂ (H 3) S rR)
      let vB12 : Fin 2 → ℚ := fun j =>
        if j = 0 then (primeSurvProb p₁ (H 2) S (hne 2)).prob (branchRemovalEvent p₁ (H 2) S rB)
        else (primeSurvProb p₂ (H 3) S (hne 3)).prob (branchRemovalEvent p₂ (H 3) S rB)
      have hv5_valid : 0 ≤ v5R ∧ 0 ≤ v5B ∧ v5R + v5B ≤ 1 / 3 := by
        refine ⟨finprob_prob_nonneg _ _, finprob_prob_nonneg _ _, ?_⟩
        have h := branchRemovalEvent_prob_sum_le S hS 5 (H 1) (by norm_num) (by decide) (hne 1) rR rB hrR hrB hrne
        simpa [headBudget, show (1 : ℚ) / ((5 : ℚ) - 2) = 1 / 3 by norm_num] using h
      have hw0_valid : 0 ≤ w0 ∧ w0 ≤ 4 / 15 :=
        ⟨finprob_prob_nonneg _ _,
         le_trans (finprob_prob_mono _ _ _ fun u hu => hu.1)
           (cell45RemovalEvent_prob_le S hS (H 1) hH.2.1 (hne 1) (rCell 0))⟩
      have hv12_valid : ∀ j : Fin 2, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (tailPair p₁ p₂ j) := by
        intro j; fin_cases j
        · refine ⟨finprob_prob_nonneg _ _, finprob_prob_nonneg _ _, ?_⟩
          exact branchRemovalEvent_prob_sum_le S hS p₁ (H 2) hP.1 (by have := hP.2.2.1; omega) (hne 2) rR rB hrR hrB hrne
        · refine ⟨finprob_prob_nonneg _ _, finprob_prob_nonneg _ _, ?_⟩
          exact branchRemovalEvent_prob_sum_le S hS p₂ (H 3) hP.2.1 (by have := hP.2.2.2.1; omega) (hne 3) rR rB hrR hrB hrne
      have hlive_sub : ∀ x : HeadSpace4 P H S, liveHeadFibre4 P H S x → concreteG45 p₁ p₂ H S rCell rR rB x := by
        intro x hlive
        rcases hexh (x 0).1 (x 0).2 with ⟨i0, hi0⟩
        have hbr0 := hbr i0
        have hnot_br : ∀ (k : Fin 3) (rBr : ℕ), (x 0).1.val % 3 = rBr →
            ¬ branchRemovalEvent (P k.succ) (H k.succ) S rBr (x k.succ) := by
          rintro k rBr hmod3 ⟨c, hcS, hdvd, hd3, hdp, h3r, hpu⟩
          apply hlive
          refine ⟨c, hcS, ?_, ?_, ?_⟩
          · -- c.2 ∣ headMod4 P H
            have hM : 3 * (P k.succ) ^ (H k.succ) ∣ headMod4 P H := by
              unfold headMod4; rw [Fin.prod_univ_four]
              have h3_dvd : 3 ∣ (P 0) ^ (H 0) := by
                have hP0 : P 0 = 3 := rfl
                rw [hP0]; exact dvd_pow_self 3 (by have := hH.1; omega)
              fin_cases k
              · exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h3_dvd dvd_rfl) (one_dvd _)) (one_dvd _) |> fun h => by simpa using h
              · have : 3 * (P 2) ^ (H 2) ∣ (P 0) ^ (H 0) * (P 2) ^ (H 2) := mul_dvd_mul h3_dvd dvd_rfl
                exact dvd_trans this ⟨(P 1) ^ (H 1) * (P 3) ^ (H 3), by ring⟩
              · have : 3 * (P 3) ^ (H 3) ∣ (P 0) ^ (H 0) * (P 3) ^ (H 3) := mul_dvd_mul h3_dvd dvd_rfl
                exact dvd_trans this ⟨(P 1) ^ (H 1) * (P 2) ^ (H 2), by ring⟩
            exact dvd_trans hdvd hM
          · intro j hj
            have hne_p : ∀ j' : Fin 4, j' ≠ 0 → j' ≠ k.succ → P j' ≠ 3 ∧ P j' ≠ P k.succ := by
              intro j' hj0 hjk; exact ⟨fun h => hj0 (headTuple4_inj hP h), fun h => hjk (headTuple4_inj hP h)⟩
            by_cases hj0 : j = 0
            · subst hj0
              have hpp : P k.succ ∣ 3 ^ (H 0) := dvd_trans hdp hj
              have := (headTuple4_prime hP k.succ).1.dvd_of_dvd_pow hpp
              have heq := (Nat.prime_dvd_prime_iff_eq (headTuple4_prime hP k.succ).1 (by norm_num)).mp this
              exact (show k.succ ≠ 0 by exact Fin.succ_ne_zero k) (headTuple4_inj hP heq)
            · by_cases hjk : j = k.succ
              · subst hjk
                have h3p : 3 ∣ (P k.succ) ^ (H k.succ) := dvd_trans hd3 hj
                have := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3p
                have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) (headTuple4_prime hP k.succ).1).mp this
                exact (show (0 : Fin 4) ≠ k.succ by exact (Fin.succ_ne_zero k).symm) (headTuple4_inj hP heq)
              · have h3p : 3 ∣ (P j) ^ (H j) := dvd_trans hd3 hj
                have := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3p
                have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) (headTuple4_prime hP j).1).mp this
                exact hj0 (headTuple4_inj hP heq.symm)
          · intro j
            have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
            have h3p_ne : (3 : ℕ) ≠ P k.succ := fun h => (Fin.succ_ne_zero k).symm (headTuple4_inj hP h)
            have hfac_le := (Nat.factorization_le_iff_dvd hc0
              (mul_ne_zero (by decide) (pow_ne_zero _ (headTuple4_prime hP k.succ).1.ne_zero))).mpr hdvd
            by_cases hj0 : j = 0
            · subst hj0
              have hf0_le := hfac_le 3
              rw [Nat.factorization_mul (by decide) (pow_ne_zero _ (headTuple4_prime hP k.succ).1.ne_zero),
                Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization,
                Finsupp.single_eq_same, (headTuple4_prime hP k.succ).1.factorization_pow,
                Finsupp.single_eq_of_ne h3p_ne, add_zero] at hf0_le
              have hf0_ge : 1 ≤ c.2.factorization 3 :=
                Nat.succ_le_of_lt ((by norm_num : Nat.Prime 3).factorization_pos_of_dvd hc0 hd3)
              have hf0_eq : c.2.factorization 3 = 1 := by omega
              simp only [P, headTuple4, Matrix.cons_val_zero, hf0_eq, pow_one]; omega
            · by_cases hjk : j = k.succ
              · subst hjk; exact hpu
              · have hf_le := hfac_le (P j)
                have hne3 : P j ≠ 3 := fun h => hj0 (headTuple4_inj hP h)
                have hnek : P j ≠ P k.succ := fun h => hjk (headTuple4_inj hP h)
                rw [Nat.factorization_mul (by decide) (pow_ne_zero _ (headTuple4_prime hP k.succ).1.ne_zero),
                  Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization,
                  Finsupp.single_eq_of_ne hne3, (headTuple4_prime hP k.succ).1.factorization_pow,
                  Finsupp.single_eq_of_ne hnek, add_zero] at hf_le
                have hf0 : c.2.factorization (P j) = 0 := by omega
                simp [hf0]
        have hnot45 : (x 0).1.val % 9 = (rCell 0).val → ¬ cell45RemovalEvent (H 1) S (rCell 0) (x 1) := by
          rintro hm0 ⟨c, hcS, hc45, h9, h5⟩
          apply hlive
          refine ⟨c, hcS, ?_, ?_, ?_⟩
          · rw [hc45]; unfold headMod4; rw [Fin.prod_univ_four]
            have h9d : 9 ∣ (P 0) ^ (H 0) := by
              have : 9 = 3 ^ 2 := by norm_num
              rw [this]; exact Nat.pow_dvd_pow 3 hH.1
            have h5d : 5 ∣ (P 1) ^ (H 1) := by
              have : 5 = 5 ^ 1 := by norm_num
              rw [this]; exact Nat.pow_dvd_pow 5 hH.2.1
            have h45d : 45 ∣ (P 0) ^ (H 0) * (P 1) ^ (H 1) := by
              have : 45 = 9 * 5 := by norm_num
              rw [this]; exact mul_dvd_mul h9d h5d
            exact dvd_trans h45d ⟨(P 2) ^ (H 2) * (P 3) ^ (H 3), by ring⟩
          · intro j hj; rw [hc45] at hj
            have h3d : 3 ∣ (P j) ^ (H j) := dvd_trans (by decide) hj
            have h5d : 5 ∣ (P j) ^ (H j) := dvd_trans (by decide) hj
            have h3eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) (headTuple4_prime hP j).1).mp
              ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3d)
            have h5eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) (headTuple4_prime hP j).1).mp
              ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5d)
            omega
          · intro j; rw [hc45]
            have hfac45 : ∀ q : ℕ, (45 : ℕ).factorization q = (if q = 3 then 2 else 0) + (if q = 5 then 1 else 0) := by
              intro q
              rw [show (45 : ℕ) = 3 ^ 2 * 5 ^ 1 by norm_num,
                Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
                (by norm_num : Nat.Prime 3).factorization_pow, (by norm_num : Nat.Prime 5).factorization_pow,
                Finsupp.single_apply, Finsupp.single_apply]
              congr 1 <;> simp [eq_comm]
            have h1 := hP.2.2.1; have h2 := hP.2.2.2.1
            fin_cases j
            · change (((3 ^ (45 : ℕ).factorization 3 : ℕ) : ℤ)) ∣ ((x 0).1.val : ℤ) - c.1
              rw [hfac45 3]; norm_num
              have hdiff : (9 : ℤ) ∣ ((x 0).1.val : ℤ) - ((rCell 0).val : ℤ) :=
                ⟨((x 0).1.val / 9 : ℕ), by have := (rCell 0).isLt; omega⟩
              simpa using dvd_add hdiff h9
            · change (((5 ^ (45 : ℕ).factorization 5 : ℕ) : ℤ)) ∣ ((x 1).1.val : ℤ) - c.1
              rw [hfac45 5]; norm_num; exact h5
            · change (((p₁ ^ (45 : ℕ).factorization p₁ : ℕ) : ℤ)) ∣ ((x 2).1.val : ℤ) - c.1
              simp only [hfac45 p₁, show p₁ ≠ 3 by omega, show p₁ ≠ 5 by omega, ↓reduceIte, add_zero, pow_zero, Nat.cast_one, one_dvd]
            · change (((p₂ ^ (45 : ℕ).factorization p₂ : ℕ) : ℤ)) ∣ ((x 3).1.val : ℤ) - c.1
              simp only [hfac45 p₂, show p₂ ≠ 3 by omega, show p₂ ≠ 5 by omega, ↓reduceIte, add_zero, pow_zero, Nat.cast_one, one_dvd]
        unfold concreteG45
        by_cases hlt : i0.val < 3
        · left
          simp only [hlt, ↓reduceIte] at hbr0
          have hm3 : (x 0).1.val % 3 = rR := by omega
          refine ⟨?_, hnot_br 0 rR hm3, hnot_br 1 rR hm3, hnot_br 2 rR hm3, fun ⟨hm0, h45⟩ => hnot45 hm0 h45⟩
          fin_cases i0 <;> simp_all
        · right
          simp only [hlt, ↓reduceIte] at hbr0
          have hm3 : (x 0).1.val % 3 = rB := by omega
          refine ⟨?_, hnot_br 0 rB hm3, hnot_br 1 rB hm3, hnot_br 2 rB hm3⟩
          fin_cases i0 <;> simp_all
      let D : ConcreteCase2Data p₁ p₂ H S hne :=
        { rCell := rCell, rR := rR, rB := rB, rCell_inj := hinj, rR_lt3 := hrR, rB_lt3 := hrB,
          rR_ne_rB := hrne, rCell_branch := hbr, rCell_exhaust := hexh,
          s := s, v5R := v5R, v5B := v5B, w0 := w0, vR12 := vR12, vB12 := vB12,
          s_eq := fun _ => rfl, v5R_eq := rfl, v5B_eq := rfl, w0_eq := rfl,
          vR12_0_eq := rfl, vB12_0_eq := rfl, vR12_1_eq := rfl, vB12_1_eq := rfl,
          s_valid := hs_valid, v5_valid := hv5_valid, w0_valid := hw0_valid,
          v12_valid := hv12_valid, live_sub_G45 := hlive_sub }
      have hbounds := case2_hitHeadMixed4_le_bounds S p₁ p₂ H hS hP hH hne D
      refine ⟨hne, Or.inr (Or.inr ⟨⟨r3, r9, hr3, hr9, hne3⟩, D, hbounds.1, case2_prob_G45_eq D, ?_⟩)⟩
      rcases hsubAB with hA | hB
      · left
        have hw0_zero : D.w0 = 0 := by
          dsimp only [D, w0]; unfold FinProb.prob
          refine Finset.sum_eq_zero fun u hu => ?_
          exfalso; rcases (Finset.mem_filter.mp hu).2.1 with ⟨c, hcS, hc45, h9, _⟩
          exact hA c hcS hc45 0 h9
        exact ⟨hA, hw0_zero, hbounds.2.1 hA⟩
      · right; exact ⟨hB, hbounds.2.2 hB⟩
    · -- CASE 1: `3 ∈ S` with no effective `9` (`c_3 = 18/11`)
      have hred9 : ∀ r9 : ℤ, (r9, 9) ∈ S → (3 : ℤ) ∣ r9 - r3 := by
        intro r9 hr9; by_contra hne3; exact h9eff ⟨r9, hr9, hne3⟩
      rcases primeSurv3_case1_props S hS (H 0) hH.1 r3 hr3 hred9 with ⟨hne0, hcap3⟩
      let hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty := fun i =>
        if h : i = 0 then h ▸ hne0 else hne_ge5 i h
      have hcap3' : ∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ (18 / 11 : ℚ) / ((3 : ℚ) ^ a) := by
        simpa [hne] using hcap3
      refine ⟨hne, Or.inr (Or.inl ⟨⟨r3, hr3, hred9⟩, hcap3', ?_, ?_⟩)⟩
      · have h := case01_hitHeadMixed4_le S p₁ p₂ H hS hP hH hne (18 / 11) (by norm_num) hcap3'
        unfold case1HeadBound; dsimp only at h ⊢; linarith
      · intro q e A B t hq _ hq_not _ hHA hHB
        have hfull := case01_unshrunk_full_exp_le S p₁ p₂ H hS hP hH hne (18 / 11) (by norm_num) (by norm_num)
          hcap3' q e A B t hq hq_not hHA hHB
        refine le_trans ?_ hfull
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => mul_nonneg ((crtFibreMeasure4 P H S hne).nonneg x) (hinge_nonneg _))
  · -- CASE 0: `3 ∉ S` (`c_3 = 6/5`)
    rcases primeSurv3_case0_props S hS (H 0) hH.1 h3 with ⟨hne0, hcap3⟩
    let hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty := fun i =>
      if h : i = 0 then h ▸ hne0 else hne_ge5 i h
    have hcap3' : ∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
        (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
          ≤ (6 / 5 : ℚ) / ((3 : ℚ) ^ a) := by
      simpa [hne] using hcap3
    refine ⟨hne, Or.inl ⟨h3, hcap3', ?_, ?_⟩⟩
    · have h := case01_hitHeadMixed4_le S p₁ p₂ H hS hP hH hne (6 / 5) (by norm_num) hcap3'
      unfold case0HeadBound; dsimp only at h ⊢; linarith
    · intro q e A B t hq _ hq_not _ hHA hHB
      have hfull := case01_unshrunk_full_exp_le S p₁ p₂ H hS hP hH hne (6 / 5) (by norm_num) (by norm_num)
        hcap3' q e A B t hq hq_not hHA hHB
      refine le_trans ?_ hfull
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => mul_nonneg ((crtFibreMeasure4 P H S hne).nonneg x) (hinge_nonneg _))

-- ============================================================================
-- Stage 3: Concrete 45-LiveBox Dominance, 3-Line Secant Branch-Coherence,
--          Stage-7 e-Jensen, Link-1 (B3) Closure, & Master Theorem
-- ============================================================================

private lemma hinge_mono {x y : ℚ} (h : x ≤ y) : hinge x ≤ hinge y :=
  max_le_max_left 0 h

private lemma headCap_div_p_lt_one_sub_budget (p : ℕ) (hp : 5 ≤ p) :
    headCap p / (p : ℚ) < 1 - headBudget p := by
  unfold headCap headBudget
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp2_pos : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  have hdiff : (1 - 1 / ((p : ℚ) - 2)) - ((p : ℚ) - 1) / ((p : ℚ) - 2) / (p : ℚ)
      = ((p : ℚ) ^ 2 - 4 * (p : ℚ) + 1) / ((p : ℚ) * ((p : ℚ) - 2)) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hp2_pos]; ring
  have hnum : (0 : ℚ) < (p : ℚ) ^ 2 - 4 * (p : ℚ) + 1 := by nlinarith
  have hpos : (0 : ℚ) < ((p : ℚ) ^ 2 - 4 * (p : ℚ) + 1) / ((p : ℚ) * ((p : ℚ) - 2)) :=
    div_pos hnum (mul_pos hp_pos hp2_pos)
  linarith

private lemma primeBranchAtom_eq_primeLevelWt (p B : ℕ) (v : ℚ) (lv : ℕ) :
    primeBranchAtom p B v lv = primeLevelWt p B (1 - v) lv := by
  unfold primeBranchAtom primeLevelWt
  by_cases h0 : lv = 0
  · subst h0; simp only [↓reduceIte]; ring
  · have h1 : 1 ≤ lv := Nat.pos_of_ne_zero h0
    by_cases hlt : lv < B
    · simp only [h0, hlt, h1, and_self, ↓reduceIte]
    · by_cases heq : lv = B
      · subst heq; simp only [h0, h1, lt_irrefl, and_false, ↓reduceIte]
      · simp only [h0, hlt, heq, and_false, ↓reduceIte]

private lemma primeLevelWt_eq_prime5HighAtom (B : ℕ) (tlen : ℚ) (b : ℕ) (hb1 : 1 ≤ b) (hbB : b ≤ B) :
    primeLevelWt 5 B tlen b = prime5HighAtom B b := by
  unfold primeLevelWt prime5HighAtom
  have hc5 : headCap 5 = 4 / 3 := by norm_num [headCap]
  have hb0 : b ≠ 0 := by omega
  have hB1 : 1 ≤ B := by omega
  by_cases hlt : b < B
  · simp only [hb0, hb1, hlt, and_self, ↓reduceIte, hc5, Nat.cast_ofNat]
  · have heq : b = B := by omega
    subst heq
    simp only [hb0, lt_irrefl, and_false, hB1, and_self, ↓reduceIte, hc5, Nat.cast_ofNat]

private lemma sum_fin_rev_Icc {A : ℕ} (f : ℕ → ℚ) :
    ∑ k : Fin A, f (A - k.val) = ∑ lv ∈ Finset.Icc 1 A, f lv := by
  refine Finset.sum_bij (fun k _ => A - k.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _; simp only [Finset.mem_Icc]; have := k.isLt; omega
  · intro a _ b _ hab; ext; have := a.isLt; have := b.isLt; omega
  · intro lv hlv
    simp only [Finset.mem_Icc] at hlv
    refine ⟨⟨A - lv, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private lemma sum_fin_rev_range {B : ℕ} (f : ℕ → ℚ) :
    ∑ k : Fin (B + 1), f (B - k.val) = ∑ lv ∈ Finset.range (B + 1), f lv := by
  refine Finset.sum_bij (fun k _ => B - k.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _; simp only [Finset.mem_range]; have := k.isLt; omega
  · intro a _ b _ hab; ext; have := a.isLt; have := b.isLt; omega
  · intro lv hlv
    simp only [Finset.mem_range] at hlv
    refine ⟨⟨B - lv, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private lemma sum_piFinset2 {B : ℕ} (f : ℕ → ℕ → ℚ) :
    ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1), f lv1 lv2
      = ∑ b12 ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (B + 1)), f (b12 0) (b12 1) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun b12 _ => (b12 0, b12 1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b12 hb
    simp only [Fintype.mem_piFinset] at hb
    exact Finset.mem_product.mpr ⟨hb 0, hb 1⟩
  · intro a _ b _ hab
    have h0 : a 0 = b 0 := congrArg Prod.fst hab
    have h1 : a 1 = b 1 := congrArg Prod.snd hab
    funext j; fin_cases j <;> assumption
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, h1⟩
    refine ⟨fun j => if j = 0 then p.1 else p.2, ?_, by simp⟩
    simp only [Fintype.mem_piFinset]; intro j; fin_cases j <;> simp [h0, h1]

private lemma intervalGrid_sum_len {Q : ℚ} (G : IntervalGrid Q) :
    ∑ k : Fin G.m, G.len k = Q := by
  have htele : ∀ n : ℕ, (hn : n ≤ G.m) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin G.m => k.val < n), G.len k = G.b ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro _; simp [G.b_zero]
    | succ r ih =>
      intro hr
      have hrlt : r < G.m := Nat.lt_of_succ_le hr
      have hsp : Finset.univ.filter (fun k : Fin G.m => k.val < r + 1)
          = insert ⟨r, hrlt⟩ (Finset.univ.filter (fun k : Fin G.m => k.val < r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hsp, Finset.sum_insert (by simp), ih (Nat.le_of_lt hrlt)]
      unfold IntervalGrid.len; change (G.b ⟨r + 1, Nat.lt_succ_of_le hr⟩ - G.b ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hrlt)⟩) + _ = _
      ring
  have hall : Finset.univ.filter (fun k : Fin G.m => k.val < G.m) = Finset.univ := by ext k; simp
  rw [← hall, htele G.m le_rfl]; exact G.b_last

private lemma mod3LevelWt_sum_eq (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) :
    ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 = s_br / mod9M3 s := by
  rw [← sum_fin_rev_Icc]
  have hlen : ∀ k : Fin A, mod3LevelWt s s_br A (A - k.val) = (mod3BranchGrid s s_br A hs hbr hA).len k :=
    fun k => (mod3BranchGrid_len s s_br A hs hbr hA k).symm
  simp_rw [hlen]
  exact intervalGrid_sum_len (mod3BranchGrid s s_br A hs hbr hA)

private lemma mod3LevelWt_nonneg (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s ≤ s_br) (hA : 3 ≤ A) (lv3 : ℕ) :
    0 ≤ mod3LevelWt s s_br A lv3 := by
  by_cases hmem : 1 ≤ lv3 ∧ lv3 ≤ A
  · let k : Fin A := ⟨A - lv3, by omega⟩
    have hk : A - k.val = lv3 := by dsimp only [k]; omega
    rw [← hk, ← mod3BranchGrid_len s s_br A hs hbr hA k]
    exact intervalGrid_len_nonneg (mod3BranchGrid s s_br A hs hbr hA) k
  · unfold mod3LevelWt
    have h1 : lv3 ≠ 1 := by omega
    have h2 : lv3 ≠ 2 := by omega
    have h3 : ¬ (3 ≤ lv3 ∧ lv3 < A) := by omega
    have h4 : lv3 ≠ A := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]; exact le_rfl

private lemma branchPrimeGrid_indQ_eq (p B : ℕ) (v : ℚ) (hp : 5 ≤ p) (hB : 1 ≤ B)
    (hv : headCap p / (p : ℚ) < 1 - v) (k : Fin (B + 1)) (b : ℕ) (hb : b ≤ B) :
    indQ ((branchPrimeGrid p B v hp hB (le_of_lt hv)).b k.succ
        ≤ if b = 0 then 1 - v else headCap p / (p : ℚ) ^ b)
      = indQ (b ≤ B - k.val) := by
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by linarith
  have hcp_pos : 0 < headCap p := headCap_gt_zero p hp
  have hk_lt : k.val < B + 1 := k.isLt
  unfold indQ
  by_cases hb0 : b = 0
  · subst hb0
    have hle : (branchPrimeGrid p B v hp hB (le_of_lt hv)).b k.succ ≤ 1 - v :=
      le_trans (intervalGrid_mono_le (branchPrimeGrid p B v hp hB (le_of_lt hv)) (Fin.le_last _))
        (le_of_eq (branchPrimeGrid p B v hp hB (le_of_lt hv)).b_last)
    simp only [↓reduceIte, hle, Nat.zero_le]
  · simp only [hb0, ↓reduceIte]
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    by_cases hkB : k.val = B
    · have hnotR : ¬ b ≤ B - k.val := by omega
      have hnotL : ¬ (branchPrimeGrid p B v hp hB (le_of_lt hv)).b k.succ ≤ headCap p / (p : ℚ) ^ b := by
        dsimp only [branchPrimeGrid, Fin.val_succ]
        simp only [hkB, show ¬ (B + 1 = 0) by omega, show ¬ (B + 1 ≤ B) by omega, ↓reduceIte]
        have hpow : (p : ℚ) ≤ (p : ℚ) ^ b := by
          calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℚ) ^ b := pow_le_pow_right₀ (le_of_lt hp_gt1) hb1
        have hdiv : headCap p / (p : ℚ) ^ b ≤ headCap p / (p : ℚ) :=
          div_le_div_of_nonneg_left (le_of_lt hcp_pos) (by linarith) hpow
        linarith
      simp only [hnotL, hnotR, ↓reduceIte]
    · have hleB : k.val + 1 ≤ B := by omega
      have hG : (branchPrimeGrid p B v hp hB (le_of_lt hv)).b k.succ = headCap p / (p : ℚ) ^ (B - k.val) := by
        dsimp only [branchPrimeGrid, Fin.val_succ]
        simp only [show ¬ (k.val + 1 = 0) by omega, hleB, ↓reduceIte]
        have hsub : B + 1 - (k.val + 1) = B - k.val := by omega
        rw [hsub]
      rw [hG]
      by_cases hble : b ≤ B - k.val
      · have hpow : (p : ℚ) ^ b ≤ (p : ℚ) ^ (B - k.val) := pow_le_pow_right₀ (le_of_lt hp_gt1) hble
        have hdiv : headCap p / (p : ℚ) ^ (B - k.val) ≤ headCap p / (p : ℚ) ^ b :=
          div_le_div_of_nonneg_left (le_of_lt hcp_pos) (by positivity) hpow
        simp only [hble, hdiv, ↓reduceIte]
      · have hgt : B - k.val < b := Nat.lt_of_not_le hble
        have hpow : (p : ℚ) ^ (B - k.val) < (p : ℚ) ^ b := pow_lt_pow_right₀ hp_gt1 hgt
        have hdiv : headCap p / (p : ℚ) ^ b < headCap p / (p : ℚ) ^ (B - k.val) :=
          div_lt_div_of_pos_left hcp_pos (by positivity) hpow
        simp only [hble, not_le.mpr hdiv, ↓reduceIte]

private lemma mod3BranchGrid_indQ_eq (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ)
    (hs : Mod9CellWeights s) (hbr : max5 s < s_br) (hA : 3 ≤ A) (k : Fin A)
    (a : ℕ) (_ha : a ≤ A) (z : Prop) [Decidable z] :
    indQ ((mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ
        ≤ if a = 0 then s_br / mod9M3 s
          else if z then
            (if a = 1 then s_br / mod9M3 s
             else if a = 2 then max5 s / mod9M3 s
             else (1 / mod9M3 s) / (3 : ℚ) ^ a)
          else 0)
      = indQ ((a = 0 ∨ z) ∧ a ≤ A - k.val) := by
  have hord := clause2a_mod9_ordering s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
  have hc3_pos : 0 < 1 / mod9M3 s := by positivity
  have hbr_div : max5 s / mod9M3 s < s_br / mod9M3 s := div_lt_div_of_pos_right hbr hM3_pos
  have hk_lt : k.val < A := k.isLt
  have hG_pos : 0 < (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ := by
    dsimp only [mod3BranchGrid, Fin.val_succ]
    simp only [show ¬ (k.val + 1 = 0) by omega, ↓reduceIte]
    split_ifs
    · positivity
    · exact div_pos (by linarith [hord.2.2.1]) hM3_pos
    · exact div_pos (by linarith [hord.2.2.1]) hM3_pos
  unfold indQ
  by_cases ha0 : a = 0
  · subst ha0
    have hle : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ ≤ s_br / mod9M3 s :=
      le_trans (intervalGrid_mono_le (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA) (Fin.le_last _))
        (le_of_eq (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b_last)
    simp only [↓reduceIte, hle, true_or, Nat.zero_le, and_self]
  · simp only [ha0, ↓reduceIte, false_or]
    by_cases hz : z
    · simp only [hz, ↓reduceIte, true_and]
      by_cases ha1 : a = 1
      · subst ha1
        have hle : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ ≤ s_br / mod9M3 s :=
          le_trans (intervalGrid_mono_le (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA) (Fin.le_last _))
            (le_of_eq (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b_last)
        simp only [↓reduceIte, hle, show 1 ≤ A - k.val by omega]
      · simp only [ha1, ↓reduceIte]
        by_cases ha2 : a = 2
        · subst ha2; simp only [↓reduceIte]
          by_cases hk1 : k.val = A - 1
          · have hG : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ = s_br / mod9M3 s := by
              dsimp only [mod3BranchGrid, Fin.val_succ]
              simp [hk1, show ¬ (A - 1 + 1 ≤ A - 2) by omega]
            rw [hG]
            simp only [not_le.mpr hbr_div, show ¬ (2 ≤ A - k.val) by omega, ↓reduceIte]
          · have hle_idx : k.succ ≤ (⟨A - 1, by omega⟩ : Fin (A + 1)) := by
              change k.val + 1 ≤ A - 1; omega
            have hG : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ ≤ max5 s / mod9M3 s := by
              refine le_trans (intervalGrid_mono_le (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA) hle_idx) (le_of_eq ?_)
              dsimp only [mod3BranchGrid]
              simp [show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega]
            simp only [hG, show 2 ≤ A - k.val by omega, ↓reduceIte]
        · simp only [ha2, ↓reduceIte]
          have ha3 : 3 ≤ a := by omega
          have hpow27 : (1 / mod9M3 s) / (3 : ℚ) ^ a ≤ 1 / (27 * mod9M3 s) := by
            have h27 : (1 / mod9M3 s) / (3 : ℚ) ^ 3 = 1 / (27 * mod9M3 s) := by ring
            rw [← h27]
            exact div_le_div_of_nonneg_left (le_of_lt hc3_pos) (by positivity)
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) ha3)
          by_cases hk1 : k.val = A - 1
          · have hG : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ = s_br / mod9M3 s := by
              dsimp only [mod3BranchGrid, Fin.val_succ]
              simp [hk1, show ¬ (A - 1 + 1 ≤ A - 2) by omega]
            rw [hG]
            have hlt : (1 / mod9M3 s) / (3 : ℚ) ^ a < s_br / mod9M3 s := by linarith [hord.2.2.2.2.2.2]
            simp only [not_le.mpr hlt, show ¬ (a ≤ A - k.val) by omega, ↓reduceIte]
          · by_cases hk2 : k.val = A - 2
            · have hG : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ = max5 s / mod9M3 s := by
                dsimp only [mod3BranchGrid, Fin.val_succ]
                simp [hk2, show A - 2 + 1 = A - 1 by omega, show ¬ (A - 1 = 0) by omega,
                  show ¬ (A - 1 ≤ A - 2) by omega]
              rw [hG]
              have hlt : (1 / mod9M3 s) / (3 : ℚ) ^ a < max5 s / mod9M3 s := by linarith [hord.2.2.2.2.2.2]
              simp only [not_le.mpr hlt, show ¬ (a ≤ A - k.val) by omega, ↓reduceIte]
            · have hle2 : k.val + 1 ≤ A - 2 := by omega
              have hG : (mod3BranchGrid s s_br A hs (le_of_lt hbr) hA).b k.succ
                  = (1 / mod9M3 s) / (3 : ℚ) ^ (A - k.val) := by
                dsimp only [mod3BranchGrid, Fin.val_succ]
                simp only [show ¬ (k.val + 1 = 0) by omega, hle2, ↓reduceIte]
                have hsub : A + 1 - (k.val + 1) = A - k.val := by omega
                rw [hsub]
              rw [hG]
              by_cases hale : a ≤ A - k.val
              · have hpow : (3 : ℚ) ^ a ≤ (3 : ℚ) ^ (A - k.val) := pow_le_pow_right₀ (by norm_num) hale
                have hdiv : (1 / mod9M3 s) / (3 : ℚ) ^ (A - k.val) ≤ (1 / mod9M3 s) / (3 : ℚ) ^ a :=
                  div_le_div_of_nonneg_left (le_of_lt hc3_pos) (by positivity) hpow
                simp only [hale, hdiv, ↓reduceIte]
              · have hgt : A - k.val < a := Nat.lt_of_not_le hale
                have hpow : (3 : ℚ) ^ (A - k.val) < (3 : ℚ) ^ a := pow_lt_pow_right₀ (by norm_num) hgt
                have hdiv : (1 / mod9M3 s) / (3 : ℚ) ^ a < (1 / mod9M3 s) / (3 : ℚ) ^ (A - k.val) :=
                  div_lt_div_of_pos_left hc3_pos (by positivity) hpow
                simp only [hale, not_le.mpr hdiv, ↓reduceIte]
    · simp only [hz, ↓reduceIte, false_and, not_le.mpr hG_pos]

private lemma prod3_subprob_hinge_alignment
    {α1 α2 α3 ι : Type*} [Fintype α1] [Fintype α2] [Fintype α3] [Fintype ι]
    (μ1 : FinProb α1) (μ2 : FinProb α2) (μ3 : FinProb α3)
    (E1 : α1 → Prop) [DecidablePred E1] (E2 : α2 → Prop) [DecidablePred E2]
    (E3 : α3 → Prop) [DecidablePred E3]
    (Q1 Q2 Q3 : ℚ) (G1 : IntervalGrid Q1) (G2 : IntervalGrid Q2) (G3 : IntervalGrid Q3)
    (hQ1 : μ1.prob E1 = Q1) (hQ2 : μ2.prob E2 = Q2) (hQ3 : μ3.prob E3 = Q3)
    (w : ι → ℚ) (hw : ∀ k, 0 ≤ w k)
    (I1 : ι → α1 → Prop) [∀ k, DecidablePred (I1 k)]
    (I2 : ι → α2 → Prop) [∀ k, DecidablePred (I2 k)]
    (I3 : ι → α3 → Prop) [∀ k, DecidablePred (I3 k)]
    (c1 c2 c3 : ι → ℚ)
    (hc1 : ∀ k, μ1.prob (fun x => E1 x ∧ I1 k x) ≤ c1 k) (hcov1 : ∀ k, G1.covers (c1 k))
    (hc2 : ∀ k, μ2.prob (fun x => E2 x ∧ I2 k x) ≤ c2 k) (hcov2 : ∀ k, G2.covers (c2 k))
    (hc3 : ∀ k, μ3.prob (fun x => E3 x ∧ I3 k x) ≤ c3 k) (hcov3 : ∀ k, G3.covers (c3 k))
    (t : ℚ) :
    ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
      ∑ x2 ∈ Finset.univ.filter E2, μ2.pmf x2 *
        ∑ x3 ∈ Finset.univ.filter E3, μ3.pmf x3 *
          hinge ((∑ k : ι, w k * indQ (I1 k x1) * indQ (I2 k x2) * indQ (I3 k x3)) - t)
      ≤ ∑ j1 : Fin G1.m, G1.len j1 *
          ∑ j2 : Fin G2.m, G2.len j2 *
            ∑ j3 : Fin G3.m, G3.len j3 *
              hinge ((∑ k : ι, w k * indQ (G1.b j1.succ ≤ c1 k)
                * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t) := by
  have h23 :
      ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
        ∑ x2 ∈ Finset.univ.filter E2, μ2.pmf x2 *
          ∑ x3 ∈ Finset.univ.filter E3, μ3.pmf x3 *
            hinge ((∑ k : ι, w k * indQ (I1 k x1) * indQ (I2 k x2) * indQ (I3 k x3)) - t)
      ≤ ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
          ∑ j2 : Fin G2.m, G2.len j2 *
            ∑ j3 : Fin G3.m, G3.len j3 *
              hinge ((∑ k : ι, (w k * indQ (I1 k x1))
                * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t) :=
    Finset.sum_le_sum fun x1 _ => mul_le_mul_of_nonneg_left
      (prod2_subprob_hinge_alignment μ2 μ3 E2 E3 Q2 Q3 G2 G3 hQ2 hQ3
        (fun k => w k * indQ (I1 k x1)) (fun k => mul_nonneg (hw k) (indQ_nonneg _))
        I2 I3 c2 c3 hc2 hcov2 hc3 hcov3 t) (μ1.nonneg x1)
  have hswap1 : ∀ (F : α1 → Fin G2.m → Fin G3.m → ℚ),
      (∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
        ∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 * F x1 j2 j3)
      = ∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
          ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 * F x1 j2 j3 := by
    intro F
    calc _ = ∑ x1 ∈ Finset.univ.filter E1,
              ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
                μ1.pmf x1 * G2.len q.1 * G3.len q.2 * F x1 q.1 q.2 := by
            simp only [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun j2 _ =>
              Finset.sum_congr rfl fun j3 _ => by ring
      _ = ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
            ∑ x1 ∈ Finset.univ.filter E1,
              μ1.pmf x1 * G2.len q.1 * G3.len q.2 * F x1 q.1 q.2 := Finset.sum_comm
      _ = _ := by
            simp only [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ =>
              Finset.sum_congr rfl fun x1 _ => by ring
  have hswap2 : ∀ (F : Fin G1.m → Fin G2.m → Fin G3.m → ℚ),
      (∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
        ∑ j1 : Fin G1.m, G1.len j1 * F j1 j2 j3)
      = ∑ j1 : Fin G1.m, G1.len j1 *
          ∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 * F j1 j2 j3 := by
    intro F
    calc _ = ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
              ∑ j1 : Fin G1.m, G1.len j1 * G2.len q.1 * G3.len q.2 * F j1 q.1 q.2 := by
            simp only [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ =>
              Finset.sum_congr rfl fun j1 _ => by ring
      _ = ∑ j1 : Fin G1.m,
            ∑ q ∈ (Finset.univ : Finset (Fin G2.m)) ×ˢ (Finset.univ : Finset (Fin G3.m)),
              G1.len j1 * G2.len q.1 * G3.len q.2 * F j1 q.1 q.2 := Finset.sum_comm
      _ = _ := by
            simp only [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ =>
              Finset.sum_congr rfl fun j3 _ => by ring
  refine le_trans h23 ?_
  rw [hswap1]
  have h1 :
      (∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
        ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
          hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) * indQ (I1 k x1)) - t))
      ≤ ∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
          ∑ j1 : Fin G1.m, G1.len j1 *
            hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k))
              * indQ (G1.b j1.succ ≤ c1 k)) - t) :=
    Finset.sum_le_sum fun j2 _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j3 _ => mul_le_mul_of_nonneg_left
        (subprob_hinge_alignment μ1 E1 I1
          (fun k => w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) c1 Q1 G1 t
          hQ1 (fun k => mul_nonneg (mul_nonneg (hw k) (indQ_nonneg _)) (indQ_nonneg _)) hc1 hcov1)
        (intervalGrid_len_nonneg G3 j3)) (intervalGrid_len_nonneg G2 j2)
  have hrewL :
      (∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
        ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
          hinge ((∑ k : ι, (w k * indQ (I1 k x1)) * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) - t))
      = (∑ j2 : Fin G2.m, G2.len j2 * ∑ j3 : Fin G3.m, G3.len j3 *
          ∑ x1 ∈ Finset.univ.filter E1, μ1.pmf x1 *
            hinge ((∑ k : ι, (w k * indQ (G2.b j2.succ ≤ c2 k) * indQ (G3.b j3.succ ≤ c3 k)) * indQ (I1 k x1)) - t)) :=
    Finset.sum_congr rfl fun j2 _ => congrArg _ (Finset.sum_congr rfl fun j3 _ =>
      congrArg _ (Finset.sum_congr rfl fun x1 _ => congrArg _
        (congrArg hinge (congrArg (· - t) (Finset.sum_congr rfl fun k _ => by ring)))))
  rw [hrewL]
  refine le_trans h1 ?_
  rw [hswap2]
  exact le_of_eq (Finset.sum_congr rfl fun j1 _ => congrArg _ (Finset.sum_congr rfl fun j2 _ =>
    congrArg _ (Finset.sum_congr rfl fun j3 _ => congrArg _
      (congrArg hinge (congrArg (· - t) (Finset.sum_congr rfl fun k _ => by ring))))))

-- ============================================================================
-- Master Case-2 G45 Branch-Aligned Hinge Bound (Truncated at Arbitrary Cutoffs)
-- ============================================================================

private def truncStageCount4 (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q : ℕ) (S : Finset Row)
    (A_c B5_c B1_c B2_c : ℕ) (x : HeadSpace4 (headTuple4 p₁ p₂) H S) (e : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (min (H 0) A_c + 1),
    ∑ b5 ∈ Finset.range (min (H 1) B5_c + 1),
      ∑ b1 ∈ Finset.range (min (H 2) B1_c + 1),
        ∑ b2 ∈ Finset.range (min (H 3) B2_c + 1),
          indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e
                ∧ ActiveOnHead4 (headTuple4 p₁ p₂) H S x c)

private lemma case2_cyl3_branch_cap {S : Finset Row} {p₁ p₂ : ℕ} {H : Fin 4 → ℕ}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (E3 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} → Prop) [DecidablePred E3]
    (rBr : ℕ) (s_br : ℚ) (hQ : (primeSurvProb 3 (H 0) S (hne 0)).prob E3 = s_br / mod9M3 D.s)
    (hE3_mod3 : ∀ u, E3 u → u.1.val % 3 = rBr) (_hrBr : rBr < 3)
    (a : ℕ) (haH : a ≤ H 0) (r : ℤ) :
    (primeSurvProb 3 (H 0) S (hne 0)).prob
        (fun u => E3 u ∧ (((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r))
      ≤ if a = 0 then s_br / mod9M3 D.s
        else if (3 : ℤ) ∣ (rBr : ℤ) - r then
          (if a = 1 then s_br / mod9M3 D.s
           else if a = 2 then max5 D.s / mod9M3 D.s
           else (1 / mod9M3 D.s) / (3 : ℚ) ^ a)
        else 0 := by
  have hM3_pos : 0 < mod9M3 D.s := by linarith [(clause2a_mod9_ordering D.s D.s_valid).1]
  by_cases ha0 : a = 0
  · subst ha0; simp only [↓reduceIte, pow_zero, Nat.cast_one, one_dvd, and_true]; exact le_of_eq hQ
  · simp only [ha0, ↓reduceIte]
    by_cases h3r : (3 : ℤ) ∣ (rBr : ℤ) - r
    · simp only [h3r, ↓reduceIte]
      by_cases ha1eq : a = 1
      · subst ha1eq; simp only [↓reduceIte]
        rw [← hQ]; exact finprob_prob_mono _ _ _ fun u hu => hu.1
      · simp only [ha1eq, ↓reduceIte]
        by_cases ha2 : a = 2
        · subst ha2; simp only [↓reduceIte]
          by_cases hex : ∃ i : Fin 5, (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - r
          · rcases hex with ⟨i0, hi0⟩
            have hsub : (primeSurvProb 3 (H 0) S (hne 0)).prob
                (fun u => E3 u ∧ (((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r))
                ≤ (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i0).val) := by
              refine finprob_prob_mono _ _ _ fun u ⟨_, hd9⟩ => ?_
              have h9u : (9 : ℤ) ∣ (u.1.val : ℤ) - r := by simpa using hd9
              have hdiff : (9 : ℤ) ∣ (u.1.val : ℤ) - ((D.rCell i0).val : ℤ) := by
                have := dvd_sub h9u hi0; simpa using this
              have hlt := (D.rCell i0).isLt; omega
            rw [case2_cell_prob D i0] at hsub
            refine le_trans hsub ?_
            unfold mod9Q
            have hle5 : D.s i0 ≤ max5 D.s := by
              unfold max5; fin_cases i0
              · exact le_max_left _ _
              · exact le_trans (le_max_left _ _) (le_max_right _ _)
              · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
              · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
              · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            exact div_le_div_of_nonneg_right hle5 (le_of_lt hM3_pos)
          · have hz : (primeSurvProb 3 (H 0) S (hne 0)).prob
                (fun u => E3 u ∧ (((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)) = 0 := by
              unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
              exfalso
              have h9u : (9 : ℤ) ∣ (u.1.val : ℤ) - r := by simpa using (Finset.mem_filter.mp hu).2.2
              rcases D.rCell_exhaust u.1 u.2 with ⟨i0, hi0⟩
              apply hex; refine ⟨i0, ?_⟩
              have hdiff : (9 : ℤ) ∣ ((D.rCell i0).val : ℤ) - (u.1.val : ℤ) :=
                ⟨-((u.1.val / 9 : ℕ) : ℤ), by omega⟩
              simpa using dvd_add hdiff h9u
            rw [hz]; exact div_nonneg (by linarith [(clause2a_mod9_ordering D.s D.s_valid).2.2.1]) (le_of_lt hM3_pos)
        · simp only [ha2, ↓reduceIte]
          refine le_trans (finprob_prob_mono _ _ _ fun u hu => hu.2) ?_
          exact case2_cyl3_hi D a haH r
    · simp only [h3r, ↓reduceIte]
      have hz : (primeSurvProb 3 (H 0) S (hne 0)).prob
          (fun u => E3 u ∧ (((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)) = 0 := by
        unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
        exfalso; rcases (Finset.mem_filter.mp hu).2 with ⟨huE, hda⟩
        have h3d : (3 : ℤ) ∣ (u.1.val : ℤ) - r :=
          dvd_trans (by exact_mod_cast dvd_pow_self 3 ha0) hda
        have hmod : u.1.val % 3 = rBr := hE3_mod3 u huE
        apply h3r
        have hdiff : (3 : ℤ) ∣ (rBr : ℤ) - (u.1.val : ℤ) := ⟨-((u.1.val / 3 : ℕ) : ℤ), by omega⟩
        simpa using dvd_add hdiff h3d
      rw [hz]

private lemma sum_idx_le_boxA0_plus {m0 m1 m2 m3 : ℕ}
    (z : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b5 b1 b2, Decidable (z a b5 b1 b2)]
    (z_idx : Fin (m0 + 1) × Fin (m1 + 1) × Fin (m2 + 1) × Fin (m3 + 1) → Prop)
    [∀ idx, Decidable (z_idx idx)]
    (hz_imp : ∀ idx, 1 ≤ idx.1.val → z_idx idx → z idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)
    (lv3 lv5 lv1 lv2 : ℕ) :
    (∑ idx : Fin (m0 + 1) × Fin (m1 + 1) × Fin (m2 + 1) × Fin (m3 + 1),
      indQ ((idx.1.val = 0 ∨ z_idx idx) ∧ idx.1.val ≤ lv3)
        * indQ (idx.2.1.val ≤ lv5) * indQ (idx.2.2.1.val ≤ lv1) * indQ (idx.2.2.2.val ≤ lv2))
    ≤ boxA0 lv5 lv1 lv2
      + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
          ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2) := by
  have hprod : (∑ idx : Fin (m0 + 1) × Fin (m1 + 1) × Fin (m2 + 1) × Fin (m3 + 1),
      indQ ((idx.1.val = 0 ∨ z_idx idx) ∧ idx.1.val ≤ lv3)
        * indQ (idx.2.1.val ≤ lv5) * indQ (idx.2.2.1.val ≤ lv1) * indQ (idx.2.2.2.val ≤ lv2))
      = ∑ a : Fin (m0 + 1), ∑ b5 : Fin (m1 + 1), ∑ b1 : Fin (m2 + 1), ∑ b2 : Fin (m3 + 1),
          indQ ((a.val = 0 ∨ z_idx (a, b5, b1, b2)) ∧ a.val ≤ lv3)
            * indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2) := by
    simp only [Fintype.sum_prod_type]
  rw [hprod]
  have hpt : ∀ a : Fin (m0 + 1), ∀ b5 : Fin (m1 + 1), ∀ b1 : Fin (m2 + 1), ∀ b2 : Fin (m3 + 1),
      indQ ((a.val = 0 ∨ z_idx (a, b5, b1, b2)) ∧ a.val ≤ lv3)
        * indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
      ≤ (if a.val = 0 then indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
         else indQ (a.val ≤ lv3) * indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
              * indQ (z a.val b5.val b1.val b2.val)) := by
    intro a b5 b1 b2
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceIte, true_or, Nat.zero_le, and_self, indQ, one_mul]; exact le_rfl
    · simp only [ha0, ↓reduceIte, false_or]
      have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero ha0
      unfold indQ
      by_cases h1 : z_idx (a, b5, b1, b2) <;> by_cases h2 : a.val ≤ lv3 <;>
        by_cases h3 : b5.val ≤ lv5 <;> by_cases h4 : b1.val ≤ lv1 <;> by_cases h5 : b2.val ≤ lv2
      · have hz' := hz_imp (a, b5, b1, b2) ha1 h1; simp [h1, h2, h3, h4, h5, hz']
      all_goals (simp [h1, h2, h3, h4, h5]; try (split_ifs <;> norm_num))
  refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b5 _ =>
    Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => hpt a b5 b1 b2) ?_
  have hsplit0 : (Finset.univ : Finset (Fin (m0 + 1))) = insert (0 : Fin (m0 + 1)) (Finset.univ.erase (0 : Fin (m0 + 1))) :=
    (Finset.insert_erase (Finset.mem_univ (0 : Fin (m0 + 1)))).symm
  rw [hsplit0, Finset.sum_insert (Finset.notMem_erase (0 : Fin (m0 + 1)) _)]
  have h0_part :
      (∑ b5 : Fin (m1 + 1), ∑ b1 : Fin (m2 + 1), ∑ b2 : Fin (m3 + 1),
        indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2))
      ≤ boxA0 lv5 lv1 lv2 := by
    rw [← sum3_factor]; unfold boxA0
    have hcnt : ∀ (m lv : ℕ), ∑ b : Fin (m + 1), indQ (b.val ≤ lv) ≤ ((1 + lv : ℕ) : ℚ) := by
      intro m lv
      have hrew : ∑ b : Fin (m + 1), indQ (b.val ≤ lv) = ((Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv)).card : ℚ) := by
        unfold indQ; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin (m + 1) => b.val ≤ lv)]
        have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv), (if b.val ≤ lv then (1 : ℚ) else 0)
            = ((Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv)).card : ℚ) := by
          have hc : ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv), (if b.val ≤ lv then (1 : ℚ) else 0)
              = ∑ _b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv), (1 : ℚ) :=
            Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_filter.mp hb).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => ¬ b.val ≤ lv), (if b.val ≤ lv then (1 : ℚ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_filter.mp hb).2]
        rw [h1, h2, add_zero]
      rw [hrew]
      have hcard : (Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv)).card ≤ 1 + lv := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        refine (Finset.card_le_card (t := Finset.range (1 + lv)) fun n hn => ?_).trans (by simp)
        rcases Finset.mem_image.mp hn with ⟨b, hb, rfl⟩
        exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hb).2; omega)
      exact_mod_cast hcard
    have h5 := hcnt m1 lv5; have h1 := hcnt m2 lv1; have h2 := hcnt m3 lv2
    have nn5 : 0 ≤ ∑ b : Fin (m1 + 1), indQ (b.val ≤ lv5) := Finset.sum_nonneg fun _ _ => indQ_nonneg _
    have nn1 : 0 ≤ ∑ b : Fin (m2 + 1), indQ (b.val ≤ lv1) := Finset.sum_nonneg fun _ _ => indQ_nonneg _
    have nn2 : 0 ≤ ∑ b : Fin (m3 + 1), indQ (b.val ≤ lv2) := Finset.sum_nonneg fun _ _ => indQ_nonneg _
    exact mul_le_mul (mul_le_mul h5 h1 nn1 (by positivity)) h2 nn2 (by positivity)
  have hpos_part :
      (∑ a ∈ Finset.univ.erase (0 : Fin (m0 + 1)), ∑ b5 : Fin (m1 + 1), ∑ b1 : Fin (m2 + 1), ∑ b2 : Fin (m3 + 1),
        (if a.val = 0 then indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
         else indQ (a.val ≤ lv3) * indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
              * indQ (z a.val b5.val b1.val b2.val)))
      ≤ ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
          ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2) := by
    have h1 : ∀ {m lo hi : ℕ} (g : ℕ → ℚ), (∀ n, 0 ≤ g n) →
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => lo ≤ k.val ∧ k.val ≤ hi), g k.val)
        ≤ ∑ n ∈ Finset.Icc lo hi, g n := by
      intro m lo hi g hg
      rw [← Finset.sum_image (f := g) (g := Fin.val) (fun a _ b _ h => Fin.ext h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => hg _)
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
    have hrew_a : ∀ a ∈ Finset.univ.erase (0 : Fin (m0 + 1)),
        (∑ b5 : Fin (m1 + 1), ∑ b1 : Fin (m2 + 1), ∑ b2 : Fin (m3 + 1),
          (if a.val = 0 then indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
           else indQ (a.val ≤ lv3) * indQ (b5.val ≤ lv5) * indQ (b1.val ≤ lv1) * indQ (b2.val ≤ lv2)
                * indQ (z a.val b5.val b1.val b2.val)))
        = indQ (a.val ≤ lv3) * (∑ b5 : Fin (m1 + 1), indQ (b5.val ≤ lv5) *
            ∑ b1 : Fin (m2 + 1), indQ (b1.val ≤ lv1) *
              ∑ b2 : Fin (m3 + 1), indQ (b2.val ≤ lv2) * indQ (z a.val b5.val b1.val b2.val)) := by
      intro a ha
      have hne0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp only [hne0, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b5 _ => Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
    rw [Finset.sum_congr rfl hrew_a]
    have hbind : ∀ {m lv : ℕ} (g : ℕ → ℚ), (∀ n, 0 ≤ g n) →
        ∑ b : Fin (m + 1), indQ (b.val ≤ lv) * g b.val ≤ ∑ n ∈ Finset.range (lv + 1), g n := by
      intro m lv g hg
      have heq : ∑ b : Fin (m + 1), indQ (b.val ≤ lv) * g b.val
          = ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => 0 ≤ b.val ∧ b.val ≤ lv), g b.val := by
        unfold indQ
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin (m + 1) => b.val ≤ lv)]
        have ha : ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv), (if b.val ≤ lv then 1 else 0) * g b.val
            = ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => 0 ≤ b.val ∧ b.val ≤ lv), g b.val := by
          have hfeq : Finset.univ.filter (fun b : Fin (m + 1) => b.val ≤ lv)
              = Finset.univ.filter (fun b : Fin (m + 1) => 0 ≤ b.val ∧ b.val ≤ lv) := by ext b; simp
          rw [hfeq]; exact Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_filter.mp hb).2.2]
        have hb : ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => ¬ b.val ≤ lv), (if b.val ≤ lv then 1 else 0) * g b.val = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_filter.mp hb).2]
        rw [ha, hb, add_zero]
      rw [heq]
      have hIcc : Finset.Icc 0 lv = Finset.range (lv + 1) := by ext n; simp only [Finset.mem_Icc, Finset.mem_range]; omega
      rw [← hIcc]; exact h1 g hg
    have ha_inner : ∀ a ∈ Finset.univ.erase (0 : Fin (m0 + 1)),
        indQ (a.val ≤ lv3) * (∑ b5 : Fin (m1 + 1), indQ (b5.val ≤ lv5) *
            ∑ b1 : Fin (m2 + 1), indQ (b1.val ≤ lv1) *
              ∑ b2 : Fin (m3 + 1), indQ (b2.val ≤ lv2) * indQ (z a.val b5.val b1.val b2.val))
        ≤ indQ (a.val ≤ lv3) * (∑ b5 ∈ Finset.range (lv5 + 1),
            ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a.val b5 b1 b2)) := by
      intro a _
      refine mul_le_mul_of_nonneg_left ?_ (indQ_nonneg _)
      refine le_trans (Finset.sum_le_sum fun b5 _ => mul_le_mul_of_nonneg_left
        (le_trans (Finset.sum_le_sum fun b1 _ => mul_le_mul_of_nonneg_left
          (hbind (fun b2 => indQ (z a.val b5.val b1.val b2)) (fun _ => indQ_nonneg _)) (indQ_nonneg _))
          (hbind (fun b1 => ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a.val b5.val b1 b2))
            (fun _ => Finset.sum_nonneg fun _ _ => indQ_nonneg _))) (indQ_nonneg _)) ?_
      exact hbind (fun b5 => ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a.val b5 b1 b2))
        (fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => indQ_nonneg _)
    refine le_trans (Finset.sum_le_sum ha_inner) ?_
    set G := fun n : ℕ => ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (lv1 + 1),
      ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z n b5 b1 b2)
    have hG_nn : ∀ n, 0 ≤ G n := fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => indQ_nonneg _
    have heq_a : ∑ a ∈ Finset.univ.erase (0 : Fin (m0 + 1)), indQ (a.val ≤ lv3) * G a.val
        = ∑ a ∈ Finset.univ.filter (fun a : Fin (m0 + 1) => 1 ≤ a.val ∧ a.val ≤ lv3), G a.val := by
      unfold indQ
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin (m0 + 1))) (fun a => a.val ≤ lv3)]
      have ha : ∑ a ∈ (Finset.univ.erase (0 : Fin (m0 + 1))).filter (fun a => a.val ≤ lv3),
          (if a.val ≤ lv3 then 1 else 0) * G a.val
          = ∑ a ∈ Finset.univ.filter (fun a : Fin (m0 + 1) => 1 ≤ a.val ∧ a.val ≤ lv3), G a.val := by
        have hfeq : (Finset.univ.erase (0 : Fin (m0 + 1))).filter (fun a => a.val ≤ lv3)
            = Finset.univ.filter (fun a : Fin (m0 + 1) => 1 ≤ a.val ∧ a.val ≤ lv3) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, ne_eq, Fin.ext_iff, Fin.val_zero]
          constructor <;> (rintro ⟨h1', h2'⟩; exact ⟨by omega, h2'⟩)
        rw [hfeq]; exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2.2]
      have hb : ∑ a ∈ (Finset.univ.erase (0 : Fin (m0 + 1))).filter (fun a => ¬ a.val ≤ lv3),
          (if a.val ≤ lv3 then 1 else 0) * G a.val = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
      rw [ha, hb, add_zero]
    rw [heq_a]; exact h1 G hG_nn
  simp only [Fin.val_zero, ↓reduceIte]
  exact add_le_add h0_part hpos_part

private lemma case2_G45_box_split {S : Finset Row} {p₁ p₂ : ℕ} {H : Fin 4 → ℕ}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (F : HeadSpace4 (headTuple4 p₁ p₂) H S → ℚ) :
    let P := headTuple4 p₁ p₂
    let μ0 := primeSurvProb 3 (H 0) S (hne 0)
    let μ1 := primeSurvProb 5 (H 1) S (hne 1)
    let μ2 := primeSurvProb p₁ (H 2) S (hne 2)
    let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
    ∑ x ∈ Finset.univ.filter D.G45, (crtFibreMeasure4 P H S hne).pmf x * F x
      = (∑ x0 ∈ Finset.univ.filter (fun u => u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val), μ0.pmf x0 *
          ∑ x1 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) u), μ1.pmf x1 *
            ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), μ2.pmf x2 *
              ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), μ3.pmf x3 * F ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)))
        + (∑ x0 ∈ Finset.univ.filter (fun u => u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val), μ0.pmf x0 *
            ∑ x1 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ cell45RemovalEvent (H 1) S (D.rCell 0) u), μ1.pmf x1 *
              ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), μ2.pmf x2 *
                ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), μ3.pmf x3 * F ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)))
        + (∑ x0 ∈ Finset.univ.filter (fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val), μ0.pmf x0 *
            ∑ x1 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rB u), μ1.pmf x1 *
              ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rB u), μ2.pmf x2 *
                ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rB u), μ3.pmf x3 * F ((headSpace4Equiv P H S).symm (x0, x1, x2, x3))) := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let μ0 := primeSurvProb 3 (H 0) S (hne 0)
  let μ1 := primeSurvProb 5 (H 1) S (hne 1)
  let μ2 := primeSurvProb p₁ (H 2) S (hne 2)
  let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val :=
    fun i j hij h => hij (D.rCell_inj (Fin.ext h))
  have hfilt : ∀ {α : Type} [Fintype α] (P' : α → Prop) [DecidablePred P'] (g : α → ℚ),
      ∑ a ∈ Finset.univ.filter P', g a = ∑ a : α, indQ (P' a) * g a := by
    intro α _ P' _ g; unfold indQ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P' (fun a => (if P' a then 1 else 0) * g a)]
    have h1 : ∑ a ∈ Finset.univ.filter P', (if P' a then (1 : ℚ) else 0) * g a = ∑ a ∈ Finset.univ.filter P', g a :=
      Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ P' a), (if P' a then (1 : ℚ) else 0) * g a = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    rw [h1, h2, add_zero]
  have hind_box : ∀ (A0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} → Prop) [DecidablePred A0]
      (A1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} → Prop) [DecidablePred A1]
      (A2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S} → Prop) [DecidablePred A2]
      (A3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S} → Prop) [DecidablePred A3]
      (G : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} →
           {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} →
           {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S} →
           {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S} → ℚ),
      (∑ x0 ∈ Finset.univ.filter A0, μ0.pmf x0 *
        ∑ x1 ∈ Finset.univ.filter A1, μ1.pmf x1 *
          ∑ x2 ∈ Finset.univ.filter A2, μ2.pmf x2 *
            ∑ x3 ∈ Finset.univ.filter A3, μ3.pmf x3 * G x0 x1 x2 x3)
      = ∑ x0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}, μ0.pmf x0 *
          ∑ x1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}, μ1.pmf x1 *
            ∑ x2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S}, μ2.pmf x2 *
              ∑ x3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}, μ3.pmf x3 *
                (indQ (A0 x0) * indQ (A1 x1) * indQ (A2 x2) * indQ (A3 x3) * G x0 x1 x2 x3) := by
    intro A0 _ A1 _ A2 _ A3 _ G
    have hmove : ∀ a b c d : ℚ, a * (b * (c * d)) = c * (a * b * d) := fun _ _ _ _ => by ring
    rw [hfilt A0]; refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [mul_left_comm]; refine congrArg (μ0.pmf x0 * ·) ?_
    rw [hfilt A1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [hmove]; refine congrArg (μ1.pmf x1 * ·) ?_
    rw [hfilt A2, Finset.mul_sum]; refine Finset.sum_congr rfl fun x2 _ => ?_
    rw [hmove]; refine congrArg (μ2.pmf x2 * ·) ?_
    rw [hfilt A3, Finset.mul_sum]; refine Finset.sum_congr rfl fun x3 _ => by ring
  let G0 (x0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S})
      (x1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S})
      (x2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S})
      (x3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) : ℚ :=
    F ((headSpace4Equiv P H S).symm (x0, x1, x2, x3))
  change _ = (∑ x0 ∈ _, μ0.pmf x0 * ∑ x1 ∈ _, μ1.pmf x1 * ∑ x2 ∈ _, μ2.pmf x2 * ∑ x3 ∈ _, μ3.pmf x3 * G0 x0 x1 x2 x3)
    + (∑ x0 ∈ _, μ0.pmf x0 * ∑ x1 ∈ _, μ1.pmf x1 * ∑ x2 ∈ _, μ2.pmf x2 * ∑ x3 ∈ _, μ3.pmf x3 * G0 x0 x1 x2 x3)
    + (∑ x0 ∈ _, μ0.pmf x0 * ∑ x1 ∈ _, μ1.pmf x1 * ∑ x2 ∈ _, μ2.pmf x2 * ∑ x3 ∈ _, μ3.pmf x3 * G0 x0 x1 x2 x3)
  rw [hind_box _ _ _ _ G0, hind_box _ _ _ _ G0, hind_box _ _ _ _ G0]
  have hadd4 : ∀ (A B : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} →
      {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} →
      {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S} →
      {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S} → ℚ),
      (∑ x0, μ0.pmf x0 * ∑ x1, μ1.pmf x1 * ∑ x2, μ2.pmf x2 * ∑ x3, μ3.pmf x3 * A x0 x1 x2 x3)
      + (∑ x0, μ0.pmf x0 * ∑ x1, μ1.pmf x1 * ∑ x2, μ2.pmf x2 * ∑ x3, μ3.pmf x3 * B x0 x1 x2 x3)
      = ∑ x0, μ0.pmf x0 * ∑ x1, μ1.pmf x1 * ∑ x2, μ2.pmf x2 * ∑ x3, μ3.pmf x3 * (A x0 x1 x2 x3 + B x0 x1 x2 x3) := by
    intro A B
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]; refine congrArg _ (Finset.sum_congr rfl fun x1 _ => ?_)
    rw [← mul_add, ← Finset.sum_add_distrib]; refine congrArg _ (Finset.sum_congr rfl fun x2 _ => ?_)
    rw [← mul_add, ← Finset.sum_add_distrib]; refine congrArg _ (Finset.sum_congr rfl fun x3 _ => by ring)
  rw [hadd4, hadd4]
  have hL : ∑ x ∈ Finset.univ.filter D.G45, (crtFibreMeasure4 P H S hne).pmf x * F x
      = ∑ x : HeadSpace4 P H S, (crtFibreMeasure4 P H S hne).pmf x * (indQ (D.G45 x) * F x) := by
    unfold indQ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ D.G45]
    have h1 : ∑ x ∈ Finset.univ.filter D.G45, (crtFibreMeasure4 P H S hne).pmf x * ((if D.G45 x then 1 else 0) * F x)
        = ∑ x ∈ Finset.univ.filter D.G45, (crtFibreMeasure4 P H S hne).pmf x * F x :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ D.G45 x),
        (crtFibreMeasure4 P H S hne).pmf x * ((if D.G45 x then 1 else 0) * F x) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [h1, h2, add_zero]
  rw [hL, crtFibreMeasure4_sum_fubini]
  change ∑ x0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}, μ0.pmf x0 *
      ∑ x1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}, μ1.pmf x1 *
        ∑ x2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S}, μ2.pmf x2 *
          ∑ x3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}, μ3.pmf x3 *
            (indQ (D.G45 ((headSpace4Equiv P H S).symm (x0, x1, x2, x3))) * G0 x0 x1 x2 x3) = _
  refine Finset.sum_congr rfl fun x0 _ => congrArg _ (Finset.sum_congr rfl fun x1 _ =>
    congrArg _ (Finset.sum_congr rfl fun x2 _ => congrArg _ (Finset.sum_congr rfl fun x3 _ => ?_)))
  have hdisj_RB : ¬ ((x0.1.val % 9 = (D.rCell 0).val ∨ x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val)
      ∧ (x0.1.val % 9 = (D.rCell 3).val ∨ x0.1.val % 9 = (D.rCell 4).val)) := by
    rintro ⟨h0 | h1 | h2, h3 | h4⟩
    · exact hcell_ne 0 3 (by decide) (h0.symm.trans h3)
    · exact hcell_ne 0 4 (by decide) (h0.symm.trans h4)
    · exact hcell_ne 1 3 (by decide) (h1.symm.trans h3)
    · exact hcell_ne 1 4 (by decide) (h1.symm.trans h4)
    · exact hcell_ne 2 3 (by decide) (h2.symm.trans h3)
    · exact hcell_ne 2 4 (by decide) (h2.symm.trans h4)
  have hdisj_0Rc : ¬ (x0.1.val % 9 = (D.rCell 0).val ∧ (x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val)) := by
    rintro ⟨h0, h1 | h2⟩
    · exact hcell_ne 0 1 (by decide) (h0.symm.trans h1)
    · exact hcell_ne 0 2 (by decide) (h0.symm.trans h2)
  have hpt2 : indQ (D.G45 ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)))
      = indQ (x0.1.val % 9 = (D.rCell 0).val ∨ x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val)
          * indQ (¬ branchRemovalEvent 5 (H 1) S D.rR x1 ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) x1)
          * indQ (¬ branchRemovalEvent p₁ (H 2) S D.rR x2) * indQ (¬ branchRemovalEvent p₂ (H 3) S D.rR x3)
        + indQ (x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val)
          * indQ (¬ branchRemovalEvent 5 (H 1) S D.rR x1 ∧ cell45RemovalEvent (H 1) S (D.rCell 0) x1)
          * indQ (¬ branchRemovalEvent p₁ (H 2) S D.rR x2) * indQ (¬ branchRemovalEvent p₂ (H 3) S D.rR x3)
        + indQ (x0.1.val % 9 = (D.rCell 3).val ∨ x0.1.val % 9 = (D.rCell 4).val)
          * indQ (¬ branchRemovalEvent 5 (H 1) S D.rB x1)
          * indQ (¬ branchRemovalEvent p₁ (H 2) S D.rB x2) * indQ (¬ branchRemovalEvent p₂ (H 3) S D.rB x3) := by
    unfold indQ ConcreteCase2Data.G45 concreteG45
    change (if ((x0.1.val % 9 = (D.rCell 0).val ∨ x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val)
        ∧ ¬ branchRemovalEvent 5 (H 1) S D.rR x1 ∧ ¬ branchRemovalEvent p₁ (H 2) S D.rR x2
        ∧ ¬ branchRemovalEvent p₂ (H 3) S D.rR x3
        ∧ ¬ (x0.1.val % 9 = (D.rCell 0).val ∧ cell45RemovalEvent (H 1) S (D.rCell 0) x1))
      ∨ ((x0.1.val % 9 = (D.rCell 3).val ∨ x0.1.val % 9 = (D.rCell 4).val)
        ∧ ¬ branchRemovalEvent 5 (H 1) S D.rB x1 ∧ ¬ branchRemovalEvent p₁ (H 2) S D.rB x2
        ∧ ¬ branchRemovalEvent p₂ (H 3) S D.rB x3) then (1 : ℚ) else 0) = _
    by_cases h0 : x0.1.val % 9 = (D.rCell 0).val
    · have hrc : ¬ (x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val) := fun h => hdisj_0Rc ⟨h0, h⟩
      have hb : ¬ (x0.1.val % 9 = (D.rCell 3).val ∨ x0.1.val % 9 = (D.rCell 4).val) := fun h => hdisj_RB ⟨Or.inl h0, h⟩
      simp only [hrc, hb, false_and, or_false, ↓reduceIte, zero_mul, add_zero]
      by_cases h5r : branchRemovalEvent 5 (H 1) S D.rR x1 <;>
        by_cases hc45 : cell45RemovalEvent (H 1) S (D.rCell 0) x1 <;>
        by_cases h1r : branchRemovalEvent p₁ (H 2) S D.rR x2 <;>
        by_cases h2r : branchRemovalEvent p₂ (H 3) S D.rR x3 <;>
        simp [h0, h5r, hc45, h1r, h2r]
    · by_cases hrc : x0.1.val % 9 = (D.rCell 1).val ∨ x0.1.val % 9 = (D.rCell 2).val
      · have hb : ¬ (x0.1.val % 9 = (D.rCell 3).val ∨ x0.1.val % 9 = (D.rCell 4).val) := fun h => hdisj_RB ⟨Or.inr hrc, h⟩
        simp only [h0, hrc, hb, false_and, or_false, or_true, true_and, not_false_eq_true, and_true, ↓reduceIte, one_mul, zero_mul, add_zero]
        by_cases h5r : branchRemovalEvent 5 (H 1) S D.rR x1 <;>
          by_cases hc45 : cell45RemovalEvent (H 1) S (D.rCell 0) x1 <;>
          by_cases h1r : branchRemovalEvent p₁ (H 2) S D.rR x2 <;>
          by_cases h2r : branchRemovalEvent p₂ (H 3) S D.rR x3 <;>
          simp [h5r, hc45, h1r, h2r]
      · by_cases hb : x0.1.val % 9 = (D.rCell 3).val ∨ x0.1.val % 9 = (D.rCell 4).val
        · simp only [h0, hrc, hb, false_or, false_and, true_and, ↓reduceIte, one_mul, zero_mul, zero_add]
          by_cases h5b : branchRemovalEvent 5 (H 1) S D.rB x1 <;>
            by_cases h1b : branchRemovalEvent p₁ (H 2) S D.rB x2 <;>
            by_cases h2b : branchRemovalEvent p₂ (H 3) S D.rB x3 <;>
            simp [h5b, h1b, h2b]
        · simp [h0, hrc, hb]
  rw [hpt2]; ring

private def case2ZBranch (S : Finset Row) (p₁ p₂ q e rBr a b5 b1 b2 : ℕ) : Prop :=
  1 ≤ a ∧ ∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ (3 : ℤ) ∣ (rBr : ℤ) - c.1

private instance (S : Finset Row) (p₁ p₂ q e rBr a b5 b1 b2 : ℕ) :
    Decidable (case2ZBranch S p₁ p₂ q e rBr a b5 b1 b2) := by
  unfold case2ZBranch; infer_instance

private def truncModOf (p₁ p₂ q e a b5 b1 b2 : ℕ) : ℕ :=
  3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e

private def truncHasRow (S : Finset Row) (p₁ p₂ q e a b5 b1 b2 : ℕ) : Prop :=
  ∃ c ∈ S, c.2 = truncModOf p₁ p₂ q e a b5 b1 b2

private noncomputable def truncResOf (S : Finset Row) (p₁ p₂ q e a b5 b1 b2 : ℕ) : ℤ :=
  @dite _ (truncHasRow S p₁ p₂ q e a b5 b1 b2) (Classical.propDecidable _) (fun h => (Classical.choose h).1) (fun _ => 0)

private lemma truncResOf_spec {S : Finset Row} (hS : DistinctOddModuliGtOne S)
    {p₁ p₂ q e a b5 b1 b2 : ℕ} {c : Row} (hcS : c ∈ S) (hcm : c.2 = truncModOf p₁ p₂ q e a b5 b1 b2) :
    c.1 = truncResOf S p₁ p₂ q e a b5 b1 b2 := by
  have hex : truncHasRow S p₁ p₂ q e a b5 b1 b2 := ⟨c, hcS, hcm⟩
  have hch := Classical.choose_spec hex
  have hceq : c = Classical.choose hex := by
    by_contra hne'; exact hS.2 c hcS _ hch.1 hne' (hcm.trans hch.2.symm)
  simp only [truncResOf, hex, ↓reduceDIte, hceq]

private abbrev truncIdx (H : Fin 4 → ℕ) (A_c B5_c B1_c B2_c : ℕ) : Type :=
  Fin (min (H 0) A_c + 1) × Fin (min (H 1) B5_c + 1) × Fin (min (H 2) B1_c + 1) × Fin (min (H 3) B2_c + 1)

private def truncI0 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) (u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}) : Prop :=
  truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
    ∧ (((3 ^ idx.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)

private noncomputable instance (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) : DecidablePred (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx) :=
  fun _ => Classical.propDecidable _

private def truncI1 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) (u : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}) : Prop :=
  truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
    ∧ (((5 ^ idx.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)

private noncomputable instance (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) : DecidablePred (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx) :=
  fun _ => Classical.propDecidable _

private def truncI2 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) (u : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S}) : Prop :=
  truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
    ∧ (((p₁ ^ idx.2.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)

private noncomputable instance (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) : DecidablePred (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx) :=
  fun _ => Classical.propDecidable _

private def truncI3 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) (u : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) : Prop :=
  truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
    ∧ (((p₂ ^ idx.2.2.2.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)

private noncomputable instance (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) : DecidablePred (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx) :=
  fun _ => Classical.propDecidable _

private def truncZBr (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c rBr : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) : Prop :=
  truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
    ∧ (3 : ℤ) ∣ (rBr : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val

private noncomputable instance (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (q e A_c B5_c B1_c B2_c rBr : ℕ)
    (idx : truncIdx H A_c B5_c B1_c B2_c) : Decidable (truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c rBr idx) :=
  Classical.propDecidable _

private lemma case2_trunc_eq_prod4 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (q e A_c B5_c B1_c B2_c : ℕ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (x0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S})
    (x1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S})
    (x2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S})
    (x3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) :
    truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c ((headSpace4Equiv (headTuple4 p₁ p₂) H S).symm (x0, x1, x2, x3)) e
      = ∑ idx : truncIdx H A_c B5_c B1_c B2_c,
          (1 : ℚ)
          * indQ (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x0)
          * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
          * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
          * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3) := by
  let P := headTuple4 p₁ p₂
  unfold truncStageCount4; simp_rw [← Fin.sum_univ_eq_sum_range]
  have hprod : ∀ F : truncIdx H A_c B5_c B1_c B2_c → ℚ,
      (∑ a : Fin (min (H 0) A_c + 1), ∑ b5 : Fin (min (H 1) B5_c + 1),
        ∑ b1 : Fin (min (H 2) B1_c + 1), ∑ b2 : Fin (min (H 3) B2_c + 1), F (a, b5, b1, b2))
      = ∑ idx : truncIdx H A_c B5_c B1_c B2_c, F idx := fun _ => by simp only [truncIdx, Fintype.sum_prod_type]
  rw [← hprod]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b5 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  let idx : truncIdx H A_c B5_c B1_c B2_c := (a, b5, b1, b2)
  have hq3 : q ≠ 3 := fun h => hq_not (by simp [h])
  have hq5 : q ≠ 5 := fun h => hq_not (by simp [h])
  have hqp1 : q ≠ p₁ := fun h => hq_not (by simp [h])
  have hqp2 : q ≠ p₂ := fun h => hq_not (by simp [h])
  have h1 := hP.2.2.1; have h2 := hP.2.2.2.1; have hne12 := hP.2.2.2.2
  have hfac : ∀ r : ℕ, (truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val).factorization r =
      (if 3 = r then idx.1.val else 0) + (if 5 = r then idx.2.1.val else 0) +
      (if p₁ = r then idx.2.2.1.val else 0) + (if p₂ = r then idx.2.2.2.val else 0) +
      (if q = r then e else 0) := by
    intro r; dsimp only [truncModOf]
    rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hP.2.1.ne_zero),
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hP.1.ne_zero),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
      (by norm_num : Nat.Prime 5).factorization_pow, hP.1.factorization_pow,
      hP.2.1.factorization_pow, hq.factorization_pow, Finsupp.single_apply]
  have hf3 : (truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val).factorization 3 = idx.1.val := by
    simp [hfac, hq3, show p₁ ≠ 3 by omega, show p₂ ≠ 3 by omega]
  have hf5 : (truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val).factorization 5 = idx.2.1.val := by
    simp [hfac, hq5, show p₁ ≠ 5 by omega, show p₂ ≠ 5 by omega]
  have hfp1 : (truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val).factorization p₁ = idx.2.2.1.val := by
    simp [hfac, hqp1, show (3 : ℕ) ≠ p₁ by omega, show (5 : ℕ) ≠ p₁ by omega, show p₂ ≠ p₁ by omega]
  have hfp2 : (truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val).factorization p₂ = idx.2.2.2.val := by
    simp [hfac, hqp2, hne12, show (3 : ℕ) ≠ p₂ by omega, show (5 : ℕ) ≠ p₂ by omega]
  have hiff : (∃ c ∈ S, c.2 = truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
        ∧ ActiveOnHead4 P H S ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) c)
      ↔ (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x0
        ∧ truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1
        ∧ truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2
        ∧ truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3) := by
    constructor
    · rintro ⟨c, hcS, hcm, hact⟩
      have hres := truncResOf_spec hS hcS hcm
      have ha0 := hact 0; have ha1 := hact 1; have ha2 := hact 2; have ha3 := hact 3
      change (((3 ^ c.2.factorization 3 : ℕ) : ℤ)) ∣ (x0.1.val : ℤ) - c.1 at ha0
      change (((5 ^ c.2.factorization 5 : ℕ) : ℤ)) ∣ (x1.1.val : ℤ) - c.1 at ha1
      change (((p₁ ^ c.2.factorization p₁ : ℕ) : ℤ)) ∣ (x2.1.val : ℤ) - c.1 at ha2
      change (((p₂ ^ c.2.factorization p₂ : ℕ) : ℤ)) ∣ (x3.1.val : ℤ) - c.1 at ha3
      rw [hcm, hf3, hres] at ha0; rw [hcm, hf5, hres] at ha1; rw [hcm, hfp1, hres] at ha2; rw [hcm, hfp2, hres] at ha3
      exact ⟨⟨⟨c, hcS, hcm⟩, ha0⟩, ⟨⟨c, hcS, hcm⟩, ha1⟩, ⟨⟨c, hcS, hcm⟩, ha2⟩, ⟨⟨c, hcS, hcm⟩, ha3⟩⟩
    · rintro ⟨⟨hex, h0⟩, ⟨_, h1'⟩, ⟨_, h2'⟩, ⟨_, h3'⟩⟩
      have hc := Classical.choose_spec hex; let c := Classical.choose hex
      have hres : c.1 = truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val :=
        truncResOf_spec hS hc.1 hc.2
      refine ⟨c, hc.1, hc.2, fun i => ?_⟩
      fin_cases i
      · change (((3 ^ c.2.factorization 3 : ℕ) : ℤ)) ∣ (x0.1.val : ℤ) - c.1; rw [hc.2, hf3, hres]; exact h0
      · change (((5 ^ c.2.factorization 5 : ℕ) : ℤ)) ∣ (x1.1.val : ℤ) - c.1; rw [hc.2, hf5, hres]; exact h1'
      · change (((p₁ ^ c.2.factorization p₁ : ℕ) : ℤ)) ∣ (x2.1.val : ℤ) - c.1; rw [hc.2, hfp1, hres]; exact h2'
      · change (((p₂ ^ c.2.factorization p₂ : ℕ) : ℤ)) ∣ (x3.1.val : ℤ) - c.1; rw [hc.2, hfp2, hres]; exact h3'
  have h1_4 : ∀ (P0 P1 P2 P3 : Prop) (d0' : Decidable P0) (d1' : Decidable P1) (d2' : Decidable P2) (d3' : Decidable P3)
      (dAll : Decidable (P0 ∧ P1 ∧ P2 ∧ P3)),
      @indQ (P0 ∧ P1 ∧ P2 ∧ P3) dAll = (1 : ℚ) * @indQ P0 d0' * @indQ P1 d1' * @indQ P2 d2' * @indQ P3 d3' := by
    intro P0 P1 P2 P3 d0' d1' d2' d3' dAll; unfold indQ
    by_cases h0 : P0 <;> by_cases h1' : P1 <;> by_cases h2' : P2 <;> by_cases h3' : P3 <;>
      simp [h0, h1', h2', h3']
  have hL : indQ (∃ c ∈ S, c.2 = truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
        ∧ ActiveOnHead4 P H S ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) c)
      = @indQ (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x0
        ∧ truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1
        ∧ truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2
        ∧ truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3) (Classical.propDecidable _) := by
    by_cases hA : (∃ c ∈ S, c.2 = truncModOf p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
        ∧ ActiveOnHead4 P H S ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) c)
    · have hB := hiff.mp hA; simp only [indQ, hA, hB, and_self, ↓reduceIte]
    · have hB : ¬ (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x0
          ∧ truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1
          ∧ truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2
          ∧ truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3) := fun hb => hA (hiff.mpr hb)
      simp only [indQ, hA, hB, ↓reduceIte]
  exact hL.trans (h1_4 _ _ _ _ _ _ _ _ (Classical.propDecidable _))

private lemma case2_G45_B_aligned_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hAc : 3 ≤ A_c) (hB5c : 1 ≤ B5_c) (hB1c : 1 ≤ B1_c) (hB2c : 1 ≤ B2_c) :
    let P := headTuple4 p₁ p₂
    let μ0 := primeSurvProb 3 (H 0) S (hne 0)
    let μ1 := primeSurvProb 5 (H 1) S (hne 1)
    let μ2 := primeSurvProb p₁ (H 2) S (hne 2)
    let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
    (∑ x0 ∈ Finset.univ.filter (fun u => u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val), μ0.pmf x0 *
      ∑ x1 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rB u), μ1.pmf x1 *
        ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rB u), μ2.pmf x2 *
          ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rB u), μ3.pmf x3 *
            hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) e - t))
    ≤ ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
        ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          mod3LevelWt D.s (mod9SB D.s) A_c lv3
            * primeLevelWt 5 B5_c (1 - D.v5B) lv5
            * primeLevelWt p₁ B1_c (1 - D.vB12 0) lv1
            * primeLevelWt p₂ B2_c (1 - D.vB12 1) lv2
            * hinge ((boxA0 lv5 lv1 lv2
                + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                    ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                      indQ (case2ZBranch S p₁ p₂ q e D.rB a b5 b1 b2)) - t) := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let μ0 := primeSurvProb 3 (H 0) S (hne 0); let μ1 := primeSurvProb 5 (H 1) S (hne 1)
  let μ2 := primeSurvProb p₁ (H 2) S (hne 2); let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
  have hord := clause2a_mod9_ordering D.s D.s_valid
  have hz := clause1a_zone_props D.v5R D.v5B D.w0 D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.w0_valid.1 D.w0_valid.2
  have hp1_5 : 5 ≤ p₁ := by have := hP.2.2.1; omega
  have hp2_5 : 5 ≤ p₂ := by have := hP.2.2.2.1; omega
  have hc5_lt_B : headCap 5 / 5 < 1 - D.v5B := by
    have h415 : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    rw [h415]; unfold tBtop at hz; linarith [hz.2.1]
  have hc1_lt_B : headCap p₁ / (p₁ : ℚ) < 1 - D.vB12 0 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₁ hp1_5
    have h2 := D.v12_valid 0; simp only [tailPair, Matrix.cons_val_zero] at h2; linarith
  have hc2_lt_B : headCap p₂ / (p₂ : ℚ) < 1 - D.vB12 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₂ hp2_5
    have h2 := D.v12_valid 1; simp only [tailPair, Matrix.cons_val_one, Matrix.cons_val] at h2; linarith
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val :=
    fun i j hij h => hij (D.rCell_inj (Fin.ext h))
  let E3B (u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}) : Prop := u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val
  let E5B (u : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}) : Prop := ¬ branchRemovalEvent 5 (H 1) S D.rB u
  let E1B (u : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S}) : Prop := ¬ branchRemovalEvent p₁ (H 2) S D.rB u
  let E2B (u : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) : Prop := ¬ branchRemovalEvent p₂ (H 3) S D.rB u
  have hQ3B : μ0.prob E3B = mod9SB D.s / mod9M3 D.s := by
    rw [finprob_prob_disj_union μ0 _ _ (fun u ⟨h3, h4⟩ => hcell_ne 3 4 (by decide) (h3.symm.trans h4)),
      case2_cell_prob D 3, case2_cell_prob D 4]; unfold mod9Q mod9SB; ring
  have hQ5B : μ1.prob E5B = 1 - D.v5B := by rw [finprob_prob_compl, D.v5B_eq]
  have hQ1B : μ2.prob E1B = 1 - D.vB12 0 := by rw [finprob_prob_compl, D.vB12_0_eq]
  have hQ2B : μ3.prob E2B = 1 - D.vB12 1 := by rw [finprob_prob_compl, D.vB12_1_eq]
  have hE3B_mod3 : ∀ u, E3B u → u.1.val % 3 = D.rB := by
    rintro u (h3 | h4)
    · have := D.rCell_branch 3; simp only [show ¬ (3 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
    · have := D.rCell_branch 4; simp only [show ¬ (4 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
  let cap3B (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ :=
    if idx.1.val = 0 then mod9SB D.s / mod9M3 D.s
    else if truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rB idx then
      (if idx.1.val = 1 then mod9SB D.s / mod9M3 D.s
       else if idx.1.val = 2 then max5 D.s / mod9M3 D.s
       else (1 / mod9M3 D.s) / (3 : ℚ) ^ idx.1.val)
    else 0
  let cap5B (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ := if idx.2.1.val = 0 then 1 - D.v5B else headCap 5 / (5 : ℚ) ^ idx.2.1.val
  let cap1B (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ := if idx.2.2.1.val = 0 then 1 - D.vB12 0 else headCap p₁ / (p₁ : ℚ) ^ idx.2.2.1.val
  let cap2B (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ := if idx.2.2.2.val = 0 then 1 - D.vB12 1 else headCap p₂ / (p₂ : ℚ) ^ idx.2.2.2.val
  let G3B := mod3BranchGrid D.s (mod9SB D.s) A_c D.s_valid (le_of_lt hord.2.2.2.2.1) hAc
  let G5B := branchPrimeGrid 5 B5_c D.v5B (by decide) hB5c (le_of_lt hc5_lt_B)
  let G1B := branchPrimeGrid p₁ B1_c (D.vB12 0) hp1_5 hB1c (le_of_lt hc1_lt_B)
  let G2B := branchPrimeGrid p₂ B2_c (D.vB12 1) hp2_5 hB2c (le_of_lt hc2_lt_B)
  have hrew : ∀ (x0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S})
      (x1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S})
      (x2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S})
      (x3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}),
      hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c ((headSpace4Equiv (headTuple4 p₁ p₂) H S).symm (x0, x1, x2, x3)) e - t)
      = hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
          (1 : ℚ)
          * indQ (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x0)
          * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
          * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
          * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t) :=
    fun x0 x1 x2 x3 => congrArg (fun v => hinge (v - t))
      (case2_trunc_eq_prod4 S p₁ p₂ H hS hP q e A_c B5_c B1_c B2_c hq hq_not x0 x1 x2 x3)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x0 _ => congrArg _
    (Finset.sum_congr rfl fun x1 _ => congrArg _
      (Finset.sum_congr rfl fun x2 _ => congrArg _
        (Finset.sum_congr rfl fun x3 _ => congrArg _ (hrew x0 x1 x2 x3)))))) ?_
  have h4 := prod4_subprob_hinge_alignment μ0 μ1 μ2 μ3 E3B E5B E1B E2B
    (mod9SB D.s / mod9M3 D.s) (1 - D.v5B) (1 - D.vB12 0) (1 - D.vB12 1)
    G3B G5B G1B G2B hQ3B hQ5B hQ1B hQ2B (fun _ => (1 : ℚ)) (fun _ => by norm_num)
    (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    cap3B cap5B cap1B cap2B
    (fun idx => by
      have haH : idx.1.val ≤ H 0 := le_trans (Nat.lt_succ_iff.mp idx.1.isLt) (min_le_left _ _)
      by_cases hrow : truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
      · refine le_trans (finprob_prob_mono μ0 _
          (fun u => E3B u ∧ (((3 ^ idx.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => ⟨hu.1, hu.2.2⟩)) ?_
        have h := case2_cyl3_branch_cap D E3B D.rB (mod9SB D.s) hQ3B hE3B_mod3 D.rB_lt3 idx.1.val haH
          (truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)
        dsimp only [cap3B, truncZBr]; by_cases ha0 : idx.1.val = 0 <;> simp [ha0, hrow] at h ⊢ <;> exact h
      · have hz0 : μ0.prob (fun u => E3B u ∧ truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx u) = 0 := by
          unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.mp hu).2.2.1 hrow
        rw [hz0]; dsimp only [cap3B, truncZBr]
        by_cases ha0 : idx.1.val = 0
        · simp only [ha0, ↓reduceIte]; rw [← hQ3B]; exact finprob_prob_nonneg _ _
        · simp [ha0, hrow])
    (fun idx => by
      have hc := mod3BranchGrid_covers D.s (mod9SB D.s) A_c D.s_valid (le_of_lt hord.2.2.2.2.1) hAc
      have hleA : idx.1.val ≤ A_c := le_trans (Nat.lt_succ_iff.mp idx.1.isLt) (min_le_right _ _)
      dsimp only [cap3B]; split_ifs
      · exact hc.1
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2 idx.1.val (by omega) hleA
      · exact ⟨0, G3B.b_zero⟩)
    (fun idx => by
      dsimp only [cap5B]; by_cases h0 : idx.2.1.val = 0
      · simp only [h0, ↓reduceIte]; rw [← hQ5B]; exact finprob_prob_mono μ1 _ _ fun u hu => hu.1
      · simp only [h0, ↓reduceIte]
        refine le_trans (finprob_prob_mono μ1 _
          (fun u => (((5 ^ idx.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => hu.2.2)) ?_
        exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) _ (Nat.pos_of_ne_zero h0)
          (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) (min_le_left _ _)) _)
    (fun idx => by
      have hc := branchPrimeGrid_covers 5 B5_c D.v5B (by decide) hB5c (le_of_lt hc5_lt_B)
      dsimp only [cap5B]; split_ifs with h0
      · exact hc.1
      · exact hc.2 idx.2.1.val (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) (min_le_right _ _)))
    (fun idx => by
      dsimp only [cap1B]; by_cases h0 : idx.2.2.1.val = 0
      · simp only [h0, ↓reduceIte]; rw [← hQ1B]; exact finprob_prob_mono μ2 _ _ fun u hu => hu.1
      · simp only [h0, ↓reduceIte]
        refine le_trans (finprob_prob_mono μ2 _
          (fun u => (((p₁ ^ idx.2.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => hu.2.2)) ?_
        exact primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1 (headTuple4_prime hP 2).2 (hne 2) _
          (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (min_le_left _ _)) _)
    (fun idx => by
      have hc := branchPrimeGrid_covers p₁ B1_c (D.vB12 0) hp1_5 hB1c (le_of_lt hc1_lt_B)
      dsimp only [cap1B]; split_ifs with h0
      · exact hc.1
      · exact hc.2 idx.2.2.1.val (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (min_le_right _ _)))
    (fun idx => by
      dsimp only [cap2B]; by_cases h0 : idx.2.2.2.val = 0
      · simp only [h0, ↓reduceIte]; rw [← hQ2B]; exact finprob_prob_mono μ3 _ _ fun u hu => hu.1
      · simp only [h0, ↓reduceIte]
        refine le_trans (finprob_prob_mono μ3 _
          (fun u => (((p₂ ^ idx.2.2.2.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => hu.2.2)) ?_
        exact primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1 (headTuple4_prime hP 3).2 (hne 3) _
          (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (min_le_left _ _)) _)
    (fun idx => by
      have hc := branchPrimeGrid_covers p₂ B2_c (D.vB12 1) hp2_5 hB2c (le_of_lt hc2_lt_B)
      dsimp only [cap2B]; split_ifs with h0
      · exact hc.1
      · exact hc.2 idx.2.2.2.val (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (min_le_right _ _)))
    t
  refine le_trans h4 ?_
  have hL_flat :
      (∑ j0 : Fin A_c, G3B.len j0 *
        ∑ j1 : Fin (B5_c + 1), G5B.len j1 *
          ∑ j2 : Fin (B1_c + 1), G1B.len j2 *
            ∑ j3 : Fin (B2_c + 1), G2B.len j3 *
              hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
                (1 : ℚ) * indQ (G3B.b j0.succ ≤ cap3B idx)
                * indQ (G5B.b j1.succ ≤ cap5B idx)
                * indQ (G1B.b j2.succ ≤ cap1B idx)
                * indQ (G2B.b j3.succ ≤ cap2B idx)) - t))
      = ∑ j0 : Fin A_c, ∑ j1 : Fin (B5_c + 1), ∑ j2 : Fin (B1_c + 1), ∑ j3 : Fin (B2_c + 1),
          G3B.len j0 * G5B.len j1 * G1B.len j2 * G2B.len j3 *
            hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
              (1 : ℚ) * indQ (G3B.b j0.succ ≤ cap3B idx)
              * indQ (G5B.b j1.succ ≤ cap5B idx)
              * indQ (G1B.b j2.succ ≤ cap1B idx)
              * indQ (G2B.b j3.succ ≤ cap2B idx)) - t) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
      Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => by ring
  have hR_rev : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℚ),
      (∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
        ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1), f lv3 lv5 lv1 lv2)
      = ∑ j0 : Fin A_c, ∑ j1 : Fin (B5_c + 1), ∑ j2 : Fin (B1_c + 1), ∑ j3 : Fin (B2_c + 1),
          f (A_c - j0.val) (B5_c - j1.val) (B1_c - j2.val) (B2_c - j3.val) := fun f => by
    rw [← sum_fin_rev_Icc]
    refine Finset.sum_congr rfl fun j0 _ => ?_
    rw [← sum_fin_rev_range]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [← sum_fin_rev_range]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [← sum_fin_rev_range]
  refine le_trans (le_of_eq hL_flat) ?_
  rw [hR_rev]
  refine Finset.sum_le_sum fun j0 _ => Finset.sum_le_sum fun j1 _ =>
    Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum fun j3 _ => ?_
  rw [show G3B.len j0 = mod3LevelWt D.s (mod9SB D.s) A_c (A_c - j0.val) from mod3BranchGrid_len ..,
    show G5B.len j1 = primeLevelWt 5 B5_c (1 - D.v5B) (B5_c - j1.val) from
      (branchPrimeGrid_len ..).trans (primeBranchAtom_eq_primeLevelWt ..),
    show G1B.len j2 = primeLevelWt p₁ B1_c (1 - D.vB12 0) (B1_c - j2.val) from
      (branchPrimeGrid_len ..).trans (primeBranchAtom_eq_primeLevelWt ..),
    show G2B.len j3 = primeLevelWt p₂ B2_c (1 - D.vB12 1) (B2_c - j3.val) from
      (branchPrimeGrid_len ..).trans (primeBranchAtom_eq_primeLevelWt ..)]
  have hnn : 0 ≤ mod3LevelWt D.s (mod9SB D.s) A_c (A_c - j0.val)
      * primeLevelWt 5 B5_c (1 - D.v5B) (B5_c - j1.val)
      * primeLevelWt p₁ B1_c (1 - D.vB12 0) (B1_c - j2.val)
      * primeLevelWt p₂ B2_c (1 - D.vB12 1) (B2_c - j3.val) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mod3LevelWt_nonneg D.s (mod9SB D.s) A_c D.s_valid (le_of_lt hord.2.2.2.2.1) hAc _)
      (primeLevelWt_nonneg 5 B5_c (1 - D.v5B) _ (by decide) hB5c (le_of_lt hc5_lt_B)))
      (primeLevelWt_nonneg p₁ B1_c (1 - D.vB12 0) _ hp1_5 hB1c (le_of_lt hc1_lt_B)))
      (primeLevelWt_nonneg p₂ B2_c (1 - D.vB12 1) _ hp2_5 hB2c (le_of_lt hc2_lt_B))
  refine mul_le_mul_of_nonneg_left ?_ hnn
  have heqS : (∑ idx : truncIdx H A_c B5_c B1_c B2_c, (1 : ℚ) * indQ (G3B.b j0.succ ≤ cap3B idx)
        * indQ (G5B.b j1.succ ≤ cap5B idx) * indQ (G1B.b j2.succ ≤ cap1B idx)
        * indQ (G2B.b j3.succ ≤ cap2B idx))
      = ∑ idx : truncIdx H A_c B5_c B1_c B2_c,
        indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rB idx) ∧ idx.1.val ≤ A_c - j0.val)
        * indQ (idx.2.1.val ≤ B5_c - j1.val) * indQ (idx.2.2.1.val ≤ B1_c - j2.val)
        * indQ (idx.2.2.2.val ≤ B2_c - j3.val) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [one_mul,
      show indQ (G3B.b j0.succ ≤ cap3B idx) = indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rB idx) ∧ idx.1.val ≤ A_c - j0.val) from
        mod3BranchGrid_indQ_eq D.s (mod9SB D.s) A_c D.s_valid hord.2.2.2.2.1 hAc j0 idx.1.val
          (le_trans (Nat.lt_succ_iff.mp idx.1.isLt) (min_le_right _ _)) (truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rB idx),
      show indQ (G5B.b j1.succ ≤ cap5B idx) = indQ (idx.2.1.val ≤ B5_c - j1.val) from
        branchPrimeGrid_indQ_eq 5 B5_c D.v5B (by decide) hB5c hc5_lt_B j1 idx.2.1.val
          (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) (min_le_right _ _)),
      show indQ (G1B.b j2.succ ≤ cap1B idx) = indQ (idx.2.2.1.val ≤ B1_c - j2.val) from
        branchPrimeGrid_indQ_eq p₁ B1_c (D.vB12 0) hp1_5 hB1c hc1_lt_B j2 idx.2.2.1.val
          (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (min_le_right _ _)),
      show indQ (G2B.b j3.succ ≤ cap2B idx) = indQ (idx.2.2.2.val ≤ B2_c - j3.val) from
        branchPrimeGrid_indQ_eq p₂ B2_c (D.vB12 1) hp2_5 hB2c hc2_lt_B j3 idx.2.2.2.val
          (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (min_le_right _ _))]
  rw [heqS]
  refine hinge_mono (sub_le_sub_right (sum_idx_le_boxA0_plus (case2ZBranch S p₁ p₂ q e D.rB)
    (truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rB) ?_
    (A_c - j0.val) (B5_c - j1.val) (B1_c - j2.val) (B2_c - j3.val)) t)
  intro idx ha1 ⟨hex, h3'⟩
  have hc := Classical.choose_spec hex
  exact ⟨ha1, Classical.choose hex, hc.1, hc.2, by rwa [truncResOf_spec hS hc.1 hc.2]⟩

private lemma sum4_swap_first {α β γ δ : Type*}
    (s0 : Finset α) (s1 : Finset β) (s2 : Finset γ) (s3 : Finset δ)
    (w0 : α → ℚ) (w1 : β → ℚ) (w2 : γ → ℚ) (w3 : δ → ℚ) (F : α → β → γ → δ → ℚ) :
    (∑ x0 ∈ s0, w0 x0 * ∑ x1 ∈ s1, w1 x1 * ∑ x2 ∈ s2, w2 x2 * ∑ x3 ∈ s3, w3 x3 * F x0 x1 x2 x3)
      = ∑ x1 ∈ s1, w1 x1 * ∑ x2 ∈ s2, w2 x2 * ∑ x3 ∈ s3, w3 x3 * ∑ x0 ∈ s0, w0 x0 * F x0 x1 x2 x3 := by
  calc _ = ∑ x0 ∈ s0, ∑ q ∈ s1 ×ˢ s2 ×ˢ s3, w0 x0 * w1 q.1 * w2 q.2.1 * w3 q.2.2 * F x0 q.1 q.2.1 q.2.2 := by
            simp only [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
              Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => by ring
    _ = ∑ q ∈ s1 ×ˢ s2 ×ˢ s3, ∑ x0 ∈ s0, w0 x0 * w1 q.1 * w2 q.2.1 * w3 q.2.2 * F x0 q.1 q.2.1 q.2.2 := Finset.sum_comm
    _ = _ := by
            simp only [Finset.sum_product, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
              Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x0 _ => by ring

private lemma case2_R_align_x0_inner (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ)) (hAc : 3 ≤ A_c)
    (E3 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} → Prop) [DecidablePred E3]
    (s_br : ℚ) (hbr : max5 D.s < s_br)
    (hQ : (primeSurvProb 3 (H 0) S (hne 0)).prob E3 = s_br / mod9M3 D.s)
    (hmod : ∀ u, E3 u → u.1.val % 3 = D.rR)
    (x1 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S})
    (x2 : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S})
    (x3 : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) :
    let G3 := mod3BranchGrid D.s s_br A_c D.s_valid (le_of_lt hbr) hAc
    let cap3R (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ :=
      if idx.1.val = 0 then s_br / mod9M3 D.s
      else if truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx then
        (if idx.1.val = 1 then s_br / mod9M3 D.s
         else if idx.1.val = 2 then max5 D.s / mod9M3 D.s
         else (1 / mod9M3 D.s) / (3 : ℚ) ^ idx.1.val)
      else 0
    (∑ x0 ∈ Finset.univ.filter E3, (primeSurvProb 3 (H 0) S (hne 0)).pmf x0 *
      hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c
        ((headSpace4Equiv (headTuple4 p₁ p₂) H S).symm (x0, x1, x2, x3)) e - t))
    ≤ ∑ j0 : Fin A_c, G3.len j0 *
        hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
          (indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
            * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
            * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3))
            * indQ (G3.b j0.succ ≤ cap3R idx)) - t) := by
  dsimp only
  let μ0 := primeSurvProb 3 (H 0) S (hne 0)
  let G3 := mod3BranchGrid D.s s_br A_c D.s_valid (le_of_lt hbr) hAc
  let cap3R (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ :=
    if idx.1.val = 0 then s_br / mod9M3 D.s
    else if truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx then
      (if idx.1.val = 1 then s_br / mod9M3 D.s
       else if idx.1.val = 2 then max5 D.s / mod9M3 D.s
       else (1 / mod9M3 D.s) / (3 : ℚ) ^ idx.1.val)
    else 0
  have hrew : ∀ (x0 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}),
      hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c ((headSpace4Equiv (headTuple4 p₁ p₂) H S).symm (x0, x1, x2, x3)) e - t)
      = hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
          (indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
            * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
            * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3))
          * indQ (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x0)) - t) := by
    intro x0
    rw [case2_trunc_eq_prod4 S p₁ p₂ H hS hP q e A_c B5_c B1_c B2_c hq hq_not x0 x1 x2 x3]
    congr 1; congr 1; refine Finset.sum_congr rfl fun idx _ => by ring
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x0 _ => congrArg _ (hrew x0))) ?_
  exact subprob_hinge_alignment μ0 E3 (truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (fun idx => indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
      * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
      * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3))
    cap3R (s_br / mod9M3 D.s) G3 t hQ
    (fun idx => mul_nonneg (mul_nonneg (indQ_nonneg _) (indQ_nonneg _)) (indQ_nonneg _))
    (fun idx => by
      have haH : idx.1.val ≤ H 0 := le_trans (Nat.lt_succ_iff.mp idx.1.isLt) (min_le_left _ _)
      by_cases hrow : truncHasRow S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
      · refine le_trans (finprob_prob_mono μ0 _
          (fun u => E3 u ∧ (((3 ^ idx.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => ⟨hu.1, hu.2.2⟩)) ?_
        have h := case2_cyl3_branch_cap D E3 D.rR s_br hQ hmod D.rR_lt3 idx.1.val haH
          (truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val)
        dsimp only [cap3R, truncZBr]; by_cases ha0 : idx.1.val = 0 <;> simp [ha0, hrow] at h ⊢ <;> exact h
      · have hz0 : μ0.prob (fun u => E3 u ∧ truncI0 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx u) = 0 := by
          unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.mp hu).2.2.1 hrow
        rw [hz0]; dsimp only [cap3R, truncZBr]
        by_cases ha0 : idx.1.val = 0
        · simp only [ha0, ↓reduceIte]; rw [← hQ]; exact finprob_prob_nonneg _ _
        · simp [ha0, hrow])
    (fun idx => by
      have hc := mod3BranchGrid_covers D.s s_br A_c D.s_valid (le_of_lt hbr) hAc
      have hleA : idx.1.val ≤ A_c := le_trans (Nat.lt_succ_iff.mp idx.1.isLt) (min_le_right _ _)
      dsimp only [cap3R]; split_ifs
      · exact hc.1
      · exact hc.1
      · exact hc.2.1
      · exact hc.2.2 idx.1.val (by omega) hleA
      · exact ⟨0, G3.b_zero⟩)

private lemma case2_R_align_x0 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ)) (hAc : 3 ≤ A_c)
    (E3 : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S} → Prop) [DecidablePred E3]
    (E5 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} → Prop) [DecidablePred E5]
    (s_br : ℚ) (hbr : max5 D.s < s_br)
    (hQ : (primeSurvProb 3 (H 0) S (hne 0)).prob E3 = s_br / mod9M3 D.s)
    (hmod : ∀ u, E3 u → u.1.val % 3 = D.rR) :
    (∑ x0 ∈ Finset.univ.filter E3, (primeSurvProb 3 (H 0) S (hne 0)).pmf x0 *
      ∑ x1 ∈ Finset.univ.filter E5, (primeSurvProb 5 (H 1) S (hne 1)).pmf x1 *
        ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), (primeSurvProb p₁ (H 2) S (hne 2)).pmf x2 *
          ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), (primeSurvProb p₂ (H 3) S (hne 3)).pmf x3 *
            hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c
              ((headSpace4Equiv (headTuple4 p₁ p₂) H S).symm (x0, x1, x2, x3)) e - t))
    ≤ ∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s s_br A_c lv3 *
        ∑ x1 ∈ Finset.univ.filter E5, (primeSurvProb 5 (H 1) S (hne 1)).pmf x1 *
          ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), (primeSurvProb p₁ (H 2) S (hne 2)).pmf x2 *
            ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), (primeSurvProb p₂ (H 3) S (hne 3)).pmf x3 *
              hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
                indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
                  * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
                  * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
                  * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t) := by
  let μ0 := primeSurvProb 3 (H 0) S (hne 0); let μ1 := primeSurvProb 5 (H 1) S (hne 1)
  let μ2 := primeSurvProb p₁ (H 2) S (hne 2); let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
  let G3 := mod3BranchGrid D.s s_br A_c D.s_valid (le_of_lt hbr) hAc
  rw [sum4_swap_first]
  refine le_trans (Finset.sum_le_sum fun x1 _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x2 _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x3 _ => mul_le_mul_of_nonneg_left
        (case2_R_align_x0_inner S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t hq hq_not hAc E3 s_br hbr hQ hmod x1 x2 x3)
        (μ3.nonneg x3))
      (μ2.nonneg x2)) (μ1.nonneg x1)) ?_
  let cap3R (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ :=
    if idx.1.val = 0 then s_br / mod9M3 D.s
    else if truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx then
      (if idx.1.val = 1 then s_br / mod9M3 D.s
       else if idx.1.val = 2 then max5 D.s / mod9M3 D.s
       else (1 / mod9M3 D.s) / (3 : ℚ) ^ idx.1.val)
    else 0
  refine le_trans (le_of_eq (sum4_swap_first (Finset.univ : Finset (Fin A_c))
    (Finset.univ.filter E5)
    (Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u))
    (Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u))
    G3.len μ1.pmf μ2.pmf μ3.pmf
    (fun j0 x1 x2 x3 => hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
      (indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
        * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
        * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3))
        * indQ (G3.b j0.succ ≤ cap3R idx)) - t))).symm) ?_
  refine le_trans ?_ (le_of_eq (sum_fin_rev_Icc (A := A_c) (fun lv3 =>
    mod3LevelWt D.s s_br A_c lv3 *
      ∑ x1 ∈ Finset.univ.filter E5, μ1.pmf x1 *
        ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), μ2.pmf x2 *
          ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), μ3.pmf x3 *
            hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
              indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
                * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
                * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
                * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t))))
  refine le_of_eq (Finset.sum_congr rfl fun j0 _ => ?_)
  rw [show G3.len j0 = mod3LevelWt D.s s_br A_c (A_c - j0.val) from mod3BranchGrid_len ..]
  refine congrArg _ (Finset.sum_congr rfl fun x1 _ => congrArg _ (Finset.sum_congr rfl fun x2 _ =>
    congrArg _ (Finset.sum_congr rfl fun x3 _ => congrArg _ (congrArg hinge (congrArg (· - t) ?_)))))
  refine Finset.sum_congr rfl fun idx _ => ?_
  have haA : idx.1.val ≤ A_c := le_trans (Nat.lt_succ_iff.mp idx.1.isLt) (min_le_right _ _)
  rw [show indQ (G3.b j0.succ ≤ cap3R idx)
        = indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ A_c - j0.val) from
      mod3BranchGrid_indQ_eq D.s s_br A_c D.s_valid hbr hAc j0 idx.1.val haA
        (truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx)]
  ring

private lemma case2_R_align_tail3_grid (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (E5 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} → Prop) [DecidablePred E5]
    (v5 : ℚ) (hQ5 : (primeSurvProb 5 (H 1) S (hne 1)).prob E5 = 1 - v5)
    (G5 : IntervalGrid (1 - v5)) (G1R : IntervalGrid (1 - D.vR12 0)) (G2R : IntervalGrid (1 - D.vR12 1))
    (w : truncIdx H A_c B5_c B1_c B2_c → ℚ) (hw : ∀ idx, 0 ≤ w idx)
    (hcov5 : ∀ idx : truncIdx H A_c B5_c B1_c B2_c,
      G5.covers (if idx.2.1.val = 0 then 1 - v5 else headCap 5 / (5 : ℚ) ^ idx.2.1.val))
    (hcov1 : ∀ idx : truncIdx H A_c B5_c B1_c B2_c,
      G1R.covers (if idx.2.2.1.val = 0 then 1 - D.vR12 0 else headCap p₁ / (p₁ : ℚ) ^ idx.2.2.1.val))
    (hcov2 : ∀ idx : truncIdx H A_c B5_c B1_c B2_c,
      G2R.covers (if idx.2.2.2.val = 0 then 1 - D.vR12 1 else headCap p₂ / (p₂ : ℚ) ^ idx.2.2.2.val)) :
    (∑ x1 ∈ Finset.univ.filter E5, (primeSurvProb 5 (H 1) S (hne 1)).pmf x1 *
      ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), (primeSurvProb p₁ (H 2) S (hne 2)).pmf x2 *
        ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), (primeSurvProb p₂ (H 3) S (hne 3)).pmf x3 *
          hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
            w idx
              * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
              * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
              * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t))
    ≤ ∑ j1 : Fin G5.m, G5.len j1 *
        ∑ j2 : Fin G1R.m, G1R.len j2 *
          ∑ j3 : Fin G2R.m, G2R.len j3 *
            hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
              w idx
                * indQ (G5.b j1.succ ≤ (if idx.2.1.val = 0 then 1 - v5 else headCap 5 / (5 : ℚ) ^ idx.2.1.val))
                * indQ (G1R.b j2.succ ≤ (if idx.2.2.1.val = 0 then 1 - D.vR12 0 else headCap p₁ / (p₁ : ℚ) ^ idx.2.2.1.val))
                * indQ (G2R.b j3.succ ≤ (if idx.2.2.2.val = 0 then 1 - D.vR12 1 else headCap p₂ / (p₂ : ℚ) ^ idx.2.2.2.val))) - t) := by
  let μ1 := primeSurvProb 5 (H 1) S (hne 1)
  let μ2 := primeSurvProb p₁ (H 2) S (hne 2); let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
  let E1R (u : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S}) : Prop := ¬ branchRemovalEvent p₁ (H 2) S D.rR u
  let E2R (u : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) : Prop := ¬ branchRemovalEvent p₂ (H 3) S D.rR u
  have hQ1R : μ2.prob E1R = 1 - D.vR12 0 := by rw [finprob_prob_compl, D.vR12_0_eq]
  have hQ2R : μ3.prob E2R = 1 - D.vR12 1 := by rw [finprob_prob_compl, D.vR12_1_eq]
  exact prod3_subprob_hinge_alignment μ1 μ2 μ3 E5 E1R E2R (1 - v5) (1 - D.vR12 0) (1 - D.vR12 1)
    G5 G1R G2R hQ5 hQ1R hQ2R w hw
    (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c)
    (fun idx => if idx.2.1.val = 0 then 1 - v5 else headCap 5 / (5 : ℚ) ^ idx.2.1.val)
    (fun idx => if idx.2.2.1.val = 0 then 1 - D.vR12 0 else headCap p₁ / (p₁ : ℚ) ^ idx.2.2.1.val)
    (fun idx => if idx.2.2.2.val = 0 then 1 - D.vR12 1 else headCap p₂ / (p₂ : ℚ) ^ idx.2.2.2.val)
    (fun idx => by
      by_cases h0 : idx.2.1.val = 0
      · simp only [h0, ↓reduceIte]; rw [← hQ5]; exact finprob_prob_mono μ1 _ _ fun u hu => hu.1
      · simp only [h0, ↓reduceIte]
        refine le_trans (finprob_prob_mono μ1 _
          (fun u => (((5 ^ idx.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => hu.2.2)) ?_
        exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) _
          (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) (min_le_left _ _)) _)
    hcov5
    (fun idx => by
      by_cases h0 : idx.2.2.1.val = 0
      · simp only [h0, ↓reduceIte]; rw [← hQ1R]; exact finprob_prob_mono μ2 _ _ fun u hu => hu.1
      · simp only [h0, ↓reduceIte]
        refine le_trans (finprob_prob_mono μ2 _
          (fun u => (((p₁ ^ idx.2.2.1.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => hu.2.2)) ?_
        exact primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1 (headTuple4_prime hP 2).2 (hne 2) _
          (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (min_le_left _ _)) _)
    hcov1
    (fun idx => by
      by_cases h0 : idx.2.2.2.val = 0
      · simp only [h0, ↓reduceIte]; rw [← hQ2R]; exact finprob_prob_mono μ3 _ _ fun u hu => hu.1
      · simp only [h0, ↓reduceIte]
        refine le_trans (finprob_prob_mono μ3 _
          (fun u => (((p₂ ^ idx.2.2.2.val : ℕ) : ℤ) ∣ (u.1.val : ℤ) - truncResOf S p₁ p₂ q e idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val))
          (fun u hu => hu.2.2)) ?_
        exact primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1 (headTuple4_prime hP 3).2 (hne 3) _
          (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (min_le_left _ _)) _)
    hcov2 t

private lemma case2_R_align_tail3 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (hB5c : 1 ≤ B5_c) (hB1c : 1 ≤ B1_c) (hB2c : 1 ≤ B2_c)
    (E5 : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S} → Prop) [DecidablePred E5]
    (v5 : ℚ) (hv5 : headCap 5 / 5 < 1 - v5)
    (hQ5 : (primeSurvProb 5 (H 1) S (hne 1)).prob E5 = 1 - v5) (lv3 : ℕ) :
    (∑ x1 ∈ Finset.univ.filter E5, (primeSurvProb 5 (H 1) S (hne 1)).pmf x1 *
      ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), (primeSurvProb p₁ (H 2) S (hne 2)).pmf x2 *
        ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), (primeSurvProb p₂ (H 3) S (hne 3)).pmf x3 *
          hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
            indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
              * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
              * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
              * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t))
    ≤ ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
        primeLevelWt 5 B5_c (1 - v5) lv5 * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
          * hinge ((boxA0 lv5 lv1 lv2
              + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                  ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                    indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)) - t) := by
  have hp1_5 : 5 ≤ p₁ := by have := hP.2.2.1; omega
  have hp2_5 : 5 ≤ p₂ := by have := hP.2.2.2.1; omega
  have hc1_lt_R : headCap p₁ / (p₁ : ℚ) < 1 - D.vR12 0 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₁ hp1_5
    have h2 := D.v12_valid 0; simp only [tailPair, Matrix.cons_val_zero] at h2; linarith
  have hc2_lt_R : headCap p₂ / (p₂ : ℚ) < 1 - D.vR12 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₂ hp2_5
    have h2 := D.v12_valid 1; simp only [tailPair, Matrix.cons_val_one, Matrix.cons_val] at h2; linarith
  let cap5 (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ := if idx.2.1.val = 0 then 1 - v5 else headCap 5 / (5 : ℚ) ^ idx.2.1.val
  let cap1R (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ := if idx.2.2.1.val = 0 then 1 - D.vR12 0 else headCap p₁ / (p₁ : ℚ) ^ idx.2.2.1.val
  let cap2R (idx : truncIdx H A_c B5_c B1_c B2_c) : ℚ := if idx.2.2.2.val = 0 then 1 - D.vR12 1 else headCap p₂ / (p₂ : ℚ) ^ idx.2.2.2.val
  let G5 := branchPrimeGrid 5 B5_c v5 (by decide) hB5c (le_of_lt hv5)
  let G1R := branchPrimeGrid p₁ B1_c (D.vR12 0) hp1_5 hB1c (le_of_lt hc1_lt_R)
  let G2R := branchPrimeGrid p₂ B2_c (D.vR12 1) hp2_5 hB2c (le_of_lt hc2_lt_R)
  have h3 := case2_R_align_tail3_grid S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t E5 v5 hQ5 G5 G1R G2R
    (fun idx => indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3))
    (fun _ => indQ_nonneg _)
    (fun idx => by
      have hc := branchPrimeGrid_covers 5 B5_c v5 (by decide) hB5c (le_of_lt hv5)
      split_ifs with h0
      · exact hc.1
      · exact hc.2 idx.2.1.val (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) (min_le_right _ _)))
    (fun idx => by
      have hc := branchPrimeGrid_covers p₁ B1_c (D.vR12 0) hp1_5 hB1c (le_of_lt hc1_lt_R)
      split_ifs with h0
      · exact hc.1
      · exact hc.2 idx.2.2.1.val (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (min_le_right _ _)))
    (fun idx => by
      have hc := branchPrimeGrid_covers p₂ B2_c (D.vR12 1) hp2_5 hB2c (le_of_lt hc2_lt_R)
      split_ifs with h0
      · exact hc.1
      · exact hc.2 idx.2.2.2.val (Nat.pos_of_ne_zero h0) (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (min_le_right _ _)))
  refine le_trans h3 ?_
  have hL_flat :
      (∑ j1 : Fin (B5_c + 1), G5.len j1 *
        ∑ j2 : Fin (B1_c + 1), G1R.len j2 *
          ∑ j3 : Fin (B2_c + 1), G2R.len j3 *
            hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
              indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
                * indQ (G5.b j1.succ ≤ cap5 idx)
                * indQ (G1R.b j2.succ ≤ cap1R idx)
                * indQ (G2R.b j3.succ ≤ cap2R idx)) - t))
      = ∑ j1 : Fin (B5_c + 1), ∑ j2 : Fin (B1_c + 1), ∑ j3 : Fin (B2_c + 1),
          G5.len j1 * G1R.len j2 * G2R.len j3 *
            hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
              indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
                * indQ (G5.b j1.succ ≤ cap5 idx)
                * indQ (G1R.b j2.succ ≤ cap1R idx)
                * indQ (G2R.b j3.succ ≤ cap2R idx)) - t) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ =>
      Finset.sum_congr rfl fun j3 _ => by ring
  have hR_rev : ∀ (f : ℕ → ℕ → ℕ → ℚ),
      (∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1), f lv5 lv1 lv2)
      = ∑ j1 : Fin (B5_c + 1), ∑ j2 : Fin (B1_c + 1), ∑ j3 : Fin (B2_c + 1),
          f (B5_c - j1.val) (B1_c - j2.val) (B2_c - j3.val) := fun f => by
    rw [← sum_fin_rev_range]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [← sum_fin_rev_range]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [← sum_fin_rev_range]
  refine le_trans (le_of_eq hL_flat) ?_
  rw [hR_rev]
  refine Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => Finset.sum_le_sum fun j3 _ => ?_
  rw [show G5.len j1 = primeLevelWt 5 B5_c (1 - v5) (B5_c - j1.val) from
      (branchPrimeGrid_len ..).trans (primeBranchAtom_eq_primeLevelWt ..),
    show G1R.len j2 = primeLevelWt p₁ B1_c (1 - D.vR12 0) (B1_c - j2.val) from
      (branchPrimeGrid_len ..).trans (primeBranchAtom_eq_primeLevelWt ..),
    show G2R.len j3 = primeLevelWt p₂ B2_c (1 - D.vR12 1) (B2_c - j3.val) from
      (branchPrimeGrid_len ..).trans (primeBranchAtom_eq_primeLevelWt ..)]
  have hnn : 0 ≤ primeLevelWt 5 B5_c (1 - v5) (B5_c - j1.val)
      * primeLevelWt p₁ B1_c (1 - D.vR12 0) (B1_c - j2.val)
      * primeLevelWt p₂ B2_c (1 - D.vR12 1) (B2_c - j3.val) :=
    mul_nonneg (mul_nonneg (primeLevelWt_nonneg 5 B5_c (1 - v5) _ (by decide) hB5c (le_of_lt hv5))
      (primeLevelWt_nonneg p₁ B1_c (1 - D.vR12 0) _ hp1_5 hB1c (le_of_lt hc1_lt_R)))
      (primeLevelWt_nonneg p₂ B2_c (1 - D.vR12 1) _ hp2_5 hB2c (le_of_lt hc2_lt_R))
  refine mul_le_mul_of_nonneg_left ?_ hnn
  have heqS : (∑ idx : truncIdx H A_c B5_c B1_c B2_c,
        indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
        * indQ (G5.b j1.succ ≤ cap5 idx) * indQ (G1R.b j2.succ ≤ cap1R idx)
        * indQ (G2R.b j3.succ ≤ cap2R idx))
      = ∑ idx : truncIdx H A_c B5_c B1_c B2_c,
        indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
        * indQ (idx.2.1.val ≤ B5_c - j1.val) * indQ (idx.2.2.1.val ≤ B1_c - j2.val)
        * indQ (idx.2.2.2.val ≤ B2_c - j3.val) :=
    Finset.sum_congr rfl fun idx _ => by
      rw [show indQ (G5.b j1.succ ≤ cap5 idx) = indQ (idx.2.1.val ≤ B5_c - j1.val) from
            branchPrimeGrid_indQ_eq 5 B5_c v5 (by decide) hB5c hv5 j1 idx.2.1.val (le_trans (Nat.lt_succ_iff.mp idx.2.1.isLt) (min_le_right _ _)),
        show indQ (G1R.b j2.succ ≤ cap1R idx) = indQ (idx.2.2.1.val ≤ B1_c - j2.val) from
            branchPrimeGrid_indQ_eq p₁ B1_c (D.vR12 0) hp1_5 hB1c hc1_lt_R j2 idx.2.2.1.val (le_trans (Nat.lt_succ_iff.mp idx.2.2.1.isLt) (min_le_right _ _)),
        show indQ (G2R.b j3.succ ≤ cap2R idx) = indQ (idx.2.2.2.val ≤ B2_c - j3.val) from
            branchPrimeGrid_indQ_eq p₂ B2_c (D.vR12 1) hp2_5 hB2c hc2_lt_R j3 idx.2.2.2.val (le_trans (Nat.lt_succ_iff.mp idx.2.2.2.isLt) (min_le_right _ _))]
  rw [heqS]
  refine hinge_mono (sub_le_sub_right (sum_idx_le_boxA0_plus (case2ZBranch S p₁ p₂ q e D.rR)
    (truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR) ?_
    lv3 (B5_c - j1.val) (B1_c - j2.val) (B2_c - j3.val)) t)
  intro idx ha1 ⟨hex, h3'⟩
  have hc := Classical.choose_spec hex
  exact ⟨ha1, Classical.choose hex, hc.1, hc.2, by rwa [truncResOf_spec hS hc.1 hc.2]⟩

private lemma case2_G45_R_aligned_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hAc : 3 ≤ A_c) (hB5c : 1 ≤ B5_c) (hB1c : 1 ≤ B1_c) (hB2c : 1 ≤ B2_c) :
    let P := headTuple4 p₁ p₂
    let μ0 := primeSurvProb 3 (H 0) S (hne 0)
    let μ1 := primeSurvProb 5 (H 1) S (hne 1)
    let μ2 := primeSurvProb p₁ (H 2) S (hne 2)
    let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
    (∑ x0 ∈ Finset.univ.filter (fun u => u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val), μ0.pmf x0 *
      ∑ x1 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) u), μ1.pmf x1 *
        ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), μ2.pmf x2 *
          ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), μ3.pmf x3 *
            hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) e - t))
    + (∑ x0 ∈ Finset.univ.filter (fun u => u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val), μ0.pmf x0 *
        ∑ x1 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ cell45RemovalEvent (H 1) S (D.rCell 0) u), μ1.pmf x1 *
          ∑ x2 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₁ (H 2) S D.rR u), μ2.pmf x2 *
            ∑ x3 ∈ Finset.univ.filter (fun u => ¬ branchRemovalEvent p₂ (H 3) S D.rR u), μ3.pmf x3 *
              hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c ((headSpace4Equiv P H S).symm (x0, x1, x2, x3)) e - t))
    ≤ (∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
          ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
            mod3LevelWt D.s (mod9SR D.s) A_c lv3
              * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5
              * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1
              * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
              * hinge ((boxA0 lv5 lv1 lv2
                  + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                      ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                        indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)) - t))
      + D.w0 * (∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
            mod3LevelWt D.s (mod9SRcut D.s) A_c lv3
              * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1
              * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
              * hinge ((boxA0 0 lv1 lv2
                  + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (0 + 1),
                      ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                        indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)) - t)) := by
  dsimp only
  let μ0 := primeSurvProb 3 (H 0) S (hne 0); let μ1 := primeSurvProb 5 (H 1) S (hne 1)
  let μ2 := primeSurvProb p₁ (H 2) S (hne 2); let μ3 := primeSurvProb p₂ (H 3) S (hne 3)
  have hord := clause2a_mod9_ordering D.s D.s_valid
  have hz := clause1a_zone_props D.v5R D.v5B D.w0 D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.w0_valid.1 D.w0_valid.2
  have hc5_lt_cut : headCap 5 / 5 < 1 - (D.v5R + D.w0) := by
    have h415 : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    rw [h415]; unfold tRcut at hz; linarith [hz.1]
  have hc5_lt_R : headCap 5 / 5 < 1 - D.v5R := by linarith [D.w0_valid.1]
  have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val :=
    fun i j hij h => hij (D.rCell_inj (Fin.ext h))
  let E3R (u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}) : Prop :=
    u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val
  let E3Rc (u : {u : Fin (3 ^ (H 0)) // u ∈ PrimeSurv 3 (H 0) S}) : Prop :=
    u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val
  let E5R_all (u : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}) : Prop := ¬ branchRemovalEvent 5 (H 1) S D.rR u
  let E5_main (u : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}) : Prop :=
    ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ ¬ cell45RemovalEvent (H 1) S (D.rCell 0) u
  let E5_cut (u : {u : Fin (5 ^ (H 1)) // u ∈ PrimeSurv 5 (H 1) S}) : Prop :=
    ¬ branchRemovalEvent 5 (H 1) S D.rR u ∧ cell45RemovalEvent (H 1) S (D.rCell 0) u
  let E1R (u : {u : Fin (p₁ ^ (H 2)) // u ∈ PrimeSurv p₁ (H 2) S}) : Prop := ¬ branchRemovalEvent p₁ (H 2) S D.rR u
  let E2R (u : {u : Fin (p₂ ^ (H 3)) // u ∈ PrimeSurv p₂ (H 3) S}) : Prop := ¬ branchRemovalEvent p₂ (H 3) S D.rR u
  have hQ3R : μ0.prob E3R = mod9SR D.s / mod9M3 D.s := by
    rw [finprob_prob_disj_union μ0 _ _ (by
      rintro u ⟨h0, h1 | h2⟩
      · exact hcell_ne 0 1 (by decide) (h0.symm.trans h1)
      · exact hcell_ne 0 2 (by decide) (h0.symm.trans h2)),
      finprob_prob_disj_union μ0 _ _ (fun u ⟨h1, h2⟩ => hcell_ne 1 2 (by decide) (h1.symm.trans h2)),
      case2_cell_prob D 0, case2_cell_prob D 1, case2_cell_prob D 2]; unfold mod9Q mod9SR; ring
  have hQ3Rc : μ0.prob E3Rc = mod9SRcut D.s / mod9M3 D.s := by
    rw [finprob_prob_disj_union μ0 _ _ (fun u ⟨h1, h2⟩ => hcell_ne 1 2 (by decide) (h1.symm.trans h2)),
      case2_cell_prob D 1, case2_cell_prob D 2]; unfold mod9Q mod9SRcut; ring
  have hQ5R : μ1.prob E5R_all = 1 - D.v5R := by rw [finprob_prob_compl, D.v5R_eq]
  have hQ5_main : μ1.prob E5_main = 1 - (D.v5R + D.w0) := by
    have hcompl : μ1.prob (fun u => ¬ E5_main u) = D.v5R + D.w0 := by
      have heq : ∀ u, (¬ E5_main u) ↔ (branchRemovalEvent 5 (H 1) S D.rR u ∨
          (cell45RemovalEvent (H 1) S (D.rCell 0) u ∧ ¬ branchRemovalEvent 5 (H 1) S D.rR u)) :=
        fun u => by dsimp only [E5_main]; tauto
      rw [finprob_prob_congr μ1 _ _ heq,
        finprob_prob_disj_union μ1 (branchRemovalEvent 5 (H 1) S D.rR)
          (fun u => cell45RemovalEvent (H 1) S (D.rCell 0) u ∧ ¬ branchRemovalEvent 5 (H 1) S D.rR u)
          (fun u ⟨h1, _, h2⟩ => h2 h1),
        ← D.v5R_eq, ← D.w0_eq]
    have hc := finprob_prob_compl μ1 E5_main; linarith
  have hE3R_mod3 : ∀ u, E3R u → u.1.val % 3 = D.rR := by
    rintro u (h0 | h1 | h2)
    · have := D.rCell_branch 0; simp only [Fin.val_zero, show (0 : ℕ) < 3 by decide, ↓reduceIte] at this; omega
    · have := D.rCell_branch 1; simp only [Fin.val_one, show (1 : ℕ) < 3 by decide, ↓reduceIte] at this; omega
    · have := D.rCell_branch 2; simp only [show (2 : Fin 5).val < 3 by decide, ↓reduceIte] at this; omega
  have hE3Rc_mod3 : ∀ u, E3Rc u → u.1.val % 3 = D.rR := fun u hu => hE3R_mod3 u (Or.inr hu)
  have h1 := case2_R_align_x0 S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t hq hq_not hAc
    E3R E5_main (mod9SR D.s) (by linarith [hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1]) hQ3R hE3R_mod3
  have h2 := case2_R_align_x0 S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t hq hq_not hAc
    E3Rc E5_cut (mod9SRcut D.s) hord.2.2.2.1 hQ3Rc hE3Rc_mod3
  have hdiff := (clause2a_standalone.2.1 D.s A_c D.s_valid hAc).2.2.2
  have hs0_nn : 0 ≤ D.s 0 / mod9M3 D.s := by
    show 0 ≤ mod9Q D.s 0; rw [← case2_cell_prob D 0]; exact finprob_prob_nonneg _ _
  let I_main (lv3 : ℕ) : ℚ :=
    ∑ x1 ∈ Finset.univ.filter E5_main, μ1.pmf x1 *
      ∑ x2 ∈ Finset.univ.filter E1R, μ2.pmf x2 *
        ∑ x3 ∈ Finset.univ.filter E2R, μ3.pmf x3 *
          hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
            indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
              * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
              * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
              * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t)
  let I_cut (lv3 : ℕ) : ℚ :=
    ∑ x1 ∈ Finset.univ.filter E5_cut, μ1.pmf x1 *
      ∑ x2 ∈ Finset.univ.filter E1R, μ2.pmf x2 *
        ∑ x3 ∈ Finset.univ.filter E2R, μ3.pmf x3 *
          hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
            indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
              * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
              * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
              * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t)
  let I_all (lv3 : ℕ) : ℚ :=
    ∑ x1 ∈ Finset.univ.filter E5R_all, μ1.pmf x1 *
      ∑ x2 ∈ Finset.univ.filter E1R, μ2.pmf x2 *
        ∑ x3 ∈ Finset.univ.filter E2R, μ3.pmf x3 *
          hinge ((∑ idx : truncIdx H A_c B5_c B1_c B2_c,
            indQ ((idx.1.val = 0 ∨ truncZBr S p₁ p₂ H q e A_c B5_c B1_c B2_c D.rR idx) ∧ idx.1.val ≤ lv3)
              * indQ (truncI1 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x1)
              * indQ (truncI2 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x2)
              * indQ (truncI3 S p₁ p₂ H q e A_c B5_c B1_c B2_c idx x3)) - t)
  have hI_add : ∀ lv3, I_main lv3 + I_cut lv3 = I_all lv3 := by
    intro lv3; dsimp only [I_main, I_cut, I_all]
    have hdisj : Disjoint (Finset.univ.filter E5_main) (Finset.univ.filter E5_cut) :=
      Finset.disjoint_left.mpr fun u h1' h2' => (Finset.mem_filter.mp h1').2.2 (Finset.mem_filter.mp h2').2.2
    have hunion : Finset.univ.filter E5_main ∪ Finset.univ.filter E5_cut = Finset.univ.filter E5R_all := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E5_main, E5_cut, E5R_all]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hcomb :
      (∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SR D.s) A_c lv3 * I_main lv3)
      + (∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * I_cut lv3)
      = (∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * I_all lv3)
        + (D.s 0 / mod9M3 D.s) * I_main 1 := by
    rw [← Finset.sum_add_distrib]
    have hsp : Finset.Icc 1 A_c = insert 1 (Finset.Icc 2 A_c) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have htail_eq : ∑ lv3 ∈ Finset.Icc 2 A_c,
        (mod3LevelWt D.s (mod9SR D.s) A_c lv3 * I_main lv3 + mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * I_cut lv3)
        = ∑ lv3 ∈ Finset.Icc 2 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * I_all lv3 :=
      Finset.sum_congr rfl fun lv3 hlv3 => by rw [hdiff.2 lv3 (Finset.mem_Icc.mp hlv3).1, ← mul_add, hI_add lv3]
    rw [htail_eq]
    have hw1 : mod3LevelWt D.s (mod9SR D.s) A_c 1 = mod3LevelWt D.s (mod9SRcut D.s) A_c 1 + D.s 0 / mod9M3 D.s := by
      linarith [hdiff.1]
    rw [hw1, ← hI_add 1]; ring
  refine le_trans (add_le_add h1 h2) ?_
  change (∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SR D.s) A_c lv3 * I_main lv3)
    + (∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * I_cut lv3) ≤ _
  rw [hcomb]
  let H_R (lv3 lv5 lv1 lv2 : ℕ) : ℚ :=
    primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
      * hinge ((boxA0 lv5 lv1 lv2
          + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
              ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)) - t)
  have hbd_all : ∀ lv3 ∈ Finset.Icc 1 A_c,
      mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * I_all lv3
      ≤ mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 *
        ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R) lv5 * H_R lv3 lv5 lv1 lv2 := fun lv3 _ => by
    refine mul_le_mul_of_nonneg_left (le_trans (case2_R_align_tail3 S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t
        hB5c hB1c hB2c E5R_all D.v5R hc5_lt_R hQ5R lv3) (le_of_eq ?_))
      (mod3LevelWt_nonneg D.s (mod9SRcut D.s) A_c D.s_valid (le_of_lt hord.2.2.2.1) hAc lv3)
    refine Finset.sum_congr rfl fun lv5 _ => Finset.sum_congr rfl fun lv1 _ => Finset.sum_congr rfl fun lv2 _ => by dsimp only [H_R]; ring
  have hbd_m1 : (D.s 0 / mod9M3 D.s) * I_main 1
      ≤ (D.s 0 / mod9M3 D.s) *
        ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R 1 lv5 lv1 lv2 := by
    refine mul_le_mul_of_nonneg_left (le_trans (case2_R_align_tail3 S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t
        hB5c hB1c hB2c E5_main (D.v5R + D.w0) hc5_lt_cut hQ5_main 1) (le_of_eq ?_)) hs0_nn
    have hsub_eq : 1 - (D.v5R + D.w0) = 1 - D.v5R - D.w0 := by ring
    rw [hsub_eq]; refine Finset.sum_congr rfl fun lv5 _ => Finset.sum_congr rfl fun lv1 _ => Finset.sum_congr rfl fun lv2 _ => by dsimp only [H_R]; ring
  refine le_trans (add_le_add (Finset.sum_le_sum hbd_all) hbd_m1) ?_
  have hp5_split : ∀ lv5,
      primeLevelWt 5 B5_c (1 - D.v5R) lv5
      = primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 + if lv5 = 0 then D.w0 else 0 := by
    intro lv5; unfold primeLevelWt; split_ifs <;> ring
  have hrew1 : ∀ lv3 : ℕ,
      (∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
        primeLevelWt 5 B5_c (1 - D.v5R) lv5 * H_R lv3 lv5 lv1 lv2)
      = (∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2)
        + D.w0 * (∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1), H_R lv3 0 lv1 lv2) := by
    intro lv3
    have hsp0 : Finset.range (B5_c + 1) = insert 0 (Finset.Icc 1 B5_c) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest : ∑ lv5 ∈ Finset.Icc 1 B5_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R) lv5 * H_R lv3 lv5 lv1 lv2
        = ∑ lv5 ∈ Finset.Icc 1 B5_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
            primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2 :=
      Finset.sum_congr rfl fun lv5 hlv5 => Finset.sum_congr rfl fun lv1 _ => Finset.sum_congr rfl fun lv2 _ => by
        rw [hp5_split lv5]; simp only [show lv5 ≠ 0 by have := (Finset.mem_Icc.mp hlv5).1; omega, ↓reduceIte, add_zero]
    rw [hrest, hp5_split 0]; simp only [↓reduceIte, add_mul, Finset.sum_add_distrib, Finset.mul_sum]; ring
  simp_rw [hrew1, mul_add, Finset.sum_add_distrib]
  have hsp1 : Finset.Icc 1 A_c = insert 1 (Finset.Icc 2 A_c) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmain_part :
      (∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 *
        ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2)
      + (D.s 0 / mod9M3 D.s) *
        (∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R 1 lv5 lv1 lv2)
      = ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
          ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
            mod3LevelWt D.s (mod9SR D.s) A_c lv3 * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2 := by
    rw [hsp1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h1' : (mod3LevelWt D.s (mod9SRcut D.s) A_c 1 + D.s 0 / mod9M3 D.s) = mod3LevelWt D.s (mod9SR D.s) A_c 1 := by
      linarith [hdiff.1]
    have htail : ∑ lv3 ∈ Finset.Icc 2 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 *
        ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2
        = ∑ lv3 ∈ Finset.Icc 2 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
            ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
              mod3LevelWt D.s (mod9SR D.s) A_c lv3 * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2 := by
      refine Finset.sum_congr rfl fun lv3 hlv3 => ?_
      rw [← hdiff.2 lv3 (Finset.mem_Icc.mp hlv3).1]
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lv5 _ => Finset.sum_congr rfl fun lv1 _ =>
        Finset.sum_congr rfl fun lv2 _ => by ring
    rw [htail]
    have hhead : mod3LevelWt D.s (mod9SRcut D.s) A_c 1 *
        (∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R 1 lv5 lv1 lv2)
        + (D.s 0 / mod9M3 D.s) *
        (∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R 1 lv5 lv1 lv2)
        = ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
            mod3LevelWt D.s (mod9SR D.s) A_c 1 * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R 1 lv5 lv1 lv2 := by
      rw [← add_mul, h1']; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lv5 _ => Finset.sum_congr rfl fun lv1 _ =>
        Finset.sum_congr rfl fun lv2 _ => by ring
    linarith
  have hw0_part :
      ∑ lv3 ∈ Finset.Icc 1 A_c, mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 *
        (D.w0 * ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1), H_R lv3 0 lv1 lv2)
      = D.w0 * ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
          mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * H_R lv3 0 lv1 lv2 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv1 _ =>
      Finset.sum_congr rfl fun lv2 _ => by ring
  have hfin1 :
      ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
        mod3LevelWt D.s (mod9SR D.s) A_c lv3 * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5 * H_R lv3 lv5 lv1 lv2
      = ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1), ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
        mod3LevelWt D.s (mod9SR D.s) A_c lv3 * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5
          * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
          * hinge ((boxA0 lv5 lv1 lv2
              + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                  ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                    indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)) - t) :=
    Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv5 _ => Finset.sum_congr rfl fun lv1 _ =>
      Finset.sum_congr rfl fun lv2 _ => by dsimp only [H_R]; ring
  have hfin2 :
      ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
        mod3LevelWt D.s (mod9SRcut D.s) A_c lv3 * H_R lv3 0 lv1 lv2
      = ∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
        mod3LevelWt D.s (mod9SRcut D.s) A_c lv3
          * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
          * hinge ((boxA0 0 lv1 lv2
              + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (0 + 1),
                  ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
                    indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)) - t) :=
    Finset.sum_congr rfl fun lv3 _ => Finset.sum_congr rfl fun lv1 _ =>
      Finset.sum_congr rfl fun lv2 _ => by dsimp only [H_R]; ring
  exact le_of_eq (by rw [add_right_comm, hmain_part, hw0_part, hfin1, hfin2])

private lemma case2_G45_branch_aligned_master (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (_hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_c B5_c B1_c B2_c : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hAc : 3 ≤ A_c) (hB5c : 1 ≤ B5_c) (hB1c : 1 ≤ B1_c) (hB2c : 1 ≤ B2_c) :
    let P := headTuple4 p₁ p₂
    let NR (lv3 lv5 lv1 lv2 : ℕ) : ℚ :=
      boxA0 lv5 lv1 lv2
        + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
            ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (case2ZBranch S p₁ p₂ q e D.rR a b5 b1 b2)
    let NB (lv3 lv5 lv1 lv2 : ℕ) : ℚ :=
      boxA0 lv5 lv1 lv2
        + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
            ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (case2ZBranch S p₁ p₂ q e D.rB a b5 b1 b2)
    ∑ x ∈ Finset.univ.filter D.G45,
        (crtFibreMeasure4 P H S hne).pmf x * hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c x e - t)
      ≤ (∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
            ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
              mod3LevelWt D.s (mod9SR D.s) A_c lv3
                * primeLevelWt 5 B5_c (1 - D.v5R - D.w0) lv5
                * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1
                * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
                * hinge (NR lv3 lv5 lv1 lv2 - t))
        + D.w0 * (∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
              mod3LevelWt D.s (mod9SRcut D.s) A_c lv3
                * primeLevelWt p₁ B1_c (1 - D.vR12 0) lv1
                * primeLevelWt p₂ B2_c (1 - D.vR12 1) lv2
                * hinge (NR lv3 0 lv1 lv2 - t))
        + (∑ lv3 ∈ Finset.Icc 1 A_c, ∑ lv5 ∈ Finset.range (B5_c + 1),
            ∑ lv1 ∈ Finset.range (B1_c + 1), ∑ lv2 ∈ Finset.range (B2_c + 1),
              mod3LevelWt D.s (mod9SB D.s) A_c lv3
                * primeLevelWt 5 B5_c (1 - D.v5B) lv5
                * primeLevelWt p₁ B1_c (1 - D.vB12 0) lv1
                * primeLevelWt p₂ B2_c (1 - D.vB12 1) lv2
                * hinge (NB lv3 lv5 lv1 lv2 - t)) := by
  dsimp only
  rw [case2_G45_box_split D (fun x => hinge (truncStageCount4 p₁ p₂ H q S A_c B5_c B1_c B2_c x e - t))]
  exact add_le_add
    (case2_G45_R_aligned_le S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t hq hq_not hAc hB5c hB1c hB2c)
    (case2_G45_B_aligned_le S p₁ p₂ H hS hP hne D q e A_c B5_c B1_c B2_c t hq hq_not hAc hB5c hB1c hB2c)

-- ============================================================================
-- Corollary 2b.1: Concrete 5-Zone 45-LiveBox Dominance (`cell45Exp`, `cell45ExactE1`)
-- ============================================================================

private lemma mod3_single_le_cellPhiFin (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (m t : ℚ)
    (hs : Mod9CellWeights s) (hbr : max5 s < s_br) (hA : 3 ≤ A) (_hm : 0 ≤ m)
    (mA : ℕ → ℚ) (hmA : ∀ a, 1 ≤ a → a ≤ A → mA a ≤ m) :
    (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t))
      ≤ cellPhiFin s s_br A m t := by
  have h1 : ∀ lv3 ∈ Finset.Icc 1 A,
      m + (∑ a ∈ Finset.Icc 1 lv3, mA a) ≤ ((lv3 + 1 : ℕ) : ℚ) * m := by
    intro lv3 hlv3
    rcases Finset.mem_Icc.mp hlv3 with ⟨h1', hA'⟩
    have hsum : ∑ a ∈ Finset.Icc 1 lv3, mA a ≤ (lv3 : ℚ) * m := by
      calc ∑ a ∈ Finset.Icc 1 lv3, mA a
          ≤ ∑ _a ∈ Finset.Icc 1 lv3, m := Finset.sum_le_sum fun a ha =>
              hmA a (Finset.mem_Icc.mp ha).1 (le_trans (Finset.mem_Icc.mp ha).2 hA')
        _ = (lv3 : ℚ) * m := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast; linarith
  have hstep : (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t))
      ≤ ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_br A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) :=
    Finset.sum_le_sum fun lv3 hlv3 => mul_le_mul_of_nonneg_left
      (hinge_mono (sub_le_sub_right (h1 lv3 hlv3) t))
      (mod3LevelWt_nonneg s s_br A hs (le_of_lt hbr) hA lv3)
  refine le_trans hstep (le_of_eq ?_)
  have hsp : Finset.Icc 1 A = insert 1 (insert 2 (insert A (Finset.Ico 3 A))) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp)]
  unfold cellPhiFin mod3LevelWt
  simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show A ≠ 1 by omega, show A ≠ 2 by omega,
    show ¬ (3 ≤ A ∧ A < A) by omega]
  have hmid : ∑ a ∈ Finset.Ico 3 A,
      (if a = 1 then s_br / mod9M3 s - max5 s / mod9M3 s
       else if a = 2 then max5 s / mod9M3 s - 1 / mod9M3 s / 27
       else if 3 ≤ a ∧ a < A then 1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)
       else if a = A then 1 / mod9M3 s / (3 : ℚ) ^ A else 0) * hinge (((a + 1 : ℕ) : ℚ) * m - t)
      = ∑ a ∈ Finset.Ico 3 A,
          (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) :=
    Finset.sum_congr rfl fun a ha => by
      rcases Finset.mem_Ico.mp ha with ⟨h3, hlt⟩
      simp [show a ≠ 1 by omega, show a ≠ 2 by omega, h3, hlt]
  rw [hmid]
  have h2m : (((1 + 1 : ℕ) : ℚ) * m - t) = 2 * m - t := by push_cast; ring
  have h3m : (((2 + 1 : ℕ) : ℚ) * m - t) = 3 * m - t := by push_cast; ring
  rw [h2m, h3m]; ring

private lemma mod3_pair_le_cellPairFin_ord (s : Fin 5 → ℚ) (s_big s_small : ℚ) (A : ℕ) (m t : ℚ)
    (hs : Mod9CellWeights s) (hsm : max5 s < s_small) (hle : s_small ≤ s_big) (hA : 3 ≤ A) (hm : 0 ≤ m)
    (mA mB : ℕ → ℚ) (hmAB : ∀ a, 1 ≤ a → a ≤ A → 0 ≤ mA a ∧ 0 ≤ mB a ∧ mA a + mB a ≤ m) :
    (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_big A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t))
    + (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_small A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mB a) - t))
      ≤ cellPhiFin s s_big A m t + (s_small / mod9M3 s) * hinge (m - t) := by
  have hord := clause2a_mod9_ordering s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
  have hc3_pos : 0 < 1 / mod9M3 s := by positivity
  let q_big := s_big / mod9M3 s
  let q_small := s_small / mod9M3 s
  have hq_sm_pos : max5 s / mod9M3 s < q_small := div_lt_div_of_pos_right hsm hM3_pos
  have hq_le : q_small ≤ q_big := div_le_div_of_nonneg_right hle (le_of_lt hM3_pos)
  have hq0 : 0 ≤ q_small := le_of_lt (lt_trans (div_pos (by linarith [hord.2.2.1]) hM3_pos) hq_sm_pos)
  let G : IntervalGrid q_big :=
    { m := A + 1
      b := fun k =>
        if k.val = 0 then 0
        else if k.val ≤ A - 2 then (1 / mod9M3 s) / (3 : ℚ) ^ (A + 1 - k.val)
        else if k.val = A - 1 then max5 s / mod9M3 s
        else if k.val = A then q_small
        else q_big
      b_zero := by simp
      b_last := by
        simp [show ¬ (A + 1 ≤ A - 2) by omega, show ¬ (A + 1 = A - 1) by omega]
      mono := fun k => by
        have hk := k.isLt; dsimp only [Fin.val_castSucc, Fin.val_succ]
        by_cases h0 : k.val = 0
        · simp only [h0, ↓reduceIte, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ A - 2 by omega]; positivity
        · by_cases h1 : k.val + 1 ≤ A - 2
          · simp only [h0, show k.val ≤ A - 2 by omega, show ¬ (k.val + 1 = 0) by omega, h1, ↓reduceIte]
            have hsub : A + 1 - k.val = (A + 1 - (k.val + 1)) + 1 := by omega
            rw [hsub, pow_succ]
            exact div_le_div_of_nonneg_left (le_of_lt hc3_pos) (by positivity)
              (by nlinarith [pow_pos (by norm_num : (0 : ℚ) < 3) (A + 1 - (k.val + 1))])
          · by_cases h2 : k.val = A - 2
            · simp only [h2, show ¬ (A - 2 = 0) by omega, le_rfl, show A - 2 + 1 = A - 1 by omega,
                show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega, ↓reduceIte]
              have hsub : A + 1 - (A - 2) = 3 := by omega
              rw [hsub, show (1 / mod9M3 s) / (3 : ℚ) ^ 3 = 1 / (27 * mod9M3 s) by ring]
              exact le_of_lt hord.2.2.2.2.2.2
            · by_cases h3 : k.val = A - 1
              · simp only [h3, show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega,
                  show A - 1 + 1 = A by omega, show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega,
                  show ¬ (A = A - 1) by omega, ↓reduceIte]
                exact le_of_lt hq_sm_pos
              · have h4 : k.val = A := by omega
                simp only [h4, show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega,
                  show ¬ (A = A - 1) by omega, show ¬ (A + 1 = 0) by omega,
                  show ¬ (A + 1 ≤ A - 2) by omega, show ¬ (A + 1 = A - 1) by omega,
                  show ¬ (A + 1 = A) by omega, ↓reduceIte]
                exact hq_le }
  let rA (j : Fin A) : ℚ :=
    if j.val = 0 then q_big else if j.val = 1 then max5 s / mod9M3 s else (1 / mod9M3 s) / (3 : ℚ) ^ (j.val + 1)
  let rB (j : Fin A) : ℚ :=
    if j.val = 0 then q_small else if j.val = 1 then max5 s / mod9M3 s else (1 / mod9M3 s) / (3 : ℚ) ^ (j.val + 1)
  have hcov : G.covers q_small := ⟨⟨A, by dsimp [G]; omega⟩, by
    dsimp only [G]; simp [show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega, show ¬ (A = A - 1) by omega]⟩
  have hfree := clause2c_free_sigma_dominance q_small q_big m t
    (fun j : Fin A => mA (j.val + 1)) (fun j : Fin A => mB (j.val + 1)) rA rB rA G hq0 hq_le hm
    (fun j => hmAB (j.val + 1) (by omega) (by have := j.isLt; omega))
    (fun j => ⟨le_rfl, by dsimp only [rA, rB]; split_ifs <;> [exact hq_le; exact le_rfl; exact le_rfl]⟩)
    hcov
  have hlen_lt : ∀ k : Fin (A + 1), k.val < A → G.len k = mod3LevelWt s s_small A (A - k.val) := by
    intro k hk
    let k' : Fin A := ⟨k.val, hk⟩
    rw [← mod3BranchGrid_len s s_small A hs (le_of_lt hsm) hA k']
    unfold IntervalGrid.len mod3BranchGrid; dsimp only [G, k', Fin.val_castSucc, Fin.val_succ]
    by_cases h0 : k.val = 0
    · simp [h0, show ¬ (0 + 1 = 0) by omega, show 0 + 1 ≤ A - 2 by omega]
    · by_cases h1 : k.val + 1 ≤ A - 2
      · simp [h0, show k.val ≤ A - 2 by omega, h1]
      · by_cases h2 : k.val = A - 2
        · simp [h2, show ¬ (A - 2 = 0) by omega, show A - 2 + 1 = A - 1 by omega,
            show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega]
        · have h3 : k.val = A - 1 := by omega
          simp [h3, show ¬ (A - 1 = 0) by omega, show ¬ (A - 1 ≤ A - 2) by omega,
            show A - 1 + 1 = A by omega, show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega,
            show ¬ (A = A - 1) by omega, q_small]
  have hlen_last : G.len ⟨A, Nat.lt_succ_self A⟩ = q_big - q_small := by
    unfold IntervalGrid.len; dsimp only [G, Fin.val_castSucc, Fin.val_succ]
    simp [show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega, show ¬ (A = A - 1) by omega,
      show ¬ (A + 1 ≤ A - 2) by omega, show ¬ (A + 1 = A - 1) by omega]
  have hind_r : ∀ (k : Fin (A + 1)) (j : Fin A),
      indQ (G.b k.succ ≤ rA j) = indQ (j.val + 1 ≤ max 1 (A - k.val)) := by
    intro k j
    have hk := k.isLt; have hj := j.isLt
    by_cases hkA : k.val = A
    · have hG : G.b k.succ = q_big := by
        dsimp only [G, Fin.val_succ]
        simp [hkA, show ¬ (A + 1 ≤ A - 2) by omega, show ¬ (A + 1 = A - 1) by omega]
      rw [hG]; unfold indQ; dsimp only [rA]
      by_cases hj0 : j.val = 0
      · simp [hj0, hkA]
      · have hnotR : ¬ j.val + 1 ≤ max 1 (A - k.val) := by omega
        by_cases hj1 : j.val = 1
        · have hlt : max5 s / mod9M3 s < q_big := lt_of_lt_of_le hq_sm_pos hq_le
          have h1not : ¬ (1 + 1 ≤ max 1 (A - k.val)) := by omega
          simp only [hj1, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte, not_le.mpr hlt, h1not]
        · have hj3 : 3 ≤ j.val + 1 := by omega
          have hpow : (1 / mod9M3 s) / (3 : ℚ) ^ (j.val + 1) ≤ 1 / (27 * mod9M3 s) := by
            rw [← show (1 / mod9M3 s) / (3 : ℚ) ^ 3 = 1 / (27 * mod9M3 s) by ring]
            exact div_le_div_of_nonneg_left (le_of_lt hc3_pos) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hj3)
          have hlt : (1 / mod9M3 s) / (3 : ℚ) ^ (j.val + 1) < q_big := by linarith [hord.2.2.2.2.2.2, hq_sm_pos, hq_le]
          simp only [hj0, hj1, ↓reduceIte, not_le.mpr hlt, hnotR]
    · have hklt : k.val < A := by omega
      have hmax : max 1 (A - k.val) = A - k.val := by omega
      rw [hmax]
      let k' : Fin A := ⟨k.val, hklt⟩
      have hGb : G.b k.succ = (mod3BranchGrid s s_small A hs (le_of_lt hsm) hA).b k'.succ := by
        dsimp only [G, mod3BranchGrid, k', Fin.val_succ]
        by_cases h1 : k.val + 1 ≤ A - 2
        · simp [h1]
        · by_cases h2 : k.val + 1 = A - 1
          · simp [h2]
          · have h3 : k.val + 1 = A := by omega
            simp [h3, q_small]
      have hle_sm : G.b k.succ ≤ q_small := by
        rw [hGb]
        exact le_trans (intervalGrid_mono_le (mod3BranchGrid s s_small A hs (le_of_lt hsm) hA) (Fin.le_last _))
          (le_of_eq (mod3BranchGrid s s_small A hs (le_of_lt hsm) hA).b_last)
      by_cases hj0 : j.val = 0
      · have hle_big : G.b k.succ ≤ q_big := le_trans hle_sm hq_le
        dsimp only [rA]; simp only [hj0, ↓reduceIte, indQ, hle_big, show 0 + 1 ≤ A - k.val by omega]
      · have hsame : rA j = if j.val + 1 = 0 then s_small / mod9M3 s
            else if True then (if j.val + 1 = 1 then s_small / mod9M3 s
              else if j.val + 1 = 2 then max5 s / mod9M3 s
              else (1 / mod9M3 s) / (3 : ℚ) ^ (j.val + 1)) else 0 := by
          dsimp only [rA]; by_cases hj1 : j.val = 1 <;> simp [hj0, hj1, show j.val + 1 = 2 ↔ j.val = 1 by omega]
        rw [hGb, hsame, mod3BranchGrid_indQ_eq s s_small A hs hsm hA k' (j.val + 1) (by omega) True]
        simp [k']
  have hind_rB : ∀ (k : Fin (A + 1)) (_hk : k.val < A) (j : Fin A),
      indQ (G.b k.succ ≤ rB j) = indQ (j.val + 1 ≤ A - k.val) := by
    intro k hk j
    by_cases hj0 : j.val = 0
    · dsimp only [rB]; simp only [hj0, ↓reduceIte, indQ]
      have hle_sm : G.b k.succ ≤ q_small := by
        have hle_idx : k.succ ≤ (⟨A, by omega⟩ : Fin (A + 2)) := by change k.val + 1 ≤ A; omega
        refine le_trans (intervalGrid_mono_le G hle_idx) (le_of_eq ?_)
        dsimp only [G]; simp [show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega, show ¬ (A = A - 1) by omega]
      simp [hle_sm, show 0 + 1 ≤ A - k.val by omega]
    · have heq : rB j = rA j := by dsimp only [rA, rB]; simp [hj0]
      rw [heq, hind_r k j, show max 1 (A - k.val) = A - k.val by omega]
  have hsum_ind : ∀ (f : ℕ → ℚ) (lv : ℕ) (_hlv : 1 ≤ lv) (hlvA : lv ≤ A),
      (∑ j : Fin A, f (j.val + 1) * indQ (j.val + 1 ≤ lv)) = ∑ a ∈ Finset.Icc 1 lv, f a := by
    intro f lv _ hlvA
    unfold indQ
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin A => j.val + 1 ≤ lv)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin A => ¬ j.val + 1 ≤ lv), f (j.val + 1) * (if j.val + 1 ≤ lv then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [h2, add_zero]
    refine Finset.sum_bij (fun j _ => j.val + 1) ?_ ?_ ?_ (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
    · intro j hj; simp only [Finset.mem_Icc]; exact ⟨by omega, (Finset.mem_filter.mp hj).2⟩
    · intro a _ b _ hab; ext; omega
    · intro a ha; rcases Finset.mem_Icc.mp ha with ⟨h1, h2⟩
      exact ⟨⟨a - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
  have hA_split : ∀ (g : Fin (A + 1) → ℚ),
      ∑ k : Fin (A + 1), g k = g ⟨A, Nat.lt_succ_self A⟩ + ∑ k : Fin A, g k.castSucc := by
    intro g; rw [Fin.sum_univ_castSucc, add_comm]; rfl
  have hLHS1 :
      (∑ k : Fin (A + 1), G.len k * hinge (m + (∑ j : Fin A, mA (j.val + 1) * indQ (G.b k.succ ≤ rA j)) - t))
      = ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_big A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t) := by
    rw [hA_split, hlen_last]
    have hlast_sum : ∑ j : Fin A, mA (j.val + 1) * indQ (G.b (⟨A, Nat.lt_succ_self A⟩ : Fin (A + 1)).succ ≤ rA j)
        = ∑ a ∈ Finset.Icc 1 1, mA a := by
      simp_rw [hind_r]; simp only [Nat.sub_self, max_eq_left (Nat.zero_le 1)]
      exact hsum_ind mA 1 le_rfl (by omega)
    rw [hlast_sum]
    have hcast : ∑ k : Fin A, G.len k.castSucc * hinge (m + (∑ j : Fin A, mA (j.val + 1) * indQ (G.b k.castSucc.succ ≤ rA j)) - t)
        = ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_small A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t) := by
      rw [← sum_fin_rev_Icc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlen_lt k.castSucc k.isLt]
      congr 2; congr 1; congr 1
      simp_rw [hind_r, Fin.val_castSucc, show max 1 (A - k.val) = A - k.val by have := k.isLt; omega]
      exact hsum_ind mA (A - k.val) (by have := k.isLt; omega) (by omega)
    rw [hcast]
    have hsp1 : Finset.Icc 1 A = insert 1 (Finset.Icc 2 A) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have htail : ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s s_small A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t)
        = ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s s_big A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t) :=
      Finset.sum_congr rfl fun lv3 hlv3 => by
        unfold mod3LevelWt; simp [show lv3 ≠ 1 by have := (Finset.mem_Icc.mp hlv3).1; omega]
    rw [htail]
    have hw1 : (q_big - q_small) + mod3LevelWt s s_small A 1 = mod3LevelWt s s_big A 1 := by
      unfold mod3LevelWt; dsimp only [q_big, q_small]; simp only [↓reduceIte]; ring
    linarith [show (q_big - q_small) * hinge (m + ∑ a ∈ Finset.Icc 1 1, mA a - t)
      + mod3LevelWt s s_small A 1 * hinge (m + ∑ a ∈ Finset.Icc 1 1, mA a - t)
      = mod3LevelWt s s_big A 1 * hinge (m + ∑ a ∈ Finset.Icc 1 1, mA a - t) by rw [← add_mul, hw1]]
  have hLHS2 :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (A + 1) => G.b k.succ ≤ q_small),
        G.len k * hinge (m + (∑ j : Fin A, mB (j.val + 1) * indQ (G.b k.succ ≤ rB j)) - t))
      = ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_small A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mB a) - t) := by
    have hfilt_eq : Finset.univ.filter (fun k : Fin (A + 1) => G.b k.succ ≤ q_small)
        = if q_small < q_big then (Finset.univ : Finset (Fin A)).image Fin.castSucc else Finset.univ := by
      split_ifs with hlt
      · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk
          have hltA : k.val < A := by
            by_contra hge
            have hkA : k.val = A := by have := k.isLt; omega
            have hG : G.b k.succ = q_big := by
              dsimp only [G, Fin.val_succ]
              simp [hkA, show ¬ (A + 1 ≤ A - 2) by omega, show ¬ (A + 1 = A - 1) by omega]
            linarith
          exact ⟨⟨k.val, hltA⟩, rfl⟩
        · rintro ⟨k', rfl⟩
          have hle_idx : k'.castSucc.succ ≤ (⟨A, by omega⟩ : Fin (A + 2)) := by
            change k'.val + 1 ≤ A; have := k'.isLt; omega
          refine le_trans (intervalGrid_mono_le G hle_idx) (le_of_eq ?_)
          dsimp only [G]; simp [show ¬ (A = 0) by omega, show ¬ (A ≤ A - 2) by omega, show ¬ (A = A - 1) by omega]
      · ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hEq : q_small = q_big := le_antisymm hq_le (not_lt.mp hlt)
        rw [hEq]
        exact le_trans (intervalGrid_mono_le G (Fin.le_last _)) (le_of_eq G.b_last)
    rw [hfilt_eq]
    have hcastB : ∑ k : Fin A,
        G.len k.castSucc * hinge (m + (∑ j : Fin A, mB (j.val + 1) * indQ (G.b k.castSucc.succ ≤ rB j)) - t)
        = ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_small A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mB a) - t) := by
      rw [← sum_fin_rev_Icc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlen_lt k.castSucc k.isLt]
      congr 2; congr 1; congr 1
      simp_rw [hind_rB k.castSucc k.isLt, Fin.val_castSucc]
      exact hsum_ind mB (A - k.val) (by have := k.isLt; omega) (by omega)
    split_ifs with hlt
    · rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h)]
      exact hcastB
    · have hEq : q_small = q_big := le_antisymm hq_le (not_lt.mp hlt)
      rw [hA_split, hlen_last, hEq, sub_self, zero_mul, zero_add]
      exact hcastB
  have hRHS1 :
      (∑ k : Fin (A + 1), G.len k * hinge (m * (1 + ∑ j : Fin A, indQ (G.b k.succ ≤ rA j)) - t))
      = cellPhiFin s s_big A m t := by
    have heq_m : ∀ k : Fin (A + 1),
        m * (1 + ∑ j : Fin A, indQ (G.b k.succ ≤ rA j))
        = m + ∑ j : Fin A, m * indQ (G.b k.succ ≤ rA j) := by
      intro k; rw [mul_add, mul_one, Finset.mul_sum]
    simp_rw [heq_m]
    rw [hA_split, hlen_last]
    have hlast_sum : ∑ j : Fin A, m * indQ (G.b (⟨A, Nat.lt_succ_self A⟩ : Fin (A + 1)).succ ≤ rA j) = m := by
      simp_rw [hind_r]; simp only [Nat.sub_self, max_eq_left (Nat.zero_le 1)]
      rw [hsum_ind (fun _ => m) 1 le_rfl (by omega)]; simp
    rw [hlast_sum]
    have hcast : ∑ k : Fin A, G.len k.castSucc * hinge (m + (∑ j : Fin A, m * indQ (G.b k.castSucc.succ ≤ rA j)) - t)
        = ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_small A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t) := by
      rw [← sum_fin_rev_Icc]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlen_lt k.castSucc k.isLt]
      congr 2; congr 1
      simp_rw [hind_r, Fin.val_castSucc, show max 1 (A - k.val) = A - k.val by have := k.isLt; omega]
      rw [hsum_ind (fun _ => m) (A - k.val) (by have := k.isLt; omega) (by omega),
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : A - k.val + 1 - 1 = A - k.val := by omega
      rw [this]; push_cast; ring
    rw [hcast]
    have hsp1 : Finset.Icc 1 A = insert 1 (Finset.Icc 2 A) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp1, Finset.sum_insert (by simp)]
    have hcombine : (q_big - q_small) * hinge (m + m - t)
        + mod3LevelWt s s_small A 1 * hinge (((1 + 1 : ℕ) : ℚ) * m - t)
        = mod3LevelWt s s_big A 1 * hinge (2 * m - t) := by
      have h2m : m + m - t = 2 * m - t := by ring
      have h2m' : ((1 + 1 : ℕ) : ℚ) * m - t = 2 * m - t := by push_cast; ring
      rw [h2m, h2m', ← add_mul]; congr 1
      unfold mod3LevelWt; dsimp only [q_big, q_small]; simp only [↓reduceIte]; ring
    have htail : ∑ lv3 ∈ Finset.Icc 2 A, mod3LevelWt s s_small A lv3 * hinge (((lv3 + 1 : ℕ) : ℚ) * m - t)
        = mod3LevelWt s s_big A 2 * hinge (3 * m - t)
          + mod3LevelWt s s_big A A * hinge (((A + 1 : ℕ) : ℚ) * m - t)
          + ∑ a ∈ Finset.Ico 3 A, (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) := by
      have hsp2' : Finset.Icc 2 A = insert 2 (insert A (Finset.Ico 3 A)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsp2', Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have h2eq : mod3LevelWt s s_small A 2 = mod3LevelWt s s_big A 2 := by unfold mod3LevelWt; simp
      have hAeq : mod3LevelWt s s_small A A = mod3LevelWt s s_big A A := by
        unfold mod3LevelWt; simp [show A ≠ 1 by omega]
      have h3m : ((2 + 1 : ℕ) : ℚ) * m - t = 3 * m - t := by push_cast; ring
      have hmid : ∑ a ∈ Finset.Ico 3 A, mod3LevelWt s s_small A a * hinge (((a + 1 : ℕ) : ℚ) * m - t)
          = ∑ a ∈ Finset.Ico 3 A, (1 / mod9M3 s / (3 : ℚ) ^ a - 1 / mod9M3 s / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t) :=
        Finset.sum_congr rfl fun a ha => by
          rcases Finset.mem_Ico.mp ha with ⟨h3, hlt⟩
          unfold mod3LevelWt; simp [show a ≠ 1 by omega, show a ≠ 2 by omega, h3, hlt]
      rw [h2eq, hAeq, h3m, hmid]; ring
    rw [← add_assoc, hcombine, htail]
    unfold cellPhiFin mod3LevelWt; dsimp only
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show A ≠ 1 by omega, show A ≠ 2 by omega,
      show ¬ (3 ≤ A ∧ A < A) by omega]
    ring
  rw [hLHS1, hLHS2, hRHS1] at hfree
  exact hfree

private lemma mod3_pair_le_cellPairFin (s : Fin 5 → ℚ) (s_a s_b : ℚ) (A : ℕ) (m t : ℚ)
    (hs : Mod9CellWeights s) (ha : max5 s < s_a) (hb : max5 s < s_b) (hA : 3 ≤ A) (hm : 0 ≤ m)
    (mA mB : ℕ → ℚ) (hmAB : ∀ a, 1 ≤ a → a ≤ A → 0 ≤ mA a ∧ 0 ≤ mB a ∧ mA a + mB a ≤ m) :
    (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_a A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mA a) - t))
    + (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt s s_b A lv3 * hinge (m + (∑ a ∈ Finset.Icc 1 lv3, mB a) - t))
      ≤ cellPairFin s s_a s_b A m t := by
  unfold cellPairFin
  rcases le_total s_b s_a with hle | hle
  · rw [max_eq_left hle, min_eq_right hle]
    exact mod3_pair_le_cellPairFin_ord s s_a s_b A m t hs hb hle hA hm mA mB hmAB
  · rw [max_eq_right hle, min_eq_left hle, add_comm]
    exact mod3_pair_le_cellPairFin_ord s s_b s_a A m t hs ha hle hA hm mB mA
      (fun a h1 h2 => by rcases hmAB a h1 h2 with ⟨x, y, z⟩; exact ⟨y, x, by linarith⟩)

private lemma case2_G45_cell45Exp_and_E1 (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A B : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hA : max 3 (H 0) ≤ A) (hB : max 1 (max (H 1) (max (H 2) (H 3))) ≤ B) :
    let P := headTuple4 p₁ p₂
    let P_tail := tailPair p₁ p₂
    (∑ x ∈ Finset.univ.filter D.G45,
        (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t))
      ≤ cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 t ∧
    (∑ x ∈ Finset.univ.filter D.G45,
        (crtFibreMeasure4 P H S hne).pmf x * (pureStageCount4 P H q S x e : ℚ))
      ≤ cell45ExactE1 P_tail D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let P_tail := tailPair p₁ p₂
  have hA3 : 3 ≤ A := le_trans (le_max_left _ _) hA
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hH0 : H 0 ≤ A := le_trans (le_max_right _ _) hA
  have hH1 : H 1 ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hB)
  have hH2 : H 2 ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB))
  have hH3 : H 3 ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hB))
  have hord := clause2a_mod9_ordering D.s D.s_valid
  have hz := clause1a_zone_props D.v5R D.v5B D.w0 D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.w0_valid.1 D.w0_valid.2
  have hp1_5 : 5 ≤ p₁ := by have := hP.2.2.1; omega
  have hp2_5 : 5 ≤ p₂ := by have := hP.2.2.2.1; omega
  have hcell45_for : ∀ t' : ℚ,
      (∑ x ∈ Finset.univ.filter D.G45,
          (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t'))
        ≤ cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 t' := by
    intro t'
    have heq_trunc : ∀ x, (pureStageCount4 P H q S x e : ℚ) = truncStageCount4 p₁ p₂ H q S A B B B x e := by
      intro x; rw [pureStageCount4_eq_sum_indQ hP H S hS hH hq hq_not]
      unfold truncStageCount4
      rw [min_eq_left hH0, min_eq_left hH1, min_eq_left hH2, min_eq_left hH3]
    simp_rw [heq_trunc]
    have hmst := case2_G45_branch_aligned_master S p₁ p₂ H hS hP hH hne D q e A B B B t' hq hq_not hA3 hB1 hB1 hB1
    refine le_trans hmst ?_
    let zR := case2ZBranch S p₁ p₂ q e D.rR
    let zB := case2ZBranch S p₁ p₂ q e D.rB
    have hexcl : ∀ a b5 b1 b2, ¬ (zR a b5 b1 b2 ∧ zB a b5 b1 b2) := by
      rintro a b5 b1 b2 ⟨⟨ha1, c1, hc1S, hc1m, h3R⟩, ⟨_, c2, hc2S, hc2m, h3B⟩⟩
      have hceq : c1 = c2 := by by_contra hne'; exact hS.2 c1 hc1S c2 hc2S hne' (hc1m.trans hc2m.symm)
      subst hceq
      have h3dvd : 3 ∣ c1.2 := by
        rw [hc1m]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self 3 (by omega)) _) _) _) _
      exact clause2a_standalone.1 D.rR D.rB c1 D.rR_lt3 D.rB_lt3 D.rR_ne_rB h3dvd ⟨h3R, h3B⟩
    let mA (lv5 lv1 lv2 a : ℕ) : ℚ :=
      ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (zR a b5 b1 b2)
    let mB (lv5 lv1 lv2 a : ℕ) : ℚ :=
      ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (zB a b5 b1 b2)
    have hmAB : ∀ lv5 lv1 lv2 a,
        0 ≤ mA lv5 lv1 lv2 a ∧ 0 ≤ mB lv5 lv1 lv2 a ∧ mA lv5 lv1 lv2 a + mB lv5 lv1 lv2 a ≤ boxA0 lv5 lv1 lv2 := by
      intro lv5 lv1 lv2 a
      refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => indQ_nonneg _,
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => indQ_nonneg _, ?_⟩
      dsimp only [mA, mB]; simp_rw [← Finset.sum_add_distrib]
      have h1 : ∀ b5 b1 b2, indQ (zR a b5 b1 b2) + indQ (zB a b5 b1 b2) ≤ 1 := fun b5 b1 b2 => by
        unfold indQ; by_cases h1 : zR a b5 b1 b2 <;> by_cases h2 : zB a b5 b1 b2
        · exact (hexcl a b5 b1 b2 ⟨h1, h2⟩).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      calc ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1),
            (indQ (zR a b5 b1 b2) + indQ (zB a b5 b1 b2))
          ≤ ∑ _b5 ∈ Finset.range (lv5 + 1), ∑ _b1 ∈ Finset.range (lv1 + 1), ∑ _b2 ∈ Finset.range (lv2 + 1), (1 : ℚ) :=
            Finset.sum_le_sum fun b5 _ => Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => h1 b5 b1 b2
        _ = boxA0 lv5 lv1 lv2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; unfold boxA0; push_cast; ring
    let S_R (s_br : ℚ) (lv5 lv1 lv2 : ℕ) : ℚ :=
      ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt D.s s_br A lv3 *
        hinge (boxA0 lv5 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mA lv5 lv1 lv2 a) - t')
    let S_B (lv5 lv1 lv2 : ℕ) : ℚ :=
      ∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt D.s (mod9SB D.s) A lv3 *
        hinge (boxA0 lv5 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mB lv5 lv1 lv2 a) - t')
    let wR_fn (lv1 lv2 : ℕ) : ℚ := primeBranchAtom p₁ B (D.vR12 0) lv1 * primeBranchAtom p₂ B (D.vR12 1) lv2
    let wB_fn (lv1 lv2 : ℕ) : ℚ := primeBranchAtom p₁ B (D.vB12 0) lv1 * primeBranchAtom p₂ B (D.vB12 1) lv2
    have hregroup :
        (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1), ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1),
          mod3LevelWt D.s (mod9SR D.s) A lv3 * primeLevelWt 5 B (1 - D.v5R - D.w0) lv5
            * primeLevelWt p₁ B (1 - D.vR12 0) lv1 * primeLevelWt p₂ B (1 - D.vR12 1) lv2
            * hinge (boxA0 lv5 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mA lv5 lv1 lv2 a) - t'))
        + D.w0 * (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1),
            mod3LevelWt D.s (mod9SRcut D.s) A lv3 * primeLevelWt p₁ B (1 - D.vR12 0) lv1 * primeLevelWt p₂ B (1 - D.vR12 1) lv2
              * hinge (boxA0 0 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mA 0 lv1 lv2 a) - t'))
        + (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1), ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1),
            mod3LevelWt D.s (mod9SB D.s) A lv3 * primeLevelWt 5 B (1 - D.v5B) lv5
              * primeLevelWt p₁ B (1 - D.vB12 0) lv1 * primeLevelWt p₂ B (1 - D.vB12 1) lv2
              * hinge (boxA0 lv5 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mB lv5 lv1 lv2 a) - t'))
        = ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1),
            ((primeLevelWt 5 B (1 - D.v5R - D.w0) 0 * wR_fn lv1 lv2 * S_R (mod9SR D.s) 0 lv1 lv2
              + D.w0 * wR_fn lv1 lv2 * S_R (mod9SRcut D.s) 0 lv1 lv2
              + primeLevelWt 5 B (1 - D.v5B) 0 * wB_fn lv1 lv2 * S_B 0 lv1 lv2)
             + ∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5
                 * (wR_fn lv1 lv2 * S_R (mod9SR D.s) lv5 lv1 lv2 + wB_fn lv1 lv2 * S_B lv5 lv1 lv2)) := by
      have hsw4 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℚ),
          (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv5 ∈ Finset.range (B + 1), ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1),
            F lv3 lv5 lv1 lv2)
          = ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1),
              ∑ lv5 ∈ Finset.range (B + 1), ∑ lv3 ∈ Finset.Icc 1 A, F lv3 lv5 lv1 lv2 := by
        intro F
        calc _ = ∑ p ∈ Finset.Icc 1 A ×ˢ Finset.range (B + 1), ∑ q ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1),
                  F p.1 p.2 q.1 q.2 := by simp only [Finset.sum_product]
          _ = ∑ q ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1), ∑ p ∈ Finset.Icc 1 A ×ˢ Finset.range (B + 1),
                  F p.1 p.2 q.1 q.2 := Finset.sum_comm
          _ = _ := by
                simp only [Finset.sum_product]
                refine Finset.sum_congr rfl fun lv1 _ => Finset.sum_congr rfl fun lv2 _ => Finset.sum_comm
      have hsw3 : ∀ (F : ℕ → ℕ → ℕ → ℚ),
          (∑ lv3 ∈ Finset.Icc 1 A, ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1), F lv3 lv1 lv2)
          = ∑ lv1 ∈ Finset.range (B + 1), ∑ lv2 ∈ Finset.range (B + 1), ∑ lv3 ∈ Finset.Icc 1 A, F lv3 lv1 lv2 := by
        intro F
        calc _ = ∑ lv3 ∈ Finset.Icc 1 A, ∑ q ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1), F lv3 q.1 q.2 := by
                  simp only [Finset.sum_product]
          _ = ∑ q ∈ Finset.range (B + 1) ×ˢ Finset.range (B + 1), ∑ lv3 ∈ Finset.Icc 1 A, F lv3 q.1 q.2 := Finset.sum_comm
          _ = _ := by simp only [Finset.sum_product]
      rw [hsw4, hsw3, hsw4, Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lv1 _ => Finset.sum_congr rfl fun lv2 _ => ?_
      have hsp0 : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp0, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hfacR : ∀ lv5,
          (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt D.s (mod9SR D.s) A lv3 * primeLevelWt 5 B (1 - D.v5R - D.w0) lv5
            * primeLevelWt p₁ B (1 - D.vR12 0) lv1 * primeLevelWt p₂ B (1 - D.vR12 1) lv2
            * hinge (boxA0 lv5 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mA lv5 lv1 lv2 a) - t'))
          = primeLevelWt 5 B (1 - D.v5R - D.w0) lv5 * wR_fn lv1 lv2 * S_R (mod9SR D.s) lv5 lv1 lv2 := by
        intro lv5; dsimp only [wR_fn, S_R]
        rw [primeBranchAtom_eq_primeLevelWt, primeBranchAtom_eq_primeLevelWt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lv3 _ => by ring
      have hfacRc :
          (∑ lv3 ∈ Finset.Icc 1 A, D.w0 * (mod3LevelWt D.s (mod9SRcut D.s) A lv3
            * primeLevelWt p₁ B (1 - D.vR12 0) lv1 * primeLevelWt p₂ B (1 - D.vR12 1) lv2
            * hinge (boxA0 0 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mA 0 lv1 lv2 a) - t')))
          = D.w0 * wR_fn lv1 lv2 * S_R (mod9SRcut D.s) 0 lv1 lv2 := by
        dsimp only [wR_fn, S_R]
        rw [primeBranchAtom_eq_primeLevelWt, primeBranchAtom_eq_primeLevelWt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lv3 _ => by ring
      have hfacB : ∀ lv5,
          (∑ lv3 ∈ Finset.Icc 1 A, mod3LevelWt D.s (mod9SB D.s) A lv3 * primeLevelWt 5 B (1 - D.v5B) lv5
            * primeLevelWt p₁ B (1 - D.vB12 0) lv1 * primeLevelWt p₂ B (1 - D.vB12 1) lv2
            * hinge (boxA0 lv5 lv1 lv2 + (∑ a ∈ Finset.Icc 1 lv3, mB lv5 lv1 lv2 a) - t'))
          = primeLevelWt 5 B (1 - D.v5B) lv5 * wB_fn lv1 lv2 * S_B lv5 lv1 lv2 := by
        intro lv5; dsimp only [wB_fn, S_B]
        rw [primeBranchAtom_eq_primeLevelWt, primeBranchAtom_eq_primeLevelWt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lv3 _ => by ring
      simp_rw [hfacR, hfacRc, hfacB]
      have hhi : (∑ lv5 ∈ Finset.Icc 1 B, primeLevelWt 5 B (1 - D.v5R - D.w0) lv5 * wR_fn lv1 lv2 * S_R (mod9SR D.s) lv5 lv1 lv2)
          + (∑ lv5 ∈ Finset.Icc 1 B, primeLevelWt 5 B (1 - D.v5B) lv5 * wB_fn lv1 lv2 * S_B lv5 lv1 lv2)
          = ∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5 * (wR_fn lv1 lv2 * S_R (mod9SR D.s) lv5 lv1 lv2 + wB_fn lv1 lv2 * S_B lv5 lv1 lv2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun lv5 hlv5 => ?_
        rcases Finset.mem_Icc.mp hlv5 with ⟨h1, h2⟩
        rw [primeLevelWt_eq_prime5HighAtom B _ lv5 h1 h2, primeLevelWt_eq_prime5HighAtom B _ lv5 h1 h2]; ring
      linarith
    rw [hregroup, sum_piFinset2]
    unfold cell45Exp
    refine Finset.sum_le_sum fun b12 _ => ?_
    let lv1 := b12 0; let lv2 := b12 1
    let wR := prodBranchWeight12 P_tail B D.vR12 b12
    let wB := prodBranchWeight12 P_tail B D.vB12 b12
    let wRB := prodBranchWeight12 P_tail B (fun j => max (D.vR12 j) (D.vB12 j)) b12
    let wRo := wR - wRB
    let wBo := wB - wRB
    have hwR_eq : wR_fn lv1 lv2 = wR := by
      dsimp only [wR_fn, wR, prodBranchWeight12, lv1, lv2]; rw [Fin.prod_univ_two]; rfl
    have hwB_eq : wB_fn lv1 lv2 = wB := by
      dsimp only [wB_fn, wB, prodBranchWeight12, lv1, lv2]; rw [Fin.prod_univ_two]; rfl
    have hw_nn : 0 ≤ wRB ∧ 0 ≤ wRo ∧ 0 ≤ wBo := by
      have hv0 := D.v12_valid 0; have hv1 := D.v12_valid 1
      have h0max : max (D.vR12 0) (D.vB12 0) ≤ headBudget (P_tail 0) := max_le (by linarith) (by linarith)
      have h1max : max (D.vR12 1) (D.vB12 1) ≤ headBudget (P_tail 1) := max_le (by linarith) (by linarith)
      have ha0_nn : 0 ≤ primeBranchAtom (P_tail 0) B (max (D.vR12 0) (D.vB12 0)) (b12 0) :=
        primeBranchAtom_nonneg _ B _ _ hp1_5 hB1 h0max
      have ha1_nn : 0 ≤ primeBranchAtom (P_tail 1) B (max (D.vR12 1) (D.vB12 1)) (b12 1) :=
        primeBranchAtom_nonneg _ B _ _ hp2_5 hB1 h1max
      have hR0 : primeBranchAtom (P_tail 0) B (max (D.vR12 0) (D.vB12 0)) (b12 0) ≤ primeBranchAtom (P_tail 0) B (D.vR12 0) (b12 0) :=
        primeBranchAtom_le_of_le _ B _ (le_max_left _ _)
      have hR1 : primeBranchAtom (P_tail 1) B (max (D.vR12 1) (D.vB12 1)) (b12 1) ≤ primeBranchAtom (P_tail 1) B (D.vR12 1) (b12 1) :=
        primeBranchAtom_le_of_le _ B _ (le_max_left _ _)
      have hB0 : primeBranchAtom (P_tail 0) B (max (D.vR12 0) (D.vB12 0)) (b12 0) ≤ primeBranchAtom (P_tail 0) B (D.vB12 0) (b12 0) :=
        primeBranchAtom_le_of_le _ B _ (le_max_right _ _)
      have hB1' : primeBranchAtom (P_tail 1) B (max (D.vR12 1) (D.vB12 1)) (b12 1) ≤ primeBranchAtom (P_tail 1) B (D.vB12 1) (b12 1) :=
        primeBranchAtom_le_of_le _ B _ (le_max_right _ _)
      have hwRB_eq : wRB = primeBranchAtom (P_tail 0) B (max (D.vR12 0) (D.vB12 0)) (b12 0)
          * primeBranchAtom (P_tail 1) B (max (D.vR12 1) (D.vB12 1)) (b12 1) := by
        dsimp only [wRB, prodBranchWeight12]; rw [Fin.prod_univ_two]
      have hwR_eq' : wR = primeBranchAtom (P_tail 0) B (D.vR12 0) (b12 0) * primeBranchAtom (P_tail 1) B (D.vR12 1) (b12 1) := by
        dsimp only [wR, prodBranchWeight12]; rw [Fin.prod_univ_two]
      have hwB_eq' : wB = primeBranchAtom (P_tail 0) B (D.vB12 0) (b12 0) * primeBranchAtom (P_tail 1) B (D.vB12 1) (b12 1) := by
        dsimp only [wB, prodBranchWeight12]; rw [Fin.prod_univ_two]
      refine ⟨by rw [hwRB_eq]; exact mul_nonneg ha0_nn ha1_nn, ?_, ?_⟩
      · dsimp only [wRo]; rw [hwR_eq', hwRB_eq]; linarith [mul_le_mul hR0 hR1 ha1_nn (le_trans ha0_nn hR0)]
      · dsimp only [wBo]; rw [hwB_eq', hwRB_eq]; linarith [mul_le_mul hB0 hB1' ha1_nn (le_trans ha0_nn hB0)]
    have hbox_nn : ∀ lv5, 0 ≤ boxA0 lv5 lv1 lv2 := fun lv5 => by unfold boxA0; positivity
    have hSR_le : ∀ s_br (hbr : max5 D.s < s_br) lv5,
        S_R s_br lv5 lv1 lv2 ≤ cellPhiFin D.s s_br A (boxA0 lv5 lv1 lv2) t' :=
      fun s_br hbr lv5 => mod3_single_le_cellPhiFin D.s s_br A (boxA0 lv5 lv1 lv2) t' D.s_valid hbr hA3 (hbox_nn lv5)
        (mA lv5 lv1 lv2) (fun a _ _ => by linarith [(hmAB lv5 lv1 lv2 a).2.1, (hmAB lv5 lv1 lv2 a).2.2])
    have hSB_le : ∀ lv5, S_B lv5 lv1 lv2 ≤ cellPhiFin D.s (mod9SB D.s) A (boxA0 lv5 lv1 lv2) t' :=
      fun lv5 => mod3_single_le_cellPhiFin D.s (mod9SB D.s) A (boxA0 lv5 lv1 lv2) t' D.s_valid hord.2.2.2.2.1 hA3 (hbox_nn lv5)
        (mB lv5 lv1 lv2) (fun a _ _ => by linarith [(hmAB lv5 lv1 lv2 a).1, (hmAB lv5 lv1 lv2 a).2.2])
    have hpair_le : ∀ s_br (hbr : max5 D.s < s_br) lv5,
        wR * S_R s_br lv5 lv1 lv2 + wB * S_B lv5 lv1 lv2
        ≤ wRB * cellPairFin D.s s_br (mod9SB D.s) A (boxA0 lv5 lv1 lv2) t'
          + wRo * cellPhiFin D.s s_br A (boxA0 lv5 lv1 lv2) t'
          + wBo * cellPhiFin D.s (mod9SB D.s) A (boxA0 lv5 lv1 lv2) t' := by
      intro s_br hbr lv5
      have hp := mod3_pair_le_cellPairFin D.s s_br (mod9SB D.s) A (boxA0 lv5 lv1 lv2) t'
        D.s_valid hbr hord.2.2.2.2.1 hA3 (hbox_nn lv5) (mA lv5 lv1 lv2) (mB lv5 lv1 lv2) (fun a _ _ => hmAB lv5 lv1 lv2 a)
      have hdecomp : wR * S_R s_br lv5 lv1 lv2 + wB * S_B lv5 lv1 lv2
          = wRB * (S_R s_br lv5 lv1 lv2 + S_B lv5 lv1 lv2) + wRo * S_R s_br lv5 lv1 lv2 + wBo * S_B lv5 lv1 lv2 := by
        dsimp only [wRo, wBo]; ring
      rw [hdecomp]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hw_nn.1)
        (mul_le_mul_of_nonneg_left (hSR_le s_br hbr lv5) hw_nn.2.1))
        (mul_le_mul_of_nonneg_left (hSB_le lv5) hw_nn.2.2)
    have hm12_eq : boxA0 0 lv1 lv2 = ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ) := by
      unfold boxA0; dsimp only [lv1, lv2]; push_cast; ring
    have hm12_hi : ∀ b5, boxA0 b5 lv1 lv2 = (((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)) * ((b5 + 1 : ℕ) : ℚ) := by
      intro b5; unfold boxA0; dsimp only [lv1, lv2]; push_cast; ring
    have hSR_gt : max5 D.s < mod9SR D.s := by linarith [hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1]
    have hlv5_0 :
        primeLevelWt 5 B (1 - D.v5R - D.w0) 0 * wR_fn lv1 lv2 * S_R (mod9SR D.s) 0 lv1 lv2
        + D.w0 * wR_fn lv1 lv2 * S_R (mod9SRcut D.s) 0 lv1 lv2
        + primeLevelWt 5 B (1 - D.v5B) 0 * wB_fn lv1 lv2 * S_B 0 lv1 lv2
        ≤ cell45Zone5 D.s A wRB wRo wBo (boxA0 0 lv1 lv2) t' D.v5R D.v5B D.w0
          - (4 / 15 : ℚ) * (wRB * cellPairFin D.s (mod9SR D.s) (mod9SB D.s) A (boxA0 0 lv1 lv2) t'
              + wRo * cellPhiFin D.s (mod9SR D.s) A (boxA0 0 lv1 lv2) t'
              + wBo * cellPhiFin D.s (mod9SB D.s) A (boxA0 0 lv1 lv2) t') := by
      rw [hwR_eq, hwB_eq]
      have h0R : primeLevelWt 5 B (1 - D.v5R - D.w0) 0 = (zoneLenA D.v5R D.v5B D.w0 - 4 / 15) + zoneLenC D.v5R D.v5B D.w0 := by
        unfold primeLevelWt headCap; simp only [↓reduceIte]; unfold tRcut at hz; linarith [hz.2.2.2.2.2.2.2.2.1]
      have h0B : primeLevelWt 5 B (1 - D.v5B) 0 = (zoneLenA D.v5R D.v5B D.w0 - 4 / 15) + zoneLenB D.v5R D.v5B D.w0 + zoneLenE D.v5R D.v5B := by
        unfold primeLevelWt headCap; simp only [↓reduceIte]; unfold tBtop at hz; linarith [hz.2.2.2.2.2.2.2.2.2.2.1]
      have hw0_eq' : D.w0 = zoneLenB D.v5R D.v5B D.w0 + zoneLenD D.v5R D.v5B D.w0 := hz.2.2.2.2.2.2.2.2.2.2.2.1.symm
      have hw0_mul : D.w0 * wR * S_R (mod9SRcut D.s) 0 lv1 lv2
          = (zoneLenB D.v5R D.v5B D.w0 + zoneLenD D.v5R D.v5B D.w0) * wR * S_R (mod9SRcut D.s) 0 lv1 lv2 :=
        congrArg (fun v => v * wR * S_R (mod9SRcut D.s) 0 lv1 lv2) hw0_eq'
      have hrew :
          primeLevelWt 5 B (1 - D.v5R - D.w0) 0 * wR * S_R (mod9SR D.s) 0 lv1 lv2
          + D.w0 * wR * S_R (mod9SRcut D.s) 0 lv1 lv2
          + primeLevelWt 5 B (1 - D.v5B) 0 * wB * S_B 0 lv1 lv2
          = (zoneLenA D.v5R D.v5B D.w0 - 4 / 15) * (wR * S_R (mod9SR D.s) 0 lv1 lv2 + wB * S_B 0 lv1 lv2)
            + zoneLenB D.v5R D.v5B D.w0 * (wR * S_R (mod9SRcut D.s) 0 lv1 lv2 + wB * S_B 0 lv1 lv2)
            + zoneLenC D.v5R D.v5B D.w0 * ((wRB + wRo) * S_R (mod9SR D.s) 0 lv1 lv2)
            + zoneLenD D.v5R D.v5B D.w0 * ((wRB + wRo) * S_R (mod9SRcut D.s) 0 lv1 lv2)
            + zoneLenE D.v5R D.v5B * ((wRB + wBo) * S_B 0 lv1 lv2) := by
        rw [h0R, h0B, hw0_mul]; dsimp only [wRo, wBo]; ring
      rw [hrew]; unfold cell45Zone5
      have hA_le := mul_le_mul_of_nonneg_left (hpair_le (mod9SR D.s) hSR_gt 0)
        (show 0 ≤ zoneLenA D.v5R D.v5B D.w0 - 4 / 15 by linarith [hz.2.2.1])
      have hB_le := mul_le_mul_of_nonneg_left (hpair_le (mod9SRcut D.s) hord.2.2.2.1 0) hz.2.2.2.2.1
      have hC_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSR_le (mod9SR D.s) hSR_gt 0)
        (show 0 ≤ wRB + wRo by linarith [hw_nn.1, hw_nn.2.1])) hz.2.2.2.2.2.1
      have hD_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSR_le (mod9SRcut D.s) hord.2.2.2.1 0)
        (show 0 ≤ wRB + wRo by linarith [hw_nn.1, hw_nn.2.1])) hz.2.2.2.2.2.2.1
      have hE_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSB_le 0)
        (show 0 ≤ wRB + wBo by linarith [hw_nn.1, hw_nn.2.2])) hz.2.2.2.2.2.2.2.1
      linarith
    have hlv5_hi :
        (∑ lv5 ∈ Finset.Icc 1 B, prime5HighAtom B lv5
          * (wR_fn lv1 lv2 * S_R (mod9SR D.s) lv5 lv1 lv2 + wB_fn lv1 lv2 * S_B lv5 lv1 lv2))
        ≤ ∑ b5 ∈ Finset.Icc 1 B, prime5HighAtom B b5
          * (wRB * cellPairFin D.s (mod9SR D.s) (mod9SB D.s) A (boxA0 b5 lv1 lv2) t'
             + wRo * cellPhiFin D.s (mod9SR D.s) A (boxA0 b5 lv1 lv2) t'
             + wBo * cellPhiFin D.s (mod9SB D.s) A (boxA0 b5 lv1 lv2) t') := by
      refine Finset.sum_le_sum fun b5 hb5 => ?_
      rw [hwR_eq, hwB_eq]
      have hnn5 : 0 ≤ prime5HighAtom B b5 := by
        rcases Finset.mem_Icc.mp hb5 with ⟨h1, h2⟩
        rw [← primeLevelWt_eq_prime5HighAtom B 1 b5 h1 h2]
        exact primeLevelWt_nonneg 5 B 1 b5 (by decide) hB1 (by norm_num [headCap])
      exact mul_le_mul_of_nonneg_left (hpair_le (mod9SR D.s) hSR_gt b5) hnn5
    unfold cell45Term
    dsimp only [wR, wB, wRB, wRo, wBo] at hlv5_0 hlv5_hi ⊢
    rw [hm12_eq] at hlv5_0; simp_rw [hm12_hi] at hlv5_hi
    exact add_le_add hlv5_0 hlv5_hi
  refine ⟨hcell45_for t, ?_⟩
  have h0 := hcell45_for 0
  have heq0 : (∑ x ∈ Finset.univ.filter D.G45, (crtFibreMeasure4 P H S hne).pmf x * (pureStageCount4 P H q S x e : ℚ))
      = ∑ x ∈ Finset.univ.filter D.G45, (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - 0) :=
    Finset.sum_congr rfl fun x _ => by rw [sub_zero, hinge_eq_self (Nat.cast_nonneg _)]
  rw [heq0]
  refine le_trans h0 ?_
  exact clause2d_e1 P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 D.s_valid hA3 hB1
    (fun j => by fin_cases j <;> simp [P_tail, tailPair, hp1_5, hp2_5])
    D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.w0_valid.1 D.w0_valid.2 D.v12_valid

-- ============================================================================
-- Corollary 2b.2: Exact Uniform Tail Bound & 3-Line Secant Branch-Coherence
-- ============================================================================

private def tailW3 (a : ℕ) : ℚ :=
  if a = 0 then 1 else if a = 1 then 2 / 3 else if a = 2 then 2 / 9 else 2 / (3 : ℚ) ^ a

private def tailWp (p b : ℕ) : ℚ :=
  if b = 0 then 1 else headCap p / (p : ℚ) ^ b

private lemma tailW3_nonneg (a : ℕ) : 0 ≤ tailW3 a := by
  unfold tailW3; split_ifs <;> positivity

private lemma tailWp_nonneg (p : ℕ) (hp : 5 ≤ p) (b : ℕ) : 0 ≤ tailWp p b := by
  unfold tailWp; split_ifs
  · norm_num
  · exact div_nonneg (le_of_lt (headCap_gt_zero p hp)) (by positivity)

private lemma case2_tail_cyl3_le {S : Finset Row} {p₁ p₂ : ℕ} {H : Fin 4 → ℕ}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) (a : ℕ) (haH : a ≤ H 0) (r : ℤ) :
    (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) ≤ tailW3 a := by
  have hord := clause2a_mod9_ordering D.s D.s_valid
  have hM3_pos : 0 < mod9M3 D.s := by linarith [hord.1]
  by_cases ha0 : a = 0
  · subst ha0; simp only [tailW3, ↓reduceIte]; exact finprob_prob_le_one _ _
  · by_cases ha1 : a = 1
    · subst ha1; simp only [tailW3, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hSR_le : mod9SR D.s ≤ 1 / 3 := by unfold mod9SR; linarith [D.s_valid.1 0, D.s_valid.1 1, D.s_valid.1 2]
      have hSB_le : mod9SB D.s ≤ 2 / 9 := by unfold mod9SB; linarith [D.s_valid.1 3, D.s_valid.1 4]
      have hbr_le : ∀ r0 : ℕ, r0 < 3 → (3 : ℤ) ∣ (r0 : ℤ) - r →
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => (3 : ℤ) ∣ (u.1.val : ℤ) - r) ≤ 2 / 3 := by
        intro r0 hr0 h3r
        have hsub : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => (3 : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u =>
                if r0 = D.rR then (u.1.val % 9 = (D.rCell 0).val ∨ u.1.val % 9 = (D.rCell 1).val ∨ u.1.val % 9 = (D.rCell 2).val)
                else if r0 = D.rB then (u.1.val % 9 = (D.rCell 3).val ∨ u.1.val % 9 = (D.rCell 4).val)
                else False) := by
          refine finprob_prob_mono _ _ _ fun u hu => ?_
          have hmod : u.1.val % 3 = r0 := by
            have hdiff : (3 : ℤ) ∣ (u.1.val : ℤ) - (r0 : ℤ) := by
              have := dvd_sub hu h3r; simpa using this
            omega
          rcases D.rCell_exhaust u.1 u.2 with ⟨i, hi⟩
          have hbr := D.rCell_branch i
          have hi3 : u.1.val % 3 = (D.rCell i).val % 3 := by omega
          split_ifs with hR hB
          · have hilt : i.val < 3 := by
              by_contra hge; simp only [hge, ↓reduceIte] at hbr
              exact D.rR_ne_rB (by omega)
            have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by
              by_cases h0' : i.val = 0
              · exact Or.inl (Fin.ext h0')
              · by_cases h1' : i.val = 1
                · exact Or.inr (Or.inl (Fin.ext h1'))
                · exact Or.inr (Or.inr (Fin.ext (by omega)))
            rcases hi012 with rfl | rfl | rfl <;> simp [hi]
          · have hige : ¬ i.val < 3 := by
              intro hlt; simp only [hlt, ↓reduceIte] at hbr; exact hR (by omega)
            have hi34 : i = 3 ∨ i = 4 := by
              have hlt := i.isLt
              by_cases h3' : i.val = 3
              · exact Or.inl (Fin.ext h3')
              · exact Or.inr (Fin.ext (by omega))
            rcases hi34 with rfl | rfl <;> simp [hi]
          · by_cases hlt : i.val < 3
            · simp only [hlt, ↓reduceIte] at hbr; exact hR (by omega)
            · simp only [hlt, ↓reduceIte] at hbr; exact hB (by omega)
        refine le_trans hsub ?_
        have hcell_ne : ∀ i j : Fin 5, i ≠ j → (D.rCell i).val ≠ (D.rCell j).val :=
          fun i j hij h => hij (D.rCell_inj (Fin.ext h))
        split_ifs
        · rw [finprob_prob_disj_union _ _ _ (by
              rintro u ⟨h0, h1 | h2⟩
              · exact hcell_ne 0 1 (by decide) (h0.symm.trans h1)
              · exact hcell_ne 0 2 (by decide) (h0.symm.trans h2)),
            finprob_prob_disj_union _ _ _ (fun u ⟨h1, h2⟩ => hcell_ne 1 2 (by decide) (h1.symm.trans h2)),
            case2_cell_prob D 0, case2_cell_prob D 1, case2_cell_prob D 2]
          unfold mod9Q
          have : D.s 0 / mod9M3 D.s + (D.s 1 / mod9M3 D.s + D.s 2 / mod9M3 D.s) = mod9SR D.s / mod9M3 D.s := by unfold mod9SR; ring
          rw [this, div_le_iff₀ hM3_pos]; linarith [hord.1]
        · rw [finprob_prob_disj_union _ _ _ (fun u ⟨h3, h4⟩ => hcell_ne 3 4 (by decide) (h3.symm.trans h4)),
            case2_cell_prob D 3, case2_cell_prob D 4]
          unfold mod9Q
          have : D.s 3 / mod9M3 D.s + D.s 4 / mod9M3 D.s = mod9SB D.s / mod9M3 D.s := by unfold mod9SB; ring
          rw [this, div_le_iff₀ hM3_pos]; linarith [hord.1]
        · simp [FinProb.prob]; norm_num
      let r0 : ℕ := (r % 3).toNat
      have hmod_nn : 0 ≤ r % 3 := Int.emod_nonneg r (by norm_num)
      have hmod_lt : r % 3 < 3 := Int.emod_lt_of_pos r (by norm_num)
      have hr0_lt : r0 < 3 := by dsimp only [r0]; omega
      have h3r : (3 : ℤ) ∣ (r0 : ℤ) - r := ⟨-(r / 3), by dsimp only [r0]; omega⟩
      simpa using hbr_le r0 hr0_lt h3r
    · by_cases ha2 : a = 2
      · subst ha2; simp only [tailW3, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        by_cases hex : ∃ i : Fin 5, (9 : ℤ) ∣ ((D.rCell i).val : ℤ) - r
        · rcases hex with ⟨i0, hi0⟩
          have hsub : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
              ≤ (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => u.1.val % 9 = (D.rCell i0).val) := by
            refine finprob_prob_mono _ _ _ fun u hd9 => ?_
            have h9u : (9 : ℤ) ∣ (u.1.val : ℤ) - r := by simpa using hd9
            have hdiff : (9 : ℤ) ∣ (u.1.val : ℤ) - ((D.rCell i0).val : ℤ) := by simpa using dvd_sub h9u hi0
            have hlt := (D.rCell i0).isLt; omega
          rw [case2_cell_prob D i0] at hsub
          refine le_trans hsub ?_
          unfold mod9Q; rw [div_le_iff₀ hM3_pos]; linarith [D.s_valid.1 i0, hord.1]
        · have hz : (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ 2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) = 0 := by
            unfold FinProb.prob; refine Finset.sum_eq_zero fun u hu => ?_
            exfalso; have h9u : (9 : ℤ) ∣ (u.1.val : ℤ) - r := by simpa using (Finset.mem_filter.mp hu).2
            rcases D.rCell_exhaust u.1 u.2 with ⟨i0, hi0⟩
            apply hex; refine ⟨i0, ?_⟩
            have hdiff : (9 : ℤ) ∣ ((D.rCell i0).val : ℤ) - (u.1.val : ℤ) := ⟨-((u.1.val / 9 : ℕ) : ℤ), by omega⟩
            simpa using dvd_add hdiff h9u
          rw [hz]; norm_num
      · simp only [tailW3, ha0, ha1, ha2, ↓reduceIte]
        refine le_trans (case2_cyl3_hi D a haH r) ?_
        have hinv : 1 / mod9M3 D.s ≤ 2 := by rw [div_le_iff₀ hM3_pos]; linarith [hord.1]
        exact div_le_div_of_nonneg_right hinv (by positivity)

private lemma case2_tail_box_geom_le (p₁ p₂ H0 H1 H2 H3 A_M B5_M B1_M B2_M : ℕ)
    (hH0 : 2 ≤ H0) (hp1 : 5 ≤ p₁) (hp2 : 5 ≤ p₂)
    (hAM : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M) :
    let idxFull := Finset.range (H0 + 1) ×ˢ Finset.range (H1 + 1) ×ˢ Finset.range (H2 + 1) ×ˢ Finset.range (H3 + 1)
    let idxTrunc := Finset.range (min H0 A_M + 1) ×ˢ Finset.range (min H1 B5_M + 1)
      ×ˢ Finset.range (min H2 B1_M + 1) ×ˢ Finset.range (min H3 B2_M + 1)
    ∑ t ∈ idxFull \ idxTrunc, tailW3 t.1 * tailWp 5 t.2.1 * tailWp p₁ t.2.2.1 * tailWp p₂ t.2.2.2
      ≤ secantTailUnif (tailPair p₁ p₂) A_M B5_M B1_M B2_M := by
  dsimp only
  let idxFull := Finset.range (H0 + 1) ×ˢ Finset.range (H1 + 1) ×ˢ Finset.range (H2 + 1) ×ˢ Finset.range (H3 + 1)
  let idxTrunc := Finset.range (min H0 A_M + 1) ×ˢ Finset.range (min H1 B5_M + 1)
    ×ˢ Finset.range (min H2 B1_M + 1) ×ˢ Finset.range (min H3 B2_M + 1)
  let term (t : ℕ × ℕ × ℕ × ℕ) : ℚ := tailW3 t.1 * tailWp 5 t.2.1 * tailWp p₁ t.2.2.1 * tailWp p₂ t.2.2.2
  have hterm_nn : ∀ t, 0 ≤ term t := fun t =>
    mul_nonneg (mul_nonneg (mul_nonneg (tailW3_nonneg _) (tailWp_nonneg 5 (by decide) _)) (tailWp_nonneg p₁ hp1 _))
      (tailWp_nonneg p₂ hp2 _)
  let Ta := Finset.Icc (A_M + 1) H0 ×ˢ Finset.range (H1 + 1) ×ˢ Finset.range (H2 + 1) ×ˢ Finset.range (H3 + 1)
  let T5 := Finset.range (H0 + 1) ×ˢ Finset.Icc (B5_M + 1) H1 ×ˢ Finset.range (H2 + 1) ×ˢ Finset.range (H3 + 1)
  let T1 := Finset.range (H0 + 1) ×ˢ Finset.range (H1 + 1) ×ˢ Finset.Icc (B1_M + 1) H2 ×ˢ Finset.range (H3 + 1)
  let T2 := Finset.range (H0 + 1) ×ˢ Finset.range (H1 + 1) ×ˢ Finset.range (H2 + 1) ×ˢ Finset.Icc (B2_M + 1) H3
  have hcover : idxFull \ idxTrunc ⊆ Ta ∪ T5 ∪ T1 ∪ T2 := by
    intro t ht
    rcases Finset.mem_sdiff.mp ht with ⟨hF, hNT⟩
    simp only [idxFull, idxTrunc, Finset.mem_product, Finset.mem_range] at hF hNT
    simp only [Ta, T5, T1, T2, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    by_cases ha : A_M < t.1
    · exact Or.inl (Or.inl (Or.inl ⟨⟨by omega, by omega⟩, hF.2.1, hF.2.2.1, hF.2.2.2⟩))
    · by_cases hb5 : B5_M < t.2.1
      · exact Or.inl (Or.inl (Or.inr ⟨hF.1, ⟨by omega, by omega⟩, hF.2.2.1, hF.2.2.2⟩))
      · by_cases hb1 : B1_M < t.2.2.1
        · exact Or.inl (Or.inr ⟨hF.1, hF.2.1, ⟨by omega, by omega⟩, hF.2.2.2⟩)
        · have hb2 : B2_M < t.2.2.2 := by omega
          exact Or.inr ⟨hF.1, hF.2.1, hF.2.2.1, ⟨by omega, by omega⟩⟩
  have hsum_union_le : ∀ (A B : Finset (ℕ × ℕ × ℕ × ℕ)),
      ∑ t ∈ A ∪ B, term t ≤ (∑ t ∈ A, term t) + (∑ t ∈ B, term t) := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term)
    have hi : 0 ≤ ∑ t ∈ A ∩ B, term t := Finset.sum_nonneg fun t _ => hterm_nn t
    linarith
  have hcov_le : ∑ t ∈ idxFull \ idxTrunc, term t
      ≤ (∑ t ∈ Ta, term t) + (∑ t ∈ T5, term t) + (∑ t ∈ T1, term t) + (∑ t ∈ T2, term t) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun t _ _ => hterm_nn t)
    have h2 := hsum_union_le (Ta ∪ T5 ∪ T1) T2
    have h3 := hsum_union_le (Ta ∪ T5) T1
    have h4 := hsum_union_le Ta T5
    linarith
  have hw3_tot : ∑ a ∈ Finset.range (H0 + 1), tailW3 a ≤ 8 / 3 := by
    have hsp : Finset.range (H0 + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 H0))) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : tailW3 0 = 1 := rfl; have h1 : tailW3 1 = 2 / 3 := rfl; have h2 : tailW3 2 = 2 / 9 := rfl
    have htail : ∑ a ∈ Finset.Icc 3 H0, tailW3 a ≤ 1 / 9 := by
      have heq : ∑ a ∈ Finset.Icc 3 H0, tailW3 a = 2 * ∑ a ∈ Finset.Icc 3 H0, (1 : ℚ) / (3 : ℚ) ^ a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => by
          have ha3 : 3 ≤ a := (Finset.mem_Icc.mp ha).1
          simp only [tailW3, show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, ↓reduceIte]; ring
      rw [heq]
      have hg := le_trans (geom_sum_rat_le 3 (by decide) 3 H0 (by decide))
        (le_of_eq (by norm_num : (1 : ℚ) / (((3 : ℚ) - 1) * (3 : ℚ) ^ (3 - 1)) = 1 / 18))
      linarith
    rw [h0, h1, h2]; linarith
  have hw3_tail : ∑ a ∈ Finset.Icc (A_M + 1) H0, tailW3 a ≤ 2 / (3 : ℚ) ^ A_M := by
    have heq : ∑ a ∈ Finset.Icc (A_M + 1) H0, tailW3 a = 2 * ∑ a ∈ Finset.Icc (A_M + 1) H0, (1 : ℚ) / (3 : ℚ) ^ a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => by
        have ha4 : 4 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
        simp only [tailW3, show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega, ↓reduceIte]; ring
    rw [heq]
    have hg := geom_sum_rat_le 3 (by decide) (A_M + 1) H0 (by omega)
    have h1 : 2 * (1 / (((3 : ℚ) - 1) * (3 : ℚ) ^ (A_M + 1 - 1))) = 1 / (3 : ℚ) ^ A_M := by
      simp only [Nat.add_sub_cancel]; field_simp; ring
    have h2 : 1 / (3 : ℚ) ^ A_M ≤ 2 / (3 : ℚ) ^ A_M := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℚ) ≤ 2)]
  have hwp_tot : ∀ (p h : ℕ), 5 ≤ p → ∑ b ∈ Finset.range (h + 1), tailWp p b ≤ headCap p := by
    intro p h hp
    have hsp : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have h0 : tailWp p 0 = 1 := rfl
    have hrest : ∑ b ∈ Finset.Icc 1 h, tailWp p b = ∑ b ∈ Finset.Icc 1 h, headCap p / (p : ℚ) ^ b :=
      Finset.sum_congr rfl fun b hb => by simp [tailWp, show b ≠ 0 by have := (Finset.mem_Icc.mp hb).1; omega]
    rw [h0, hrest]
    have hg := headBudget_geom_le p h hp
    have hcap_eq : 1 + headBudget p = headCap p := by
      unfold headBudget headCap
      have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      have hne0 : (p : ℚ) - 2 ≠ 0 := by linarith
      field_simp [hne0]; ring
    linarith
  have hwp_tail : ∀ (p h B_M : ℕ), 5 ≤ p → 1 ≤ B_M →
      ∑ b ∈ Finset.Icc (B_M + 1) h, tailWp p b ≤ headBudget p / (p : ℚ) ^ B_M := by
    intro p h B_M hp hBM
    have heq : ∑ b ∈ Finset.Icc (B_M + 1) h, tailWp p b = headCap p * ∑ b ∈ Finset.Icc (B_M + 1) h, (1 : ℚ) / (p : ℚ) ^ b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => by
        have hb1 : 1 ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
        simp only [tailWp, show b ≠ 0 by omega, ↓reduceIte]; ring
    rw [heq]
    have hg := geom_sum_rat_le p (by omega) (B_M + 1) h (by omega)
    have hident : headCap p * (1 / (((p : ℚ) - 1) * (p : ℚ) ^ (B_M + 1 - 1))) = headBudget p / (p : ℚ) ^ B_M := by
      simp only [Nat.add_sub_cancel]; unfold headCap headBudget
      have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      have h1 : (p : ℚ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℚ) - 2 ≠ 0 := by linarith
      have h3 : (p : ℚ) ^ B_M ≠ 0 := by positivity
      field_simp [h1, h2, h3]
    have hm := mul_le_mul_of_nonneg_left hg (le_of_lt (headCap_gt_zero p hp))
    linarith
  have hmul4_le : ∀ {a a' b b' c c' d d' : ℚ}, 0 ≤ a → a ≤ a' → 0 ≤ b → b ≤ b' → 0 ≤ c → c ≤ c' → 0 ≤ d → d ≤ d' →
      a * b * c * d ≤ a' * b' * c' * d' := fun ha ha' hb hb' hc hc' hd hd' =>
    mul_le_mul (mul_le_mul (mul_le_mul ha' hb' hb (le_trans ha ha')) hc' hc (mul_nonneg (le_trans ha ha') (le_trans hb hb')))
      hd' hd (mul_nonneg (mul_nonneg (le_trans ha ha') (le_trans hb hb')) (le_trans hc hc'))
  have hTa : ∑ t ∈ Ta, term t ≤ (2 / (3 : ℚ) ^ A_M) * headCap 5 * headCap p₁ * headCap p₂ := by
    simp only [Ta, Finset.sum_product, term]; rw [← sum4_factor]
    exact hmul4_le (Finset.sum_nonneg fun _ _ => tailW3_nonneg _) hw3_tail
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg 5 (by decide) _) (hwp_tot 5 H1 (by decide))
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₁ hp1 _) (hwp_tot p₁ H2 hp1)
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₂ hp2 _) (hwp_tot p₂ H3 hp2)
  have hT5 : ∑ t ∈ T5, term t ≤ (8 / 3 : ℚ) * (headBudget 5 / (5 : ℚ) ^ B5_M) * headCap p₁ * headCap p₂ := by
    simp only [T5, Finset.sum_product, term]; rw [← sum4_factor]
    exact hmul4_le (Finset.sum_nonneg fun _ _ => tailW3_nonneg _) hw3_tot
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg 5 (by decide) _) (hwp_tail 5 H1 B5_M (by decide) hB5)
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₁ hp1 _) (hwp_tot p₁ H2 hp1)
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₂ hp2 _) (hwp_tot p₂ H3 hp2)
  have hT1 : ∑ t ∈ T1, term t ≤ (8 / 3 : ℚ) * headCap 5 * (headBudget p₁ / (p₁ : ℚ) ^ B1_M) * headCap p₂ := by
    simp only [T1, Finset.sum_product, term]; rw [← sum4_factor]
    exact hmul4_le (Finset.sum_nonneg fun _ _ => tailW3_nonneg _) hw3_tot
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg 5 (by decide) _) (hwp_tot 5 H1 (by decide))
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₁ hp1 _) (hwp_tail p₁ H2 B1_M hp1 hB1)
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₂ hp2 _) (hwp_tot p₂ H3 hp2)
  have hT2 : ∑ t ∈ T2, term t ≤ (8 / 3 : ℚ) * headCap 5 * headCap p₁ * (headBudget p₂ / (p₂ : ℚ) ^ B2_M) := by
    simp only [T2, Finset.sum_product, term]; rw [← sum4_factor]
    exact hmul4_le (Finset.sum_nonneg fun _ _ => tailW3_nonneg _) hw3_tot
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg 5 (by decide) _) (hwp_tot 5 H1 (by decide))
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₁ hp1 _) (hwp_tot p₁ H2 hp1)
      (Finset.sum_nonneg fun _ _ => tailWp_nonneg p₂ hp2 _) (hwp_tail p₂ H3 B2_M hp2 hB2)
  unfold secantTailUnif tailPair; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

private lemma case2_G45_tail_exp_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_M B5_M B1_M B2_M : ℕ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hAM : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M) :
    let P := headTuple4 p₁ p₂
    ∑ x ∈ Finset.univ.filter D.G45,
        (crtFibreMeasure4 P H S hne).pmf x
          * ((pureStageCount4 P H q S x e : ℚ) - truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e)
      ≤ secantTailUnif (tailPair p₁ p₂) A_M B5_M B1_M B2_M := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  let idxFull := Finset.range (H 0 + 1) ×ˢ Finset.range (H 1 + 1) ×ˢ Finset.range (H 2 + 1) ×ˢ Finset.range (H 3 + 1)
  let idxTrunc := Finset.range (min (H 0) A_M + 1) ×ˢ Finset.range (min (H 1) B5_M + 1)
    ×ˢ Finset.range (min (H 2) B1_M + 1) ×ˢ Finset.range (min (H 3) B2_M + 1)
  let actAt (t : ℕ × ℕ × ℕ × ℕ) (x : HeadSpace4 P H S) : Prop :=
    ∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 * q ^ e ∧ ActiveOnHead4 P H S x c
  have : ∀ t, DecidablePred (actAt t) := fun _ _ => Classical.propDecidable _
  have hsub_idx : idxTrunc ⊆ idxFull := by
    intro t ht; simp only [idxTrunc, idxFull, Finset.mem_product, Finset.mem_range] at ht ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hdiff_eq : ∀ x,
      (pureStageCount4 P H q S x e : ℚ) - truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e
      = ∑ t ∈ idxFull \ idxTrunc, indQ (actAt t x) := by
    intro x
    have h1 : (pureStageCount4 P H q S x e : ℚ) = ∑ t ∈ idxFull, indQ (actAt t x) := by
      rw [pureStageCount4_eq_sum_indQ hP H S hS hH hq hq_not]
      simp only [idxFull, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b5 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by
          unfold indQ; exact if_congr Iff.rfl rfl rfl
    have h2 : truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e = ∑ t ∈ idxTrunc, indQ (actAt t x) := by
      unfold truncStageCount4
      simp only [idxTrunc, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b5 _ =>
        Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by
          unfold indQ; exact if_congr Iff.rfl rfl rfl
    rw [h1, h2, ← Finset.sum_sdiff_eq_sub hsub_idx]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => congrArg (μ.pmf x * ·) (hdiff_eq x))) ?_
  have hfull_le :
      (∑ x ∈ Finset.univ.filter D.G45, μ.pmf x * ∑ t ∈ idxFull \ idxTrunc, indQ (actAt t x))
      ≤ ∑ t ∈ idxFull \ idxTrunc, μ.prob (actAt t) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => mul_nonneg (μ.nonneg x) (Finset.sum_nonneg fun _ _ => indQ_nonneg _))) ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun t _ => (finprob_prob_eq_sum_indQ μ (actAt t)).symm)
  refine le_trans hfull_le ?_
  have hp1_5 : 5 ≤ p₁ := by have := hP.2.2.1; omega
  have hp2_5 : 5 ≤ p₂ := by have := hP.2.2.2.1; omega
  have hprob_le : ∀ t ∈ idxFull, μ.prob (actAt t) ≤ tailW3 t.1 * tailWp 5 t.2.1 * tailWp p₁ t.2.2.1 * tailWp p₂ t.2.2.2 := by
    intro t ht
    simp only [idxFull, Finset.mem_product, Finset.mem_range] at ht
    by_cases hex : ∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2 * q ^ e
    · rcases hex with ⟨c0, hc0S, hc0m⟩
      have hact_eq : ∀ x, actAt t x ↔ ActiveOnHead4 P H S x c0 := fun x => by
        constructor
        · rintro ⟨c, hcS, hcm, hact⟩
          have hceq : c = c0 := by by_contra hne'; exact hS.2 c hcS c0 hc0S hne' (hcm.trans hc0m.symm)
          rwa [← hceq]
        · exact fun hact => ⟨c0, hc0S, hc0m, hact⟩
      rw [finprob_prob_congr μ _ _ hact_eq]
      have hq3 : q ≠ 3 := fun h => hq_not (by simp [h])
      have hq5 : q ≠ 5 := fun h => hq_not (by simp [h])
      have hqp1 : q ≠ p₁ := fun h => hq_not (by simp [h])
      have hqp2 : q ≠ p₂ := fun h => hq_not (by simp [h])
      have h1 := hP.2.2.1; have h2 := hP.2.2.2.1; have hne12 := hP.2.2.2.2
      have hfac : ∀ r : ℕ, c0.2.factorization r =
          (if 3 = r then t.1 else 0) + (if 5 = r then t.2.1 else 0) +
          (if p₁ = r then t.2.2.1 else 0) + (if p₂ = r then t.2.2.2 else 0) + (if q = r then e else 0) := by
        intro r; rw [hc0m,
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hq.ne_zero),
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hP.2.1.ne_zero),
          Nat.factorization_mul (by positivity) (pow_ne_zero _ hP.1.ne_zero),
          Nat.factorization_mul (by positivity) (by positivity)]
        simp only [Finsupp.add_apply, (by norm_num : Nat.Prime 3).factorization_pow,
          (by norm_num : Nat.Prime 5).factorization_pow, hP.1.factorization_pow,
          hP.2.1.factorization_pow, hq.factorization_pow, Finsupp.single_apply]
      have hf3 : c0.2.factorization 3 = t.1 := by simp [hfac, hq3, show p₁ ≠ 3 by omega, show p₂ ≠ 3 by omega]
      have hf5 : c0.2.factorization 5 = t.2.1 := by simp [hfac, hq5, show p₁ ≠ 5 by omega, show p₂ ≠ 5 by omega]
      have hfp1 : c0.2.factorization p₁ = t.2.2.1 := by
        simp [hfac, hqp1, show (3 : ℕ) ≠ p₁ by omega, show (5 : ℕ) ≠ p₁ by omega, show p₂ ≠ p₁ by omega]
      have hfp2 : c0.2.factorization p₂ = t.2.2.2 := by
        simp [hfac, hqp2, hne12, show (3 : ℕ) ≠ p₂ by omega, show (5 : ℕ) ≠ p₂ by omega]
      have hprod4 := crtFibreMeasure4_prob_prod4_head p₁ p₂ H S hne
        (fun u => ((3 ^ t.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
        (fun u => ((5 ^ t.2.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
        (fun u => ((p₁ ^ t.2.2.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
        (fun u => ((p₂ ^ t.2.2.2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
        (fun x => ActiveOnHead4 P H S x c0)
        (fun x => by
          unfold ActiveOnHead4; constructor
          · intro h; refine ⟨?_, ?_, ?_, ?_⟩
            · have := h 0; change (((3 ^ c0.2.factorization 3 : ℕ) : ℤ)) ∣ _ at this; rwa [hf3] at this
            · have := h 1; change (((5 ^ c0.2.factorization 5 : ℕ) : ℤ)) ∣ _ at this; rwa [hf5] at this
            · have := h 2; change (((p₁ ^ c0.2.factorization p₁ : ℕ) : ℤ)) ∣ _ at this; rwa [hfp1] at this
            · have := h 3; change (((p₂ ^ c0.2.factorization p₂ : ℕ) : ℤ)) ∣ _ at this; rwa [hfp2] at this
          · rintro ⟨h0, h1', h2', h3'⟩ i; fin_cases i
            · change (((3 ^ c0.2.factorization 3 : ℕ) : ℤ)) ∣ _; rwa [hf3]
            · change (((5 ^ c0.2.factorization 5 : ℕ) : ℤ)) ∣ _; rwa [hf5]
            · change (((p₁ ^ c0.2.factorization p₁ : ℕ) : ℤ)) ∣ _; rwa [hfp1]
            · change (((p₂ ^ c0.2.factorization p₂ : ℕ) : ℤ)) ∣ _; rwa [hfp2])
      rw [hprod4]
      have hc0 := case2_tail_cyl3_le D t.1 (by omega) c0.1
      have hc1 : (primeSurvProb 5 (H 1) S (hne 1)).prob (fun u => ((5 ^ t.2.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1) ≤ tailWp 5 t.2.1 := by
        unfold tailWp; by_cases h0 : t.2.1 = 0
        · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
        · simp only [h0, ↓reduceIte]; exact primeSurvProb_cylinder_cap_le S hS 5 (H 1) (by norm_num) ⟨2, by norm_num⟩ (hne 1) _ (Nat.pos_of_ne_zero h0) (by omega) c0.1
      have hc2 : (primeSurvProb p₁ (H 2) S (hne 2)).prob (fun u => ((p₁ ^ t.2.2.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1) ≤ tailWp p₁ t.2.2.1 := by
        unfold tailWp; by_cases h0 : t.2.2.1 = 0
        · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
        · simp only [h0, ↓reduceIte]; exact primeSurvProb_cylinder_cap_le S hS p₁ (H 2) (headTuple4_prime hP 2).1 (headTuple4_prime hP 2).2 (hne 2) _ (Nat.pos_of_ne_zero h0) (by omega) c0.1
      have hc3 : (primeSurvProb p₂ (H 3) S (hne 3)).prob (fun u => ((p₂ ^ t.2.2.2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1) ≤ tailWp p₂ t.2.2.2 := by
        unfold tailWp; by_cases h0 : t.2.2.2 = 0
        · simp only [h0, ↓reduceIte]; exact finprob_prob_le_one _ _
        · simp only [h0, ↓reduceIte]; exact primeSurvProb_cylinder_cap_le S hS p₂ (H 3) (headTuple4_prime hP 3).1 (headTuple4_prime hP 3).2 (hne 3) _ (Nat.pos_of_ne_zero h0) (by omega) c0.1
      have n1 := finprob_prob_nonneg (primeSurvProb 5 (H 1) S (hne 1)) (fun u => ((5 ^ t.2.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
      have n2 := finprob_prob_nonneg (primeSurvProb p₁ (H 2) S (hne 2)) (fun u => ((p₁ ^ t.2.2.1 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
      have n3 := finprob_prob_nonneg (primeSurvProb p₂ (H 3) S (hne 3)) (fun u => ((p₂ ^ t.2.2.2 : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c0.1)
      exact mul_le_mul (mul_le_mul (mul_le_mul hc0 hc1 n1 (tailW3_nonneg _)) hc2 n2 (mul_nonneg (tailW3_nonneg _) (tailWp_nonneg 5 (by decide) _)))
        hc3 n3 (mul_nonneg (mul_nonneg (tailW3_nonneg _) (tailWp_nonneg 5 (by decide) _)) (tailWp_nonneg p₁ hp1_5 _))
    · have hz : μ.prob (actAt t) = 0 := by
        unfold FinProb.prob; refine Finset.sum_eq_zero fun x hx => ?_
        exfalso; rcases (Finset.mem_filter.mp hx).2 with ⟨c, hcS, hcm, _⟩; exact hex ⟨c, hcS, hcm⟩
      rw [hz]
      exact mul_nonneg (mul_nonneg (mul_nonneg (tailW3_nonneg _) (tailWp_nonneg 5 (by decide) _)) (tailWp_nonneg p₁ hp1_5 _))
        (tailWp_nonneg p₂ hp2_5 _)
  refine le_trans (Finset.sum_le_sum fun t ht => hprob_le t (Finset.mem_sdiff.mp ht).1) ?_
  exact case2_tail_box_geom_le p₁ p₂ (H 0) (H 1) (H 2) (H 3) A_M B5_M B1_M B2_M hH.1 hp1_5 hp2_5 hAM hB5 hB1 hB2

private lemma sum_Icc_swap (M : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ lv ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 lv, f lv k)
      = ∑ k ∈ Finset.Icc 1 M, ∑ lv ∈ Finset.Icc k M, f lv k := by
  have hL : (∑ lv ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 lv, f lv k)
      = ∑ lv ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, if k ≤ lv then f lv k else 0 := by
    refine Finset.sum_congr rfl fun lv hlv => ?_
    have hlvM : lv ≤ M := (Finset.mem_Icc.mp hlv).2
    symm; rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun k => k ≤ lv)]
    have h1 : (Finset.Icc 1 M).filter (fun k => k ≤ lv) = Finset.Icc 1 lv := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ lv), (if k ≤ lv then f lv k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
    rw [h1, h2, add_zero]
    exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_Icc.mp hk).2]
  have hR : (∑ k ∈ Finset.Icc 1 M, ∑ lv ∈ Finset.Icc k M, f lv k)
      = ∑ k ∈ Finset.Icc 1 M, ∑ lv ∈ Finset.Icc 1 M, if k ≤ lv then f lv k else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    symm; rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun lv => k ≤ lv)]
    have h1 : (Finset.Icc 1 M).filter (fun lv => k ≤ lv) = Finset.Icc k M := by
      ext lv; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : ∑ lv ∈ (Finset.Icc 1 M).filter (fun lv => ¬ k ≤ lv), (if k ≤ lv then f lv k else 0) = 0 :=
      Finset.sum_eq_zero fun lv hlv => by simp [(Finset.mem_filter.mp hlv).2]
    rw [h1, h2, add_zero]
    exact Finset.sum_congr rfl fun lv hlv => by simp [(Finset.mem_Icc.mp hlv).1]
  rw [hL, hR, Finset.sum_comm]

private lemma sum_range_swap (M : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ lv ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (lv + 1), f lv k)
      = ∑ k ∈ Finset.range (M + 1), ∑ lv ∈ Finset.Icc k M, f lv k := by
  have hL : (∑ lv ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (lv + 1), f lv k)
      = ∑ lv ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1), if k ≤ lv then f lv k else 0 := by
    refine Finset.sum_congr rfl fun lv hlv => ?_
    have hlvM : lv ≤ M := by have := Finset.mem_range.mp hlv; omega
    symm; rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun k => k ≤ lv)]
    have h1 : (Finset.range (M + 1)).filter (fun k => k ≤ lv) = Finset.range (lv + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : ∑ k ∈ (Finset.range (M + 1)).filter (fun k => ¬ k ≤ lv), (if k ≤ lv then f lv k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
    rw [h1, h2, add_zero]
    exact Finset.sum_congr rfl fun k hk => by simp [show k ≤ lv by have := Finset.mem_range.mp hk; omega]
  have hR : (∑ k ∈ Finset.range (M + 1), ∑ lv ∈ Finset.Icc k M, f lv k)
      = ∑ k ∈ Finset.range (M + 1), ∑ lv ∈ Finset.range (M + 1), if k ≤ lv then f lv k else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    symm; rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun lv => k ≤ lv)]
    have h1 : (Finset.range (M + 1)).filter (fun lv => k ≤ lv) = Finset.Icc k M := by
      ext lv; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    have h2 : ∑ lv ∈ (Finset.range (M + 1)).filter (fun lv => ¬ k ≤ lv), (if k ≤ lv then f lv k else 0) = 0 :=
      Finset.sum_eq_zero fun lv hlv => by simp [(Finset.mem_filter.mp hlv).2]
    rw [h1, h2, add_zero]
    exact Finset.sum_congr rfl fun lv hlv => by simp [(Finset.mem_Icc.mp hlv).1]
  rw [hL, hR, Finset.sum_comm]

private lemma sum4_secant_swap (A_M B5_M B1_M B2_M : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℚ) (z : ℕ → ℕ → ℕ → ℕ → ℚ) :
    (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
      ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
        W lv3 lv5 lv1 lv2 *
          (∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
            ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), z a b5 b1 b2))
    = ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
        ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
          (∑ lv3 ∈ Finset.Icc a A_M, ∑ lv5 ∈ Finset.Icc b5 B5_M,
            ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2) * z a b5 b1 b2 := by
  -- Swap 1D by 1D using `sum_Icc_swap` and `sum_range_swap`:
  simp_rw [Finset.mul_sum]
  have h1 : ∀ (lv3 lv5 lv1 : ℕ),
      (∑ lv2 ∈ Finset.range (B2_M + 1), ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
        ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), W lv3 lv5 lv1 lv2 * z a b5 b1 b2)
      = ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (lv1 + 1),
          ∑ b2 ∈ Finset.range (B2_M + 1), ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2 := by
    intro lv3 lv5 lv1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b5 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => sum_range_swap B2_M (fun lv2 b2 => W lv3 lv5 lv1 lv2 * z a b5 b1 b2)
  simp_rw [h1]
  have h2 : ∀ (lv3 lv5 : ℕ),
      (∑ lv1 ∈ Finset.range (B1_M + 1), ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
        ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (B2_M + 1), ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2)
      = ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (B1_M + 1),
          ∑ b2 ∈ Finset.range (B2_M + 1), ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2 := by
    intro lv3 lv5
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b5 _ => ?_
    rw [sum_range_swap B1_M (fun lv1 b1 => ∑ b2 ∈ Finset.range (B2_M + 1), ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2)]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
  simp_rw [h2]
  have h3 : ∀ (lv3 : ℕ),
      (∑ lv5 ∈ Finset.range (B5_M + 1), ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
        ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
          ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2)
      = ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (B5_M + 1), ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
          ∑ lv5 ∈ Finset.Icc b5 B5_M, ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2 := by
    intro lv3
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_range_swap B5_M (fun lv5 b5 => ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
      ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2)]
    refine Finset.sum_congr rfl fun b5 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
  simp_rw [h3]
  rw [sum_Icc_swap A_M (fun lv3 a => ∑ b5 ∈ Finset.range (B5_M + 1), ∑ b1 ∈ Finset.range (B1_M + 1),
    ∑ b2 ∈ Finset.range (B2_M + 1), ∑ lv5 ∈ Finset.Icc b5 B5_M, ∑ lv1 ∈ Finset.Icc b1 B1_M,
      ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv5 lv1 lv2 * z a b5 b1 b2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b5 _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b2 _ => ?_
  simp_rw [← Finset.sum_mul]

private lemma sum3_secant_swap (A_M B1_M B2_M : ℕ)
    (W : ℕ → ℕ → ℕ → ℚ) (z : ℕ → ℕ → ℕ → ℚ) :
    (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
      W lv3 lv1 lv2 * (∑ a ∈ Finset.Icc 1 lv3, ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), z a b1 b2))
    = ∑ a ∈ Finset.Icc 1 A_M, ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
        (∑ lv3 ∈ Finset.Icc a A_M, ∑ lv1 ∈ Finset.Icc b1 B1_M, ∑ lv2 ∈ Finset.Icc b2 B2_M, W lv3 lv1 lv2) * z a b1 b2 := by
  have h := sum4_secant_swap A_M 0 B1_M B2_M (fun lv3 _ lv1 lv2 => W lv3 lv1 lv2) (fun a _ b1 b2 => z a b1 b2)
  simpa using h

private lemma case2_G45_secantStage7_le (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (q e A_M B5_M B1_M B2_M : ℕ) (t : ℚ)
    (hq : q.Prime) (hq_not : q ∉ ({3, 5, p₁, p₂} : Finset ℕ))
    (hAM : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M) :
    let P := headTuple4 p₁ p₂
    (∑ x ∈ Finset.univ.filter D.G45,
        (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t))
      ≤ secantStage7 (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 t := by
  dsimp only
  let P := headTuple4 p₁ p₂
  let P_tail := tailPair p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  -- Step 1: split `pureStageCount4 = truncStageCount4 + tail`, using `hinge (X + Y - t) ≤ hinge (X - t) + Y`:
  have hsplit_hinge :
      (∑ x ∈ Finset.univ.filter D.G45, μ.pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t))
      ≤ (∑ x ∈ Finset.univ.filter D.G45, μ.pmf x * hinge (truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e - t))
        + (∑ x ∈ Finset.univ.filter D.G45, μ.pmf x * ((pureStageCount4 P H q S x e : ℚ) - truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
    have hY_nn : 0 ≤ (pureStageCount4 P H q S x e : ℚ) - truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e := by
      rw [pureStageCount4_eq_sum_indQ hP H S hS hH hq hq_not]
      unfold truncStageCount4
      have h1 : (∑ a ∈ Finset.range (min (H 0) A_M + 1), ∑ b5 ∈ Finset.range (min (H 1) B5_M + 1),
          ∑ b1 ∈ Finset.range (min (H 2) B1_M + 1), ∑ b2 ∈ Finset.range (min (H 3) B2_M + 1),
            indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ ActiveOnHead4 P H S x c))
          ≤ ∑ a ∈ Finset.range (H 0 + 1), ∑ b5 ∈ Finset.range (H 1 + 1),
            ∑ b1 ∈ Finset.range (H 2 + 1), ∑ b2 ∈ Finset.range (H 3 + 1),
              indQ (∃ c ∈ S, c.2 = 3 ^ a * 5 ^ b5 * p₁ ^ b1 * p₂ ^ b2 * q ^ e ∧ ActiveOnHead4 P H S x c) := by
        simp only [← Finset.sum_product']
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => indQ_nonneg _)
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      linarith
    unfold hinge
    exact max_le (add_nonneg (le_max_left _ _) hY_nn) (by linarith [le_max_right (0 : ℚ) (truncStageCount4 p₁ p₂ H q S A_M B5_M B1_M B2_M x e - t)])
  have htail := case2_G45_tail_exp_le S p₁ p₂ H hS hP hH hne D q e A_M B5_M B1_M B2_M hq hq_not hAM hB5 hB1 hB2
  have hmst := case2_G45_branch_aligned_master S p₁ p₂ H hS hP hH hne D q e A_M B5_M B1_M B2_M t hq hq_not hAM hB5 hB1 hB2
  refine le_trans hsplit_hinge (le_trans (add_le_add hmst htail) ?_)
  -- Step 2: apply pointwise secant bound `clause2a_standalone.2.2.1` to each of the 3 terms of `hmst`!
  let zR := case2ZBranch S p₁ p₂ q e D.rR
  let zB := case2ZBranch S p₁ p₂ q e D.rB
  have hexcl : ∀ a b5 b1 b2, ¬ (zR a b5 b1 b2 ∧ zB a b5 b1 b2) := by
    rintro a b5 b1 b2 ⟨⟨ha1, c1, hc1S, hc1m, h3R⟩, ⟨_, c2, hc2S, hc2m, h3B⟩⟩
    have hceq : c1 = c2 := by by_contra hne'; exact hS.2 c1 hc1S c2 hc2S hne' (hc1m.trans hc2m.symm)
    subst hceq
    have h3dvd : 3 ∣ c1.2 := by
      rw [hc1m]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_pow_self 3 (by omega)) _) _) _) _
    exact clause2a_standalone.1 D.rR D.rB c1 D.rR_lt3 D.rB_lt3 D.rR_ne_rB h3dvd ⟨h3R, h3B⟩
  have hord := clause2a_mod9_ordering D.s D.s_valid
  have hz := clause1a_zone_props D.v5R D.v5B D.w0 D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.w0_valid.1 D.w0_valid.2
  have hp1_5 : 5 ≤ p₁ := by have := hP.2.2.1; omega
  have hp2_5 : 5 ≤ p₂ := by have := hP.2.2.2.1; omega
  have hc5_cut : headCap 5 / 5 ≤ 1 - D.v5R - D.w0 := by
    have h415 : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    rw [h415]; unfold tRcut at hz; linarith [hz.1]
  have hc5_B : headCap 5 / 5 ≤ 1 - D.v5B := by
    have h415 : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    rw [h415]; unfold tBtop at hz; linarith [hz.2.1]
  have hc1_R : headCap p₁ / (p₁ : ℚ) ≤ 1 - D.vR12 0 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₁ hp1_5
    have h2 := D.v12_valid 0; simp only [tailPair, Matrix.cons_val_zero] at h2; linarith
  have hc1_B : headCap p₁ / (p₁ : ℚ) ≤ 1 - D.vB12 0 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₁ hp1_5
    have h2 := D.v12_valid 0; simp only [tailPair, Matrix.cons_val_zero] at h2; linarith
  have hc2_R : headCap p₂ / (p₂ : ℚ) ≤ 1 - D.vR12 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₂ hp2_5
    have h2 := D.v12_valid 1; simp only [tailPair, Matrix.cons_val_one, Matrix.cons_val] at h2; linarith
  have hc2_B : headCap p₂ / (p₂ : ℚ) ≤ 1 - D.vB12 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget p₂ hp2_5
    have h2 := D.v12_valid 1; simp only [tailPair, Matrix.cons_val_one, Matrix.cons_val] at h2; linarith
  have hbox_pos : ∀ lv5 lv1 lv2, (0 : ℚ) < boxA0 lv5 lv1 lv2 := fun lv5 lv1 lv2 => by unfold boxA0; positivity
  have hsec_pt : ∀ (z : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b5 b1 b2, Decidable (z a b5 b1 b2)]
      (lv3 lv5 lv1 lv2 : ℕ), 1 ≤ lv3 →
      hinge ((boxA0 lv5 lv1 lv2
          + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
              ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2)) - t)
      ≤ hinge (boxA0 lv5 lv1 lv2 - t)
        + secSlope (boxA0 lv5 lv1 lv2) lv3 t
          * (∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
              ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2)) := by
    intro z _ lv3 lv5 lv1 lv2 hlv3
    refine (clause2a_standalone.2.2 (boxA0 lv5 lv1 lv2) t (hbox_pos lv5 lv1 lv2)).1 lv3 _ hlv3 ?_ ?_
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => indQ_nonneg _
    · calc ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1), ∑ b1 ∈ Finset.range (lv1 + 1),
            ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2)
          ≤ ∑ _a ∈ Finset.Icc 1 lv3, ∑ _b5 ∈ Finset.range (lv5 + 1), ∑ _b1 ∈ Finset.range (lv1 + 1),
              ∑ _b2 ∈ Finset.range (lv2 + 1), (1 : ℚ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => indQ_le_one _
        _ = (lv3 : ℚ) * boxA0 lv5 lv1 lv2 := by
            simp only [Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul, mul_one]
            rw [show lv3 + 1 - 1 = lv3 by omega]; unfold boxA0; push_cast; ring
  have hbox_sec : ∀ (s_br t5 t1 t2 : ℚ) (hbr : max5 D.s ≤ s_br)
      (ht5 : headCap 5 / 5 ≤ t5) (ht1 : headCap p₁ / (p₁ : ℚ) ≤ t1) (ht2 : headCap p₂ / (p₂ : ℚ) ≤ t2)
      (z : ℕ → ℕ → ℕ → ℕ → Prop) [∀ a b5 b1 b2, Decidable (z a b5 b1 b2)],
      (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
        ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
          mod3LevelWt D.s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
            * primeLevelWt p₁ B1_M t1 lv1 * primeLevelWt p₂ B2_M t2 lv2
            * hinge ((boxA0 lv5 lv1 lv2
                + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                    ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2)) - t))
      ≤ secantBaseBox P_tail B5_M B1_M B2_M (s_br / mod9M3 D.s) t5 t1 t2 t
        + ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              secantWBox P_tail A_M B5_M B1_M B2_M D.s s_br t5 t1 t2 t a b5 b1 b2 * indQ (z a b5 b1 b2) := by
    intro s_br t5 t1 t2 hbr ht5 ht1 ht2 z _
    have hstep :
        (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
          ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
            mod3LevelWt D.s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
              * primeLevelWt p₁ B1_M t1 lv1 * primeLevelWt p₂ B2_M t2 lv2
              * hinge ((boxA0 lv5 lv1 lv2
                  + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                      ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2)) - t))
        ≤ ∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv5 ∈ Finset.range (B5_M + 1),
          ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
            (mod3LevelWt D.s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
              * primeLevelWt p₁ B1_M t1 lv1 * primeLevelWt p₂ B2_M t2 lv2 * hinge (boxA0 lv5 lv1 lv2 - t)
             + (mod3LevelWt D.s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
                * primeLevelWt p₁ B1_M t1 lv1 * primeLevelWt p₂ B2_M t2 lv2 * secSlope (boxA0 lv5 lv1 lv2) lv3 t)
                * (∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (lv5 + 1),
                    ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (z a b5 b1 b2))) := by
      refine Finset.sum_le_sum fun lv3 hlv3 => Finset.sum_le_sum fun lv5 _ =>
        Finset.sum_le_sum fun lv1 _ => Finset.sum_le_sum fun lv2 _ => ?_
      have hnn : 0 ≤ mod3LevelWt D.s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
          * primeLevelWt p₁ B1_M t1 lv1 * primeLevelWt p₂ B2_M t2 lv2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mod3LevelWt_nonneg D.s s_br A_M D.s_valid hbr hAM lv3)
          (primeLevelWt_nonneg 5 B5_M t5 lv5 (by decide) hB5 ht5))
          (primeLevelWt_nonneg p₁ B1_M t1 lv1 hp1_5 hB1 ht1))
          (primeLevelWt_nonneg p₂ B2_M t2 lv2 hp2_5 hB2 ht2)
      have hm := mul_le_mul_of_nonneg_left (hsec_pt z lv3 lv5 lv1 lv2 (Finset.mem_Icc.mp hlv3).1) hnn
      linarith
    refine le_trans hstep (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · unfold secantBaseBox P_tail tailPair; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← mod3LevelWt_sum_eq D.s s_br A_M D.s_valid hbr hAM, Finset.sum_mul]
      refine Finset.sum_congr rfl fun lv3 _ => ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lv5 _ => Finset.sum_congr rfl fun lv1 _ =>
        Finset.sum_congr rfl fun lv2 _ => by ring
    · rw [sum4_secant_swap A_M B5_M B1_M B2_M
        (fun lv3 lv5 lv1 lv2 => mod3LevelWt D.s s_br A_M lv3 * primeLevelWt 5 B5_M t5 lv5
          * primeLevelWt p₁ B1_M t1 lv1 * primeLevelWt p₂ B2_M t2 lv2 * secSlope (boxA0 lv5 lv1 lv2) lv3 t)
        (fun a b5 b1 b2 => indQ (z a b5 b1 b2))]
      rfl
  have hRcut_sec :
      D.w0 * (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
          mod3LevelWt D.s (mod9SRcut D.s) A_M lv3
            * primeLevelWt p₁ B1_M (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_M (1 - D.vR12 1) lv2
            * hinge ((boxA0 0 lv1 lv2
                + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (0 + 1),
                    ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (zR a b5 b1 b2)) - t))
      ≤ secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut D.s) D.w0 (1 - D.vR12 0) (1 - D.vR12 1) t
        + ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
            ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
              secantWRcutSlice P_tail A_M B1_M B2_M D.s D.w0 (1 - D.vR12 0) (1 - D.vR12 1) t a b5 b1 b2 * indQ (zR a b5 b1 b2) := by
    have hstep :
        (∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
          mod3LevelWt D.s (mod9SRcut D.s) A_M lv3
            * primeLevelWt p₁ B1_M (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_M (1 - D.vR12 1) lv2
            * hinge ((boxA0 0 lv1 lv2
                + ∑ a ∈ Finset.Icc 1 lv3, ∑ b5 ∈ Finset.range (0 + 1),
                    ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (zR a b5 b1 b2)) - t))
        ≤ ∑ lv3 ∈ Finset.Icc 1 A_M, ∑ lv1 ∈ Finset.range (B1_M + 1), ∑ lv2 ∈ Finset.range (B2_M + 1),
            (mod3LevelWt D.s (mod9SRcut D.s) A_M lv3 * primeLevelWt p₁ B1_M (1 - D.vR12 0) lv1
                * primeLevelWt p₂ B2_M (1 - D.vR12 1) lv2 * hinge (boxA0 0 lv1 lv2 - t)
             + (mod3LevelWt D.s (mod9SRcut D.s) A_M lv3 * primeLevelWt p₁ B1_M (1 - D.vR12 0) lv1
                * primeLevelWt p₂ B2_M (1 - D.vR12 1) lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t)
                * (∑ a ∈ Finset.Icc 1 lv3, ∑ b1 ∈ Finset.range (lv1 + 1), ∑ b2 ∈ Finset.range (lv2 + 1), indQ (zR a 0 b1 b2))) := by
      refine Finset.sum_le_sum fun lv3 hlv3 => Finset.sum_le_sum fun lv1 _ => Finset.sum_le_sum fun lv2 _ => ?_
      have hnn : 0 ≤ mod3LevelWt D.s (mod9SRcut D.s) A_M lv3
          * primeLevelWt p₁ B1_M (1 - D.vR12 0) lv1 * primeLevelWt p₂ B2_M (1 - D.vR12 1) lv2 :=
        mul_nonneg (mul_nonneg (mod3LevelWt_nonneg D.s (mod9SRcut D.s) A_M D.s_valid (le_of_lt hord.2.2.2.1) hAM lv3)
          (primeLevelWt_nonneg p₁ B1_M (1 - D.vR12 0) lv1 hp1_5 hB1 hc1_R))
          (primeLevelWt_nonneg p₂ B2_M (1 - D.vR12 1) lv2 hp2_5 hB2 hc2_R)
      have hpt := hsec_pt zR lv3 0 lv1 lv2 (Finset.mem_Icc.mp hlv3).1
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hpt ⊢
      have hm := mul_le_mul_of_nonneg_left hpt hnn; linarith
    refine le_trans (mul_le_mul_of_nonneg_left hstep D.w0_valid.1) (le_of_eq ?_)
    simp_rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · unfold secantBaseRcutSlice mod9QRcut P_tail tailPair; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← mod3LevelWt_sum_eq D.s (mod9SRcut D.s) A_M D.s_valid (le_of_lt hord.2.2.2.1) hAM, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lv3 _ => ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun lv1 _ => Finset.sum_congr rfl fun lv2 _ => by ring
    · rw [sum3_secant_swap A_M B1_M B2_M
        (fun lv3 lv1 lv2 => mod3LevelWt D.s (mod9SRcut D.s) A_M lv3 * primeLevelWt p₁ B1_M (1 - D.vR12 0) lv1
          * primeLevelWt p₂ B2_M (1 - D.vR12 1) lv2 * secSlope (boxA0 0 lv1 lv2) lv3 t)
        (fun a b1 b2 => indQ (zR a 0 b1 b2))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsp0 : Finset.range (B5_M + 1) = insert 0 (Finset.Icc 1 B5_M) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp0, Finset.sum_insert (by simp)]
      have hzero : ∑ b5 ∈ Finset.Icc 1 B5_M, ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
          secantWRcutSlice P_tail A_M B1_M B2_M D.s D.w0 (1 - D.vR12 0) (1 - D.vR12 1) t a b5 b1 b2 * indQ (zR a b5 b1 b2) = 0 :=
        Finset.sum_eq_zero fun b5 hb5 => Finset.sum_eq_zero fun b1 _ => Finset.sum_eq_zero fun b2 _ => by
          unfold secantWRcutSlice; simp [show b5 ≠ 0 by have := (Finset.mem_Icc.mp hb5).1; omega]
      rw [hzero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      unfold secantWRcutSlice P_tail tailPair; simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hR_sec := hbox_sec (mod9SR D.s) (1 - D.v5R - D.w0) (1 - D.vR12 0) (1 - D.vR12 1)
    (le_of_lt (by linarith [hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1])) hc5_cut hc1_R hc2_R zR
  have hB_sec := hbox_sec (mod9SB D.s) (1 - D.v5B) (1 - D.vB12 0) (1 - D.vB12 1)
    (le_of_lt hord.2.2.2.2.1) hc5_B hc1_B hc2_B zB
  -- Combine `secantWR * indQ zR + secantWB * indQ zB ≤ max secantWR secantWB`:
  have hW_comb :
      (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1), ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
        secantWBox P_tail A_M B5_M B1_M B2_M D.s (mod9SR D.s) (1 - D.v5R - D.w0) (1 - D.vR12 0) (1 - D.vR12 1) t a b5 b1 b2 * indQ (zR a b5 b1 b2))
      + (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1), ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
        secantWRcutSlice P_tail A_M B1_M B2_M D.s D.w0 (1 - D.vR12 0) (1 - D.vR12 1) t a b5 b1 b2 * indQ (zR a b5 b1 b2))
      + (∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1), ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
        secantWBox P_tail A_M B5_M B1_M B2_M D.s (mod9SB D.s) (1 - D.v5B) (1 - D.vB12 0) (1 - D.vB12 1) t a b5 b1 b2 * indQ (zB a b5 b1 b2))
      ≤ ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1), ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
        max (secantWR P_tail A_M B5_M B1_M B2_M D.s D.v5R D.w0 D.vR12 t a b5 b1 b2)
            (secantWB P_tail A_M B5_M B1_M B2_M D.s D.v5B D.vB12 t a b5 b1 b2) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b5 _ =>
      Finset.sum_le_sum fun b1 _ => Finset.sum_le_sum fun b2 _ => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hWR_nn : 0 ≤ secantWR P_tail A_M B5_M B1_M B2_M D.s D.v5R D.w0 D.vR12 t a b5 b1 b2 := by
      unfold secantWR secantWBox secantWRcutSlice P_tail tailPair
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine add_nonneg (Finset.sum_nonneg fun lv3 hlv3 => Finset.sum_nonneg fun lv5 _ =>
        Finset.sum_nonneg fun lv1 _ => Finset.sum_nonneg fun lv2 _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (mod3LevelWt_nonneg D.s (mod9SR D.s) A_M D.s_valid (le_of_lt (by linarith [hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1])) hAM lv3)
            (primeLevelWt_nonneg 5 B5_M (1 - D.v5R - D.w0) lv5 (by decide) hB5 hc5_cut))
            (primeLevelWt_nonneg p₁ B1_M (1 - D.vR12 0) lv1 hp1_5 hB1 hc1_R))
            (primeLevelWt_nonneg p₂ B2_M (1 - D.vR12 1) lv2 hp2_5 hB2 hc2_R))
            (secSlope_nonneg t (hbox_pos lv5 lv1 lv2) (le_trans ha1 (Finset.mem_Icc.mp hlv3).1))) ?_
      split_ifs
      · exact mul_nonneg D.w0_valid.1 (Finset.sum_nonneg fun lv3 hlv3 => Finset.sum_nonneg fun lv1 _ =>
          Finset.sum_nonneg fun lv2 _ => mul_nonneg (mul_nonneg (mul_nonneg
            (mod3LevelWt_nonneg D.s (mod9SRcut D.s) A_M D.s_valid (le_of_lt hord.2.2.2.1) hAM lv3)
            (primeLevelWt_nonneg p₁ B1_M (1 - D.vR12 0) lv1 hp1_5 hB1 hc1_R))
            (primeLevelWt_nonneg p₂ B2_M (1 - D.vR12 1) lv2 hp2_5 hB2 hc2_R))
            (secSlope_nonneg t (hbox_pos 0 lv1 lv2) (le_trans ha1 (Finset.mem_Icc.mp hlv3).1)))
      · exact le_rfl
    have hrew : secantWBox P_tail A_M B5_M B1_M B2_M D.s (mod9SR D.s) (1 - D.v5R - D.w0) (1 - D.vR12 0) (1 - D.vR12 1) t a b5 b1 b2 * indQ (zR a b5 b1 b2)
        + secantWRcutSlice P_tail A_M B1_M B2_M D.s D.w0 (1 - D.vR12 0) (1 - D.vR12 1) t a b5 b1 b2 * indQ (zR a b5 b1 b2)
        + secantWBox P_tail A_M B5_M B1_M B2_M D.s (mod9SB D.s) (1 - D.v5B) (1 - D.vB12 0) (1 - D.vB12 1) t a b5 b1 b2 * indQ (zB a b5 b1 b2)
        = secantWR P_tail A_M B5_M B1_M B2_M D.s D.v5R D.w0 D.vR12 t a b5 b1 b2 * indQ (zR a b5 b1 b2)
          + secantWB P_tail A_M B5_M B1_M B2_M D.s D.v5B D.vB12 t a b5 b1 b2 * indQ (zB a b5 b1 b2) := by
      unfold secantWR secantWB; ring
    rw [hrew]; unfold indQ
    by_cases h1 : zR a b5 b1 b2 <;> by_cases h2 : zB a b5 b1 b2
    · exact (hexcl a b5 b1 b2 ⟨h1, h2⟩).elim
    · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero]; exact le_max_left _ _
    · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add]; exact le_max_right _ _
    · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]; exact le_trans hWR_nn (le_max_left _ _)
  unfold secantStage7 mod9QR mod9QB
  linarith

-- ============================================================================
-- Corollary 2b.3: Stage-7 `7^e` e-Jensen & Clause 2 Master Theorem
-- ============================================================================

private lemma secantStage7_nonneg (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ)
    (hP0 : 11 ≤ P_tail 0) (hP1 : 13 ≤ P_tail 1)
    (hAM : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M)
    (hs : Mod9CellWeights s) (hv5 : 0 ≤ v5R ∧ 0 ≤ v5B ∧ v5R + v5B ≤ 1 / 3)
    (hw0 : 0 ≤ w0 ∧ w0 ≤ 4 / 15)
    (hv12 : ∀ j : Fin 2, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j)) :
    0 ≤ secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0 vR12 vB12 t := by
  have hord := clause2a_mod9_ordering s hs
  have hM3_pos : 0 < mod9M3 s := by linarith [hord.1]
  have hz := clause1a_zone_props v5R v5B w0 hv5.1 hv5.2.1 hv5.2.2 hw0.1 hw0.2
  have hp1_5 : 5 ≤ P_tail 0 := by omega
  have hp2_5 : 5 ≤ P_tail 1 := by omega
  have hc5_cut : headCap 5 / 5 ≤ 1 - v5R - w0 := by
    have h415 : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    rw [h415]; unfold tRcut at hz; linarith [hz.1]
  have hc5_B : headCap 5 / 5 ≤ 1 - v5B := by
    have h415 : headCap 5 / 5 = 4 / 15 := by norm_num [headCap]
    rw [h415]; unfold tBtop at hz; linarith [hz.2.1]
  have hc1_R : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ 1 - vR12 0 := by
    have h1 := headCap_div_p_lt_one_sub_budget (P_tail 0) hp1_5; linarith [(hv12 0).1, (hv12 0).2.1, (hv12 0).2.2]
  have hc1_B : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ 1 - vB12 0 := by
    have h1 := headCap_div_p_lt_one_sub_budget (P_tail 0) hp1_5; linarith [(hv12 0).1, (hv12 0).2.1, (hv12 0).2.2]
  have hc2_R : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ 1 - vR12 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget (P_tail 1) hp2_5; linarith [(hv12 1).1, (hv12 1).2.1, (hv12 1).2.2]
  have hc2_B : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ 1 - vB12 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget (P_tail 1) hp2_5; linarith [(hv12 1).1, (hv12 1).2.1, (hv12 1).2.2]
  have hbase_nn : ∀ q_br t5 t1 t2, 0 ≤ q_br → headCap 5 / 5 ≤ t5 →
      headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ t1 → headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ t2 →
      0 ≤ secantBaseBox P_tail B5_M B1_M B2_M q_br t5 t1 t2 t := fun q_br t5 t1 t2 hq ht5 ht1 ht2 =>
    mul_nonneg hq (Finset.sum_nonneg fun lv5 _ => Finset.sum_nonneg fun lv1 _ => Finset.sum_nonneg fun lv2 _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (primeLevelWt_nonneg 5 B5_M t5 lv5 (by decide) hB5 ht5)
        (primeLevelWt_nonneg (P_tail 0) B1_M t1 lv1 hp1_5 hB1 ht1))
        (primeLevelWt_nonneg (P_tail 1) B2_M t2 lv2 hp2_5 hB2 ht2)) (hinge_nonneg _))
  have hRcut_nn : 0 ≤ secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - vR12 0) (1 - vR12 1) t :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith [hord.2.2.1, hord.2.2.2.1]) (le_of_lt hM3_pos)) hw0.1)
      (Finset.sum_nonneg fun lv1 _ => Finset.sum_nonneg fun lv2 _ =>
        mul_nonneg (mul_nonneg (primeLevelWt_nonneg (P_tail 0) B1_M (1 - vR12 0) lv1 hp1_5 hB1 hc1_R)
          (primeLevelWt_nonneg (P_tail 1) B2_M (1 - vR12 1) lv2 hp2_5 hB2 hc2_R)) (hinge_nonneg _))
  have htail_nn : 0 ≤ secantTailUnif P_tail A_M B5_M B1_M B2_M := by
    unfold secantTailUnif
    have h5 := le_of_lt (headCap_gt_zero 5 (by decide))
    have h1 := le_of_lt (headCap_gt_zero (P_tail 0) hp1_5)
    have h2 := le_of_lt (headCap_gt_zero (P_tail 1) hp2_5)
    have hb5 : 0 ≤ headBudget 5 := headBudget_nonneg (by decide)
    have hb1 : 0 ≤ headBudget (P_tail 0) := headBudget_nonneg (by omega)
    have hb2 : 0 ≤ headBudget (P_tail 1) := headBudget_nonneg (by omega)
    positivity
  have hmax_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 A_M, ∑ b5 ∈ Finset.range (B5_M + 1),
      ∑ b1 ∈ Finset.range (B1_M + 1), ∑ b2 ∈ Finset.range (B2_M + 1),
        max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 vR12 t a b5 b1 b2)
            (secantWB P_tail A_M B5_M B1_M B2_M s v5B vB12 t a b5 b1 b2) :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b5 _ => Finset.sum_nonneg fun b1 _ =>
      Finset.sum_nonneg fun b2 _ => le_trans (by
        unfold secantWB secantWBox
        refine Finset.sum_nonneg fun lv3 hlv3 => Finset.sum_nonneg fun lv5 _ =>
          Finset.sum_nonneg fun lv1 _ => Finset.sum_nonneg fun lv2 _ =>
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (mod3LevelWt_nonneg s (mod9SB s) A_M hs (le_of_lt hord.2.2.2.2.1) hAM lv3)
              (primeLevelWt_nonneg 5 B5_M (1 - v5B) lv5 (by decide) hB5 hc5_B))
              (primeLevelWt_nonneg (P_tail 0) B1_M (1 - vB12 0) lv1 hp1_5 hB1 hc1_B))
              (primeLevelWt_nonneg (P_tail 1) B2_M (1 - vB12 1) lv2 hp2_5 hB2 hc2_B))
              (secSlope_nonneg t (by unfold boxA0; positivity) (le_trans (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hlv3).1)))
        (le_max_right _ _)
  unfold secantStage7
  have h1 := hbase_nn (mod9QR s) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1)
    (div_nonneg (by linarith [hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2.1]) (le_of_lt hM3_pos)) hc5_cut hc1_R hc2_R
  have h2 := hbase_nn (mod9QB s) (1 - v5B) (1 - vB12 0) (1 - vB12 1)
    (div_nonneg (by linarith [hord.2.2.1, hord.2.2.2.2.1]) (le_of_lt hM3_pos)) hc5_B hc1_B hc2_B
  linarith

private lemma geom7_sum_le_one (H_7 : ℕ) :
    ∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) ≤ 1 := by
  have heq : ∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) = 6 * ∑ e ∈ Finset.Icc 1 H_7, (1 : ℚ) / (7 : ℚ) ^ e := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
  rw [heq]
  have hg := le_trans (geom_sum_rat_le 7 (by decide) 1 H_7 le_rfl)
    (le_of_eq (by norm_num : (1 : ℚ) / (((7 : ℚ) - 1) * (7 : ℚ) ^ (1 - 1)) = 1 / 6))
  linarith

private lemma case2_G45_stage7_e_jensen (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    (D : ConcreteCase2Data p₁ p₂ H S hne)
    (H_7 A_M B5_M B1_M B2_M : ℕ) (γ_7 K_7 : ℚ)
    (hAM : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M) (hγ : 0 ≤ γ_7) :
    let P := headTuple4 p₁ p₂
    (γ_7 / 6) * (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
        (∑ x ∈ Finset.univ.filter D.G45,
          (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K_7)))
      ≤ (γ_7 / 6) * secantStage7 (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7 := by
  dsimp only
  have h7_not : (7 : ℕ) ∉ ({3, 5, p₁, p₂} : Finset ℕ) := by
    have := hP.2.2.1; have := hP.2.2.2.1; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsec_nn : 0 ≤ secantStage7 (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7 :=
    secantStage7_nonneg (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7
      hP.2.2.1 hP.2.2.2.1 hAM hB5 hB1 hB2 D.s_valid D.v5_valid D.w0_valid D.v12_valid
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc ∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
          (∑ x ∈ Finset.univ.filter D.G45,
            (crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).pmf x * hinge ((pureStageCount4 (headTuple4 p₁ p₂) H 7 S x e : ℚ) - K_7))
      ≤ ∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
          secantStage7 (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7 :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (case2_G45_secantStage7_le S p₁ p₂ H hS hP hH hne D 7 e A_M B5_M B1_M B2_M K_7
            (by norm_num) h7_not hAM hB5 hB1 hB2) (by positivity)
    _ = (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e)) *
          secantStage7 (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7 := (Finset.sum_mul ..).symm
    _ ≤ 1 * secantStage7 (tailPair p₁ p₂) A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7 :=
        mul_le_mul_of_nonneg_right (geom7_sum_le_one H_7) hsec_nn
    _ = _ := one_mul _

private theorem clause2_livebox_and_secant7_dominance : ConcreteLiveBoxAndSecant7DominanceProp := by
  refine ⟨clause2a_standalone, ?_⟩
  intro S p₁ p₂ H hne D hS hP hH
  refine ⟨?_, ?_⟩
  · intro q e t hq _ hq_not _
    refine ⟨?_, ?_⟩
    · intro A B hA hB
      have hce := case2_G45_cell45Exp_and_E1 S p₁ p₂ H hS hP hH hne D q e A B t hq hq_not hA hB
      refine ⟨?_, hce.1, hce.2⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        (fun x _ _ => mul_nonneg ((crtFibreMeasure4 (headTuple4 p₁ p₂) H S hne).nonneg x) (hinge_nonneg _))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, D.live_sub_G45 x (Finset.mem_filter.mp hx).2⟩
    · intro A_M B5_M B1_M B2_M hAM hB5 hB1 hB2
      exact case2_G45_secantStage7_le S p₁ p₂ H hS hP hH hne D q e A_M B5_M B1_M B2_M t hq hq_not hAM hB5 hB1 hB2
  · intro H_7 A_M B5_M B1_M B2_M γ_7 K_7 hAM hB5 hB1 hB2 hγ _
    exact case2_G45_stage7_e_jensen S p₁ p₂ H hS hP hH hne D H_7 A_M B5_M B1_M B2_M γ_7 K_7 hAM hB5 hB1 hB2 hγ

-- ============================================================================
-- Clause 4d (Link 1 B3 Concrete-S Closure) & Clause 4 Master Theorem
-- ============================================================================

private lemma primeUnshrunkAtom_nonneg (p : ℕ) (cp : ℚ) (B b : ℕ) (hp : 2 ≤ p)
    (hcp0 : 0 ≤ cp) (hcp1 : cp / (p : ℚ) ≤ 1) :
    0 ≤ primeUnshrunkAtom p cp B b := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  unfold primeUnshrunkAtom
  split_ifs with h0 hlt heq
  · linarith
  · refine mul_nonneg hcp0 ?_
    have hpow : (p : ℚ) ^ b ≤ (p : ℚ) ^ (b + 1) := by rw [pow_succ]; nlinarith [pow_pos hp_pos b]
    have hdiv : (1 : ℚ) / (p : ℚ) ^ (b + 1) ≤ 1 / (p : ℚ) ^ b :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hp_pos b) hpow
    linarith
  · exact div_nonneg hcp0 (by positivity)
  · exact le_rfl

private lemma unshrunkHeadExp_nonneg (P_tail : Fin 2 → ℕ) (c3 : ℚ) (A B : ℕ) (t : ℚ)
    (hP0 : 5 ≤ P_tail 0) (hP1 : 5 ≤ P_tail 1) (hc3_0 : 0 ≤ c3) (hc3_1 : c3 / 3 ≤ 1) :
    0 ≤ unshrunkHeadExp P_tail c3 A B t := by
  have hc5_1 : headCap 5 / 5 ≤ 1 := by norm_num [headCap]
  have hc1_1 : headCap (P_tail 0) / (P_tail 0 : ℚ) ≤ 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget (P_tail 0) hP0
    have h2 := headBudget_nonneg (by omega : 3 ≤ P_tail 0); linarith
  have hc2_1 : headCap (P_tail 1) / (P_tail 1 : ℚ) ≤ 1 := by
    have h1 := headCap_div_p_lt_one_sub_budget (P_tail 1) hP1
    have h2 := headBudget_nonneg (by omega : 3 ≤ P_tail 1); linarith
  unfold unshrunkHeadExp
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b5 _ =>
    Finset.sum_nonneg fun b1 _ => Finset.sum_nonneg fun b2 _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (primeUnshrunkAtom_nonneg 3 c3 A a (by decide) hc3_0 hc3_1)
        (primeUnshrunkAtom_nonneg 5 (headCap 5) B b5 (by decide) (le_of_lt (headCap_gt_zero 5 (by decide))) hc5_1))
        (primeUnshrunkAtom_nonneg (P_tail 0) (headCap (P_tail 0)) B b1 (by omega) (le_of_lt (headCap_gt_zero _ hP0)) hc1_1))
        (primeUnshrunkAtom_nonneg (P_tail 1) (headCap (P_tail 1)) B b2 (by omega) (le_of_lt (headCap_gt_zero _ hP1)) hc2_1))
        (hinge_nonneg _)

private lemma clause4d_link1_b3_closure (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
    (A B A_M B5_M B1_M B2_M : ℕ) {ι : Type} [Fintype ι]
    (q_k : ι → ℕ) (e_k : ι → ℕ) (H_7 : ℕ) (γ_7 K7 : ℚ) (c t : ι → ℚ) (pyDPBound : ℚ)
    (hS : DistinctOddModuliGtOne S) (hP : ValidTailPair p₁ p₂)
    (hH : ValidHeadExponents4 (headTuple4 p₁ p₂) H S)
    (hA : max 3 (H 0) ≤ A) (hB : max 1 (max (H 1) (max (H 2) (H 3))) ≤ B)
    (hAM : 3 ≤ A_M) (hB5 : 1 ≤ B5_M) (hB1 : 1 ≤ B1_M) (hB2 : 1 ≤ B2_M)
    (hγ : 0 ≤ γ_7) (_hK7 : 0 ≤ K7) (hc : ∀ k, 0 ≤ c k)
    (hJ_lt1 : (∑ k : ι, c k * hinge (-t k)) < 1)
    (hqk : ∀ k : ι, (q_k k).Prime ∧ Odd (q_k k) ∧ q_k k ∉ ({3, 5, p₁, p₂} : Finset ℕ) ∧ 1 ≤ e_k k)
    (h299 : All299EndpointsLe p₁ p₂ A B A_M B5_M B1_M B2_M γ_7 K7 c t
      (∑ k : ι, c k * hinge (-t k)) pyDPBound) :
    ∃ hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty,
      coupledMasterSum4 p₁ p₂ H S hne q_k e_k H_7 γ_7 K7 c t ≤ pyDPBound := by
  let P := headTuple4 p₁ p₂
  let P_tail := tailPair p₁ p₂
  set J_base : ℚ := ∑ k : ι, c k * hinge (-t k)
  have hJ0 : 0 ≤ J_base := Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (hinge_nonneg _)
  have hA3 : 3 ≤ A := le_trans (le_max_left _ _) hA
  have hB1' : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hHA : H 0 ≤ A := le_trans (le_max_right _ _) hA
  have hHB : max (H 1) (max (H 2) (H 3)) ≤ B := le_trans (le_max_right _ _) hB
  have h7_not : (7 : ℕ) ∉ ({3, 5, p₁, p₂} : Finset ℕ) := by
    have := hP.2.2.1; have := hP.2.2.2.1; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  -- Helper for Case 0 & Case 1 (identical argument parameterized by `c3, L_c`):
  have hcase01_close : ∀ (hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty)
      (c3 L_c : ℚ), 0 < c3 → c3 / 3 < 1 →
      (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
        (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r) ≤ c3 / ((3 : ℚ) ^ a)) →
      (crtFibreMeasure4 P H S hne).prob (hitHeadMixed4 P H S) ≤ L_c →
      thm14UnshrunkObjRescaled P_tail A B L_c c3 (γ_7 / 6) K7 c t J_base ≤ pyDPBound →
      coupledMasterSum4 p₁ p₂ H S hne q_k e_k H_7 γ_7 K7 c t ≤ pyDPBound := by
    intro hne c3 L_c hc3_pos hc3_lt1 hcap3 hLS_le hobj_le
    let μ := crtFibreMeasure4 P H S hne
    set L_S := μ.prob (hitHeadMixed4 P H S)
    have hstage7 :
        (γ_7 / 6) * (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
          ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
            μ.pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K7))
        ≤ (γ_7 / 6) * unshrunkHeadExp P_tail c3 A B K7 := by
      have hu_nn : 0 ≤ unshrunkHeadExp P_tail c3 A B K7 :=
        unshrunkHeadExp_nonneg P_tail c3 A B K7
          (by show 5 ≤ p₁; have := hP.2.2.1; omega) (by show 5 ≤ p₂; have := hP.2.2.2.1; omega)
          (le_of_lt hc3_pos) (le_of_lt hc3_lt1)
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      calc ∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
              ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S), μ.pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K7)
          ≤ ∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) * unshrunkHeadExp P_tail c3 A B K7 := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x _ _ => mul_nonneg (μ.nonneg x) (hinge_nonneg _))) ?_
            exact case01_unshrunk_full_exp_le S p₁ p₂ H hS hP hH hne c3 hc3_pos hc3_lt1 hcap3 7 e A B K7 (by norm_num) h7_not hHA hHB
        _ = (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e)) * unshrunkHeadExp P_tail c3 A B K7 := (Finset.sum_mul ..).symm
        _ ≤ 1 * unshrunkHeadExp P_tail c3 A B K7 := mul_le_mul_of_nonneg_right (geom7_sum_le_one H_7) hu_nn
        _ = _ := one_mul _
    have hk_bound : ∀ k : ι,
        (∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S), μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
        ≤ unshrunkHeadExp P_tail c3 A B (t k) - L_S * hinge (-t k) := by
      intro k
      have hfull := case01_unshrunk_full_exp_le S p₁ p₂ H hS hP hH hne c3 hc3_pos hc3_lt1 hcap3
        (q_k k) (e_k k) A B (t k) (hqk k).1 (hqk k).2.2.1 hHA hHB
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (HeadSpace4 P H S))
        (hitHeadMixed4 P H S) (fun x => μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
      have hhit_ge : L_S * hinge (-t k)
          ≤ ∑ x ∈ Finset.univ.filter (hitHeadMixed4 P H S), μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k) := by
        dsimp only [L_S]; unfold FinProb.prob; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (hinge_mono (by linarith [Nat.cast_nonneg (α := ℚ) (pureStageCount4 P H (q_k k) S x (e_k k))])) (μ.nonneg x)
      change ∑ x ∈ Finset.univ.filter (fun x => ¬ hitHeadMixed4 P H S x), _ ≤ _
      linarith
    have hsum_k :
        (∑ k : ι, c k * ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
          μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
        ≤ (∑ k : ι, c k * unshrunkHeadExp P_tail c3 A B (t k)) - L_S * J_base := by
      calc _ ≤ ∑ k : ι, c k * (unshrunkHeadExp P_tail c3 A B (t k) - L_S * hinge (-t k)) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk_bound k) (hc k)
        _ = (∑ k : ι, c k * unshrunkHeadExp P_tail c3 A B (t k)) - L_S * (∑ k : ι, c k * hinge (-t k)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        _ = _ := rfl
    have hLS_mono : L_S * (1 - J_base) ≤ L_c * (1 - J_base) := mul_le_mul_of_nonneg_right hLS_le (by linarith)
    unfold coupledMasterSum4
    unfold thm14UnshrunkObjRescaled at hobj_le
    linarith
  rcases clause1_concrete_case012_extraction S p₁ p₂ H hS hP hH with ⟨hne, hC0 | hC1 | hC2⟩
  · -- Case 0:
    refine ⟨hne, hcase01_close hne (6 / 5) (case0HeadBound p₁ p₂) (by norm_num) (by norm_num) hC0.2.1 hC0.2.2.1 h299.2.2.2⟩
  · -- Case 1:
    refine ⟨hne, hcase01_close hne (18 / 11) (case1HeadBound p₁ p₂) (by norm_num) (by norm_num) hC1.2.1 hC1.2.2.1 h299.2.2.1⟩
  · -- Case 2 (SubA or SubB):
    rcases hC2 with ⟨_, D, _, hprob_G45, hsubA | hsubB⟩
    · -- Subcase A (`D.w0 = 0`):
      rcases hsubA with ⟨_, hw0_zero, hLH_A⟩
      refine ⟨hne, ?_⟩
      let μ := crtFibreMeasure4 P H S hne
      set L_S := μ.prob (hitHeadMixed4 P H S)
      set M_br := cell45TotalMass D.s D.v5R D.v5B 0 D.vR12 D.vB12
      have hprob_G45' : μ.prob D.G45 = M_br := by rw [hprob_G45, hw0_zero]
      have hstage7 :
          (γ_7 / 6) * (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
            ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S), μ.pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K7))
          ≤ (γ_7 / 6) * secantStage7 P_tail A_M B5_M B1_M B2_M D.s D.v5R D.v5B 0 D.vR12 D.vB12 K7 := by
        rw [← hw0_zero]
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, D.live_sub_G45 x (Finset.mem_filter.mp hx).2⟩)
            (fun x _ _ => mul_nonneg (μ.nonneg x) (hinge_nonneg _))) (by positivity)) (by linarith)) ?_
        exact case2_G45_stage7_e_jensen S p₁ p₂ H hS hP hH hne D H_7 A_M B5_M B1_M B2_M γ_7 K7 hAM hB5 hB1 hB2 hγ
      have hk_bound : ∀ k : ι,
          (∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S), μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
          ≤ cell45Exp P_tail A B D.s D.v5R D.v5B 0 D.vR12 D.vB12 (t k) - (M_br - (1 - L_S)) * hinge (-t k) := by
        intro k
        have hce := (case2_G45_cell45Exp_and_E1 S p₁ p₂ H hS hP hH hne D (q_k k) (e_k k) A B (t k)
          (hqk k).1 (hqk k).2.2.1 hA hB).1
        rw [hw0_zero] at hce
        have hsub : Finset.univ.filter (liveHeadFibre4 P H S) ⊆ Finset.univ.filter D.G45 :=
          fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, D.live_sub_G45 x (Finset.mem_filter.mp hx).2⟩
        have hdiff_mass : ∑ x ∈ (Finset.univ.filter D.G45) \ (Finset.univ.filter (liveHeadFibre4 P H S)), μ.pmf x
            = M_br - (1 - L_S) := by
          rw [Finset.sum_sdiff_eq_sub hsub]
          have hlive_prob : μ.prob (liveHeadFibre4 P H S) = 1 - L_S := finprob_prob_compl μ (hitHeadMixed4 P H S)
          unfold FinProb.prob at hprob_G45' hlive_prob; linarith
        have hdiff_ge : (M_br - (1 - L_S)) * hinge (-t k)
            ≤ ∑ x ∈ (Finset.univ.filter D.G45) \ (Finset.univ.filter (liveHeadFibre4 P H S)),
                μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k) := by
          rw [← hdiff_mass, Finset.sum_mul]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (hinge_mono (by linarith [Nat.cast_nonneg (α := ℚ) (pureStageCount4 P H (q_k k) S x (e_k k))])) (μ.nonneg x)
        have hsp := Finset.sum_sdiff_eq_sub hsub (f := fun x => μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
        linarith
      have hsum_k :
          (∑ k : ι, c k * ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
            μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
          ≤ (∑ k : ι, c k * cell45Exp P_tail A B D.s D.v5R D.v5B 0 D.vR12 D.vB12 (t k)) - (M_br - (1 - L_S)) * J_base := by
        calc _ ≤ ∑ k : ι, c k * (cell45Exp P_tail A B D.s D.v5R D.v5B 0 D.vR12 D.vB12 (t k) - (M_br - (1 - L_S)) * hinge (-t k)) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk_bound k) (hc k)
          _ = (∑ k : ι, c k * cell45Exp P_tail A B D.s D.v5R D.v5B 0 D.vR12 D.vB12 (t k)) - (M_br - (1 - L_S)) * (∑ k : ι, c k * hinge (-t k)) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                refine congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
          _ = _ := rfl
      have hL_mono : L_S * (1 - J_base) ≤ cell45LHSubA P_tail D.s D.v5R D.v5B D.vR12 D.vB12 * (1 - J_base) :=
        mul_le_mul_of_nonneg_right hLH_A (by linarith)
      have h81 := clause4c_subA_81_reduction P_tail A B A_M B5_M B1_M B2_M (γ_7 / 6) K7 c t J_base pyDPBound
        hA3 hB1' hAM hB5 hB1 hB2 hP.2.2.1 hP.2.2.2.1 (by linarith) hc hJ0 hJ_lt1 h299.2.1
        D.s D.v5R D.v5B D.vR12 D.vB12 D.s_valid D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.v12_valid
      unfold coupledMasterSum4
      unfold thm14FullObjSubARescaled at h81
      linarith
    · -- Subcase B:
      rcases hsubB with ⟨_, hLH_B⟩
      refine ⟨hne, ?_⟩
      let μ := crtFibreMeasure4 P H S hne
      set L_S := μ.prob (hitHeadMixed4 P H S)
      set M_br := cell45TotalMass D.s D.v5R D.v5B D.w0 D.vR12 D.vB12
      have hstage7 :
          (γ_7 / 6) * (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
            ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S), μ.pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K7))
          ≤ (γ_7 / 6) * secantStage7 P_tail A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K7 := by
        refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, D.live_sub_G45 x (Finset.mem_filter.mp hx).2⟩)
            (fun x _ _ => mul_nonneg (μ.nonneg x) (hinge_nonneg _))) (by positivity)) (by linarith)) ?_
        exact case2_G45_stage7_e_jensen S p₁ p₂ H hS hP hH hne D H_7 A_M B5_M B1_M B2_M γ_7 K7 hAM hB5 hB1 hB2 hγ
      have hk_bound : ∀ k : ι,
          (∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S), μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
          ≤ cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 (t k) - (M_br - (1 - L_S)) * hinge (-t k) := by
        intro k
        have hce := (case2_G45_cell45Exp_and_E1 S p₁ p₂ H hS hP hH hne D (q_k k) (e_k k) A B (t k)
          (hqk k).1 (hqk k).2.2.1 hA hB).1
        have hsub : Finset.univ.filter (liveHeadFibre4 P H S) ⊆ Finset.univ.filter D.G45 :=
          fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, D.live_sub_G45 x (Finset.mem_filter.mp hx).2⟩
        have hdiff_mass : ∑ x ∈ (Finset.univ.filter D.G45) \ (Finset.univ.filter (liveHeadFibre4 P H S)), μ.pmf x
            = M_br - (1 - L_S) := by
          rw [Finset.sum_sdiff_eq_sub hsub]
          have hlive_prob : μ.prob (liveHeadFibre4 P H S) = 1 - L_S := finprob_prob_compl μ (hitHeadMixed4 P H S)
          unfold FinProb.prob at hprob_G45 hlive_prob; linarith
        have hdiff_ge : (M_br - (1 - L_S)) * hinge (-t k)
            ≤ ∑ x ∈ (Finset.univ.filter D.G45) \ (Finset.univ.filter (liveHeadFibre4 P H S)),
                μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k) := by
          rw [← hdiff_mass, Finset.sum_mul]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (hinge_mono (by linarith [Nat.cast_nonneg (α := ℚ) (pureStageCount4 P H (q_k k) S x (e_k k))])) (μ.nonneg x)
        have hsp := Finset.sum_sdiff_eq_sub hsub (f := fun x => μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
        linarith
      have hsum_k :
          (∑ k : ι, c k * ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
            μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))
          ≤ (∑ k : ι, c k * cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 (t k)) - (M_br - (1 - L_S)) * J_base := by
        calc _ ≤ ∑ k : ι, c k * (cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 (t k) - (M_br - (1 - L_S)) * hinge (-t k)) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk_bound k) (hc k)
          _ = (∑ k : ι, c k * cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 (t k)) - (M_br - (1 - L_S)) * (∑ k : ι, c k * hinge (-t k)) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                refine congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
          _ = _ := rfl
      have hL_mono : L_S * (1 - J_base) ≤ cell45LHSubB P_tail D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 * (1 - J_base) :=
        mul_le_mul_of_nonneg_right hLH_B (by linarith)
      have h216 := clause4b_subB_216_reduction P_tail A B A_M B5_M B1_M B2_M (γ_7 / 6) K7 c t J_base pyDPBound
        hA3 hB1' hAM hB5 hB1 hB2 hP.2.2.1 hP.2.2.2.1 (by linarith) hc hJ0 hJ_lt1 h299.1
        D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 D.s_valid D.v5_valid.1 D.v5_valid.2.1 D.v5_valid.2.2 D.w0_valid.1 D.w0_valid.2 D.v12_valid
      unfold coupledMasterSum4
      unfold thm14FullObjSubBRescaled at h216
      linarith

private theorem clause4_thm14_299_reduction : Thm14Full299EndpointReductionProp := by
  refine ⟨?_, ?_, ?_, ?_, clause4e_constants⟩
  · intro ι _ L_v Sec_7 M_br J_base c7 c E hJ
    exact clause4a_rescaling L_v Sec_7 M_br J_base c7 c E hJ
  · intro P_tail A B A_M B5_M B1_M B2_M ι _ c7 K7 c t J_base K_bd hA hB hAM hB5 hB1 hB2 hP0 hP1 hc7 hc hJ0 hJ1 hend
      s v5R v5B w0 vR12 vB12 hs hv5R hv5B hv5sum hw0 hw0_le hv12
    exact clause4b_subB_216_reduction P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base K_bd hA hB hAM hB5 hB1 hB2
      hP0 hP1 hc7 hc hJ0 hJ1 hend s v5R v5B w0 vR12 vB12 hs hv5R hv5B hv5sum hw0 hw0_le hv12
  · intro P_tail A B A_M B5_M B1_M B2_M ι _ c7 K7 c t J_base K_bd hA hB hAM hB5 hB1 hB2 hP0 hP1 hc7 hc hJ0 hJ1 hend
      s v5R v5B vR12 vB12 hs hv5R hv5B hv5sum hv12
    exact clause4c_subA_81_reduction P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base K_bd hA hB hAM hB5 hB1 hB2
      hP0 hP1 hc7 hc hJ0 hJ1 hend s v5R v5B vR12 vB12 hs hv5R hv5B hv5sum hv12
  · intro S p₁ p₂ H A B A_M B5_M B1_M B2_M ι _ q_k e_k H_7 γ_7 K7 c t pyDPBound
      hS hP hH hA hB hAM hB5 hB1 hB2 hγ hK7 hc hJ1 hqk h299
    exact clause4d_link1_b3_closure S p₁ p₂ H A B A_M B5_M B1_M B2_M q_k e_k H_7 γ_7 K7 c t pyDPBound
      hS hP hH hA hB hAM hB5 hB1 hB2 hγ hK7 hc hJ1 hqk h299

-- ============================================================================
-- Master Flight 9 Theorem
-- ============================================================================

theorem covering_to_cell45_and_secant7 : CoveringToCell45AndSecant7Prop :=
  ⟨clause1_concrete_case012_extraction,
   clause2_livebox_and_secant7_dominance,
   clause3_secant7_convexity,
   clause4_thm14_299_reduction⟩

end E7
