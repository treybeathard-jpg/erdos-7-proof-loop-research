import Flights.F20261205Mod9Transversal.Target
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace E7

open Finset BigOperators

-- ============================================================================
-- Part 0: Reusable Kernel-Fast `allFin` & Simplex Convexity Engine
-- ============================================================================

private def allFinGo (n : ℕ) (p : Fin n → Bool) : (k : ℕ) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && allFinGo n p k (Nat.le_of_succ_le hk)

private def allFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  allFinGo n p n (le_refl n)

private lemma allFinGo_true {n : ℕ} {p : Fin n → Bool} :
    ∀ {k : ℕ} (hk : k ≤ n), allFinGo n p k hk = true →
      ∀ (i : Fin n), i.val < k → p i = true
  | 0, _, _, i, hi => by omega
  | k + 1, hk, htrue, i, hi => by
    simp only [allFinGo, Bool.and_eq_true] at htrue
    by_cases heq : i.val = k
    · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
      rw [hfin]; exact htrue.1
    · exact allFinGo_true (Nat.le_of_succ_le hk) htrue.2 i (by omega)

private lemma allFin_true {n : ℕ} {p : Fin n → Bool} (h : allFin n p = true) :
    ∀ i : Fin n, p i = true :=
  fun i => allFinGo_true (le_refl n) h i i.isLt

private lemma max5_le_iff {f : Fin 5 → ℚ} {c : ℚ} :
    max5 f ≤ c ↔ ∀ i : Fin 5, f i ≤ c := by
  unfold max5
  constructor
  · intro h i
    fin_cases i
    · exact le_trans (le_max_left _ _) h
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h
    · exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h
    · exact le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) h
    · exact le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) h
  · intro h
    exact max_le (h 0) (max_le (h 1) (max_le (h 2) (max_le (h 3) (h 4))))

private lemma le_max5_of_mem {f : Fin 5 → ℚ} (i : Fin 5) : f i ≤ max5 f :=
  (max5_le_iff.mp (le_refl _)) i

private lemma max5_mul_const_nonneg {f : Fin 5 → ℚ} {c : ℚ} (hc : 0 ≤ c) :
    max5 (fun i => c * f i) = c * max5 f := by
  apply le_antisymm
  · rw [max5_le_iff]
    intro i
    exact mul_le_mul_of_nonneg_left (le_max5_of_mem i) hc
  · have hmem : ∃ i : Fin 5, max5 f = f i := by
      unfold max5
      rcases max_choice (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4)))) with h | h
      · exact ⟨0, h⟩
      · rw [h]
        rcases max_choice (f 1) (max (f 2) (max (f 3) (f 4))) with h1 | h1
        · exact ⟨1, h1⟩
        · rw [h1]
          rcases max_choice (f 2) (max (f 3) (f 4)) with h2 | h2
          · exact ⟨2, h2⟩
          · rw [h2]
            rcases max_choice (f 3) (f 4) with h3 | h3
            · exact ⟨3, h3⟩
            · exact ⟨4, h3⟩
    rcases hmem with ⟨i, hi⟩
    rw [hi]
    exact le_max5_of_mem (f := fun j => c * f j) i

private lemma max5_div_const_pos {f : Fin 5 → ℚ} {c : ℚ} (hc : 0 < c) :
    max5 (fun i => f i / c) = max5 f / c := by
  have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr (le_of_lt hc)
  have h := max5_mul_const_nonneg (f := f) hinv
  have hfn : (fun i => f i / c) = (fun i => c⁻¹ * f i) := by
    ext i; rw [div_eq_inv_mul]
  rw [hfn, h, div_eq_inv_mul]

private lemma mod9M3_bounds {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) :
    (∀ i : Fin 5, 1 / 18 ≤ s i ∧ s i ≤ 1 / 9)
    ∧ 1 / 2 ≤ mod9M3 s ∧ mod9M3 s ≤ 5 / 9 := by
  have hsum : (∑ i : Fin 5, (1 / 9 - s i)) = 5 / 9 - mod9M3 s := by
    unfold mod9M3
    rw [Finset.sum_sub_distrib]
    norm_num [Fin.sum_univ_five]
  have hm1 : 1 / 2 ≤ mod9M3 s := by linarith [hs.2]
  have hm2 : mod9M3 s ≤ 5 / 9 := by
    have hnn : 0 ≤ ∑ i : Fin 5, (1 / 9 - s i) :=
      Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hs.1 i))
    linarith
  refine ⟨?_, hm1, hm2⟩
  intro i
  refine ⟨?_, hs.1 i⟩
  have hle : 1 / 9 - s i ≤ ∑ j : Fin 5, (1 / 9 - s j) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hs.1 j)) (Finset.mem_univ i)
  linarith [hs.2]

private lemma mod9M3_pos {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) : 0 < mod9M3 s := by
  have h := (mod9M3_bounds hs).2.1
  linarith

private lemma mod9Q_nonneg {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) (i : Fin 5) :
    0 ≤ mod9Q s i := by
  unfold mod9Q
  have hi := (mod9M3_bounds hs).1 i
  have hm := mod9M3_pos hs
  exact div_nonneg (by linarith) (le_of_lt hm)

private lemma mod9A3_nonneg {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) :
    0 ≤ mod9A3 s := by
  unfold mod9A3
  exact div_nonneg (by norm_num) (le_of_lt (mod9M3_pos hs))

private lemma allocCell_bounds {B : ℚ} {v : Fin 2 → ℚ} {w : Fin 5 → ℚ}
    (hv : ValidAlloc B v w) (i : Fin 5) :
    0 ≤ allocCell v w i ∧ allocCell v w i ≤ 2 * B := by
  unfold allocCell
  have hv0 : 0 ≤ v (brOf i) := hv.1 (brOf i)
  have hw0 : 0 ≤ w i := hv.2.2.1 i
  have hvB : v (brOf i) ≤ B := by
    have h0 := hv.1 0; have h1 := hv.1 1; have hs := hv.2.1
    fin_cases i <;> (simp only [brOf]; norm_num; linarith)
  have hwB : w i ≤ B := by
    have hle : w i ≤ ∑ j : Fin 5, w j :=
      Finset.single_le_sum (fun j _ => hv.2.2.1 j) (Finset.mem_univ i)
    linarith [hv.2.2.2]
  exact ⟨by linarith, by linarith⟩

/-- Algebraic convexity over `ℚ` on a function space `α → ℚ`. -/
private def IsConvexQ {α : Type*} (F : (α → ℚ) → ℚ) : Prop :=
  ∀ (x y : α → ℚ) (t : ℚ), 0 ≤ t → t ≤ 1 →
    F (fun a => (1 - t) * x a + t * y a) ≤ (1 - t) * F x + t * F y

private lemma isConvexQ_const {α : Type*} (c : ℚ) : IsConvexQ (fun _ : α → ℚ => c) := by
  intro x y t _ _
  ring_nf
  exact le_refl _

private lemma isConvexQ_eval {α : Type*} (a : α) : IsConvexQ (fun x : α → ℚ => x a) := by
  intro x y t _ _
  exact le_refl _

private lemma isConvexQ_neg_eval {α : Type*} (a : α) : IsConvexQ (fun x : α → ℚ => -x a) := by
  intro x y t _ _
  linarith

private lemma isConvexQ_add {α : Type*} {F G : (α → ℚ) → ℚ}
    (hF : IsConvexQ F) (hG : IsConvexQ G) : IsConvexQ (fun x => F x + G x) := by
  intro x y t ht0 ht1
  have h1 := hF x y t ht0 ht1
  have h2 := hG x y t ht0 ht1
  linarith

private lemma isConvexQ_sub_affine {α : Type*} {F G : (α → ℚ) → ℚ}
    (hF : IsConvexQ F)
    (hG : ∀ (x y : α → ℚ) (t : ℚ), G (fun a => (1 - t) * x a + t * y a) = (1 - t) * G x + t * G y) :
    IsConvexQ (fun x => F x - G x) := by
  intro x y t ht0 ht1
  have h1 := hF x y t ht0 ht1
  have h2 := hG x y t
  linarith

private lemma isConvexQ_mul_nonneg {α : Type*} {F : (α → ℚ) → ℚ} {c : ℚ}
    (hc : 0 ≤ c) (hF : IsConvexQ F) : IsConvexQ (fun x => c * F x) := by
  intro x y t ht0 ht1
  have h1 := mul_le_mul_of_nonneg_left (hF x y t ht0 ht1) hc
  linarith

private lemma isConvexQ_mul_const_eval {α : Type*} (c : ℚ) (a : α) :
    IsConvexQ (fun x : α → ℚ => c * x a) := by
  intro x y t _ _
  linarith

private lemma isConvexQ_max {α : Type*} {F G : (α → ℚ) → ℚ}
    (hF : IsConvexQ F) (hG : IsConvexQ G) : IsConvexQ (fun x => max (F x) (G x)) := by
  intro x y t ht0 ht1
  have h1 : 0 ≤ 1 - t := by linarith
  refine max_le ?_ ?_
  · calc F (fun a => (1 - t) * x a + t * y a)
        ≤ (1 - t) * F x + t * F y := hF x y t ht0 ht1
      _ ≤ (1 - t) * max (F x) (G x) + t * max (F y) (G y) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
  · calc G (fun a => (1 - t) * x a + t * y a)
        ≤ (1 - t) * G x + t * G y := hG x y t ht0 ht1
      _ ≤ (1 - t) * max (F x) (G x) + t * max (F y) (G y) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)

private lemma isConvexQ_max5 {α : Type*} {f : Fin 5 → (α → ℚ) → ℚ}
    (hf : ∀ i : Fin 5, IsConvexQ (f i)) :
    IsConvexQ (fun x => max5 (fun i => f i x)) := by
  unfold max5
  exact isConvexQ_max (hf 0)
    (isConvexQ_max (hf 1) (isConvexQ_max (hf 2) (isConvexQ_max (hf 3) (hf 4))))

private lemma isConvexQ_sum {α ι : Type*} (s : Finset ι) (f : ι → (α → ℚ) → ℚ)
    (hf : ∀ i ∈ s, IsConvexQ (f i)) :
    IsConvexQ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isConvexQ_const (0 : ℚ)
  | insert a s ha ih =>
    have hfa : IsConvexQ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : IsConvexQ (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := isConvexQ_add hfa hfs
    simpa [Finset.sum_insert ha] using hadd

private lemma isConvexQ_le_fin_comb {α : Type*} {F : (α → ℚ) → ℚ} (hF : IsConvexQ F) :
    ∀ (n : ℕ) (w : Fin n → ℚ) (xs : Fin n → α → ℚ),
      (∀ k, 0 ≤ w k) → (∑ k : Fin n, w k = 1) →
      F (fun a => ∑ k : Fin n, w k * xs k a) ≤ ∑ k : Fin n, w k * F (xs k)
  | 0, w, _, _, hsum => by simp at hsum
  | n + 1, w, xs, hnn, hsum => by
    rw [Fin.sum_univ_castSucc] at hsum ⊢
    have hfn : (fun a => ∑ k : Fin (n + 1), w k * xs k a)
        = (fun a => (∑ j : Fin n, w j.castSucc * xs j.castSucc a) + w (Fin.last n) * xs (Fin.last n) a) := by
      ext a; exact Fin.sum_univ_castSucc _
    rw [hfn]
    set t := w (Fin.last n)
    have ht0 : 0 ≤ t := hnn (Fin.last n)
    have hpre_nn : 0 ≤ ∑ j : Fin n, w j.castSucc :=
      Finset.sum_nonneg (fun j _ => hnn j.castSucc)
    have hpre_eq : ∑ j : Fin n, w j.castSucc = 1 - t := by linarith
    have ht1 : t ≤ 1 := by linarith
    by_cases h1 : t = 1
    · have hzeros : ∀ j : Fin n, w j.castSucc = 0 := by
        intro j
        have hle : w j.castSucc ≤ ∑ k : Fin n, w k.castSucc :=
          Finset.single_le_sum (fun k _ => hnn k.castSucc) (Finset.mem_univ j)
        have hjn : 0 ≤ w j.castSucc := hnn j.castSucc
        linarith
      have heq_arg : (fun a => (∑ j : Fin n, w j.castSucc * xs j.castSucc a) + t * xs (Fin.last n) a)
          = xs (Fin.last n) := by
        ext a
        simp [hzeros, h1]
      rw [heq_arg]
      simp [hzeros, h1]
    · have h1mt_pos : 0 < 1 - t := by
        rcases lt_or_eq_of_le ht1 with hlt | heq
        · linarith
        · exact absurd heq h1
      let w' : Fin n → ℚ := fun j => w j.castSucc / (1 - t)
      have hw'_nn : ∀ j, 0 ≤ w' j := fun j => div_nonneg (hnn j.castSucc) (le_of_lt h1mt_pos)
      have hw'_sum : ∑ j : Fin n, w' j = 1 := by
        dsimp only [w']
        rw [← Finset.sum_div, hpre_eq, div_self (ne_of_gt h1mt_pos)]
      have heq_arg : (fun a => (∑ j : Fin n, w j.castSucc * xs j.castSucc a) + t * xs (Fin.last n) a)
          = (fun a => (1 - t) * (∑ j : Fin n, w' j * xs j.castSucc a) + t * xs (Fin.last n) a) := by
        ext a
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        dsimp only [w']
        field_simp [ne_of_gt h1mt_pos]
      rw [heq_arg]
      have hstep := hF (fun a => ∑ j : Fin n, w' j * xs j.castSucc a) (xs (Fin.last n)) t ht0 ht1
      have hih := isConvexQ_le_fin_comb hF n w' (fun j => xs j.castSucc) hw'_nn hw'_sum
      have hmul := mul_le_mul_of_nonneg_left hih (le_of_lt h1mt_pos)
      have hsum_eq : (1 - t) * (∑ j : Fin n, w' j * F (xs j.castSucc))
          = ∑ j : Fin n, w j.castSucc * F (xs j.castSucc) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        dsimp only [w']
        field_simp [ne_of_gt h1mt_pos]
      linarith

private lemma isConvexQ_le_max_of_comb {α : Type*} {F : (α → ℚ) → ℚ} {n : ℕ} {M : ℚ}
    (hF : IsConvexQ F) (w : Fin n → ℚ) (xs : Fin n → α → ℚ)
    (hnn : ∀ k, 0 ≤ w k) (hsum : ∑ k : Fin n, w k = 1)
    (hvert : ∀ k : Fin n, F (xs k) ≤ M) :
    F (fun a => ∑ k : Fin n, w k * xs k a) ≤ M := by
  calc F (fun a => ∑ k : Fin n, w k * xs k a)
      ≤ ∑ k : Fin n, w k * F (xs k) := isConvexQ_le_fin_comb hF n w xs hnn hsum
    _ ≤ ∑ k : Fin n, w k * M :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hvert k) (hnn k))
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The 3 vertices of `{v : Fin 2 → ℚ | 0 ≤ v, v 0 + v 1 ≤ B}`: `0`, `(B, 0)`, `(0, B)`. -/
private def vVert (B : ℚ) (k : Fin 3) : Fin 2 → ℚ :=
  fun b => if k.val = b.val + 1 then B else 0

/-- The 2 nonzero vertices `(B, 0)` and `(0, B)` of `{v 0 + v 1 = B}`. -/
private def vVertPos (B : ℚ) (k : Fin 2) : Fin 2 → ℚ :=
  fun b => if b = k then B else 0

/-- The 6 vertices of `{w : Fin 5 → ℚ | 0 ≤ w, ∑ w ≤ B}`: `0` and `B e_i`. -/
private def wVert (B : ℚ) (k : Fin 6) : Fin 5 → ℚ :=
  fun i => if k.val = i.val + 1 then B else 0

/-- The 5 nonzero vertices `B e_i` of `{∑ w = B}`. -/
private def wVertPos (B : ℚ) (k : Fin 5) : Fin 5 → ℚ :=
  fun i => if i = k then B else 0

/-- The 6 vertices of the continuous mod-9 5-cell simplex `Mod9CellWeights`. -/
private def sVert6 (k : Fin 6) : Fin 5 → ℚ :=
  fun i => if k.val = i.val + 1 then 1 / 18 else 1 / 9

/-- The 3 canonical symmetry vertices of `Mod9CellWeights`: `v_none`, `v_R`, `v_B`. -/
private def sVert3 (sv : Fin 3) : Fin 5 → ℚ :=
  match sv with
  | ⟨0, _⟩ => fun _ => 1 / 9
  | ⟨1, _⟩ => fun i => if i = 0 then 1 / 18 else 1 / 9
  | ⟨2, _⟩ => fun i => if i = 3 then 1 / 18 else 1 / 9

private lemma convex_le_on_vSimplex {B M : ℚ} {F : (Fin 2 → ℚ) → ℚ}
    (hB : 0 ≤ B) (hF : IsConvexQ F)
    (hvert : ∀ k : Fin 3, F (vVert B k) ≤ M)
    {v : Fin 2 → ℚ} (hv0 : ∀ b, 0 ≤ v b) (hvB : v 0 + v 1 ≤ B) :
    F v ≤ M := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hveq : v = vVert 0 0 := by
      ext b; fin_cases b <;>
        (have h0 := hv0 0; have h1 := hv0 1; simp only [vVert]; norm_num; linarith)
    rw [hveq]; exact hvert 0
  · let w : Fin 3 → ℚ := fun k =>
      match k with
      | ⟨0, _⟩ => (B - v 0 - v 1) / B
      | ⟨1, _⟩ => v 0 / B
      | ⟨2, _⟩ => v 1 / B
    have hw_nn : ∀ k : Fin 3, 0 ≤ w k := by
      intro k; fin_cases k
      · exact div_nonneg (by linarith) (le_of_lt hBpos)
      · exact div_nonneg (hv0 0) (le_of_lt hBpos)
      · exact div_nonneg (hv0 1) (le_of_lt hBpos)
    have hw_sum : ∑ k : Fin 3, w k = 1 := by
      simp only [Fin.sum_univ_three, w]
      field_simp [ne_of_gt hBpos]
      ring
    have hveq : v = (fun b => ∑ k : Fin 3, w k * vVert B k b) := by
      ext b; fin_cases b <;>
        (simp only [Fin.sum_univ_three, w, vVert]; norm_num; field_simp [ne_of_gt hBpos])
    rw [hveq]
    exact isConvexQ_le_max_of_comb hF w (vVert B) hw_nn hw_sum hvert

private lemma convex_le_on_vSimplex_eq {B M : ℚ} {F : (Fin 2 → ℚ) → ℚ}
    (hB : 0 ≤ B) (hF : IsConvexQ F)
    (hvert : ∀ k : Fin 2, F (vVertPos B k) ≤ M)
    {v : Fin 2 → ℚ} (hv0 : ∀ b, 0 ≤ v b) (hvB : v 0 + v 1 = B) :
    F v ≤ M := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hveq : v = vVertPos 0 0 := by
      ext b; fin_cases b <;>
        (have h0 := hv0 0; have h1 := hv0 1; simp only [vVertPos]; norm_num; linarith)
    rw [hveq]; exact hvert 0
  · let w : Fin 2 → ℚ := fun k => v k / B
    have hw_nn : ∀ k : Fin 2, 0 ≤ w k := fun k => div_nonneg (hv0 k) (le_of_lt hBpos)
    have hw_sum : ∑ k : Fin 2, w k = 1 := by
      simp only [Fin.sum_univ_two, w]
      field_simp [ne_of_gt hBpos]; linarith
    have hveq : v = (fun b => ∑ k : Fin 2, w k * vVertPos B k b) := by
      ext b; fin_cases b <;>
        (simp only [Fin.sum_univ_two, w, vVertPos]; norm_num; field_simp [ne_of_gt hBpos])
    rw [hveq]
    exact isConvexQ_le_max_of_comb hF w (vVertPos B) hw_nn hw_sum hvert

private lemma convex_le_on_wSimplex {B M : ℚ} {F : (Fin 5 → ℚ) → ℚ}
    (hB : 0 ≤ B) (hF : IsConvexQ F)
    (hvert : ∀ k : Fin 6, F (wVert B k) ≤ M)
    {w : Fin 5 → ℚ} (hw0 : ∀ i, 0 ≤ w i) (hwB : (∑ i : Fin 5, w i) ≤ B) :
    F w ≤ M := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hweq : w = wVert 0 0 := by
      ext i
      have hi0 : 0 ≤ w i := hw0 i
      have hle : w i ≤ ∑ j : Fin 5, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      simp only [wVert]
      split_ifs <;> linarith
    rw [hweq]; exact hvert 0
  · let c : Fin 6 → ℚ := fun k =>
      if h : k.val = 0 then (B - ∑ i : Fin 5, w i) / B
      else w ⟨k.val - 1, by omega⟩ / B
    have hc_nn : ∀ k : Fin 6, 0 ≤ c k := by
      intro k
      by_cases hk : k.val = 0
      · simp only [c, hk, ↓reduceDIte]
        exact div_nonneg (by linarith) (le_of_lt hBpos)
      · simp only [c, hk, ↓reduceDIte]
        exact div_nonneg (hw0 _) (le_of_lt hBpos)
    have hc_sum : ∑ k : Fin 6, c k = 1 := by
      simp only [Fin.sum_univ_six, Fin.sum_univ_five, c]
      norm_num
      field_simp [ne_of_gt hBpos]
      ring
    have hweq : w = (fun i => ∑ k : Fin 6, c k * wVert B k i) := by
      ext i; fin_cases i <;>
        (simp only [Fin.sum_univ_six, c, wVert]; norm_num; field_simp [ne_of_gt hBpos])
    rw [hweq]
    exact isConvexQ_le_max_of_comb hF c (wVert B) hc_nn hc_sum hvert

private lemma convex_le_on_wSimplex_eq {B M : ℚ} {F : (Fin 5 → ℚ) → ℚ}
    (hB : 0 ≤ B) (hF : IsConvexQ F)
    (hvert : ∀ k : Fin 5, F (wVertPos B k) ≤ M)
    {w : Fin 5 → ℚ} (hw0 : ∀ i, 0 ≤ w i) (hwB : (∑ i : Fin 5, w i) = B) :
    F w ≤ M := by
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hweq : w = wVertPos 0 0 := by
      ext i
      have hi0 : 0 ≤ w i := hw0 i
      have hle : w i ≤ ∑ j : Fin 5, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      simp only [wVertPos]
      split_ifs <;> linarith
    rw [hweq]; exact hvert 0
  · let c : Fin 5 → ℚ := fun k => w k / B
    have hc_nn : ∀ k : Fin 5, 0 ≤ c k := fun k => div_nonneg (hw0 k) (le_of_lt hBpos)
    have hc_sum : ∑ k : Fin 5, c k = 1 := by
      dsimp only [c]
      rw [← Finset.sum_div, hwB, div_self (ne_of_gt hBpos)]
    have hweq : w = (fun i => ∑ k : Fin 5, c k * wVertPos B k i) := by
      ext i; fin_cases i <;>
        (simp only [Fin.sum_univ_five, c, wVertPos]; norm_num; field_simp [ne_of_gt hBpos])
    rw [hweq]
    exact isConvexQ_le_max_of_comb hF c (wVertPos B) hc_nn hc_sum hvert

private lemma convex_le_on_sSimplex {M : ℚ} {F : (Fin 5 → ℚ) → ℚ}
    (hF : IsConvexQ F)
    (hvert : ∀ k : Fin 6, F (sVert6 k) ≤ M)
    {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) :
    F s ≤ M := by
  let r : Fin 5 → ℚ := fun i => 1 / 9 - s i
  let R : ℚ := ∑ i : Fin 5, r i
  let c : Fin 6 → ℚ := fun k =>
    if h : k.val = 0 then 1 - 18 * R
    else 18 * r ⟨k.val - 1, by omega⟩
  have hc_nn : ∀ k : Fin 6, 0 ≤ c k := by
    intro k
    by_cases hk : k.val = 0
    · simp only [c, hk, ↓reduceDIte]
      linarith [hs.2]
    · simp only [c, hk, ↓reduceDIte]
      have := hs.1 ⟨k.val - 1, by omega⟩
      dsimp only [r]; linarith
  have hc_sum : ∑ k : Fin 6, c k = 1 := by
    simp only [Fin.sum_univ_six, c, R, Fin.sum_univ_five]
    norm_num
    ring
  have hseq : s = (fun i => ∑ k : Fin 6, c k * sVert6 k i) := by
    ext i; fin_cases i <;>
      (simp only [Fin.sum_univ_six, c, sVert6, R, r, Fin.sum_univ_five]; norm_num; ring)
  rw [hseq]
  exact isConvexQ_le_max_of_comb hF c sVert6 hc_nn hc_sum hvert

/-- Linear interpolation on `[0, B]` for functions convex (or affine) in a scalar parameter. -/
private lemma affine_le_on_Icc {B r : ℚ} {a b K₀ K₁ : ℚ}
    (hB : 0 < B) (hr0 : 0 ≤ r) (hrB : r ≤ B)
    (h0 : a ≤ K₀) (h1 : a + b * B ≤ K₀ + K₁ * B) :
    a + b * r ≤ K₀ + K₁ * r := by
  have h1' : (a + b * B) * r ≤ (K₀ + K₁ * B) * r := mul_le_mul_of_nonneg_right h1 hr0
  have h0' : a * (B - r) ≤ K₀ * (B - r) := mul_le_mul_of_nonneg_right h0 (by linarith)
  have hcomb : (a + b * r) * B ≤ (K₀ + K₁ * r) * B := by nlinarith
  exact le_of_mul_le_mul_right hcomb hB

/-- Branch-preserving cell permutations reducing `sVert6` (`Fin 6`) to `sVert3` (`Fin 3`). -/
private def sVert6To3 : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2

private def sVert6Perm : Fin 6 → Equiv.Perm (Fin 5)
  | ⟨0, _⟩ => Equiv.refl (Fin 5)
  | ⟨1, _⟩ => Equiv.refl (Fin 5)
  | ⟨2, _⟩ => Equiv.swap 0 1
  | ⟨3, _⟩ => Equiv.swap 0 2
  | ⟨4, _⟩ => Equiv.refl (Fin 5)
  | ⟨5, _⟩ => Equiv.swap 3 4

private lemma sVert6Perm_brOf (k : Fin 6) (i : Fin 5) :
    brOf (sVert6Perm k i) = brOf i := by
  fin_cases k <;> fin_cases i <;> decide

private lemma sVert6_eq_comp_sVert3 (k : Fin 6) (i : Fin 5) :
    sVert6 k i = sVert3 (sVert6To3 k) (sVert6Perm k i) := by
  fin_cases k <;> fin_cases i <;>
    norm_num [sVert6, sVert3, sVert6To3, sVert6Perm, Equiv.swap_apply_def]

private lemma sum_fin5_perm (σ : Equiv.Perm (Fin 5)) (f : Fin 5 → ℚ) :
    (∑ i : Fin 5, f (σ i)) = ∑ i : Fin 5, f i :=
  Equiv.sum_comp σ f

private lemma max5_perm (σ : Equiv.Perm (Fin 5)) (f : Fin 5 → ℚ) :
    max5 (fun i => f (σ i)) = max5 f := by
  apply le_antisymm
  · rw [max5_le_iff]; intro i; exact le_max5_of_mem (σ i)
  · rw [max5_le_iff]; intro i
    have h := le_max5_of_mem (f := fun j => f (σ j)) (σ.symm i)
    simpa using h

private lemma branch_sum_perm (k : Fin 6) (f : Fin 5 → ℚ) :
    (f (sVert6Perm k 0) + f (sVert6Perm k 1) + f (sVert6Perm k 2) = f 0 + f 1 + f 2)
    ∧ (f (sVert6Perm k 3) + f (sVert6Perm k 4) = f 3 + f 4) := by
  fin_cases k <;>
    (simp only [sVert6Perm, Equiv.refl_apply, Equiv.swap_apply_def]; constructor <;> (norm_num; try ring))

private lemma mod9M3_sVert6 (k : Fin 6) : mod9M3 (sVert6 k) = mod9M3 (sVert3 (sVert6To3 k)) := by
  unfold mod9M3
  simp_rw [sVert6_eq_comp_sVert3 k]
  exact sum_fin5_perm (sVert6Perm k) _

private lemma mod9Q_sVert6 (k : Fin 6) (i : Fin 5) :
    mod9Q (sVert6 k) i = mod9Q (sVert3 (sVert6To3 k)) (sVert6Perm k i) := by
  unfold mod9Q
  rw [sVert6_eq_comp_sVert3 k i, mod9M3_sVert6 k]

private lemma mod9A3_sVert6 (k : Fin 6) :
    mod9A3 (sVert6 k) = mod9A3 (sVert3 (sVert6To3 k)) := by
  unfold mod9A3
  rw [mod9M3_sVert6 k]

private lemma mod9M3Tot_sVert6 (k : Fin 6) :
    mod9M3Tot (sVert6 k) = mod9M3Tot (sVert3 (sVert6To3 k)) := by
  unfold mod9M3Tot
  have hq_eq : mod9Q (sVert6 k) = fun i => mod9Q (sVert3 (sVert6To3 k)) (sVert6Perm k i) :=
    funext (mod9Q_sVert6 k)
  rw [hq_eq, (branch_sum_perm k (mod9Q (sVert3 (sVert6To3 k)))).1,
      (branch_sum_perm k (mod9Q (sVert3 (sVert6To3 k)))).2,
      max5_perm (sVert6Perm k) (mod9Q (sVert3 (sVert6To3 k))), mod9A3_sVert6 k]

private lemma allocCell_perm (k : Fin 6) (v : Fin 2 → ℚ) (w : Fin 5 → ℚ) (i : Fin 5) :
    allocCell v w i = allocCell v (fun j => w ((sVert6Perm k).symm j)) (sVert6Perm k i) := by
  unfold allocCell
  dsimp only
  rw [sVert6Perm_brOf k i, Equiv.symm_apply_apply]

private lemma sVert6_valid (sk : Fin 6) : Mod9CellWeights (sVert6 sk) := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases sk <;> fin_cases i <;> norm_num [sVert6]
  · fin_cases sk <;> norm_num [sVert6, Fin.sum_univ_five]

private lemma sVert3_valid (sv : Fin 3) : Mod9CellWeights (sVert3 sv) := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases sv <;> fin_cases i <;> norm_num [sVert3]
  · fin_cases sv <;> norm_num [sVert3, Fin.sum_univ_five]

private lemma sum_mod9Q_sVert3 (sv : Fin 3) : ∑ i : Fin 5, mod9Q (sVert3 sv) i = 1 := by
  fin_cases sv <;> norm_num [mod9Q, mod9M3, sVert3, Fin.sum_univ_five]

private lemma validAlloc_vVertPos_wVertPos {B : ℚ} (hB : 0 ≤ B) (xb : Fin 2) (yc : Fin 5) :
    ValidAlloc B (vVertPos B xb) (wVertPos B yc) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b; fin_cases b <;> fin_cases xb <;> simp [vVertPos, hB]
  · fin_cases xb <;> simp [vVertPos]
  · intro i; fin_cases i <;> fin_cases yc <;> simp [wVertPos, hB]
  · fin_cases yc <;> simp [wVertPos]

private lemma sVert6_perm_wPos (sk : Fin 6) (B : ℚ) (yc : Fin 5) :
    (fun j => wVertPos B yc ((sVert6Perm sk).symm j)) = wVertPos B (sVert6Perm sk yc) := by
  ext j; simp only [wVertPos]
  exact if_congr (Equiv.symm_apply_eq (sVert6Perm sk)) rfl rfl

private lemma sVert6_perm_wOpt (sk : Fin 6) (B : ℚ) (yc : Fin 6) :
    ∃ yc' : Fin 6, (fun j => wVert B yc ((sVert6Perm sk).symm j)) = wVert B yc' := by
  by_cases h0 : yc.val = 0
  · refine ⟨0, ?_⟩; ext j; simp [wVert, h0]
  · let idx : Fin 5 := sVert6Perm sk ⟨yc.val - 1, by omega⟩
    refine ⟨⟨idx.val + 1, by omega⟩, ?_⟩
    ext j; simp only [wVert]
    have hiff : yc.val = ((sVert6Perm sk).symm j).val + 1 ↔ idx.val + 1 = j.val + 1 := by
      constructor
      · intro heq
        have h1 : (⟨yc.val - 1, by omega⟩ : Fin 5) = (sVert6Perm sk).symm j :=
          Fin.ext (by dsimp only; omega)
        have h2 : idx = j := by dsimp only [idx]; rw [h1, Equiv.apply_symm_apply]
        rw [h2]
      · intro heq
        have h2 : idx = j := Fin.ext (by omega)
        have h1 : (⟨yc.val - 1, by omega⟩ : Fin 5) = (sVert6Perm sk).symm j := by
          rw [← h2]; simp [idx]
        have hv := congrArg Fin.val h1; dsimp only at hv; omega
    exact if_congr hiff rfl rfl

private lemma validAlloc_perm {B : ℚ} (k : Fin 6) {v : Fin 2 → ℚ} {w : Fin 5 → ℚ}
    (hv : ValidAlloc B v w) :
    ValidAlloc B v (fun j => w ((sVert6Perm k).symm j)) := by
  refine ⟨hv.1, hv.2.1, fun j => hv.2.2.1 _, ?_⟩
  rw [sum_fin5_perm (sVert6Perm k).symm w]
  exact hv.2.2.2

/-- Exact `90`-scaled integer tables for the 3 canonical symmetry vertices `sVert3`. -/
private def q90 (sv : Fin 3) (i : Fin 5) : ℤ :=
  match sv with
  | ⟨0, _⟩ => 18
  | ⟨1, _⟩ => if i = 0 then 10 else 20
  | ⟨2, _⟩ => if i = 3 then 10 else 20

private def a3_90 (sv : Fin 3) : ℤ :=
  match sv with
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 10

private def m3Tot90 (sv : Fin 3) : ℤ :=
  match sv with
  | ⟨0, _⟩ => 81
  | ⟨1, _⟩ => 80
  | ⟨2, _⟩ => 90

private lemma mod9Q_sVert3 (sv : Fin 3) (i : Fin 5) :
    mod9Q (sVert3 sv) i = (q90 sv i : ℚ) / 90 := by
  fin_cases sv <;> fin_cases i <;>
    norm_num [mod9Q, mod9M3, sVert3, q90, Fin.sum_univ_five]

private lemma mod9A3_sVert3 (sv : Fin 3) :
    mod9A3 (sVert3 sv) = (a3_90 sv : ℚ) / 90 := by
  fin_cases sv <;> norm_num [mod9A3, mod9M3, sVert3, a3_90, Fin.sum_univ_five]

private lemma mod9M3Tot_sVert3 (sv : Fin 3) :
    mod9M3Tot (sVert3 sv) = (m3Tot90 sv : ℚ) / 90 := by
  fin_cases sv <;>
    norm_num [mod9M3Tot, mod9Q, mod9M3, mod9A3, max5, sVert3, m3Tot90, Fin.sum_univ_five]

private lemma mod9M3Tot_le_one {s : Fin 5 → ℚ} (hs : Mod9CellWeights s) :
    mod9M3Tot s ≤ 1 := by
  have hm := mod9M3_pos hs
  suffices hnum :
      max (s 0 + s 1 + s 2) (s 3 + s 4) + max5 s + 1 / 18 - mod9M3 s ≤ 0 by
    unfold mod9M3Tot mod9Q mod9A3
    have h1 : mod9Q s 0 + mod9Q s 1 + mod9Q s 2 = (s 0 + s 1 + s 2) / mod9M3 s := by
      unfold mod9Q; ring
    have h2 : mod9Q s 3 + mod9Q s 4 = (s 3 + s 4) / mod9M3 s := by
      unfold mod9Q; ring
    have hmax1 : max ((s 0 + s 1 + s 2) / mod9M3 s) ((s 3 + s 4) / mod9M3 s)
        = max (s 0 + s 1 + s 2) (s 3 + s 4) / mod9M3 s := by
      have := max_mul_of_nonneg (s 0 + s 1 + s 2) (s 3 + s 4) (inv_nonneg.mpr (le_of_lt hm))
      simpa [div_eq_mul_inv] using this.symm
    have hmax2 : max5 (fun i => s i / mod9M3 s) = max5 s / mod9M3 s :=
      max5_div_const_pos hm
    have hrew : max (s 0 / mod9M3 s + s 1 / mod9M3 s + s 2 / mod9M3 s)
          (s 3 / mod9M3 s + s 4 / mod9M3 s)
        + max5 (fun i => s i / mod9M3 s) + 1 / 18 / mod9M3 s
        = (max (s 0 + s 1 + s 2) (s 3 + s 4) + max5 s + 1 / 18) / mod9M3 s := by
      have h1' : s 0 / mod9M3 s + s 1 / mod9M3 s + s 2 / mod9M3 s
          = (s 0 + s 1 + s 2) / mod9M3 s := by ring
      have h2' : s 3 / mod9M3 s + s 4 / mod9M3 s = (s 3 + s 4) / mod9M3 s := by ring
      rw [h1', h2', hmax1, hmax2]
      ring
    rw [hrew, div_le_one hm]
    linarith
  have hconv : IsConvexQ (fun x : Fin 5 → ℚ =>
      max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18 - mod9M3 x) := by
    refine isConvexQ_sub_affine ?_ ?_
    · refine isConvexQ_add (isConvexQ_add ?_ ?_) (isConvexQ_const _)
      · refine isConvexQ_max ?_ ?_
        · exact isConvexQ_add (isConvexQ_add (isConvexQ_eval 0) (isConvexQ_eval 1)) (isConvexQ_eval 2)
        · exact isConvexQ_add (isConvexQ_eval 3) (isConvexQ_eval 4)
      · exact isConvexQ_max5 (fun i => isConvexQ_eval i)
    · intro x y t
      unfold mod9M3
      simp only [Fin.sum_univ_five]
      ring
  refine convex_le_on_sSimplex hconv ?_ hs
  intro k
  fin_cases k <;> norm_num [sVert6, max5, mod9M3, Fin.sum_univ_five]

/-- Integer helper `allocPosInt`: `0, 1, 2` for nonzero branch/cell placement `(xb : Fin 2, yc : Fin 5)`. -/
private def allocPosInt (xb : Fin 2) (yc : Fin 5) (i : Fin 5) : ℤ :=
  (if brOf i = xb then 1 else 0) + (if i = yc then 1 else 0)

/-- Integer helper `allocOptInt`: `0, 1, 2` for optional branch/cell placement `(xb : Fin 3, yc : Fin 6)`. -/
private def allocOptInt (xb : Fin 3) (yc : Fin 6) (i : Fin 5) : ℤ :=
  (if xb.val = (brOf i).val + 1 then 1 else 0) + (if yc.val = i.val + 1 then 1 else 0)

private lemma allocCell_vVertPos_wVertPos (B : ℚ) (xb : Fin 2) (yc : Fin 5) (i : Fin 5) :
    allocCell (vVertPos B xb) (wVertPos B yc) i = B * (allocPosInt xb yc i : ℚ) := by
  unfold allocCell vVertPos wVertPos allocPosInt
  push_cast
  split_ifs <;> ring

private lemma allocCell_vVert_wVert (B : ℚ) (xb : Fin 3) (yc : Fin 6) (i : Fin 5) :
    allocCell (vVert B xb) (wVert B yc) i = B * (allocOptInt xb yc i : ℚ) := by
  unfold allocCell vVert wVert allocOptInt
  push_cast
  split_ifs <;> ring

/-- Push any `ValidAlloc B v w` to exact budget equality `v' 0 + v' 1 = B`, `∑ w' = B`
    with pointwise `allocCell v w i ≤ allocCell v' w' i`. -/
private lemma validAlloc_lift_eq {B : ℚ} {v : Fin 2 → ℚ} {w : Fin 5 → ℚ}
    (hv : ValidAlloc B v w) :
    ∃ (v' : Fin 2 → ℚ) (w' : Fin 5 → ℚ),
      (∀ b, 0 ≤ v' b) ∧ v' 0 + v' 1 = B ∧
      (∀ i, 0 ≤ w' i) ∧ (∑ i : Fin 5, w' i) = B ∧
      (∀ i, allocCell v w i ≤ allocCell v' w' i) := by
  let dv := B - (v 0 + v 1)
  let dw := B - ∑ i : Fin 5, w i
  have hdv : 0 ≤ dv := by dsimp only [dv]; linarith [hv.2.1]
  have hdw : 0 ≤ dw := by dsimp only [dw]; linarith [hv.2.2.2]
  let v' : Fin 2 → ℚ := fun b => if b = 0 then v 0 + dv else v b
  let w' : Fin 5 → ℚ := fun i => if i = 0 then w 0 + dw else w i
  refine ⟨v', w', ?_, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only [v']; split_ifs <;> linarith [hv.1 b, hv.1 0, hdv]
  · dsimp only [v', dv]; norm_num; ring
  · intro i; dsimp only [w']; split_ifs <;> linarith [hv.2.2.1 i, hv.2.2.1 0, hdw]
  · simp only [Fin.sum_univ_five, w', dw]; norm_num; ring
  · intro i
    unfold allocCell
    have hvle : v (brOf i) ≤ v' (brOf i) := by
      dsimp only [v']; split_ifs with h <;> [rw [h]; skip] <;> linarith
    have hwle : w i ≤ w' i := by
      dsimp only [w']; split_ifs with h <;> [rw [h]; skip] <;> linarith
    linarith

-- ============================================================================
-- Part 1: Mod-9 + Product-Independence Head Polytope Bounds (`Mod9HeadPolytopeProp`)
-- ============================================================================

private lemma mod9L35_le_one_third {s : Fin 5 → ℚ} {v₀ : Fin 2 → ℚ} {w₀ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s) (hv₀ : ValidAlloc (1 / 3) v₀ w₀) :
    mod9L35 s v₀ w₀ ≤ 1 / 3 := by
  have hm := mod9M3_pos hs
  -- Rewrite mod9L35 s v₀ w₀ <= 1/3 as numerator <= 0 (linear in s, v₀, w₀!)
  suffices hnum :
      (∑ i : Fin 5, s i * allocCell v₀ w₀ i) + (1 / 18) * (1 / 3) - (1 / 3) * mod9M3 s ≤ 0 by
    unfold mod9L35 mod9Q mod9A3
    have hrew : (∑ i : Fin 5, s i / mod9M3 s * allocCell v₀ w₀ i) + 1 / 18 / mod9M3 s * (1 / 3)
        = ((∑ i : Fin 5, s i * allocCell v₀ w₀ i) + 1 / 18 * (1 / 3)) / mod9M3 s := by
      rw [add_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => by ring)
      · ring
    rw [hrew, div_le_iff₀ hm]
    linarith
  have hconv_s : IsConvexQ (fun x : Fin 5 → ℚ =>
      (∑ i : Fin 5, x i * allocCell v₀ w₀ i) + (1 / 18) * (1 / 3) - (1 / 3) * mod9M3 x) := by
    refine isConvexQ_sub_affine ?_ ?_
    · refine isConvexQ_add ?_ (isConvexQ_const _)
      refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
      have := isConvexQ_mul_const_eval (allocCell v₀ w₀ i) i
      simpa [mul_comm] using this
    · intro x y t; unfold mod9M3; simp only [Fin.sum_univ_five]; ring
  refine convex_le_on_sSimplex hconv_s ?_ hs
  intro sk
  -- Now reduce v₀ and w₀ via convexity to vertices!
  have hconv_v : IsConvexQ (fun v : Fin 2 → ℚ =>
      (∑ i : Fin 5, sVert6 sk i * allocCell v w₀ i) + 1 / 18 * (1 / 3) - 1 / 3 * mod9M3 (sVert6 sk)) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) (fun _ _ _ => by ring)
    refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
    unfold allocCell
    intro x y t _ _; ring_nf; exact le_refl _
  refine convex_le_on_vSimplex (by norm_num) hconv_v ?_ hv₀.1 hv₀.2.1
  intro vk
  have hconv_w : IsConvexQ (fun w : Fin 5 → ℚ =>
      (∑ i : Fin 5, sVert6 sk i * allocCell (vVert (1 / 3) vk) w i)
        + 1 / 18 * (1 / 3) - 1 / 3 * mod9M3 (sVert6 sk)) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) (fun _ _ _ => by ring)
    refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
    unfold allocCell
    intro x y t _ _; ring_nf; exact le_refl _
  refine convex_le_on_wSimplex (by norm_num) hconv_w ?_ hv₀.2.2.1 hv₀.2.2.2
  intro wk
  -- Now at (sVert6 sk, vVert (1/3) vk, wVert (1/3) wk), reduce by sVert6 -> sVert3!
  have hm3 : 0 < mod9M3 (sVert6 sk) := mod9M3_pos (sVert6_valid sk)
  suffices hq : mod9L35 (sVert6 sk) (vVert (1 / 3) vk) (wVert (1 / 3) wk) ≤ 1 / 3 by
    unfold mod9L35 mod9Q mod9A3 at hq
    have hrew : (∑ i : Fin 5, sVert6 sk i / mod9M3 (sVert6 sk) * allocCell (vVert (1 / 3) vk) (wVert (1 / 3) wk) i)
          + 1 / 18 / mod9M3 (sVert6 sk) * (1 / 3)
        = ((∑ i : Fin 5, sVert6 sk i * allocCell (vVert (1 / 3) vk) (wVert (1 / 3) wk) i)
          + 1 / 18 * (1 / 3)) / mod9M3 (sVert6 sk) := by
      rw [add_div, Finset.sum_div]; congr 1
      · refine Finset.sum_congr rfl (fun i _ => by ring)
      · ring
    rw [hrew, div_le_iff₀ hm3] at hq
    linarith
  -- Permute sk to sv = sVert6To3 sk, wk' = perm(wk)
  let sv := sVert6To3 sk
  rcases sVert6_perm_wOpt sk (1 / 3) wk with ⟨wk', hwk'⟩
  have heq_L : mod9L35 (sVert6 sk) (vVert (1 / 3) vk) (wVert (1 / 3) wk)
      = mod9L35 (sVert3 sv) (vVert (1 / 3) vk) (wVert (1 / 3) wk') := by
    unfold mod9L35
    have hsum_eq :
        (∑ i : Fin 5, mod9Q (sVert6 sk) i * allocCell (vVert (1 / 3) vk) (wVert (1 / 3) wk) i)
        = ∑ i : Fin 5, mod9Q (sVert3 sv) (sVert6Perm sk i) *
            allocCell (vVert (1 / 3) vk) (wVert (1 / 3) wk') (sVert6Perm sk i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mod9Q_sVert6 sk i, allocCell_perm sk, hwk']
    rw [hsum_eq, sum_fin5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i * allocCell (vVert (1 / 3) vk) (wVert (1 / 3) wk') i),
        mod9A3_sVert6 sk]
  rw [heq_L]
  -- Now pure integer check on (sv : Fin 3, vk : Fin 3, wk' : Fin 6), scaled by 270!
  have hint :
      (∑ i : Fin 5, q90 sv i * allocOptInt vk wk' i) + a3_90 sv ≤ 90 := by
    have hchk : allFin 3 (fun a => allFin 3 (fun b => allFin 6 (fun c =>
        decide ((∑ i : Fin 5, q90 a i * allocOptInt b c i) + a3_90 a ≤ 90)))) = true := by
      decide
    exact of_decide_eq_true (allFin_true (allFin_true (allFin_true hchk sv) vk) wk')
  have hq_cast : (((∑ i : Fin 5, q90 sv i * allocOptInt vk wk' i) + a3_90 sv : ℤ) : ℚ) ≤ (90 : ℚ) := by
    exact_mod_cast hint
  unfold mod9L35
  simp_rw [mod9Q_sVert3 sv, allocCell_vVert_wVert, mod9A3_sVert3 sv]
  push_cast at hq_cast
  have hsum_rew : (∑ i : Fin 5, (q90 sv i : ℚ) / 90 * ((1 / 3 : ℚ) * (allocOptInt vk wk' i : ℚ)))
      = (∑ i : Fin 5, (q90 sv i : ℚ) * (allocOptInt vk wk' i : ℚ)) / 270 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum_rew]
  linarith

/-- Integer kernel check for `mod9Case2_3` at `s₁ = 1/5` (scaled by `1350`, bound `820`). -/
private def checkMod9_357_int (sv : Fin 3) (xb0 xb1 : Fin 2) (yc0 yc1 : Fin 5) : Bool :=
  let v12 : ℤ := ∑ i : Fin 5,
    q90 sv i * (15 - (3 - allocPosInt xb0 yc0 i) * (5 - allocPosInt xb1 yc1 i))
  decide (v12 + a3_90 sv * 8 + (90 + m3Tot90 sv) ≤ 820)

private lemma mod9Case2_3_s1_one_fifth_vert3 (sv : Fin 3) (xb0 xb1 : Fin 2) (yc0 yc1 : Fin 5) :
    mod9Case2_3 (sVert3 sv) (1 / 5)
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1)
      (wVertPos (1 / 3) yc0) (wVertPos (1 / 5) yc1) ≤ 82 / 135 := by
  have hchk : allFin 3 (fun a => allFin 2 (fun b0 => allFin 2 (fun b1 =>
      allFin 5 (fun c0 => allFin 5 (fun c1 => checkMod9_357_int a b0 b1 c0 c1))))) = true := by
    decide
  have htrue := of_decide_eq_true
    (allFin_true (allFin_true (allFin_true (allFin_true (allFin_true hchk sv) xb0) xb1) yc0) yc1)
  have hq : (((∑ i : Fin 5,
      q90 sv i * (15 - (3 - allocPosInt xb0 yc0 i) * (5 - allocPosInt xb1 yc1 i)))
      + a3_90 sv * 8 + (90 + m3Tot90 sv) : ℤ) : ℚ) ≤ (820 : ℚ) := by
    exact_mod_cast htrue
  push_cast at hq
  unfold mod9Case2_3
  simp_rw [mod9Q_sVert3 sv, allocCell_vVertPos_wVertPos, mod9A3_sVert3 sv, mod9M3Tot_sVert3 sv]
  have hsum_rew :
      (∑ i : Fin 5, (q90 sv i : ℚ) / 90 *
        (1 - (1 - 1 / 3 * (allocPosInt xb0 yc0 i : ℚ)) * (1 - 1 / 5 * (allocPosInt xb1 yc1 i : ℚ))))
      = (∑ i : Fin 5, (q90 sv i : ℚ) *
        (15 - (3 - (allocPosInt xb0 yc0 i : ℚ)) * (5 - (allocPosInt xb1 yc1 i : ℚ)))) / 1350 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum_rew]
  linarith

/-- Integer kernel check for `mod9TransvCase2_35` `v12 + a3` part at `σ = 1/5` (scaled by `1350`, bound `640`). -/
private def checkTransv35_int (sv : Fin 3) (xb0 xb1 : Fin 2) (yc0 yc1 : Fin 5) : Bool :=
  let v12 : ℤ := ∑ i : Fin 5,
    q90 sv i * (15 - (3 - allocPosInt xb0 yc0 i) * (5 - allocPosInt xb1 yc1 i))
  decide (v12 + a3_90 sv * 8 ≤ 640)

private lemma transv35_core_one_fifth_vert3 (sv : Fin 3) (xb0 xb1 : Fin 2) (yc0 yc1 : Fin 5) :
    (∑ i : Fin 5, mod9Q (sVert3 sv) i *
        (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
           * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i)))
      + mod9A3 (sVert3 sv) * (1 / 3 + 1 / 5) ≤ 64 / 135 := by
  have hchk : allFin 3 (fun a => allFin 2 (fun b0 => allFin 2 (fun b1 =>
      allFin 5 (fun c0 => allFin 5 (fun c1 => checkTransv35_int a b0 b1 c0 c1))))) = true := by
    decide
  have htrue := of_decide_eq_true
    (allFin_true (allFin_true (allFin_true (allFin_true (allFin_true hchk sv) xb0) xb1) yc0) yc1)
  have hq : (((∑ i : Fin 5,
      q90 sv i * (15 - (3 - allocPosInt xb0 yc0 i) * (5 - allocPosInt xb1 yc1 i)))
      + a3_90 sv * 8 : ℤ) : ℚ) ≤ (640 : ℚ) := by
    exact_mod_cast htrue
  push_cast at hq
  simp_rw [mod9Q_sVert3 sv, allocCell_vVertPos_wVertPos, mod9A3_sVert3 sv]
  have hsum_rew :
      (∑ i : Fin 5, (q90 sv i : ℚ) / 90 *
        (1 - (1 - 1 / 3 * (allocPosInt xb0 yc0 i : ℚ)) * (1 - 1 / 5 * (allocPosInt xb1 yc1 i : ℚ))))
      = (∑ i : Fin 5, (q90 sv i : ℚ) *
        (15 - (3 - (allocPosInt xb0 yc0 i : ℚ)) * (5 - (allocPosInt xb1 yc1 i : ℚ)))) / 1350 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum_rew]
  linarith

private lemma mod9_transv35_core_bound {σ : ℚ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 5)
    {s : Fin 5 → ℚ} {v₀ v₁ : Fin 2 → ℚ} {w₀ w₁ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s) (hv₀ : ValidAlloc (1 / 3) v₀ w₀) (hv₁ : ValidAlloc σ v₁ w₁) :
    (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i)))
      + mod9A3 s * (1 / 3 + σ) ≤ 1 / 3 + (19 / 27) * σ := by
  -- First lift v₀, w₀ to budget equality 1/3 and v₁, w₁ to budget equality σ
  rcases validAlloc_lift_eq hv₀ with ⟨v₀', w₀', hv₀'0, hv₀'s, hw₀'0, hw₀'s, hle₀⟩
  rcases validAlloc_lift_eq hv₁ with ⟨v₁', w₁', hv₁'0, hv₁'s, hw₁'0, hw₁'s, hle₁⟩
  have hmono :
      (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i)))
        ≤ ∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (mod9Q_nonneg hs i)
    have h0' : allocCell v₀' w₀' i ≤ 1 := by
      have := (allocCell_bounds ⟨hv₀'0, le_of_eq hv₀'s, hw₀'0, le_of_eq hw₀'s⟩ i).2; linarith
    have h1 : allocCell v₁ w₁ i ≤ 1 := by
      have := (allocCell_bounds hv₁ i).2; linarith
    have h1' : allocCell v₁' w₁' i ≤ 1 := by
      have := (allocCell_bounds ⟨hv₁'0, le_of_eq hv₁'s, hw₁'0, le_of_eq hw₁'s⟩ i).2; linarith
    have hle0i := hle₀ i
    have hle1i := hle₁ i
    nlinarith
  refine le_trans (add_le_add hmono (le_refl _)) ?_
  -- Clear denominator M₃ > 0: numerator is affine in s!
  have hm := mod9M3_pos hs
  suffices hnum :
      (∑ i : Fin 5, s i * (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i)))
        + (1 / 18) * (1 / 3 + σ) - (1 / 3 + (19 / 27) * σ) * mod9M3 s ≤ 0 by
    unfold mod9Q mod9A3
    have hrew :
        (∑ i : Fin 5, s i / mod9M3 s * (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i)))
          + 1 / 18 / mod9M3 s * (1 / 3 + σ)
        = ((∑ i : Fin 5, s i * (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i)))
          + 1 / 18 * (1 / 3 + σ)) / mod9M3 s := by
      rw [add_div, Finset.sum_div]; congr 1
      · refine Finset.sum_congr rfl (fun i _ => by ring)
      · ring
    rw [hrew, div_le_iff₀ hm]
    linarith
  -- Step 1: reduce s to sVert6 sk
  have hconv_s : IsConvexQ (fun x : Fin 5 → ℚ =>
      (∑ i : Fin 5, x i * (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i)))
        + 1 / 18 * (1 / 3 + σ) - (1 / 3 + 19 / 27 * σ) * mod9M3 x) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) ?_
    · refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
      simpa [mul_comm] using isConvexQ_mul_const_eval (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i)) i
    · intro x y t; unfold mod9M3; simp only [Fin.sum_univ_five]; ring
  refine convex_le_on_sSimplex hconv_s ?_ hs
  intro sk
  -- Step 2: reduce v₀', w₀', v₁', w₁' sequentially by coordinate-wise linearity (hence convexity)!
  have hconv_v0 : IsConvexQ (fun v : Fin 2 → ℚ =>
      (∑ i : Fin 5, sVert6 sk i * (1 - (1 - allocCell v w₀' i) * (1 - allocCell v₁' w₁' i)))
        + 1 / 18 * (1 / 3 + σ) - (1 / 3 + 19 / 27 * σ) * mod9M3 (sVert6 sk)) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) (fun _ _ _ => by ring)
    refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
    unfold allocCell; intro x y t _ _; ring_nf; exact le_refl _
  refine convex_le_on_vSimplex_eq (by norm_num) hconv_v0 ?_ hv₀'0 hv₀'s
  intro xb0
  have hconv_w0 : IsConvexQ (fun w : Fin 5 → ℚ =>
      (∑ i : Fin 5, sVert6 sk i * (1 - (1 - allocCell (vVertPos (1 / 3) xb0) w i) * (1 - allocCell v₁' w₁' i)))
        + 1 / 18 * (1 / 3 + σ) - (1 / 3 + 19 / 27 * σ) * mod9M3 (sVert6 sk)) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) (fun _ _ _ => by ring)
    refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
    unfold allocCell; intro x y t _ _; ring_nf; exact le_refl _
  refine convex_le_on_wSimplex_eq (by norm_num) hconv_w0 ?_ hw₀'0 hw₀'s
  intro yc0
  have hconv_v1 : IsConvexQ (fun v : Fin 2 → ℚ =>
      (∑ i : Fin 5, sVert6 sk i * (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i) * (1 - allocCell v w₁' i)))
        + 1 / 18 * (1 / 3 + σ) - (1 / 3 + 19 / 27 * σ) * mod9M3 (sVert6 sk)) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) (fun _ _ _ => by ring)
    refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
    unfold allocCell; intro x y t _ _; ring_nf; exact le_refl _
  refine convex_le_on_vSimplex_eq hσ0 hconv_v1 ?_ hv₁'0 hv₁'s
  intro xb1
  have hconv_w1 : IsConvexQ (fun w : Fin 5 → ℚ =>
      (∑ i : Fin 5, sVert6 sk i * (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
          * (1 - allocCell (vVertPos σ xb1) w i)))
        + 1 / 18 * (1 / 3 + σ) - (1 / 3 + 19 / 27 * σ) * mod9M3 (sVert6 sk)) := by
    refine isConvexQ_sub_affine (isConvexQ_add ?_ (isConvexQ_const _)) (fun _ _ _ => by ring)
    refine isConvexQ_sum Finset.univ _ (fun i _ => ?_)
    unfold allocCell; intro x y t _ _; ring_nf; exact le_refl _
  refine convex_le_on_wSimplex_eq hσ0 hconv_w1 ?_ hw₁'0 hw₁'s
  intro yc1
  -- Now permute sk to sv = sVert6To3 sk!
  have hm3 : 0 < mod9M3 (sVert6 sk) := mod9M3_pos (sVert6_valid sk)
  suffices hq :
      (∑ i : Fin 5, mod9Q (sVert6 sk) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1) i)))
        + mod9A3 (sVert6 sk) * (1 / 3 + σ) ≤ 1 / 3 + (19 / 27) * σ by
    unfold mod9Q mod9A3 at hq
    have hrew :
        (∑ i : Fin 5, sVert6 sk i / mod9M3 (sVert6 sk) *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1) i)))
          + 1 / 18 / mod9M3 (sVert6 sk) * (1 / 3 + σ)
        = ((∑ i : Fin 5, sVert6 sk i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1) i)))
          + 1 / 18 * (1 / 3 + σ)) / mod9M3 (sVert6 sk) := by
      rw [add_div, Finset.sum_div]; congr 1
      · refine Finset.sum_congr rfl (fun i _ => by ring)
      · ring
    rw [hrew, div_le_iff₀ hm3] at hq
    linarith
  let sv := sVert6To3 sk
  let yc0' := sVert6Perm sk yc0
  let yc1' := sVert6Perm sk yc1
  have hperm_eq :
      (∑ i : Fin 5, mod9Q (sVert6 sk) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1) i)))
        + mod9A3 (sVert6 sk) * (1 / 3 + σ)
      = (∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1') i)))
        + mod9A3 (sVert3 sv) * (1 / 3 + σ) := by
    have hsum : (∑ i : Fin 5, mod9Q (sVert6 sk) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1) i)))
        = ∑ i : Fin 5, mod9Q (sVert3 sv) (sVert6Perm sk i) *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') (sVert6Perm sk i))
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1') (sVert6Perm sk i))) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mod9Q_sVert6 sk i, allocCell_perm sk (vVertPos (1 / 3) xb0), sVert6_perm_wPos,
          allocCell_perm sk (vVertPos σ xb1), sVert6_perm_wPos]
    rw [hsum, sum_fin5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1') i))), mod9A3_sVert6 sk]
  rw [hperm_eq]
  -- Now affine in σ ∈ [0, 1/5]: check endpoints σ = 0 and σ = 1/5!
  have haff :
      (∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos σ xb1) (wVertPos σ yc1') i)))
        + mod9A3 (sVert3 sv) * (1 / 3 + σ)
      = ((∑ i : Fin 5, mod9Q (sVert3 sv) i * allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
          + mod9A3 (sVert3 sv) * (1 / 3))
        + ((∑ i : Fin 5, mod9Q (sVert3 sv) i *
              (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
              * (allocPosInt xb1 yc1' i : ℚ))
            + mod9A3 (sVert3 sv)) * σ := by
    simp_rw [allocCell_vVertPos_wVertPos σ xb1 yc1']
    have hsplit :
        (∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - σ * (allocPosInt xb1 yc1' i : ℚ))))
        = ∑ i : Fin 5,
            (mod9Q (sVert3 sv) i * allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i
              + mod9Q (sVert3 sv) i *
                (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
                * (allocPosInt xb1 yc1' i : ℚ) * σ) := by
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [haff]
  refine affine_le_on_Icc (by norm_num : (0 : ℚ) < 1 / 5) hσ0 hσ1 ?_ ?_
  · -- Endpoint σ = 0: reduces to mod9L35 <= 1/3!
    exact mod9L35_le_one_third (sVert3_valid sv) (validAlloc_vVertPos_wVertPos (by norm_num) xb0 yc0')
  · -- Endpoint σ = 1/5: exact integer check `transv35_core_one_fifth_vert3`!
    have h15 := transv35_core_one_fifth_vert3 sv xb0 xb1 yc0' yc1'
    have haff15 :
        (∑ i : Fin 5, mod9Q (sVert3 sv) i *
            (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
               * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)))
          + mod9A3 (sVert3 sv) * (1 / 3 + 1 / 5)
        = ((∑ i : Fin 5, mod9Q (sVert3 sv) i * allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
            + mod9A3 (sVert3 sv) * (1 / 3))
          + ((∑ i : Fin 5, mod9Q (sVert3 sv) i *
                (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
                * (allocPosInt xb1 yc1' i : ℚ))
              + mod9A3 (sVert3 sv)) * (1 / 5) := by
      simp_rw [allocCell_vVertPos_wVertPos (1 / 5 : ℚ) xb1 yc1']
      have hsplit :
          (∑ i : Fin 5, mod9Q (sVert3 sv) i *
            (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
               * (1 - (1 / 5 : ℚ) * (allocPosInt xb1 yc1' i : ℚ))))
          = ∑ i : Fin 5,
              (mod9Q (sVert3 sv) i * allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i
                + mod9Q (sVert3 sv) i *
                  (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
                  * (allocPosInt xb1 yc1' i : ℚ) * (1 / 5)) := by
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    linarith

private lemma mod9TransvCase2_35_bound {σ rem_non3 : ℚ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 5) (hrem : 0 ≤ rem_non3)
    {s : Fin 5 → ℚ} {v₀ v₁ : Fin 2 → ℚ} {w₀ w₁ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s) (hv₀ : ValidAlloc (1 / 3) v₀ w₀) (hv₁ : ValidAlloc σ v₁ w₁) :
    mod9TransvCase2_35 s σ rem_non3 v₀ v₁ w₀ w₁ ≤ 1 / 3 + (19 / 27) * σ + 2 * rem_non3 := by
  unfold mod9TransvCase2_35
  have h1 := mod9_transv35_core_bound hσ0 hσ1 hs hv₀ hv₁
  have h2 : rem_non3 * (1 + mod9M3Tot s) ≤ 2 * rem_non3 := by
    have hm := mod9M3Tot_le_one hs
    nlinarith
  linarith

private lemma mod9Case2_3_bound {s₁ : ℚ} (hs10 : 0 ≤ s₁) (hs11 : s₁ ≤ 1 / 5)
    {s : Fin 5 → ℚ} {v₀ v₁ : Fin 2 → ℚ} {w₀ w₁ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s) (hv₀ : ValidAlloc (1 / 3) v₀ w₀) (hv₁ : ValidAlloc s₁ v₁ w₁) :
    mod9Case2_3 s s₁ v₀ v₁ w₀ w₁ ≤ 1 / 3 + (37 / 27) * s₁ := by
  have h := mod9TransvCase2_35_bound hs10 hs11 (by linarith : 0 ≤ (1 / 3 : ℚ) * s₁) hs hv₀ hv₁
  unfold mod9TransvCase2_35 at h
  unfold mod9Case2_3
  linarith

/-- Monotonicity of `mod9Case2_4Raw` in each coordinate `α j i` for `0 ≤ s₂ ≤ 1/9`. -/
private lemma mod9Case2_4Raw_mono {s₂ : ℚ} (hs20 : 0 ≤ s₂) (hs21 : s₂ ≤ 1 / 9)
    {s : Fin 5 → ℚ} (hs : Mod9CellWeights s)
    {α β : Fin 3 → Fin 5 → ℚ}
    (hle : ∀ j i, 0 ≤ α j i ∧ α j i ≤ β j i)
    (hcap : ∀ i, β 0 i ≤ 2 / 3 ∧ β 1 i ≤ 2 / 5 ∧ β 2 i ≤ 2 * s₂) :
    mod9Case2_4Raw s s₂ α ≤ mod9Case2_4Raw s s₂ β := by
  -- Step coordinate by coordinate (j = 0, then 1, then 2)
  have hstep : ∀ (l : Fin 3) (γ δ : Fin 3 → Fin 5 → ℚ),
      (∀ j ≠ l, ∀ i, γ j i = δ j i) →
      (∀ i, γ l i ≤ δ l i) →
      (∀ i, 0 ≤ γ 0 i ∧ γ 0 i ≤ 2 / 3) →
      (∀ i, 0 ≤ γ 1 i ∧ γ 1 i ≤ 2 / 5) →
      (∀ i, 0 ≤ γ 2 i ∧ γ 2 i ≤ 2 * s₂) →
      mod9Case2_4Raw s s₂ γ ≤ mod9Case2_4Raw s s₂ δ := by
    intro l γ δ hsame hle_l h0 h1 h2
    -- Helper: max a b - max a' b' <= max (a - a') (b - b'), here if a' <= a and b' <= b,
    -- max a b - max a' b' <= (a - a') + (b - b') when a-a' >= 0, b-b' >= 0!
    -- Even better: for any q_i >= 0 and d_i = δ l i - γ l i >= 0:
    --   max(R_γ, B_γ) - max(R_δ, B_δ) <= ∑ i, q_i * d_i
    --   max5(q_i*(1-γ)) - max5(q_i*(1-δ)) <= ∑ i, q_i * d_i
    -- Therefore discOf(ps, l) drops by at most 3 * ps * ∑ i, q_i * d_i,
    -- while v12 increases by ∑ i, q_i * (∏_{j ≠ l} (1 - γ j i)) * d_i!
    have hdiff_disc : ∀ (ps : ℚ), 0 ≤ ps →
        ps * ((∑ i : Fin 5, mod9Q s i * (1 - γ l i))
          + max (mod9Q s 0 * (1 - γ l 0) + mod9Q s 1 * (1 - γ l 1) + mod9Q s 2 * (1 - γ l 2))
                (mod9Q s 3 * (1 - γ l 3) + mod9Q s 4 * (1 - γ l 4))
          + max5 (fun i => mod9Q s i * (1 - γ l i)))
        - ps * ((∑ i : Fin 5, mod9Q s i * (1 - δ l i))
          + max (mod9Q s 0 * (1 - δ l 0) + mod9Q s 1 * (1 - δ l 1) + mod9Q s 2 * (1 - δ l 2))
                (mod9Q s 3 * (1 - δ l 3) + mod9Q s 4 * (1 - δ l 4))
          + max5 (fun i => mod9Q s i * (1 - δ l i)))
        ≤ (3 * ps) * (∑ i : Fin 5, mod9Q s i * (δ l i - γ l i)) := by
      intro ps hps
      let D := ∑ i : Fin 5, mod9Q s i * (δ l i - γ l i)
      have hqi : ∀ i, 0 ≤ mod9Q s i * (δ l i - γ l i) :=
        fun i => mul_nonneg (mod9Q_nonneg hs i) (sub_nonneg.mpr (hle_l i))
      have h1_eq : (∑ i : Fin 5, mod9Q s i * (1 - γ l i)) - (∑ i : Fin 5, mod9Q s i * (1 - δ l i)) = D := by
        dsimp only [D]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have h2_le :
          max (mod9Q s 0 * (1 - γ l 0) + mod9Q s 1 * (1 - γ l 1) + mod9Q s 2 * (1 - γ l 2))
              (mod9Q s 3 * (1 - γ l 3) + mod9Q s 4 * (1 - γ l 4))
          ≤ max (mod9Q s 0 * (1 - δ l 0) + mod9Q s 1 * (1 - δ l 1) + mod9Q s 2 * (1 - δ l 2))
                (mod9Q s 3 * (1 - δ l 3) + mod9Q s 4 * (1 - δ l 4)) + D := by
        refine max_le ?_ ?_
        · have hR : (mod9Q s 0 * (1 - γ l 0) + mod9Q s 1 * (1 - γ l 1) + mod9Q s 2 * (1 - γ l 2))
              - (mod9Q s 0 * (1 - δ l 0) + mod9Q s 1 * (1 - δ l 1) + mod9Q s 2 * (1 - δ l 2)) ≤ D := by
            dsimp only [D]; simp only [Fin.sum_univ_five]
            have h3 := hqi 3; have h4 := hqi 4; linarith
          have hlm := le_max_left
            (mod9Q s 0 * (1 - δ l 0) + mod9Q s 1 * (1 - δ l 1) + mod9Q s 2 * (1 - δ l 2))
            (mod9Q s 3 * (1 - δ l 3) + mod9Q s 4 * (1 - δ l 4))
          linarith
        · have hB : (mod9Q s 3 * (1 - γ l 3) + mod9Q s 4 * (1 - γ l 4))
              - (mod9Q s 3 * (1 - δ l 3) + mod9Q s 4 * (1 - δ l 4)) ≤ D := by
            dsimp only [D]; simp only [Fin.sum_univ_five]
            have h0' := hqi 0; have h1' := hqi 1; have h2' := hqi 2; linarith
          have hrm := le_max_right
            (mod9Q s 0 * (1 - δ l 0) + mod9Q s 1 * (1 - δ l 1) + mod9Q s 2 * (1 - δ l 2))
            (mod9Q s 3 * (1 - δ l 3) + mod9Q s 4 * (1 - δ l 4))
          linarith
      have h3_le : max5 (fun i => mod9Q s i * (1 - γ l i))
          ≤ max5 (fun i => mod9Q s i * (1 - δ l i)) + D := by
        rw [max5_le_iff]
        intro i
        have hle_i : mod9Q s i * (δ l i - γ l i) ≤ D :=
          Finset.single_le_sum (fun j _ => hqi j) (Finset.mem_univ i)
        have hm_i := le_max5_of_mem (f := fun j => mod9Q s j * (1 - δ l j)) i
        linarith
      nlinarith
    fin_cases l
    · -- l = 0: ps = p12 = (1/5) * s₂, other factors (1 - γ 1 i)(1 - γ 2 i) >= (3/5)*(1 - 2*s₂) >= 3*(1/5)*s₂
      have hd := hdiff_disc ((1 / 5) * s₂) (by linarith)
      have hs1 : ∀ i, γ 1 i = δ 1 i := hsame 1 (by decide)
      have hs2 : ∀ i, γ 2 i = δ 2 i := hsame 2 (by decide)
      have hv12_diff :
          (∑ i : Fin 5, mod9Q s i * (1 - (1 - δ 0 i) * (1 - δ 1 i) * (1 - δ 2 i)))
          - (∑ i : Fin 5, mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - γ 2 i)))
          ≥ (3 * ((1 / 5) * s₂)) * (∑ i : Fin 5, mod9Q s i * (δ 0 i - γ 0 i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← hs1 i, ← hs2 i]
        have hfac : 3 * ((1 / 5) * s₂) ≤ (1 - γ 1 i) * (1 - γ 2 i) := by
          have := (h1 i).2; have := (h2 i).2; nlinarith
        have hnn : 0 ≤ mod9Q s i * (δ 0 i - γ 0 i) :=
          mul_nonneg (mod9Q_nonneg hs i) (sub_nonneg.mpr (hle_l i))
        have hid : mod9Q s i * (1 - (1 - δ 0 i) * (1 - γ 1 i) * (1 - γ 2 i))
            - mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - γ 2 i))
            = (1 - γ 1 i) * (1 - γ 2 i) * (mod9Q s i * (δ 0 i - γ 0 i)) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hfac hnn
      unfold mod9Case2_4Raw
      dsimp only
      change _ ≤ _
      have hd0 : ((1 / 5) * s₂) * ((∑ i : Fin 5, mod9Q s i * (1 - γ 0 i))
            + max (mod9Q s 0 * (1 - γ 0 0) + mod9Q s 1 * (1 - γ 0 1) + mod9Q s 2 * (1 - γ 0 2))
                  (mod9Q s 3 * (1 - γ 0 3) + mod9Q s 4 * (1 - γ 0 4))
            + max5 (fun i => mod9Q s i * (1 - γ 0 i)))
          - ((1 / 5) * s₂) * ((∑ i : Fin 5, mod9Q s i * (1 - δ 0 i))
            + max (mod9Q s 0 * (1 - δ 0 0) + mod9Q s 1 * (1 - δ 0 1) + mod9Q s 2 * (1 - δ 0 2))
                  (mod9Q s 3 * (1 - δ 0 3) + mod9Q s 4 * (1 - δ 0 4))
            + max5 (fun i => mod9Q s i * (1 - δ 0 i)))
          ≤ (3 * ((1 / 5) * s₂)) * (∑ i : Fin 5, mod9Q s i * (δ 0 i - γ 0 i)) := hd
      simp_rw [hs1, hs2] at hv12_diff ⊢
      linarith
    · -- l = 1: ps = p02 = (1/3) * s₂, other factors (1 - γ 0 i)(1 - γ 2 i) >= (1/3)*(1 - 2*s₂) >= 3*(1/3)*s₂
      have hd := hdiff_disc ((1 / 3) * s₂) (by linarith)
      have hs0 : ∀ i, γ 0 i = δ 0 i := hsame 0 (by decide)
      have hs2 : ∀ i, γ 2 i = δ 2 i := hsame 2 (by decide)
      have hv12_diff :
          (∑ i : Fin 5, mod9Q s i * (1 - (1 - δ 0 i) * (1 - δ 1 i) * (1 - δ 2 i)))
          - (∑ i : Fin 5, mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - γ 2 i)))
          ≥ (3 * ((1 / 3) * s₂)) * (∑ i : Fin 5, mod9Q s i * (δ 1 i - γ 1 i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← hs0 i, ← hs2 i]
        have hfac : 3 * ((1 / 3) * s₂) ≤ (1 - γ 0 i) * (1 - γ 2 i) := by
          have := (h0 i).2; have := (h2 i).2; nlinarith
        have hnn : 0 ≤ mod9Q s i * (δ 1 i - γ 1 i) :=
          mul_nonneg (mod9Q_nonneg hs i) (sub_nonneg.mpr (hle_l i))
        have hid : mod9Q s i * (1 - (1 - γ 0 i) * (1 - δ 1 i) * (1 - γ 2 i))
            - mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - γ 2 i))
            = (1 - γ 0 i) * (1 - γ 2 i) * (mod9Q s i * (δ 1 i - γ 1 i)) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hfac hnn
      unfold mod9Case2_4Raw
      dsimp only
      have hd1 : ((1 / 3) * s₂) * ((∑ i : Fin 5, mod9Q s i * (1 - γ 1 i))
            + max (mod9Q s 0 * (1 - γ 1 0) + mod9Q s 1 * (1 - γ 1 1) + mod9Q s 2 * (1 - γ 1 2))
                  (mod9Q s 3 * (1 - γ 1 3) + mod9Q s 4 * (1 - γ 1 4))
            + max5 (fun i => mod9Q s i * (1 - γ 1 i)))
          - ((1 / 3) * s₂) * ((∑ i : Fin 5, mod9Q s i * (1 - δ 1 i))
            + max (mod9Q s 0 * (1 - δ 1 0) + mod9Q s 1 * (1 - δ 1 1) + mod9Q s 2 * (1 - δ 1 2))
                  (mod9Q s 3 * (1 - δ 1 3) + mod9Q s 4 * (1 - δ 1 4))
            + max5 (fun i => mod9Q s i * (1 - δ 1 i)))
          ≤ (3 * ((1 / 3) * s₂)) * (∑ i : Fin 5, mod9Q s i * (δ 1 i - γ 1 i)) := hd
      simp_rw [hs0, hs2] at hv12_diff ⊢
      linarith
    · -- l = 2: ps = p01 = 1/15, other factors (1 - γ 0 i)(1 - γ 1 i) >= (1/3)*(3/5) = 1/5 = 3*(1/15)!
      have hd := hdiff_disc ((1 / 3) * (1 / 5)) (by norm_num)
      have hs0 : ∀ i, γ 0 i = δ 0 i := hsame 0 (by decide)
      have hs1 : ∀ i, γ 1 i = δ 1 i := hsame 1 (by decide)
      have hv12_diff :
          (∑ i : Fin 5, mod9Q s i * (1 - (1 - δ 0 i) * (1 - δ 1 i) * (1 - δ 2 i)))
          - (∑ i : Fin 5, mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - γ 2 i)))
          ≥ (3 * ((1 / 3) * (1 / 5))) * (∑ i : Fin 5, mod9Q s i * (δ 2 i - γ 2 i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← hs0 i, ← hs1 i]
        have hfac : 3 * ((1 / 3) * (1 / 5)) ≤ (1 - γ 0 i) * (1 - γ 1 i) := by
          have := (h0 i).2; have := (h1 i).2; nlinarith
        have hnn : 0 ≤ mod9Q s i * (δ 2 i - γ 2 i) :=
          mul_nonneg (mod9Q_nonneg hs i) (sub_nonneg.mpr (hle_l i))
        have hid : mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - δ 2 i))
            - mod9Q s i * (1 - (1 - γ 0 i) * (1 - γ 1 i) * (1 - γ 2 i))
            = (1 - γ 0 i) * (1 - γ 1 i) * (mod9Q s i * (δ 2 i - γ 2 i)) := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hfac hnn
      unfold mod9Case2_4Raw
      dsimp only
      have hd2 : ((1 / 3) * (1 / 5)) * ((∑ i : Fin 5, mod9Q s i * (1 - γ 2 i))
            + max (mod9Q s 0 * (1 - γ 2 0) + mod9Q s 1 * (1 - γ 2 1) + mod9Q s 2 * (1 - γ 2 2))
                  (mod9Q s 3 * (1 - γ 2 3) + mod9Q s 4 * (1 - γ 2 4))
            + max5 (fun i => mod9Q s i * (1 - γ 2 i)))
          - ((1 / 3) * (1 / 5)) * ((∑ i : Fin 5, mod9Q s i * (1 - δ 2 i))
            + max (mod9Q s 0 * (1 - δ 2 0) + mod9Q s 1 * (1 - δ 2 1) + mod9Q s 2 * (1 - δ 2 2))
                  (mod9Q s 3 * (1 - δ 2 3) + mod9Q s 4 * (1 - δ 2 4))
            + max5 (fun i => mod9Q s i * (1 - δ 2 i)))
          ≤ (3 * ((1 / 3) * (1 / 5))) * (∑ i : Fin 5, mod9Q s i * (δ 2 i - γ 2 i)) := hd
      simp_rw [hs0, hs1] at hv12_diff ⊢
      linarith
  let mid1 : Fin 3 → Fin 5 → ℚ := fun j i => if j = 0 then β 0 i else α j i
  let mid2 : Fin 3 → Fin 5 → ℚ := fun j i => if j = 2 then α 2 i else β j i
  have h01 : mod9Case2_4Raw s s₂ α ≤ mod9Case2_4Raw s s₂ mid1 := by
    refine hstep 0 α mid1 ?_ ?_ ?_ ?_ ?_
    · intro j hj i; dsimp only [mid1]; simp [hj]
    · intro i; dsimp only [mid1]; simp [(hle 0 i).2]
    · intro i; exact ⟨(hle 0 i).1, le_trans (hle 0 i).2 (hcap i).1⟩
    · intro i; exact ⟨(hle 1 i).1, le_trans (hle 1 i).2 (hcap i).2.1⟩
    · intro i; exact ⟨(hle 2 i).1, le_trans (hle 2 i).2 (hcap i).2.2⟩
  have h12 : mod9Case2_4Raw s s₂ mid1 ≤ mod9Case2_4Raw s s₂ mid2 := by
    refine hstep 1 mid1 mid2 ?_ ?_ ?_ ?_ ?_
    · intro j hj i; fin_cases j <;> simp [mid1, mid2] at hj ⊢
    · intro i; dsimp only [mid1, mid2]; simp [(hle 1 i).2]
    · intro i; dsimp only [mid1]; simp; exact ⟨le_trans (hle 0 i).1 (hle 0 i).2, (hcap i).1⟩
    · intro i; dsimp only [mid1]; simp; exact ⟨(hle 1 i).1, le_trans (hle 1 i).2 (hcap i).2.1⟩
    · intro i; dsimp only [mid1]; simp; exact ⟨(hle 2 i).1, le_trans (hle 2 i).2 (hcap i).2.2⟩
  have h23 : mod9Case2_4Raw s s₂ mid2 ≤ mod9Case2_4Raw s s₂ β := by
    refine hstep 2 mid2 β ?_ ?_ ?_ ?_ ?_
    · intro j hj i; dsimp only [mid2]; simp [hj]
    · intro i; dsimp only [mid2]; simp [(hle 2 i).2]
    · intro i; dsimp only [mid2]; simp; exact ⟨le_trans (hle 0 i).1 (hle 0 i).2, (hcap i).1⟩
    · intro i; dsimp only [mid2]; simp; exact ⟨le_trans (hle 1 i).1 (hle 1 i).2, (hcap i).2.1⟩
    · intro i; dsimp only [mid2]; simp; exact ⟨(hle 2 i).1, le_trans (hle 2 i).2 (hcap i).2.2⟩
  exact le_trans h01 (le_trans h12 h23)

/-- Integer kernel check for `mod9Case2_4` at `s₂ = 1/9` (scaled by `12150`, bound `9410`). -/
private def max5Int (f : Fin 5 → ℤ) : ℤ :=
  max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))

private lemma max5Int_cast (f : Fin 5 → ℤ) :
    (max5Int f : ℚ) = max5 (fun i => (f i : ℚ)) := by
  unfold max5Int max5
  push_cast
  rfl

private def checkMod9_35711_int (sv : Fin 3) (xb0 xb1 xb2 : Fin 2) (yc0 yc1 yc2 : Fin 5) : Bool :=
  let s0 (i : Fin 5) : ℤ := 3 - allocPosInt xb0 yc0 i
  let s1 (i : Fin 5) : ℤ := 5 - allocPosInt xb1 yc1 i
  let s2 (i : Fin 5) : ℤ := 9 - allocPosInt xb2 yc2 i
  let v12 : ℤ := ∑ i : Fin 5, q90 sv i * (135 - s0 i * s1 i * s2 i)
  let disc (g : Fin 5 → ℤ) : ℤ :=
    (∑ i : Fin 5, q90 sv i * g i)
    + max (q90 sv 0 * g 0 + q90 sv 1 * g 1 + q90 sv 2 * g 2)
          (q90 sv 3 * g 3 + q90 sv 4 * g 4)
    + max5Int (fun i => q90 sv i * g i)
  let base : ℤ := a3_90 sv * 104 + (90 + m3Tot90 sv)
  decide (v12 + disc s2 + disc s1 + disc s0 + base ≤ 9410)

private lemma mod9Case2_4_one_ninth_vert3 (sv : Fin 3)
    (xb0 xb1 xb2 : Fin 2) (yc0 yc1 yc2 : Fin 5) :
    mod9Case2_4 (sVert3 sv) (1 / 9)
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos (1 / 9) xb2)
      (wVertPos (1 / 3) yc0) (wVertPos (1 / 5) yc1) (wVertPos (1 / 9) yc2) ≤ 941 / 1215 := by
  have hchk : allFin 3 (fun a =>
      allFin 2 (fun b0 => allFin 2 (fun b1 => allFin 2 (fun b2 =>
      allFin 5 (fun c0 => allFin 5 (fun c1 => allFin 5 (fun c2 =>
        checkMod9_35711_int a b0 b1 b2 c0 c1 c2))))))) = true := by
    decide
  have htrue := of_decide_eq_true
    (allFin_true (allFin_true (allFin_true (allFin_true
      (allFin_true (allFin_true (allFin_true hchk sv) xb0) xb1) xb2) yc0) yc1) yc2)
  have hq : ((((∑ i : Fin 5, q90 sv i * (135 - (3 - allocPosInt xb0 yc0 i)
        * (5 - allocPosInt xb1 yc1 i) * (9 - allocPosInt xb2 yc2 i)))
      + ((∑ i : Fin 5, q90 sv i * (9 - allocPosInt xb2 yc2 i))
        + max (q90 sv 0 * (9 - allocPosInt xb2 yc2 0) + q90 sv 1 * (9 - allocPosInt xb2 yc2 1) + q90 sv 2 * (9 - allocPosInt xb2 yc2 2))
              (q90 sv 3 * (9 - allocPosInt xb2 yc2 3) + q90 sv 4 * (9 - allocPosInt xb2 yc2 4))
        + max5Int (fun i => q90 sv i * (9 - allocPosInt xb2 yc2 i)))
      + ((∑ i : Fin 5, q90 sv i * (5 - allocPosInt xb1 yc1 i))
        + max (q90 sv 0 * (5 - allocPosInt xb1 yc1 0) + q90 sv 1 * (5 - allocPosInt xb1 yc1 1) + q90 sv 2 * (5 - allocPosInt xb1 yc1 2))
              (q90 sv 3 * (5 - allocPosInt xb1 yc1 3) + q90 sv 4 * (5 - allocPosInt xb1 yc1 4))
        + max5Int (fun i => q90 sv i * (5 - allocPosInt xb1 yc1 i)))
      + ((∑ i : Fin 5, q90 sv i * (3 - allocPosInt xb0 yc0 i))
        + max (q90 sv 0 * (3 - allocPosInt xb0 yc0 0) + q90 sv 1 * (3 - allocPosInt xb0 yc0 1) + q90 sv 2 * (3 - allocPosInt xb0 yc0 2))
              (q90 sv 3 * (3 - allocPosInt xb0 yc0 3) + q90 sv 4 * (3 - allocPosInt xb0 yc0 4))
        + max5Int (fun i => q90 sv i * (3 - allocPosInt xb0 yc0 i)))
      + (a3_90 sv * 104 + (90 + m3Tot90 sv))) : ℤ) : ℚ) ≤ (9410 : ℚ) := by
    exact_mod_cast htrue
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_max,
    Int.cast_ofNat, max5Int_cast] at hq
  unfold mod9Case2_4 mod9Case2_4Raw
  dsimp only
  simp_rw [mod9Q_sVert3 sv, allocCell_vVertPos_wVertPos, mod9A3_sVert3 sv, mod9M3Tot_sVert3 sv]
  have hmax_c : ∀ (c : ℚ) (x y : ℚ), 0 ≤ c → max (x * c) (y * c) = max x y * c := by
    intro c x y hc; exact (max_mul_of_nonneg x y hc).symm
  have hv12_rew :
      (∑ i : Fin 5, (q90 sv i : ℚ) / 90 *
        (1 - (1 - 1 / 3 * (allocPosInt xb0 yc0 i : ℚ))
           * (1 - 1 / 5 * (allocPosInt xb1 yc1 i : ℚ))
           * (1 - 1 / 9 * (allocPosInt xb2 yc2 i : ℚ))))
      = (∑ i : Fin 5, (q90 sv i : ℚ) *
        (135 - (3 - (allocPosInt xb0 yc0 i : ℚ)) * (5 - (allocPosInt xb1 yc1 i : ℚ))
             * (9 - (allocPosInt xb2 yc2 i : ℚ)))) / 12150 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hdisc_rew : ∀ (B : ℚ) (D : ℕ) (ps : ℚ) (xb : Fin 2) (yc : Fin 5),
      B * (D : ℚ) = 1 → ps / (90 * (D : ℚ)) = 1 / 12150 → 0 < (D : ℚ) →
      ps * ((∑ i : Fin 5, (q90 sv i : ℚ) / 90 * (1 - B * (allocPosInt xb yc i : ℚ)))
        + max ((q90 sv 0 : ℚ) / 90 * (1 - B * (allocPosInt xb yc 0 : ℚ))
               + (q90 sv 1 : ℚ) / 90 * (1 - B * (allocPosInt xb yc 1 : ℚ))
               + (q90 sv 2 : ℚ) / 90 * (1 - B * (allocPosInt xb yc 2 : ℚ)))
              ((q90 sv 3 : ℚ) / 90 * (1 - B * (allocPosInt xb yc 3 : ℚ))
               + (q90 sv 4 : ℚ) / 90 * (1 - B * (allocPosInt xb yc 4 : ℚ)))
        + max5 (fun i => (q90 sv i : ℚ) / 90 * (1 - B * (allocPosInt xb yc i : ℚ))))
      = ((∑ i : Fin 5, (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ)))
        + max ((q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ))
               + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ))
               + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ)))
              ((q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ))
               + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ)))
        + max5 (fun i => (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ)))) / 12150 := by
    intro B D ps xb yc hBD hps hDpos
    have hterm : ∀ i : Fin 5, (q90 sv i : ℚ) / 90 * (1 - B * (allocPosInt xb yc i : ℚ))
        = (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ)) / (90 * (D : ℚ)) := by
      intro i
      have hB : B = 1 / (D : ℚ) := by
        field_simp [ne_of_gt hDpos]; linarith
      rw [hB]; field_simp [ne_of_gt hDpos]
    simp_rw [hterm]
    have hs1 : (∑ i : Fin 5, (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ)) / (90 * (D : ℚ)))
        = (∑ i : Fin 5, (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ))) / (90 * (D : ℚ)) :=
      (Finset.sum_div _ _ _).symm
    have hm1 : max ((q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ)) / (90 * (D : ℚ))
          + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ)) / (90 * (D : ℚ))
          + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ)) / (90 * (D : ℚ)))
        ((q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ)) / (90 * (D : ℚ))
          + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ)) / (90 * (D : ℚ)))
        = max ((q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ))
            + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ))
            + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ)))
          ((q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ))
            + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ))) / (90 * (D : ℚ)) := by
      have ha : (q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ)) / (90 * (D : ℚ))
          + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ)) / (90 * (D : ℚ))
          + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ)) / (90 * (D : ℚ))
          = ((q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ))
            + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ))
            + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ))) * (90 * (D : ℚ))⁻¹ := by ring
      have hb : (q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ)) / (90 * (D : ℚ))
          + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ)) / (90 * (D : ℚ))
          = ((q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ))
            + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ))) * (90 * (D : ℚ))⁻¹ := by ring
      rw [ha, hb, hmax_c _ _ _ (inv_nonneg.mpr (by positivity)), ← div_eq_mul_inv]
    have hm2 : max5 (fun i => (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ)) / (90 * (D : ℚ)))
        = max5 (fun i => (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ))) / (90 * (D : ℚ)) :=
      max5_div_const_pos (by positivity)
    rw [hs1, hm1, hm2]
    calc ps * ((∑ i : Fin 5, (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ))) / (90 * (D : ℚ))
            + max ((q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ))
                + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ))
                + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ)))
              ((q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ))
                + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ))) / (90 * (D : ℚ))
            + max5 (fun i => (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ))) / (90 * (D : ℚ)))
        = ((∑ i : Fin 5, (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ)))
            + max ((q90 sv 0 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 0 : ℚ))
                + (q90 sv 1 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 1 : ℚ))
                + (q90 sv 2 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 2 : ℚ)))
              ((q90 sv 3 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 3 : ℚ))
                + (q90 sv 4 : ℚ) * ((D : ℚ) - (allocPosInt xb yc 4 : ℚ)))
            + max5 (fun i => (q90 sv i : ℚ) * ((D : ℚ) - (allocPosInt xb yc i : ℚ))))
          * (ps / (90 * (D : ℚ))) := by ring
      _ = _ := by rw [hps]; ring
  rw [hv12_rew,
      hdisc_rew (1 / 9) 9 ((1 / 3) * (1 / 5)) xb2 yc2 (by norm_num) (by norm_num) (by norm_num),
      hdisc_rew (1 / 5) 5 ((1 / 3) * (1 / 9)) xb1 yc1 (by norm_num) (by norm_num) (by norm_num),
      hdisc_rew (1 / 3) 3 ((1 / 5) * (1 / 9)) xb0 yc0 (by norm_num) (by norm_num) (by norm_num)]
  push_cast at hq ⊢
  linarith

private lemma mod9Case2_4_bound {s₂ : ℚ} (hs20 : 0 ≤ s₂) (hs21 : s₂ ≤ 1 / 9)
    {s : Fin 5 → ℚ} {v₀ v₁ v₂ : Fin 2 → ℚ} {w₀ w₁ w₂ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s)
    (hv₀ : ValidAlloc (1 / 3) v₀ w₀) (hv₁ : ValidAlloc (1 / 5) v₁ w₁) (hv₂ : ValidAlloc s₂ v₂ w₂) :
    mod9Case2_4 s s₂ v₀ v₁ v₂ w₀ w₁ w₂ ≤ 82 / 135 + (203 / 135) * s₂ := by
  -- Step 1: Use monotonicity to lift all 3 allocations to exact budget equality!
  rcases validAlloc_lift_eq hv₀ with ⟨v₀', w₀', hv₀'0, hv₀'s, hw₀'0, hw₀'s, hle₀⟩
  rcases validAlloc_lift_eq hv₁ with ⟨v₁', w₁', hv₁'0, hv₁'s, hw₁'0, hw₁'s, hle₁⟩
  rcases validAlloc_lift_eq hv₂ with ⟨v₂', w₂', hv₂'0, hv₂'s, hw₂'0, hw₂'s, hle₂⟩
  have hmono : mod9Case2_4 s s₂ v₀ v₁ v₂ w₀ w₁ w₂ ≤ mod9Case2_4 s s₂ v₀' v₁' v₂' w₀' w₁' w₂' := by
    unfold mod9Case2_4
    refine mod9Case2_4Raw_mono hs20 hs21 hs ?_ ?_
    · intro j i
      fin_cases j
      · exact ⟨(allocCell_bounds hv₀ i).1, hle₀ i⟩
      · exact ⟨(allocCell_bounds hv₁ i).1, hle₁ i⟩
      · exact ⟨(allocCell_bounds hv₂ i).1, hle₂ i⟩
    · intro i
      refine ⟨?_, ?_, ?_⟩
      · have := (allocCell_bounds ⟨hv₀'0, le_of_eq hv₀'s, hw₀'0, le_of_eq hw₀'s⟩ i).2; linarith
      · have := (allocCell_bounds ⟨hv₁'0, le_of_eq hv₁'s, hw₁'0, le_of_eq hw₁'s⟩ i).2; linarith
      · have := (allocCell_bounds ⟨hv₂'0, le_of_eq hv₂'s, hw₂'0, le_of_eq hw₂'s⟩ i).2; linarith
  refine le_trans hmono ?_
  -- Step 2: Rewrite M₃ * (mod9Case2_4 - bound) <= 0 — convex in s, and coordinate-wise convex in each v_j, w_j!
  let K := 82 / 135 + (203 / 135) * s₂
  let p01 : ℚ := (1 / 3) * (1 / 5)
  let p02 : ℚ := (1 / 3) * s₂
  let p12 : ℚ := (1 / 5) * s₂
  let trip : ℚ := (1 / 3) * (1 / 5) * s₂
  let numF (x : Fin 5 → ℚ) (u₀ u₁ u₂ : Fin 5 → ℚ) : ℚ :=
    (∑ i : Fin 5, x i * (1 - (1 - u₀ i) * (1 - u₁ i) * (1 - u₂ i)))
    + p01 * ((∑ i : Fin 5, x i * (1 - u₂ i))
        + max (x 0 * (1 - u₂ 0) + x 1 * (1 - u₂ 1) + x 2 * (1 - u₂ 2))
              (x 3 * (1 - u₂ 3) + x 4 * (1 - u₂ 4))
        + max5 (fun i => x i * (1 - u₂ i)))
    + p02 * ((∑ i : Fin 5, x i * (1 - u₁ i))
        + max (x 0 * (1 - u₁ 0) + x 1 * (1 - u₁ 1) + x 2 * (1 - u₁ 2))
              (x 3 * (1 - u₁ 3) + x 4 * (1 - u₁ 4))
        + max5 (fun i => x i * (1 - u₁ i)))
    + p12 * ((∑ i : Fin 5, x i * (1 - u₀ i))
        + max (x 0 * (1 - u₀ 0) + x 1 * (1 - u₀ 1) + x 2 * (1 - u₀ 2))
              (x 3 * (1 - u₀ 3) + x 4 * (1 - u₀ 4))
        + max5 (fun i => x i * (1 - u₀ i)))
    + (1 / 18) * (1 / 3 + 1 / 5 + s₂ + p01 + p02 + p12)
    + trip * (mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18)
    - K * mod9M3 x
  have hnum_iff : ∀ (x : Fin 5 → ℚ) (hx : Mod9CellWeights x)
      (a0 a1 a2 : Fin 2 → ℚ) (b0 b1 b2 : Fin 5 → ℚ),
      mod9Case2_4 x s₂ a0 a1 a2 b0 b1 b2 ≤ K ↔
      numF x (allocCell a0 b0) (allocCell a1 b1) (allocCell a2 b2) ≤ 0 := by
    intro x hx a0 a1 a2 b0 b1 b2
    have hmp := mod9M3_pos hx
    have hM : mod9Case2_4 x s₂ a0 a1 a2 b0 b1 b2 * mod9M3 x
        = numF x (allocCell a0 b0) (allocCell a1 b1) (allocCell a2 b2) + K * mod9M3 x := by
      unfold mod9Case2_4 mod9Case2_4Raw numF mod9M3Tot mod9Q mod9A3
      dsimp only
      have hdiv_max : ∀ (f : Fin 5 → ℚ),
          max (f 0 / mod9M3 x + f 1 / mod9M3 x + f 2 / mod9M3 x)
              (f 3 / mod9M3 x + f 4 / mod9M3 x)
          = max (f 0 + f 1 + f 2) (f 3 + f 4) / mod9M3 x := by
        intro f
        have h1 : f 0 / mod9M3 x + f 1 / mod9M3 x + f 2 / mod9M3 x = (f 0 + f 1 + f 2) * (mod9M3 x)⁻¹ := by ring
        have h2 : f 3 / mod9M3 x + f 4 / mod9M3 x = (f 3 + f 4) * (mod9M3 x)⁻¹ := by ring
        rw [h1, h2, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hmp)), ← div_eq_mul_inv]
      have hdisc_m : ∀ (f : Fin 5 → ℚ),
          ((∑ i : Fin 5, x i / mod9M3 x * f i)
            + max (x 0 / mod9M3 x * f 0 + x 1 / mod9M3 x * f 1 + x 2 / mod9M3 x * f 2)
                  (x 3 / mod9M3 x * f 3 + x 4 / mod9M3 x * f 4)
            + max5 (fun i => x i / mod9M3 x * f i)) * mod9M3 x
          = (∑ i : Fin 5, x i * f i)
            + max (x 0 * f 0 + x 1 * f 1 + x 2 * f 2) (x 3 * f 3 + x 4 * f 4)
            + max5 (fun i => x i * f i) := by
        intro f
        have hfa : ∀ i, x i / mod9M3 x * f i = (x i * f i) / mod9M3 x := fun i => by ring
        simp_rw [hfa]
        rw [← Finset.sum_div, hdiv_max (fun i => x i * f i), max5_div_const_pos hmp]
        field_simp [ne_of_gt hmp]
      have htot_m : (1 + (max (x 0 / mod9M3 x + x 1 / mod9M3 x + x 2 / mod9M3 x)
            (x 3 / mod9M3 x + x 4 / mod9M3 x)
          + max5 (fun i => x i / mod9M3 x) + 1 / 18 / mod9M3 x)) * mod9M3 x
          = mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18 := by
        rw [hdiv_max x, max5_div_const_pos hmp]
        field_simp [ne_of_gt hmp]
        ring
      have hv12_m : (∑ i : Fin 5, x i / mod9M3 x *
          (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i))) * mod9M3 x
          = ∑ i : Fin 5, x i *
            (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => by field_simp [ne_of_gt hmp])
      calc (_ + _ + _ + _ + _) * mod9M3 x
          = (∑ i : Fin 5, x i / mod9M3 x *
              (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i))) * mod9M3 x
            + p01 * (((∑ i : Fin 5, x i / mod9M3 x * (1 - allocCell a2 b2 i))
              + max (x 0 / mod9M3 x * (1 - allocCell a2 b2 0) + x 1 / mod9M3 x * (1 - allocCell a2 b2 1) + x 2 / mod9M3 x * (1 - allocCell a2 b2 2))
                    (x 3 / mod9M3 x * (1 - allocCell a2 b2 3) + x 4 / mod9M3 x * (1 - allocCell a2 b2 4))
              + max5 (fun i => x i / mod9M3 x * (1 - allocCell a2 b2 i))) * mod9M3 x)
            + p02 * (((∑ i : Fin 5, x i / mod9M3 x * (1 - allocCell a1 b1 i))
              + max (x 0 / mod9M3 x * (1 - allocCell a1 b1 0) + x 1 / mod9M3 x * (1 - allocCell a1 b1 1) + x 2 / mod9M3 x * (1 - allocCell a1 b1 2))
                    (x 3 / mod9M3 x * (1 - allocCell a1 b1 3) + x 4 / mod9M3 x * (1 - allocCell a1 b1 4))
              + max5 (fun i => x i / mod9M3 x * (1 - allocCell a1 b1 i))) * mod9M3 x)
            + p12 * (((∑ i : Fin 5, x i / mod9M3 x * (1 - allocCell a0 b0 i))
              + max (x 0 / mod9M3 x * (1 - allocCell a0 b0 0) + x 1 / mod9M3 x * (1 - allocCell a0 b0 1) + x 2 / mod9M3 x * (1 - allocCell a0 b0 2))
                    (x 3 / mod9M3 x * (1 - allocCell a0 b0 3) + x 4 / mod9M3 x * (1 - allocCell a0 b0 4))
              + max5 (fun i => x i / mod9M3 x * (1 - allocCell a0 b0 i))) * mod9M3 x)
            + (1 / 18 / mod9M3 x * (1 / 3 + 1 / 5 + s₂) + 1 / 18 / mod9M3 x * (p01 + p02 + p12)) * mod9M3 x
            + trip * ((1 + (max (x 0 / mod9M3 x + x 1 / mod9M3 x + x 2 / mod9M3 x)
                  (x 3 / mod9M3 x + x 4 / mod9M3 x)
                + max5 (fun i => x i / mod9M3 x) + 1 / 18 / mod9M3 x)) * mod9M3 x) := by ring
        _ = _ := by
            rw [hv12_m, hdisc_m, hdisc_m, hdisc_m, htot_m]
            field_simp [ne_of_gt hmp]
            ring
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hmp)
      linarith
    · intro h
      have h1 : mod9Case2_4 x s₂ a0 a1 a2 b0 b1 b2 * mod9M3 x ≤ K * mod9M3 x := by linarith
      exact le_of_mul_le_mul_right h1 hmp
  rw [hnum_iff s hs]
  -- Reduce s to sVert6 sk
  have hconv_s : IsConvexQ (fun x : Fin 5 → ℚ =>
      numF x (allocCell v₀' w₀') (allocCell v₁' w₁') (allocCell v₂' w₂')) := by
    dsimp only [numF]
    have hdisc_conv : ∀ (ps : ℚ) (u : Fin 5 → ℚ), 0 ≤ ps →
        IsConvexQ (fun x : Fin 5 → ℚ =>
          ps * ((∑ i : Fin 5, x i * (1 - u i))
            + max (x 0 * (1 - u 0) + x 1 * (1 - u 1) + x 2 * (1 - u 2))
                  (x 3 * (1 - u 3) + x 4 * (1 - u 4))
            + max5 (fun i => x i * (1 - u i)))) := by
      intro ps u hps
      refine isConvexQ_mul_nonneg hps (isConvexQ_add (isConvexQ_add ?_ ?_) ?_)
      · exact isConvexQ_sum Finset.univ _ (fun i _ => by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u i) i)
      · refine isConvexQ_max ?_ ?_
        · exact isConvexQ_add (isConvexQ_add
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u 0) (0 : Fin 5))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u 1) (1 : Fin 5)))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u 2) (2 : Fin 5))
        · exact isConvexQ_add
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u 3) (3 : Fin 5))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u 4) (4 : Fin 5))
      · exact isConvexQ_max5 (fun i => by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - u i) i)
    refine isConvexQ_sub_affine ?_ (fun x y t => by unfold mod9M3; simp only [Fin.sum_univ_five]; ring)
    refine isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ ?_) ?_) ?_)
      (isConvexQ_const _)) ?_
    · exact isConvexQ_sum Finset.univ _ (fun i _ => by
        simpa [mul_comm] using isConvexQ_mul_const_eval
          (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i) * (1 - allocCell v₂' w₂' i)) i)
    · exact hdisc_conv p01 _ (by norm_num [p01])
    · exact hdisc_conv p02 _ (by dsimp only [p02]; linarith)
    · exact hdisc_conv p12 _ (by dsimp only [p12]; linarith)
    · refine isConvexQ_mul_nonneg (by dsimp only [trip]; linarith) ?_
      refine isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ ?_) (isConvexQ_max5 (fun i => isConvexQ_eval i)))
        (isConvexQ_const _)
      · exact isConvexQ_sum Finset.univ _ (fun i _ => isConvexQ_eval i)
      · exact isConvexQ_max
          (isConvexQ_add (isConvexQ_add (isConvexQ_eval 0) (isConvexQ_eval 1)) (isConvexQ_eval 2))
          (isConvexQ_add (isConvexQ_eval 3) (isConvexQ_eval 4))
  refine convex_le_on_sSimplex hconv_s ?_ hs
  intro sk
  -- Helper: convexity of numF in a single allocation variable (v or w) when the other two are fixed
  have hdisc_conv_v : ∀ (x : Fin 5 → ℚ) (ps : ℚ) (w : Fin 5 → ℚ), 0 ≤ ps →
      IsConvexQ (fun v : Fin 2 → ℚ =>
        ps * ((∑ i : Fin 5, x i * (1 - allocCell v w i))
          + max (x 0 * (1 - allocCell v w 0) + x 1 * (1 - allocCell v w 1) + x 2 * (1 - allocCell v w 2))
                (x 3 * (1 - allocCell v w 3) + x 4 * (1 - allocCell v w 4))
          + max5 (fun i => x i * (1 - allocCell v w i)))) := by
    intro x ps w hps
    refine isConvexQ_mul_nonneg hps (isConvexQ_add (isConvexQ_add ?_ ?_) ?_)
    · exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
    · exact isConvexQ_max
        (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
        (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
    · exact isConvexQ_max5 (fun i => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  have hdisc_conv_w : ∀ (x : Fin 5 → ℚ) (ps : ℚ) (v : Fin 2 → ℚ), 0 ≤ ps →
      IsConvexQ (fun w : Fin 5 → ℚ =>
        ps * ((∑ i : Fin 5, x i * (1 - allocCell v w i))
          + max (x 0 * (1 - allocCell v w 0) + x 1 * (1 - allocCell v w 1) + x 2 * (1 - allocCell v w 2))
                (x 3 * (1 - allocCell v w 3) + x 4 * (1 - allocCell v w 4))
          + max5 (fun i => x i * (1 - allocCell v w i)))) := by
    intro x ps v hps
    refine isConvexQ_mul_nonneg hps (isConvexQ_add (isConvexQ_add ?_ ?_) ?_)
    · exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
    · exact isConvexQ_max
        (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
        (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
    · exact isConvexQ_max5 (fun i => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  -- Reduce v₀', w₀', v₁', w₁', v₂', w₂' to vertices!
  have hconv_v0 : IsConvexQ (fun v : Fin 2 → ℚ =>
      numF (sVert6 sk) (allocCell v w₀') (allocCell v₁' w₁') (allocCell v₂' w₂')) := by
    dsimp only [numF]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ (isConvexQ_const _))
        (isConvexQ_const _)) (hdisc_conv_v _ p12 _ (by dsimp only [p12]; linarith)))
        (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
    exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  refine convex_le_on_vSimplex_eq (by norm_num) hconv_v0 ?_ hv₀'0 hv₀'s
  intro xb0
  have hconv_w0 : IsConvexQ (fun w : Fin 5 → ℚ =>
      numF (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) w) (allocCell v₁' w₁') (allocCell v₂' w₂')) := by
    dsimp only [numF]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ (isConvexQ_const _))
        (isConvexQ_const _)) (hdisc_conv_w _ p12 _ (by dsimp only [p12]; linarith)))
        (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
    exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  refine convex_le_on_wSimplex_eq (by norm_num) hconv_w0 ?_ hw₀'0 hw₀'s
  intro yc0
  have hconv_v1 : IsConvexQ (fun v : Fin 2 → ℚ =>
      numF (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell v w₁') (allocCell v₂' w₂')) := by
    dsimp only [numF]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ (isConvexQ_const _))
        (hdisc_conv_v _ p02 _ (by dsimp only [p02]; linarith))) (isConvexQ_const _))
        (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
    exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  refine convex_le_on_vSimplex_eq (by norm_num) hconv_v1 ?_ hv₁'0 hv₁'s
  intro xb1
  have hconv_w1 : IsConvexQ (fun w : Fin 5 → ℚ =>
      numF (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell (vVertPos (1 / 5) xb1) w) (allocCell v₂' w₂')) := by
    dsimp only [numF]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ (isConvexQ_const _))
        (hdisc_conv_w _ p02 _ (by dsimp only [p02]; linarith))) (isConvexQ_const _))
        (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
    exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  refine convex_le_on_wSimplex_eq (by norm_num) hconv_w1 ?_ hw₁'0 hw₁'s
  intro yc1
  have hconv_v2 : IsConvexQ (fun v : Fin 2 → ℚ =>
      numF (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1)) (allocCell v w₂')) := by
    dsimp only [numF]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_
        (hdisc_conv_v _ p01 _ (by norm_num [p01]))) (isConvexQ_const _)) (isConvexQ_const _))
        (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
    exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  refine convex_le_on_vSimplex_eq hs20 hconv_v2 ?_ hv₂'0 hv₂'s
  intro xb2
  have hconv_w2 : IsConvexQ (fun w : Fin 5 → ℚ =>
      numF (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1))
        (allocCell (vVertPos s₂ xb2) w)) := by
    dsimp only [numF]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_
        (hdisc_conv_w _ p01 _ (by norm_num [p01]))) (isConvexQ_const _)) (isConvexQ_const _))
        (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
    exact isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
  refine convex_le_on_wSimplex_eq hs20 hconv_w2 ?_ hw₂'0 hw₂'s
  intro yc2
  -- Switch back to mod9Case2_4 <= K at vertex (sVert6 sk, ...), permute to sVert3 sv!
  rw [← hnum_iff (sVert6 sk) (sVert6_valid sk)]
  let sv := sVert6To3 sk
  let yc0' := sVert6Perm sk yc0
  let yc1' := sVert6Perm sk yc1
  let yc2' := sVert6Perm sk yc2
  have hperm_eq :
      mod9Case2_4 (sVert6 sk) s₂
        (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos s₂ xb2)
        (wVertPos (1 / 3) yc0) (wVertPos (1 / 5) yc1) (wVertPos s₂ yc2)
      = mod9Case2_4 (sVert3 sv) s₂
        (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos s₂ xb2)
        (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos s₂ yc2') := by
    have ha0 : ∀ i, allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i
        = allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') (sVert6Perm sk i) := fun i => by
      rw [allocCell_perm sk, sVert6_perm_wPos]
    have ha1 : ∀ i, allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i
        = allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') (sVert6Perm sk i) := fun i => by
      rw [allocCell_perm sk, sVert6_perm_wPos]
    have ha2 : ∀ i, allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2) i
        = allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2') (sVert6Perm sk i) := fun i => by
      rw [allocCell_perm sk, sVert6_perm_wPos]
    have hdisc_p : ∀ (f g : Fin 5 → ℚ), (∀ i, f i = g (sVert6Perm sk i)) →
        ((∑ i : Fin 5, f i) + max (f 0 + f 1 + f 2) (f 3 + f 4) + max5 f)
        = (∑ i : Fin 5, g i) + max (g 0 + g 1 + g 2) (g 3 + g 4) + max5 g := by
      intro f g hfg
      have hfn : f = fun i => g (sVert6Perm sk i) := funext hfg
      rw [hfn, sum_fin5_perm (sVert6Perm sk) g, (branch_sum_perm sk g).1,
          (branch_sum_perm sk g).2, max5_perm (sVert6Perm sk) g]
    unfold mod9Case2_4 mod9Case2_4Raw
    dsimp only
    have hv12_p :
        (∑ i : Fin 5, mod9Q (sVert6 sk) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i)
             * (1 - allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2) i)))
        = ∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2') i)) := by
      rw [← sum_fin5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2') i)))]
      refine Finset.sum_congr rfl (fun i _ => by rw [mod9Q_sVert6 sk i, ha0 i, ha1 i, ha2 i])
    have hd2 := hdisc_p
      (fun i => mod9Q (sVert6 sk) i * (1 - allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2) i))
      (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos s₂ xb2) (wVertPos s₂ yc2') i))
      (fun i => by rw [mod9Q_sVert6 sk i, ha2 i])
    have hd1 := hdisc_p
      (fun i => mod9Q (sVert6 sk) i * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i))
      (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i))
      (fun i => by rw [mod9Q_sVert6 sk i, ha1 i])
    have hd0 := hdisc_p
      (fun i => mod9Q (sVert6 sk) i * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i))
      (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i))
      (fun i => by rw [mod9Q_sVert6 sk i, ha0 i])
    rw [hv12_p, mod9A3_sVert6 sk, mod9M3Tot_sVert6 sk, hd2, hd1, hd0]
  rw [hperm_eq]
  -- Now mod9Case2_4 (sVert3 sv) t ... is CONVEX in t ∈ [0, 1/9] (every term is affine or max of affine in t!)
  have hconv_t : IsConvexQ (fun (t : Unit → ℚ) =>
      mod9Case2_4 (sVert3 sv) (t ())
        (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos (t ()) xb2)
        (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos (t ()) yc2')
      - (82 / 135 + (203 / 135) * (t ()))) := by
    intro t₁ t₂ lam hlam0 hlam1
    have hrew_t : ∀ r : ℚ,
        mod9Case2_4 (sVert3 sv) r
          (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos r xb2)
          (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos r yc2')
        = (∑ i : Fin 5, mod9Q (sVert3 sv) i *
              (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
                 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
                 * (1 - r * (allocPosInt xb2 yc2' i : ℚ))))
          + ((1 / 3) * (1 / 5)) * ((∑ i : Fin 5, mod9Q (sVert3 sv) i * (1 - r * (allocPosInt xb2 yc2' i : ℚ)))
              + max (mod9Q (sVert3 sv) 0 * (1 - r * (allocPosInt xb2 yc2' 0 : ℚ))
                     + mod9Q (sVert3 sv) 1 * (1 - r * (allocPosInt xb2 yc2' 1 : ℚ))
                     + mod9Q (sVert3 sv) 2 * (1 - r * (allocPosInt xb2 yc2' 2 : ℚ)))
                    (mod9Q (sVert3 sv) 3 * (1 - r * (allocPosInt xb2 yc2' 3 : ℚ))
                     + mod9Q (sVert3 sv) 4 * (1 - r * (allocPosInt xb2 yc2' 4 : ℚ)))
              + max5 (fun i => mod9Q (sVert3 sv) i * (1 - r * (allocPosInt xb2 yc2' i : ℚ))))
          + ((1 / 3) * r) * ((∑ i : Fin 5, mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i))
              + max (mod9Q (sVert3 sv) 0 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') 0)
                     + mod9Q (sVert3 sv) 1 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') 1)
                     + mod9Q (sVert3 sv) 2 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') 2))
                    (mod9Q (sVert3 sv) 3 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') 3)
                     + mod9Q (sVert3 sv) 4 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') 4))
              + max5 (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)))
          + ((1 / 5) * r) * ((∑ i : Fin 5, mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i))
              + max (mod9Q (sVert3 sv) 0 * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') 0)
                     + mod9Q (sVert3 sv) 1 * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') 1)
                     + mod9Q (sVert3 sv) 2 * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') 2))
                    (mod9Q (sVert3 sv) 3 * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') 3)
                     + mod9Q (sVert3 sv) 4 * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') 4))
              + max5 (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)))
          + (mod9A3 (sVert3 sv) * (1 / 3 + 1 / 5 + r)
              + mod9A3 (sVert3 sv) * ((1 / 3) * (1 / 5) + (1 / 3) * r + (1 / 5) * r)
              + ((1 / 3) * (1 / 5) * r) * (1 + mod9M3Tot (sVert3 sv))) := by
      intro r
      unfold mod9Case2_4 mod9Case2_4Raw
      dsimp only
      simp_rw [allocCell_vVertPos_wVertPos r xb2 yc2']
    have haux : IsConvexQ (fun (t : Unit → ℚ) =>
        ((1 / 3) * (1 / 5)) *
          (max (mod9Q (sVert3 sv) 0 * (1 - t () * (allocPosInt xb2 yc2' 0 : ℚ))
                + mod9Q (sVert3 sv) 1 * (1 - t () * (allocPosInt xb2 yc2' 1 : ℚ))
                + mod9Q (sVert3 sv) 2 * (1 - t () * (allocPosInt xb2 yc2' 2 : ℚ)))
               (mod9Q (sVert3 sv) 3 * (1 - t () * (allocPosInt xb2 yc2' 3 : ℚ))
                + mod9Q (sVert3 sv) 4 * (1 - t () * (allocPosInt xb2 yc2' 4 : ℚ)))
           + max5 (fun i => mod9Q (sVert3 sv) i * (1 - t () * (allocPosInt xb2 yc2' i : ℚ))))) := by
      refine isConvexQ_mul_nonneg (by norm_num) (isConvexQ_add ?_ ?_)
      · exact isConvexQ_max (by intro a b u _ _; ring_nf; exact le_refl _)
          (by intro a b u _ _; ring_nf; exact le_refl _)
      · exact isConvexQ_max5 (fun i => by intro a b u _ _; ring_nf; exact le_refl _)
    have hm := haux t₁ t₂ lam hlam0 hlam1
    dsimp only at hm ⊢
    rw [hrew_t ((1 - lam) * t₁ () + lam * t₂ ()), hrew_t (t₁ ()), hrew_t (t₂ ())]
    simp only [Fin.sum_univ_five] at *
    linarith
  have h0 : mod9Case2_4 (sVert3 sv) 0
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos 0 xb2)
      (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos 0 yc2') ≤ 82 / 135 := by
    have heq0 : mod9Case2_4 (sVert3 sv) 0
        (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos 0 xb2)
        (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos 0 yc2')
        = mod9Case2_3 (sVert3 sv) (1 / 5)
          (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1)
          (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') := by
      unfold mod9Case2_4 mod9Case2_4Raw mod9Case2_3 mod9M3Tot
      dsimp only
      simp_rw [allocCell_vVertPos_wVertPos (0 : ℚ) xb2 yc2']
      have hqsum : ∑ i : Fin 5, mod9Q (sVert3 sv) i = 1 := sum_mod9Q_sVert3 sv
      simp only [zero_mul, sub_zero, mul_one, mul_zero, add_zero, zero_mul]
      rw [hqsum]
      ring
    rw [heq0]
    exact mod9Case2_3_s1_one_fifth_vert3 sv xb0 xb1 yc0' yc1'
  have h9 := mod9Case2_4_one_ninth_vert3 sv xb0 xb1 xb2 yc0' yc1' yc2'
  have hstep := hconv_t (fun _ => 0) (fun _ => 1 / 9) (9 * s₂) (by linarith) (by linarith)
  have hlin : (1 - 9 * s₂) * 0 + 9 * s₂ * (1 / 9) = s₂ := by ring
  have hfun : (fun _ : Unit => (1 - 9 * s₂) * (0 : ℚ) + 9 * s₂ * (1 / 9)) = (fun _ => s₂) := by
    ext _; exact hlin
  rw [hfun] at hstep
  dsimp only [K] at *
  have h0' : mod9Case2_4 (sVert3 sv) 0
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos 0 xb2)
      (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos 0 yc2')
      - (82 / 135 + 203 / 135 * 0) ≤ 0 := by linarith
  have h9' : mod9Case2_4 (sVert3 sv) (1 / 9)
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos (1 / 9) xb2)
      (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos (1 / 9) yc2')
      - (82 / 135 + 203 / 135 * (1 / 9)) ≤ 0 := by linarith
  have hcomb : (1 - 9 * s₂) * (mod9Case2_4 (sVert3 sv) 0
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos 0 xb2)
      (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos 0 yc2')
      - (82 / 135 + 203 / 135 * 0))
    + 9 * s₂ * (mod9Case2_4 (sVert3 sv) (1 / 9)
      (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1) (vVertPos (1 / 9) xb2)
      (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1') (wVertPos (1 / 9) yc2')
      - (82 / 135 + 203 / 135 * (1 / 9))) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0')
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) h9')
  linarith

/-- Integer kernel check for `mod9TransvCase2_357` core at `σ = 1/10` (scaled by `13500`, bound `8990`). -/
private def checkTransv357_int (sv : Fin 3) (xb0 xb1 xb2 : Fin 2) (yc0 yc1 yc2 : Fin 5) : Bool :=
  let v12 : ℤ := ∑ i : Fin 5,
    q90 sv i * (150 - (3 - allocPosInt xb0 yc0 i) * (5 - allocPosInt xb1 yc1 i)
                    * (10 - allocPosInt xb2 yc2 i))
  decide (v12 + a3_90 sv * 95 + 10 * (90 + m3Tot90 sv) ≤ 8990)

private lemma transv357_core_one_tenth_vert3 (sv : Fin 3)
    (xb0 xb1 xb2 : Fin 2) (yc0 yc1 yc2 : Fin 5) :
    (∑ i : Fin 5, mod9Q (sVert3 sv) i *
        (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
           * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i)
           * (1 - allocCell (vVertPos (1 / 10) xb2) (wVertPos (1 / 10) yc2) i)))
      + mod9A3 (sVert3 sv) * (1 / 3 + 1 / 5 + 1 / 10)
      + (1 / 15) * (1 + mod9M3Tot (sVert3 sv)) ≤ 899 / 1350 := by
  have hchk : allFin 3 (fun a =>
      allFin 2 (fun b0 => allFin 2 (fun b1 => allFin 2 (fun b2 =>
      allFin 5 (fun c0 => allFin 5 (fun c1 => allFin 5 (fun c2 =>
        checkTransv357_int a b0 b1 b2 c0 c1 c2))))))) = true := by
    decide
  have htrue := of_decide_eq_true
    (allFin_true (allFin_true (allFin_true (allFin_true
      (allFin_true (allFin_true (allFin_true hchk sv) xb0) xb1) xb2) yc0) yc1) yc2)
  have hq : (((∑ i : Fin 5,
      q90 sv i * (150 - (3 - allocPosInt xb0 yc0 i) * (5 - allocPosInt xb1 yc1 i)
                      * (10 - allocPosInt xb2 yc2 i)))
      + a3_90 sv * 95 + 10 * (90 + m3Tot90 sv) : ℤ) : ℚ) ≤ (8990 : ℚ) := by
    exact_mod_cast htrue
  push_cast at hq
  simp_rw [mod9Q_sVert3 sv, allocCell_vVertPos_wVertPos, mod9A3_sVert3 sv, mod9M3Tot_sVert3 sv]
  have hsum_rew :
      (∑ i : Fin 5, (q90 sv i : ℚ) / 90 *
        (1 - (1 - 1 / 3 * (allocPosInt xb0 yc0 i : ℚ))
           * (1 - 1 / 5 * (allocPosInt xb1 yc1 i : ℚ))
           * (1 - 1 / 10 * (allocPosInt xb2 yc2 i : ℚ))))
      = (∑ i : Fin 5, (q90 sv i : ℚ) *
        (150 - (3 - (allocPosInt xb0 yc0 i : ℚ)) * (5 - (allocPosInt xb1 yc1 i : ℚ))
             * (10 - (allocPosInt xb2 yc2 i : ℚ)))) / 13500 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum_rew]
  linarith

private lemma mod9TransvCase2_357_bound {σ rem_non3_T : ℚ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1 / 10) (hrem : 0 ≤ rem_non3_T)
    {s : Fin 5 → ℚ} {v₀ v₁ v₂ : Fin 2 → ℚ} {w₀ w₁ w₂ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s)
    (hv₀ : ValidAlloc (1 / 3) v₀ w₀) (hv₁ : ValidAlloc (1 / 5) v₁ w₁) (hv₂ : ValidAlloc σ v₂ w₂) :
    mod9TransvCase2_357 s σ rem_non3_T v₀ v₁ v₂ w₀ w₁ w₂
      ≤ 82 / 135 + (79 / 135) * σ + 2 * rem_non3_T := by
  have hrem_le : rem_non3_T * (1 + mod9M3Tot s) ≤ 2 * rem_non3_T := by
    have := mod9M3Tot_le_one hs; nlinarith
  unfold mod9TransvCase2_357
  suffices hcore :
      (∑ i : Fin 5, mod9Q s i *
        (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
      + mod9A3 s * (1 / 3 + 1 / 5 + σ)
      + (1 / 15) * (1 + mod9M3Tot s) ≤ 82 / 135 + (79 / 135) * σ by
    linarith
  rcases validAlloc_lift_eq hv₀ with ⟨v₀', w₀', hv₀'0, hv₀'s, hw₀'0, hw₀'s, hle₀⟩
  rcases validAlloc_lift_eq hv₁ with ⟨v₁', w₁', hv₁'0, hv₁'s, hw₁'0, hw₁'s, hle₁⟩
  rcases validAlloc_lift_eq hv₂ with ⟨v₂', w₂', hv₂'0, hv₂'s, hw₂'0, hw₂'s, hle₂⟩
  have hmono :
      (∑ i : Fin 5, mod9Q s i *
        (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
      ≤ ∑ i : Fin 5, mod9Q s i *
        (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i) * (1 - allocCell v₂' w₂' i)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (mod9Q_nonneg hs i)
    have ha0 : 0 ≤ 1 - allocCell v₀' w₀' i := by
      have := (allocCell_bounds ⟨hv₀'0, le_of_eq hv₀'s, hw₀'0, le_of_eq hw₀'s⟩ i).2; linarith
    have ha1 : 0 ≤ 1 - allocCell v₁' w₁' i := by
      have := (allocCell_bounds ⟨hv₁'0, le_of_eq hv₁'s, hw₁'0, le_of_eq hw₁'s⟩ i).2; linarith
    have ha2 : 0 ≤ 1 - allocCell v₂' w₂' i := by
      have := (allocCell_bounds ⟨hv₂'0, le_of_eq hv₂'s, hw₂'0, le_of_eq hw₂'s⟩ i).2; linarith
    have hb0 : 1 - allocCell v₀' w₀' i ≤ 1 - allocCell v₀ w₀ i := by linarith [hle₀ i]
    have hb1 : 1 - allocCell v₁' w₁' i ≤ 1 - allocCell v₁ w₁ i := by linarith [hle₁ i]
    have hb2 : 1 - allocCell v₂' w₂' i ≤ 1 - allocCell v₂ w₂ i := by linarith [hle₂ i]
    have hprod : (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i) * (1 - allocCell v₂' w₂' i)
        ≤ (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i) :=
      mul_le_mul (mul_le_mul hb0 hb1 ha1 (by linarith)) hb2 ha2 (mul_nonneg (by linarith) (by linarith))
    linarith
  refine le_trans (add_le_add (add_le_add hmono (le_refl _)) (le_refl _)) ?_
  let K := 82 / 135 + (79 / 135) * σ
  let numT (x : Fin 5 → ℚ) (u₀ u₁ u₂ : Fin 5 → ℚ) : ℚ :=
    (∑ i : Fin 5, x i * (1 - (1 - u₀ i) * (1 - u₁ i) * (1 - u₂ i)))
    + (1 / 18) * (1 / 3 + 1 / 5 + σ)
    + (1 / 15) * (mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18)
    - K * mod9M3 x
  have hnum_iff : ∀ (x : Fin 5 → ℚ) (hx : Mod9CellWeights x)
      (a0 a1 a2 : Fin 2 → ℚ) (b0 b1 b2 : Fin 5 → ℚ),
      ((∑ i : Fin 5, mod9Q x i *
        (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i)))
      + mod9A3 x * (1 / 3 + 1 / 5 + σ)
      + (1 / 15) * (1 + mod9M3Tot x) ≤ K)
      ↔ numT x (allocCell a0 b0) (allocCell a1 b1) (allocCell a2 b2) ≤ 0 := by
    intro x hx a0 a1 a2 b0 b1 b2
    have hmp := mod9M3_pos hx
    have hM : ((∑ i : Fin 5, mod9Q x i *
          (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i)))
        + mod9A3 x * (1 / 3 + 1 / 5 + σ)
        + (1 / 15) * (1 + mod9M3Tot x)) * mod9M3 x
        = numT x (allocCell a0 b0) (allocCell a1 b1) (allocCell a2 b2) + K * mod9M3 x := by
      unfold numT mod9M3Tot mod9Q mod9A3
      have hdiv_max :
          max (x 0 / mod9M3 x + x 1 / mod9M3 x + x 2 / mod9M3 x)
              (x 3 / mod9M3 x + x 4 / mod9M3 x)
          = max (x 0 + x 1 + x 2) (x 3 + x 4) / mod9M3 x := by
        have h1 : x 0 / mod9M3 x + x 1 / mod9M3 x + x 2 / mod9M3 x = (x 0 + x 1 + x 2) * (mod9M3 x)⁻¹ := by ring
        have h2 : x 3 / mod9M3 x + x 4 / mod9M3 x = (x 3 + x 4) * (mod9M3 x)⁻¹ := by ring
        rw [h1, h2, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hmp)), ← div_eq_mul_inv]
      have hv12_m : (∑ i : Fin 5, x i / mod9M3 x *
          (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i))) * mod9M3 x
          = ∑ i : Fin 5, x i *
            (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i) * (1 - allocCell a2 b2 i)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by field_simp [ne_of_gt hmp])
      rw [add_mul, add_mul, hv12_m, hdiv_max, max5_div_const_pos hmp]
      field_simp [ne_of_gt hmp]
      ring
    constructor
    · intro h; have := mul_le_mul_of_nonneg_right h (le_of_lt hmp); linarith
    · intro h; exact le_of_mul_le_mul_right (by linarith) hmp
  rw [hnum_iff s hs]
  have hconv_s : IsConvexQ (fun x : Fin 5 → ℚ =>
      numT x (allocCell v₀' w₀') (allocCell v₁' w₁') (allocCell v₂' w₂')) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add ?_ (isConvexQ_const _)) ?_)
      (fun x y t => by unfold mod9M3; simp only [Fin.sum_univ_five]; ring)
    · exact isConvexQ_sum Finset.univ _ (fun i _ => by
        simpa [mul_comm] using isConvexQ_mul_const_eval
          (1 - (1 - allocCell v₀' w₀' i) * (1 - allocCell v₁' w₁' i) * (1 - allocCell v₂' w₂' i)) i)
    · refine isConvexQ_mul_nonneg (by norm_num) ?_
      refine isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ ?_) (isConvexQ_max5 (fun i => isConvexQ_eval i)))
        (isConvexQ_const _)
      · exact isConvexQ_sum Finset.univ _ (fun i _ => isConvexQ_eval i)
      · exact isConvexQ_max
          (isConvexQ_add (isConvexQ_add (isConvexQ_eval 0) (isConvexQ_eval 1)) (isConvexQ_eval 2))
          (isConvexQ_add (isConvexQ_eval 3) (isConvexQ_eval 4))
  refine convex_le_on_sSimplex hconv_s ?_ hs
  intro sk
  -- Linear in each of v₀', w₀', v₁', w₁', v₂', w₂'!
  have hcv0 : IsConvexQ (fun v : Fin 2 → ℚ =>
      numT (sVert6 sk) (allocCell v w₀') (allocCell v₁' w₁') (allocCell v₂' w₂')) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add
      (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
      (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
  refine convex_le_on_vSimplex_eq (by norm_num) hcv0 ?_ hv₀'0 hv₀'s
  intro xb0
  have hcw0 : IsConvexQ (fun w : Fin 5 → ℚ =>
      numT (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) w) (allocCell v₁' w₁') (allocCell v₂' w₂')) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add
      (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
      (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
  refine convex_le_on_wSimplex_eq (by norm_num) hcw0 ?_ hw₀'0 hw₀'s
  intro yc0
  have hcv1 : IsConvexQ (fun v : Fin 2 → ℚ =>
      numT (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0)) (allocCell v w₁') (allocCell v₂' w₂')) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add
      (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
      (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
  refine convex_le_on_vSimplex_eq (by norm_num) hcv1 ?_ hv₁'0 hv₁'s
  intro xb1
  have hcw1 : IsConvexQ (fun w : Fin 5 → ℚ =>
      numT (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell (vVertPos (1 / 5) xb1) w) (allocCell v₂' w₂')) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add
      (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
      (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
  refine convex_le_on_wSimplex_eq (by norm_num) hcw1 ?_ hw₁'0 hw₁'s
  intro yc1
  have hcv2 : IsConvexQ (fun v : Fin 2 → ℚ =>
      numT (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1)) (allocCell v w₂')) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add
      (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
      (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
  refine convex_le_on_vSimplex_eq hσ0 hcv2 ?_ hv₂'0 hv₂'s
  intro xb2
  have hcw2 : IsConvexQ (fun w : Fin 5 → ℚ =>
      numT (sVert6 sk) (allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0))
        (allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1)) (allocCell (vVertPos σ xb2) w)) := by
    dsimp only [numT]
    refine isConvexQ_sub_affine (isConvexQ_add (isConvexQ_add
      (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
      (isConvexQ_const _)) (isConvexQ_const _)) (fun _ _ _ => by ring)
  refine convex_le_on_wSimplex_eq hσ0 hcw2 ?_ hw₂'0 hw₂'s
  intro yc2
  rw [← hnum_iff (sVert6 sk) (sVert6_valid sk)]
  let sv := sVert6To3 sk
  let yc0' := sVert6Perm sk yc0
  let yc1' := sVert6Perm sk yc1
  let yc2' := sVert6Perm sk yc2
  have hperm_eq :
      ((∑ i : Fin 5, mod9Q (sVert6 sk) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i)
             * (1 - allocCell (vVertPos σ xb2) (wVertPos σ yc2) i)))
        + mod9A3 (sVert6 sk) * (1 / 3 + 1 / 5 + σ)
        + (1 / 15) * (1 + mod9M3Tot (sVert6 sk)))
      = ((∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - allocCell (vVertPos σ xb2) (wVertPos σ yc2') i)))
        + mod9A3 (sVert3 sv) * (1 / 3 + 1 / 5 + σ)
        + (1 / 15) * (1 + mod9M3Tot (sVert3 sv))) := by
    have hsum :
        (∑ i : Fin 5, mod9Q (sVert6 sk) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0) i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1) i)
             * (1 - allocCell (vVertPos σ xb2) (wVertPos σ yc2) i)))
        = ∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - allocCell (vVertPos σ xb2) (wVertPos σ yc2') i)) := by
      rw [← sum_fin5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - allocCell (vVertPos σ xb2) (wVertPos σ yc2') i)))]
      refine Finset.sum_congr rfl (fun i _ => by
        rw [mod9Q_sVert6 sk i, allocCell_perm sk (vVertPos (1 / 3) xb0), sVert6_perm_wPos,
            allocCell_perm sk (vVertPos (1 / 5) xb1), sVert6_perm_wPos,
            allocCell_perm sk (vVertPos σ xb2), sVert6_perm_wPos])
    rw [hsum, mod9A3_sVert6 sk, mod9M3Tot_sVert6 sk]
  rw [hperm_eq]
  -- Affine in σ ∈ [0, 1/10]!
  have haff : ∀ r : ℚ,
      ((∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - allocCell (vVertPos r xb2) (wVertPos r yc2') i)))
        + mod9A3 (sVert3 sv) * (1 / 3 + 1 / 5 + r)
        + (1 / 15) * (1 + mod9M3Tot (sVert3 sv)))
      = mod9Case2_3 (sVert3 sv) (1 / 5)
          (vVertPos (1 / 3) xb0) (vVertPos (1 / 5) xb1)
          (wVertPos (1 / 3) yc0') (wVertPos (1 / 5) yc1')
        + ((∑ i : Fin 5, mod9Q (sVert3 sv) i *
              (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
              * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
              * (allocPosInt xb2 yc2' i : ℚ))
            + mod9A3 (sVert3 sv)) * r := by
    intro r
    unfold mod9Case2_3
    simp_rw [allocCell_vVertPos_wVertPos r xb2 yc2']
    have hsplit :
        (∑ i : Fin 5, mod9Q (sVert3 sv) i *
          (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
             * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
             * (1 - r * (allocPosInt xb2 yc2' i : ℚ))))
        = ∑ i : Fin 5,
            (mod9Q (sVert3 sv) i *
              (1 - (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
                 * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i))
             + mod9Q (sVert3 sv) i *
                (1 - allocCell (vVertPos (1 / 3) xb0) (wVertPos (1 / 3) yc0') i)
                * (1 - allocCell (vVertPos (1 / 5) xb1) (wVertPos (1 / 5) yc1') i)
                * (allocPosInt xb2 yc2' i : ℚ) * r) := by
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [haff σ]
  refine affine_le_on_Icc (by norm_num : (0 : ℚ) < 1 / 10) hσ0 hσ1 ?_ ?_
  · exact mod9Case2_3_s1_one_fifth_vert3 sv xb0 xb1 yc0' yc1'
  · have h10 := transv357_core_one_tenth_vert3 sv xb0 xb1 xb2 yc0' yc1' yc2'
    rw [haff (1 / 10)] at h10
    linarith

private lemma weierstrass_prod_ge {ι : Type} [Fintype ι] (a : ι → ℚ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    1 - ∑ j : ι, a j ≤ ∏ j : ι, (1 - a j) := by
  classical
  suffices h : ∀ s : Finset ι, 1 - ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 - a j) from h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hnn : 0 ≤ ∑ k ∈ s, a k := Finset.sum_nonneg (fun k _ => (ha k).1)
    have haj0 := (ha j).1
    have haj1 := (ha j).2
    have hprod_le : (1 - a j) * (1 - ∑ k ∈ s, a k) ≤ (1 - a j) * ∏ k ∈ s, (1 - a k) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    nlinarith

private lemma exp_prod_bounds {ι : Type} [Fintype ι] (x : ι → ℝ) (σ : ℝ)
    (hx : ∀ j, 0 ≤ x j) (hsum : (∑ j : ι, x j) ≤ σ) :
    (∏ j : ι, (1 + x j)) - 1 ≤ Real.exp σ - 1
    ∧ (∏ j : ι, (1 + x j)) - 1 - (∑ j : ι, x j) ≤ Real.exp σ - 1 - σ := by
  have hprod : ∏ j : ι, (1 + x j) ≤ Real.exp (∑ j : ι, x j) := by
    rw [Real.exp_sum]
    have hstep : ∀ s : Finset ι, ∏ j ∈ s, (1 + x j) ≤ ∏ j ∈ s, Real.exp (x j) := by
      classical
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (by linarith [Real.add_one_le_exp (x a)]) ih
          (Finset.prod_nonneg (fun j _ => by linarith [hx j]))
          (le_of_lt (Real.exp_pos _))
    exact hstep Finset.univ
  have hexp_mono : Real.exp (∑ j : ι, x j) ≤ Real.exp σ := Real.exp_le_exp.mpr hsum
  refine ⟨by linarith, ?_⟩
  -- Need exp(S) - S <= exp(σ) - σ for 0 <= S <= σ:
  -- Note exp(σ) - exp(S) = exp(S) * (exp(σ - S) - 1) >= 1 * (σ - S) = σ - S!
  have hS_nn : 0 ≤ ∑ j : ι, x j := Finset.sum_nonneg (fun j _ => hx j)
  have hexpS_ge1 : 1 ≤ Real.exp (∑ j : ι, x j) := Real.one_le_exp hS_nn
  have hdiff_ge : σ - (∑ j : ι, x j) ≤ Real.exp (σ - ∑ j : ι, x j) - 1 := by
    linarith [Real.add_one_le_exp (σ - ∑ j : ι, x j)]
  have hprod_exp : Real.exp (∑ j : ι, x j) * (Real.exp (σ - ∑ j : ι, x j) - 1)
      = Real.exp σ - Real.exp (∑ j : ι, x j) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  have hstep : σ - ∑ j : ι, x j ≤ Real.exp σ - Real.exp (∑ j : ι, x j) := by
    rw [← hprod_exp]
    have hnn : 0 ≤ σ - ∑ j : ι, x j := by linarith
    nlinarith
  linarith

private theorem mod9_head_polytope_proof : Mod9HeadPolytopeProp := by
  refine ⟨?_, ?_, ?_, by norm_num, weierstrass_prod_ge, exp_prod_bounds, ?_, ?_⟩
  · intro s₁ hs10 hs11
    refine ⟨by linarith, by linarith, ?_⟩
    intro s v₀ v₁ w₀ w₁ hs hv₀ hv₁
    exact mod9Case2_3_bound hs10 hs11 hs hv₀ hv₁
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · intro s₂ hs20 hs21
    dsimp only
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · intro s α β hs hle hcap
      exact mod9Case2_4Raw_mono hs20 hs21 hs hle hcap
    · intro s v₀ v₁ v₂ w₀ w₁ w₂ hs hv₀ hv₁ hv₂
      exact mod9Case2_4_bound hs20 hs21 hs hv₀ hv₁ hv₂
  · intro σ rem hσ0 hσ1 hrem
    refine ⟨by linarith, by linarith, ?_⟩
    intro s v₀ v₁ w₀ w₁ hs hv₀ hv₁
    exact mod9TransvCase2_35_bound hσ0 hσ1 hrem hs hv₀ hv₁
  · intro σ rem hσ0 hσ1 hrem
    refine ⟨by linarith, by linarith, ?_⟩
    intro s v₀ v₁ v₂ w₀ w₁ w₂ hs hv₀ hv₁ hv₂
    exact mod9TransvCase2_357_bound hσ0 hσ1 hrem hs hv₀ hv₁ hv₂

-- ============================================================================
-- Part 2: Zero-Bloat Compound-Poisson `≤_icx` & Exact Rational Envelopes
-- ============================================================================

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma factorial_mul_pow_le_factorial_add (N k : ℕ) :
    N.factorial * (N + 1) ^ k ≤ (k + N).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1 + N).factorial = (k + 1 + N) * (k + N).factorial := by
      rw [show k + 1 + N = (k + N) + 1 by omega, Nat.factorial_succ]
    rw [hstep, pow_succ, ← mul_assoc, mul_comm (N.factorial * (N + 1) ^ k) (N + 1)]
    exact Nat.mul_le_mul (by omega) ih

private lemma exp_le_expUpperRat (N : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hxN : x < (N : ℝ) + 1) :
    Real.exp x ≤ expUpperRat x N := by
  unfold expUpperRat
  have hsum := real_hasSum_exp x
  have htail : HasSum (fun k : ℕ => x ^ (k + N) / ((k + N).factorial : ℝ))
      (Real.exp x - ∑ n ∈ Finset.range N, x ^ n / (n.factorial : ℝ)) :=
    (hasSum_nat_add_iff N (f := fun n : ℕ => x ^ n / (n.factorial : ℝ))).mpr
      (by simpa [sub_add_cancel] using hsum)
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hr0 : 0 ≤ x / ((N : ℝ) + 1) := div_nonneg hx0 (le_of_lt hNp1)
  have hr1 : x / ((N : ℝ) + 1) < 1 := (div_lt_one hNp1).mpr hxN
  have hgeom : HasSum (fun k : ℕ => (x ^ N / (N.factorial : ℝ)) * (x / ((N : ℝ) + 1)) ^ k)
      ((x ^ N / (N.factorial : ℝ)) / (1 - x / ((N : ℝ) + 1))) := by
    have hg := hasSum_geometric_of_lt_one hr0 hr1
    simpa [div_eq_mul_inv] using hg.mul_left (x ^ N / (N.factorial : ℝ))
  have hterm : ∀ k : ℕ,
      x ^ (k + N) / ((k + N).factorial : ℝ)
        ≤ (x ^ N / (N.factorial : ℝ)) * (x / ((N : ℝ) + 1)) ^ k := by
    intro k
    have hfac_nat := factorial_mul_pow_le_factorial_add N k
    have hfac : (N.factorial : ℝ) * ((N : ℝ) + 1) ^ k ≤ ((k + N).factorial : ℝ) := by
      exact_mod_cast hfac_nat
    have hden_pos : (0 : ℝ) < (N.factorial : ℝ) * ((N : ℝ) + 1) ^ k := by positivity
    have hden2_pos : (0 : ℝ) < ((k + N).factorial : ℝ) := by positivity
    rw [pow_add, mul_comm (x ^ k) (x ^ N), div_pow]
    calc x ^ N * x ^ k / ((k + N).factorial : ℝ)
        ≤ x ^ N * x ^ k / ((N.factorial : ℝ) * ((N : ℝ) + 1) ^ k) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hfac
      _ = (x ^ N / (N.factorial : ℝ)) * (x ^ k / ((N : ℝ) + 1) ^ k) := by ring
  have hle : Real.exp x - ∑ n ∈ Finset.range N, x ^ n / (n.factorial : ℝ)
      ≤ (x ^ N / (N.factorial : ℝ)) / (1 - x / ((N : ℝ) + 1)) := by
    rw [← htail.tsum_eq, ← hgeom.tsum_eq]
    exact htail.summable.tsum_le_tsum hterm hgeom.summable
  linarith

private lemma exp_neg_le_expNegUpperRat (M : ℕ) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Real.exp (-lam) ≤ expNegUpperRat lam M := by
  unfold expNegUpperRat
  have hsum := real_hasSum_exp (-lam)
  let N := 2 * M + 1
  have htail : HasSum (fun k : ℕ => (-lam) ^ (k + N) / ((k + N).factorial : ℝ))
      (Real.exp (-lam) - ∑ n ∈ Finset.range N, (-lam) ^ n / (n.factorial : ℝ)) :=
    (hasSum_nat_add_iff N (f := fun n : ℕ => (-lam) ^ n / (n.factorial : ℝ))).mpr
      (by simpa [sub_add_cancel] using hsum)
  let g : ℕ → ℝ := fun k => (-lam) ^ (k + N) / ((k + N).factorial : ℝ)
  have hg_sum : Summable g := htail.summable
  have heven : Summable (fun j : ℕ => g (2 * j)) :=
    hg_sum.comp_injective (fun a b h => by omega)
  have hodd : Summable (fun j : ℕ => g (2 * j + 1)) :=
    hg_sum.comp_injective (fun a b h => by omega)
  have hpair_eq : ∑' k : ℕ, g k = ∑' j : ℕ, (g (2 * j) + g (2 * j + 1)) := by
    rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
  have hpair_nonpos : ∀ j : ℕ, g (2 * j) + g (2 * j + 1) ≤ 0 := by
    intro j
    dsimp only [g, N]
    have hexp1 : 2 * j + (2 * M + 1) = 2 * (j + M) + 1 := by omega
    have hexp2 : 2 * j + 1 + (2 * M + 1) = (2 * (j + M) + 1) + 1 := by omega
    rw [hexp1, hexp2]
    have hneg1 : (-lam) ^ (2 * (j + M) + 1) = -(lam ^ (2 * (j + M) + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hneg2 : (-lam) ^ (2 * (j + M) + 1 + 1) = lam ^ (2 * (j + M) + 1) * lam := by
      rw [pow_succ, hneg1]; ring
    rw [hneg1, hneg2]
    set m := 2 * (j + M) + 1
    rw [Nat.factorial_succ m, Nat.cast_mul]
    have hden_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hmp1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
    have hcomb : -(lam ^ m) / (m.factorial : ℝ) + lam ^ m * lam / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
        = -(lam ^ m / (m.factorial : ℝ)) * (1 - lam / ((m + 1 : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hden_pos, ne_of_gt hmp1_pos]; ring
    rw [hcomb]
    have hfac1 : 0 ≤ lam ^ m / (m.factorial : ℝ) := by positivity
    have hfac2 : 0 ≤ 1 - lam / ((m + 1 : ℕ) : ℝ) := by
      have : lam / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hmp1_pos).mpr (by linarith)
      linarith
    nlinarith
  have hle0 : ∑' k : ℕ, g k ≤ 0 := by
    rw [hpair_eq]
    have := (heven.add hodd).tsum_le_tsum hpair_nonpos summable_zero
    simpa using this
  have heq_tail : ∑' k : ℕ, g k
      = Real.exp (-lam) - ∑ n ∈ Finset.range N, (-lam) ^ n / (n.factorial : ℝ) :=
    htail.tsum_eq
  linarith

private lemma karamata_tp_bpGp (p p₀ : ℕ) (hp₀ : 3 ≤ p₀) (hp : p₀ ≤ p) :
    let q_p : ℝ := (1 / ((p : ℝ) - 2)) * (((p₀ : ℝ) - 1) / (p₀ : ℝ))
    (0 < q_p ∧ q_p ≤ 1)
    ∧ (∑' a : ℕ, tpTail p (a + 1)) = 1 / ((p : ℝ) - 2)
    ∧ (∑' a : ℕ, bpGpTail p p₀ (a + 1)) = 1 / ((p : ℝ) - 2)
    ∧ (∀ k : ℕ, (∑' a : ℕ, tpTail p (k + a + 1)) ≤ ∑' a : ℕ, bpGpTail p p₀ (k + a + 1)) := by
  have hp0_r : (3 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀
  have hp_r : (p₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := le_trans hp0_r hp_r
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
  have hinv_p0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hp_pos)
  have hinv_p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hinv_p00 : 0 ≤ (p₀ : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hp0_pos)
  have hinv_p01 : (p₀ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have htp_sum : ∀ k : ℕ,
      (∑' a : ℕ, tpTail p (k + a + 1)) = (1 / ((p : ℝ) - 2)) / (p : ℝ) ^ k := by
    intro k
    have hfn : (fun a : ℕ => tpTail p (k + a + 1))
        = (fun a : ℕ => (((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ) ^ (k + 1))) * ((p : ℝ)⁻¹) ^ a) := by
      ext a
      unfold tpTail
      have hne : k + a + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [show k + a + 1 = (k + 1) + a by omega, pow_add, inv_pow]
      field_simp [ne_of_gt hp_pos]
    rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one hinv_p0 hinv_p1]
    have h1 : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [ne_of_gt hp_pos]
    rw [h1, pow_succ]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [ne_of_gt hp_pos, hp1, hp2]
  have hbp_sum : ∀ k : ℕ,
      (∑' a : ℕ, bpGpTail p p₀ (k + a + 1)) = (1 / ((p : ℝ) - 2)) / (p₀ : ℝ) ^ k := by
    intro k
    have hfn : (fun a : ℕ => bpGpTail p p₀ (k + a + 1))
        = (fun a : ℕ => ((1 / ((p : ℝ) - 2)) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (k + 1))) * ((p₀ : ℝ)⁻¹) ^ a) := by
      ext a
      unfold bpGpTail
      have hne : k + a + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [show k + a + 1 = (k + 1) + a by omega, pow_add, inv_pow]
      field_simp [ne_of_gt hp0_pos]
    rw [hfn, tsum_mul_left, tsum_geometric_of_lt_one hinv_p00 hinv_p01]
    have h1 : 1 - (p₀ : ℝ)⁻¹ = ((p₀ : ℝ) - 1) / (p₀ : ℝ) := by field_simp [ne_of_gt hp0_pos]
    rw [h1, pow_succ]
    have hp01 : (p₀ : ℝ) - 1 ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [ne_of_gt hp0_pos, hp01, hp2]
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hp01_pos : (0 : ℝ) < (p₀ : ℝ) - 1 := by linarith
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact mul_pos (one_div_pos.mpr hp2_pos) (div_pos hp01_pos hp0_pos)
  · have h1 : (1 : ℝ) / ((p : ℝ) - 2) ≤ 1 := (div_le_one hp2_pos).mpr (by linarith)
    have h2 : ((p₀ : ℝ) - 1) / (p₀ : ℝ) ≤ 1 := (div_le_one hp0_pos).mpr (by linarith)
    have h1nn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 2) := le_of_lt (one_div_pos.mpr hp2_pos)
    have h2nn : (0 : ℝ) ≤ ((p₀ : ℝ) - 1) / (p₀ : ℝ) := le_of_lt (div_pos hp01_pos hp0_pos)
    nlinarith
  · simpa using htp_sum 0
  · simpa using hbp_sum 0
  · intro k
    rw [htp_sum k, hbp_sum k]
    exact div_le_div_of_nonneg_left (le_of_lt (one_div_pos.mpr hp2_pos)) (pow_pos hp0_pos k)
      (pow_le_pow_left₀ (le_of_lt hp0_pos) hp_r k)

private lemma discreteIncrConvex_ge_linear {f : ℕ → ℝ} (hf : DiscreteIncrConvex f) :
    ∀ n : ℕ, f 0 + (n : ℝ) * (f 1 - f 0) ≤ f n := by
  have hdiff : ∀ n : ℕ, f 1 - f 0 ≤ f (n + 1) - f n := by
    intro n
    induction n with
    | zero => exact le_refl _
    | succ k ih => exact le_trans ih (hf.2 k)
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    linarith [hdiff k]

private lemma bern_le_icx_poisson (q : ℝ) (f : ℕ → ℝ) (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hf : DiscreteIncrConvex f)
    (hsum_f : Summable (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * f n)) :
    (1 - q) * f 0 + q * f 1 ≤ ∑' n : ℕ, Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * f n := by
  have hexp := real_hasSum_exp q
  have hpoi_one : HasSum (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ))) 1 := by
    have h := hexp.mul_left (Real.exp (-q))
    have h1 : Real.exp (-q) * Real.exp q = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rwa [h1] at h
  have hpoi_mean : HasSum (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * (n : ℝ)) q := by
    have hshift : HasSum (fun k : ℕ => Real.exp (-q) * (q ^ (k + 1) / ((k + 1).factorial : ℝ)) * ((k + 1 : ℕ) : ℝ)) q := by
      have hfn : (fun k : ℕ => Real.exp (-q) * (q ^ (k + 1) / ((k + 1).factorial : ℝ)) * ((k + 1 : ℕ) : ℝ))
          = (fun k : ℕ => q * (Real.exp (-q) * (q ^ k / (k.factorial : ℝ)))) := by
        ext k
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
      rw [hfn]
      simpa using hpoi_one.mul_left q
    have hshift' := (hasSum_nat_add_iff 1
        (f := fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * (n : ℝ))).mp hshift
    simpa using hshift'
  have hlin_sum : HasSum
      (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * (f 0 + (n : ℝ) * (f 1 - f 0)))
      ((1 - q) * f 0 + q * f 1) := by
    have h1 := hpoi_one.mul_right (f 0)
    have h2 := hpoi_mean.mul_right (f 1 - f 0)
    have h3 := h1.add h2
    have hfn : (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * f 0
          + Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * (n : ℝ) * (f 1 - f 0))
        = (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * (f 0 + (n : ℝ) * (f 1 - f 0))) := by
      ext n; ring
    rw [hfn] at h3
    have hval : 1 * f 0 + q * (f 1 - f 0) = (1 - q) * f 0 + q * f 1 := by ring
    rwa [hval] at h3
  rw [← hlin_sum.tsum_eq]
  refine hlin_sum.summable.tsum_le_tsum ?_ hsum_f
  intro n
  have hpn : 0 ≤ Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) := by
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg (pow_nonneg hq0 n) (by positivity))
  exact mul_le_mul_of_nonneg_left (discreteIncrConvex_ge_linear hf n) hpn

private lemma mult_discrete_convex (φ : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Set.Ici 0) φ) (hmono : MonotoneOn φ (Set.Ici 0))
    (w a b : ℝ) (hw : 0 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    φ (w * a) + φ (w * b) ≤ φ w + φ (w * a * b) := by
  have hwa_ge : w ≤ w * a := by nlinarith
  have hwb_ge : w ≤ w * b := by nlinarith
  have hab_ge : w * a ≤ w * a * b := by nlinarith [mul_nonneg hw (le_trans (by norm_num : (0 : ℝ) ≤ 1) ha)]
  by_cases hlt : w < w * a * b
  · have hden_pos : 0 < w * a * b - w := by linarith
    have hden_ne : w * a * b - w ≠ 0 := ne_of_gt hden_pos
    let t := (w * a - w) / (w * a * b - w)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden_pos)
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have h1mt : 0 ≤ 1 - t := by linarith
    have hwa : (1 - t) * w + t * (w * a * b) = w * a := by
      dsimp only [t]
      calc (1 - (w * a - w) / (w * a * b - w)) * w + (w * a - w) / (w * a * b - w) * (w * a * b)
          = w + (w * a - w) / (w * a * b - w) * (w * a * b - w) := by ring
        _ = w + (w * a - w) := by rw [div_mul_cancel₀ _ hden_ne]
        _ = w * a := by ring
    have hwb_le : w * b ≤ t * w + (1 - t) * (w * a * b) := by
      have hid : t * w + (1 - t) * (w * a * b) = w + w * a * b - w * a := by
        dsimp only [t]
        calc (w * a - w) / (w * a * b - w) * w + (1 - (w * a - w) / (w * a * b - w)) * (w * a * b)
            = w * a * b - (w * a - w) / (w * a * b - w) * (w * a * b - w) := by ring
          _ = w * a * b - (w * a - w) := by rw [div_mul_cancel₀ _ hden_ne]
          _ = w + w * a * b - w * a := by ring
      rw [hid]
      have hfac : 0 ≤ w * (a - 1) * (b - 1) :=
        mul_nonneg (mul_nonneg hw (by linarith)) (by linarith)
      linarith
    have hw_mem : w ∈ Set.Ici (0 : ℝ) := hw
    have hwab_mem : w * a * b ∈ Set.Ici (0 : ℝ) := le_trans hw (le_trans hwa_ge hab_ge)
    have hwb_mem : w * b ∈ Set.Ici (0 : ℝ) := le_trans hw hwb_ge
    have hmid_mem : t * w + (1 - t) * (w * a * b) ∈ Set.Ici (0 : ℝ) := le_trans hwb_mem hwb_le
    have h1 : φ (w * a) ≤ (1 - t) * φ w + t * φ (w * a * b) := by
      have h1' := hconv.2 hw_mem hwab_mem h1mt ht0 (by ring)
      simp only [smul_eq_mul] at h1'
      rwa [hwa] at h1'
    have h2 : φ (w * b) ≤ t * φ w + (1 - t) * φ (w * a * b) := by
      have h2' := hconv.2 hw_mem hwab_mem ht0 h1mt (by ring)
      simp only [smul_eq_mul] at h2'
      exact le_trans (hmono hwb_mem hmid_mem hwb_le) h2'
    linarith
  · have hle_w : w * a * b ≤ w := le_of_not_gt hlt
    have heq : w * a * b = w := le_antisymm hle_w (le_trans hwa_ge hab_ge)
    have hwa_eq : w * a = w := le_antisymm (le_trans hab_ge hle_w) hwa_ge
    have hwb_le2 : w * b ≤ w * a * b := by
      have : 0 ≤ w * (a - 1) * b := mul_nonneg (mul_nonneg hw (by linarith)) (by linarith)
      linarith
    have hwb_eq : w * b = w := le_antisymm (le_trans hwb_le2 hle_w) hwb_ge
    rw [heq, hwa_eq, hwb_eq]

private lemma geom_moment_identities {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' a : ℕ, r ^ a) = 1 / (1 - r)
    ∧ (∑' a : ℕ, (a : ℝ) * r ^ a) = r / (1 - r) ^ 2
    ∧ (∑' a : ℕ, (a : ℝ) ^ 2 * r ^ a) = r * (1 + r) / (1 - r) ^ 3
    ∧ (∑' a : ℕ, (a : ℝ) ^ 3 * r ^ a) = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hs0 : Summable (fun a : ℕ => r ^ a) := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable (fun a : ℕ => (a : ℝ) * r ^ a) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 : Summable (fun a : ℕ => (a : ℝ) ^ 2 * r ^ a) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs3 : Summable (fun a : ℕ => (a : ℝ) ^ 3 * r ^ a) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
  have h1mr : 1 - r ≠ 0 := by linarith
  have hS0 : (∑' a : ℕ, r ^ a) = 1 / (1 - r) := by
    rw [tsum_geometric_of_lt_one hr0 hr1, one_div]
  have hshift : ∀ (f : ℕ → ℝ), Summable f → f 0 = 0 → (∑' a : ℕ, f a) = ∑' a : ℕ, f (a + 1) := by
    intro f hf hf0
    have h := (hasSum_nat_add_iff 1 (f := f)).mpr (by simpa [hf0] using hf.hasSum)
    exact h.tsum_eq.symm
  have hS1 : (∑' a : ℕ, (a : ℝ) * r ^ a) = r / (1 - r) ^ 2 := by
    have heq := hshift (fun a : ℕ => (a : ℝ) * r ^ a) hs1 (by simp)
    have hstep : (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) * r ^ (a + 1))
        = r * (∑' a : ℕ, (a : ℝ) * r ^ a) + r * (∑' a : ℕ, r ^ a) := by
      have hfn : (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * r ^ (a + 1))
          = (fun a : ℕ => r * ((a : ℝ) * r ^ a) + r * r ^ a) := by
        ext a; push_cast; rw [pow_succ]; ring
      rw [hfn, (hs1.mul_left r).tsum_add (hs0.mul_left r), tsum_mul_left, tsum_mul_left]
    rw [hstep, hS0] at heq
    have : (1 - r) * (∑' a : ℕ, (a : ℝ) * r ^ a) = r / (1 - r) := by
      field_simp [h1mr] at heq ⊢; linarith
    field_simp [h1mr] at this ⊢; linarith
  have hS2 : (∑' a : ℕ, (a : ℝ) ^ 2 * r ^ a) = r * (1 + r) / (1 - r) ^ 3 := by
    have heq := hshift (fun a : ℕ => (a : ℝ) ^ 2 * r ^ a) hs2 (by simp)
    have hstep : (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ 2 * r ^ (a + 1))
        = r * (∑' a : ℕ, (a : ℝ) ^ 2 * r ^ a)
          + (2 * r) * (∑' a : ℕ, (a : ℝ) * r ^ a)
          + r * (∑' a : ℕ, r ^ a) := by
      have hfn : (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ 2 * r ^ (a + 1))
          = (fun a : ℕ => (r * ((a : ℝ) ^ 2 * r ^ a) + (2 * r) * ((a : ℝ) * r ^ a)) + r * r ^ a) := by
        ext a; push_cast; rw [pow_succ]; ring
      rw [hfn, ((hs2.mul_left r).add (hs1.mul_left (2 * r))).tsum_add (hs0.mul_left r),
          (hs2.mul_left r).tsum_add (hs1.mul_left (2 * r)),
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rw [hstep, hS1, hS0] at heq
    field_simp [h1mr] at heq ⊢; linarith
  have hS3 : (∑' a : ℕ, (a : ℝ) ^ 3 * r ^ a) = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
    have heq := hshift (fun a : ℕ => (a : ℝ) ^ 3 * r ^ a) hs3 (by simp)
    have hstep : (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) ^ 3 * r ^ (a + 1))
        = r * (∑' a : ℕ, (a : ℝ) ^ 3 * r ^ a)
          + (3 * r) * (∑' a : ℕ, (a : ℝ) ^ 2 * r ^ a)
          + (3 * r) * (∑' a : ℕ, (a : ℝ) * r ^ a)
          + r * (∑' a : ℕ, r ^ a) := by
      have hfn : (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ 3 * r ^ (a + 1))
          = (fun a : ℕ => ((r * ((a : ℝ) ^ 3 * r ^ a) + (3 * r) * ((a : ℝ) ^ 2 * r ^ a))
              + (3 * r) * ((a : ℝ) * r ^ a)) + r * r ^ a) := by
        ext a; push_cast; rw [pow_succ]; ring
      rw [hfn,
          (((hs3.mul_left r).add (hs2.mul_left (3 * r))).add (hs1.mul_left (3 * r))).tsum_add (hs0.mul_left r),
          ((hs3.mul_left r).add (hs2.mul_left (3 * r))).tsum_add (hs1.mul_left (3 * r)),
          (hs3.mul_left r).tsum_add (hs2.mul_left (3 * r)),
          tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rw [hstep, hS2, hS1, hS0] at heq
    field_simp [h1mr] at heq ⊢; linarith
  exact ⟨hS0, hS1, hS2, hS3⟩

private lemma compound_poisson_moments (p₀ : ℕ) (σ : ℝ) (hp₀ : 3 ≤ p₀) (_hσ : 0 ≤ σ) :
    let lam : ℝ := σ * ((p₀ : ℝ) - 1) / (p₀ : ℝ)
    let e1G : ℝ := 1 + (p₀ : ℝ) / ((p₀ : ℝ) - 1)
    let e3G : ℝ := 1 + (p₀ : ℝ) * (7 * (p₀ : ℝ) ^ 2 - 2 * (p₀ : ℝ) + 1) / ((p₀ : ℝ) - 1) ^ 3
    (∑' a : ℕ, ((a + 2 : ℕ) : ℝ) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (a + 1))) = e1G
    ∧ (∑' a : ℕ, (((a + 2 : ℕ) : ℝ) ^ 3) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (a + 1))) = e3G
    ∧ (∑' r : ℕ, Real.exp (-lam) * (lam ^ r / (r.factorial : ℝ)) * e1G ^ r) = Real.exp σ
    ∧ (∑' r : ℕ, Real.exp (-lam) * (lam ^ r / (r.factorial : ℝ)) * e3G ^ r)
        = Real.exp (σ * (7 * (p₀ : ℝ) ^ 2 - 2 * (p₀ : ℝ) + 1) / ((p₀ : ℝ) - 1) ^ 2) := by
  have hp0_r : (3 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀
  have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
  have hp0_ne : (p₀ : ℝ) ≠ 0 := ne_of_gt hp0_pos
  have hp1_ne : (p₀ : ℝ) - 1 ≠ 0 := by linarith
  let r : ℝ := (p₀ : ℝ)⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (le_of_lt hp0_pos)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have h1mr : 1 - r = ((p₀ : ℝ) - 1) / (p₀ : ℝ) := by dsimp only [r]; field_simp [hp0_ne]
  have hs0 := summable_geometric_of_lt_one hr0 hr1
  have hs1 : Summable (fun a : ℕ => (a : ℝ) * r ^ a) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hs3 := summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
  obtain ⟨hS0, hS1, hS2, hS3⟩ := geom_moment_identities hr0 hr1
  let c : ℝ := ((p₀ : ℝ) - 1) / (p₀ : ℝ)
  have hpoi_pgf : ∀ (lam u : ℝ),
      (∑' k : ℕ, Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) * u ^ k)
      = Real.exp (lam * (u - 1)) := by
    intro lam u
    have hfn : (fun k : ℕ => Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) * u ^ k)
        = (fun k : ℕ => Real.exp (-lam) * ((lam * u) ^ k / (k.factorial : ℝ))) := by
      ext k; rw [mul_pow]; ring
    rw [hfn, tsum_mul_left, (real_hasSum_exp (lam * u)).tsum_eq, ← Real.exp_add]
    congr 1; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun a : ℕ => ((a + 2 : ℕ) : ℝ) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (a + 1)))
        = (fun a : ℕ => c * ((a : ℝ) * r ^ a) + (2 * c) * r ^ a) := by
      ext a; dsimp only [c, r]; push_cast; rw [pow_succ, inv_pow]; field_simp [hp0_ne]
    rw [hfn, (hs1.mul_left c).tsum_add (hs0.mul_left (2 * c)), tsum_mul_left, tsum_mul_left,
        hS1, hS0, h1mr]
    dsimp only [c, r]
    field_simp [hp0_ne, hp1_ne]
    ring
  · have hfn : (fun a : ℕ => (((a + 2 : ℕ) : ℝ) ^ 3) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (a + 1)))
        = (fun a : ℕ => ((c * ((a : ℝ) ^ 3 * r ^ a) + (6 * c) * ((a : ℝ) ^ 2 * r ^ a))
            + (12 * c) * ((a : ℝ) * r ^ a)) + (8 * c) * r ^ a) := by
      ext a; dsimp only [c, r]; push_cast; rw [pow_succ, inv_pow]; field_simp [hp0_ne]; ring
    rw [hfn,
        (((hs3.mul_left c).add (hs2.mul_left (6 * c))).add (hs1.mul_left (12 * c))).tsum_add (hs0.mul_left (8 * c)),
        ((hs3.mul_left c).add (hs2.mul_left (6 * c))).tsum_add (hs1.mul_left (12 * c)),
        (hs3.mul_left c).tsum_add (hs2.mul_left (6 * c)),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
        hS3, hS2, hS1, hS0, h1mr]
    dsimp only [c, r]
    field_simp [hp0_ne, hp1_ne]
    ring
  · rw [hpoi_pgf]
    congr 1
    field_simp [hp0_ne, hp1_ne]
    ring
  · rw [hpoi_pgf]
    congr 1
    field_simp [hp0_ne, hp1_ne]
    ring

private theorem compound_poisson_icx_proof : CompoundPoissonICXProp := by
  refine ⟨exp_le_expUpperRat, exp_neg_le_expNegUpperRat, karamata_tp_bpGp,
    bern_le_icx_poisson, mult_discrete_convex, compound_poisson_moments, ?_⟩
  intro r hr g hg
  have h1 : ∏ _i : Fin r, (2 : ℕ) ≤ ∏ i : Fin r, g i :=
    Finset.prod_le_prod (fun i _ => hg i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : 256 ≤ 2 ^ r := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  exact le_trans h2 h1

-- ============================================================================
-- Part 3: 1-Line Live-Excess Coupling Theorem (`LiveExcessCouplingProp`)
-- ============================================================================

private lemma countHits_le_succ_proper (S : List Row) (hS : S.Pairwise (fun a b => a.2 ≠ b.2))
    (d : ℕ) (x : ℤ) :
    countHitsAtMod S d x ≤ 1 + countProperHitsAtMod S d x := by
  induction S with
  | nil => simp [countHitsAtMod, countProperHitsAtMod]
  | cons c rest ih =>
    rcases List.pairwise_cons.mp hS with ⟨hneq, hrest⟩
    have ih' := ih hrest
    unfold countHitsAtMod countProperHitsAtMod at ih' ⊢
    by_cases hcd : c.2 = d
    · -- Since rest has NO element with modulus d, countHitsAtMod rest = countProperHitsAtMod rest!
      have heq_rest :
          (rest.filter (fun r => decide (d ∣ r.2 ∧ InClass r x)))
          = rest.filter (fun r => decide (d ∣ r.2 ∧ r.2 ≠ d ∧ InClass r x)) := by
        refine List.filter_congr ?_
        intro r hr
        have hrne : r.2 ≠ d := by
          have := hneq r hr
          omega
        simp [hrne]
      simp only [List.filter_cons, hcd, dvd_refl, true_and, ne_eq, not_true_eq_false, false_and,
        decide_false, Bool.false_eq_true, ↓reduceIte, heq_rest]
      by_cases h1 : InClass c x <;> simp [h1]
    · by_cases h1 : d ∣ c.2 ∧ InClass c x
      · have hd1 : decide (d ∣ c.2 ∧ InClass c x) = true := decide_eq_true h1
        have hd2 : decide (d ∣ c.2 ∧ c.2 ≠ d ∧ InClass c x) = true := decide_eq_true ⟨h1.1, hcd, h1.2⟩
        simp only [List.filter_cons, hd1, hd2, ↓reduceIte, List.length_cons]
        omega
      · have h2 : ¬ (d ∣ c.2 ∧ c.2 ≠ d ∧ InClass c x) := fun h => h1 ⟨h.1, h.2.2⟩
        simp only [List.filter_cons, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih'

/-- Integer kernel check for `H = {3, 5}` `EXC_1^LIN` at `r = 1/3` (scaled by `810`, bound `640`). -/
private def checkExc1Lin35_int (sv : Fin 3) (xb0 : Fin 3) (yc0 : Fin 6) : Bool :=
  let u0 (i : Fin 5) : ℤ := allocOptInt xb0 yc0 i
  let s5 (i : Fin 5) : ℤ := 3 - u0 i
  let L810 : ℤ := 3 * (∑ i : Fin 5, q90 sv i * u0 i) + 3 * a3_90 sv
  let t1 : ℤ := max (q90 sv 0 * s5 0 + q90 sv 1 * s5 1 + q90 sv 2 * s5 2)
                    (q90 sv 3 * s5 3 + q90 sv 4 * s5 4)
  let t2 : ℤ := max5Int (fun i => q90 sv i * s5 i)
  let t3 : ℤ := a3_90 sv * max5Int s5
  let E270 : ℤ := 90 + t1 + t2 + t3 + m3Tot90 sv
  decide (L810 + E270 ≤ 640)

private lemma exc1Lin35_one_third_vert3 (sv : Fin 3) (xb0 : Fin 3) (yc0 : Fin 6) :
    mod9L35 (sVert3 sv) (vVert (1 / 3) xb0) (wVert (1 / 3) yc0)
      + (1 / 3) * exc1Lin35 (sVert3 sv) (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) ≤ 64 / 81 := by
  have hchk : allFin 3 (fun a => allFin 3 (fun b => allFin 6 (fun c =>
      checkExc1Lin35_int a b c))) = true := by
    decide
  have htrue := of_decide_eq_true (allFin_true (allFin_true (allFin_true hchk sv) xb0) yc0)
  have hq : (((3 * (∑ i : Fin 5, q90 sv i * allocOptInt xb0 yc0 i) + 3 * a3_90 sv)
      + (90
        + max (q90 sv 0 * (3 - allocOptInt xb0 yc0 0) + q90 sv 1 * (3 - allocOptInt xb0 yc0 1) + q90 sv 2 * (3 - allocOptInt xb0 yc0 2))
              (q90 sv 3 * (3 - allocOptInt xb0 yc0 3) + q90 sv 4 * (3 - allocOptInt xb0 yc0 4))
        + max5Int (fun i => q90 sv i * (3 - allocOptInt xb0 yc0 i))
        + a3_90 sv * max5Int (fun i => 3 - allocOptInt xb0 yc0 i)
        + m3Tot90 sv) : ℤ) : ℚ) ≤ (640 : ℚ) := by
    exact_mod_cast htrue
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_max,
    Int.cast_ofNat, max5Int_cast] at hq
  unfold mod9L35 exc1Lin35
  dsimp only
  simp_rw [mod9Q_sVert3 sv, allocCell_vVert_wVert, mod9A3_sVert3 sv, mod9M3Tot_sVert3 sv]
  have hs5 : ∀ i : Fin 5, (1 : ℚ) - 1 / 3 * (allocOptInt xb0 yc0 i : ℚ)
      = (3 - (allocOptInt xb0 yc0 i : ℚ)) / 3 := fun i => by ring
  simp_rw [hs5]
  have hL : (∑ i : Fin 5, (q90 sv i : ℚ) / 90 * (1 / 3 * (allocOptInt xb0 yc0 i : ℚ)))
      = (∑ i : Fin 5, (q90 sv i : ℚ) * (allocOptInt xb0 yc0 i : ℚ)) / 270 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have hmax1 :
      max ((q90 sv 0 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 0 : ℚ)) / 3)
           + (q90 sv 1 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 1 : ℚ)) / 3)
           + (q90 sv 2 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 2 : ℚ)) / 3))
          ((q90 sv 3 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 3 : ℚ)) / 3)
           + (q90 sv 4 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 4 : ℚ)) / 3))
      = max ((q90 sv 0 : ℚ) * (3 - (allocOptInt xb0 yc0 0 : ℚ))
             + (q90 sv 1 : ℚ) * (3 - (allocOptInt xb0 yc0 1 : ℚ))
             + (q90 sv 2 : ℚ) * (3 - (allocOptInt xb0 yc0 2 : ℚ)))
            ((q90 sv 3 : ℚ) * (3 - (allocOptInt xb0 yc0 3 : ℚ))
             + (q90 sv 4 : ℚ) * (3 - (allocOptInt xb0 yc0 4 : ℚ))) / 270 := by
    have ha : (q90 sv 0 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 0 : ℚ)) / 3)
        + (q90 sv 1 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 1 : ℚ)) / 3)
        + (q90 sv 2 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 2 : ℚ)) / 3)
        = ((q90 sv 0 : ℚ) * (3 - (allocOptInt xb0 yc0 0 : ℚ))
          + (q90 sv 1 : ℚ) * (3 - (allocOptInt xb0 yc0 1 : ℚ))
          + (q90 sv 2 : ℚ) * (3 - (allocOptInt xb0 yc0 2 : ℚ))) * (270 : ℚ)⁻¹ := by ring
    have hb : (q90 sv 3 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 3 : ℚ)) / 3)
        + (q90 sv 4 : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 4 : ℚ)) / 3)
        = ((q90 sv 3 : ℚ) * (3 - (allocOptInt xb0 yc0 3 : ℚ))
          + (q90 sv 4 : ℚ) * (3 - (allocOptInt xb0 yc0 4 : ℚ))) * (270 : ℚ)⁻¹ := by ring
    rw [ha, hb, ← max_mul_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ (270 : ℚ)⁻¹), ← div_eq_mul_inv]
  have hmax2 :
      max5 (fun i => (q90 sv i : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 i : ℚ)) / 3))
      = max5 (fun i => (q90 sv i : ℚ) * (3 - (allocOptInt xb0 yc0 i : ℚ))) / 270 := by
    have hfn : (fun i => (q90 sv i : ℚ) / 90 * ((3 - (allocOptInt xb0 yc0 i : ℚ)) / 3))
        = (fun i => ((q90 sv i : ℚ) * (3 - (allocOptInt xb0 yc0 i : ℚ))) / 270) := by
      ext i; ring
    rw [hfn, max5_div_const_pos (by norm_num)]
  have hmax3 :
      max5 (fun i => (3 - (allocOptInt xb0 yc0 i : ℚ)) / 3)
      = max5 (fun i => (3 - (allocOptInt xb0 yc0 i : ℚ))) / 3 :=
    max5_div_const_pos (by norm_num)
  rw [hL, hmax1, hmax2, hmax3]
  linarith

private lemma exc1Lin35_case2_bound {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3)
    {s : Fin 5 → ℚ} {v₀ : Fin 2 → ℚ} {w₀ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s) (hv₀ : ValidAlloc (1 / 3) v₀ w₀) :
    mod9L35 s v₀ w₀ + r * exc1Lin35 s v₀ w₀ ≤ 1 / 3 + (37 / 27) * r := by
  -- Affine in r ∈ [0, 1/3] -> check r = 0 (mod9L35_le_one_third) and r = 1/3!
  have haff : mod9L35 s v₀ w₀ + r * exc1Lin35 s v₀ w₀ = mod9L35 s v₀ w₀ + exc1Lin35 s v₀ w₀ * r := by ring
  rw [haff]
  refine affine_le_on_Icc (by norm_num : (0 : ℚ) < 1 / 3) hr0 hr1 (mod9L35_le_one_third hs hv₀) ?_
  -- Now prove mod9L35 s v₀ w₀ + (1/3) * exc1Lin35 s v₀ w₀ <= 64/81 for ALL continuous s, v₀, w₀!
  have hgoal : (1 / 3 : ℚ) + (37 / 27) * (1 / 3) = 64 / 81 := by norm_num
  rw [hgoal, mul_comm (exc1Lin35 s v₀ w₀) (1 / 3)]
  let num35 (x : Fin 5 → ℚ) (u : Fin 5 → ℚ) : ℚ :=
    (∑ i : Fin 5, x i * u i) + (1 / 18) * (1 / 3)
    + (1 / 3) * ((1 / 3) * mod9M3 x
      + max (x 0 * (1 - u 0) + x 1 * (1 - u 1) + x 2 * (1 - u 2))
            (x 3 * (1 - u 3) + x 4 * (1 - u 4))
      + max5 (fun i => x i * (1 - u i))
      + (1 / 18) * max5 (fun i => 1 - u i)
      + (1 / 3) * (max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18))
    - (64 / 81) * mod9M3 x
  have hnum_iff : ∀ (x : Fin 5 → ℚ) (hx : Mod9CellWeights x) (v : Fin 2 → ℚ) (w : Fin 5 → ℚ),
      mod9L35 x v w + (1 / 3) * exc1Lin35 x v w ≤ 64 / 81 ↔ num35 x (allocCell v w) ≤ 0 := by
    intro x hx v w
    have hmp := mod9M3_pos hx
    have hM : (mod9L35 x v w + (1 / 3) * exc1Lin35 x v w) * mod9M3 x
        = num35 x (allocCell v w) + (64 / 81) * mod9M3 x := by
      unfold mod9L35 exc1Lin35 num35 mod9M3Tot mod9Q mod9A3
      dsimp only
      have hdiv_max : ∀ (f : Fin 5 → ℚ),
          max (f 0 / mod9M3 x + f 1 / mod9M3 x + f 2 / mod9M3 x)
              (f 3 / mod9M3 x + f 4 / mod9M3 x)
          = max (f 0 + f 1 + f 2) (f 3 + f 4) / mod9M3 x := by
        intro f
        have h1 : f 0 / mod9M3 x + f 1 / mod9M3 x + f 2 / mod9M3 x = (f 0 + f 1 + f 2) * (mod9M3 x)⁻¹ := by ring
        have h2 : f 3 / mod9M3 x + f 4 / mod9M3 x = (f 3 + f 4) * (mod9M3 x)⁻¹ := by ring
        rw [h1, h2, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hmp)), ← div_eq_mul_inv]
      have hsum_m : (∑ i : Fin 5, x i / mod9M3 x * allocCell v w i) * mod9M3 x
          = ∑ i : Fin 5, x i * allocCell v w i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by field_simp [ne_of_gt hmp])
      have hfa : ∀ i : Fin 5, x i / mod9M3 x * (1 - allocCell v w i)
          = (x i * (1 - allocCell v w i)) / mod9M3 x := fun i => by ring
      have hmax1 :
          max (x 0 / mod9M3 x * (1 - allocCell v w 0) + x 1 / mod9M3 x * (1 - allocCell v w 1) + x 2 / mod9M3 x * (1 - allocCell v w 2))
              (x 3 / mod9M3 x * (1 - allocCell v w 3) + x 4 / mod9M3 x * (1 - allocCell v w 4))
          = max (x 0 * (1 - allocCell v w 0) + x 1 * (1 - allocCell v w 1) + x 2 * (1 - allocCell v w 2))
                (x 3 * (1 - allocCell v w 3) + x 4 * (1 - allocCell v w 4)) / mod9M3 x := by
        simp_rw [hfa]; exact hdiv_max (fun i => x i * (1 - allocCell v w i))
      have hmax2 : max5 (fun i => x i / mod9M3 x * (1 - allocCell v w i))
          = max5 (fun i => x i * (1 - allocCell v w i)) / mod9M3 x := by
        simp_rw [hfa]; exact max5_div_const_pos hmp
      rw [hmax1, hmax2, hdiv_max x, max5_div_const_pos hmp]
      rw [add_mul, add_mul, hsum_m]
      field_simp [ne_of_gt hmp]
      ring
    constructor
    · intro h; have := mul_le_mul_of_nonneg_right h (le_of_lt hmp); linarith
    · intro h; exact le_of_mul_le_mul_right (by linarith) hmp
  rw [hnum_iff s hs]
  -- Reduce s to sVert6 sk
  have hconv_s : IsConvexQ (fun x : Fin 5 → ℚ => num35 x (allocCell v₀ w₀)) := by
    dsimp only [num35]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add ?_ (isConvexQ_const _)) (isConvexQ_mul_nonneg (by norm_num) ?_))
      (fun x y t => by unfold mod9M3; simp only [Fin.sum_univ_five]; ring)
    · exact isConvexQ_sum Finset.univ _ (fun i _ => by
        simpa [mul_comm] using isConvexQ_mul_const_eval (allocCell v₀ w₀ i) i)
    · refine isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add ?_ ?_) ?_) (isConvexQ_const _)) ?_
      · exact isConvexQ_mul_nonneg (by norm_num) (isConvexQ_sum Finset.univ _ (fun i _ => isConvexQ_eval i))
      · refine isConvexQ_max ?_ ?_
        · exact isConvexQ_add (isConvexQ_add
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - allocCell v₀ w₀ 0) (0 : Fin 5))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - allocCell v₀ w₀ 1) (1 : Fin 5)))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - allocCell v₀ w₀ 2) (2 : Fin 5))
        · exact isConvexQ_add
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - allocCell v₀ w₀ 3) (3 : Fin 5))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - allocCell v₀ w₀ 4) (4 : Fin 5))
      · exact isConvexQ_max5 (fun i => by
          simpa [mul_comm] using isConvexQ_mul_const_eval (1 - allocCell v₀ w₀ i) i)
      · refine isConvexQ_mul_nonneg (by norm_num) (isConvexQ_add (isConvexQ_add ?_ ?_) (isConvexQ_const _))
        · exact isConvexQ_max
            (isConvexQ_add (isConvexQ_add (isConvexQ_eval 0) (isConvexQ_eval 1)) (isConvexQ_eval 2))
            (isConvexQ_add (isConvexQ_eval 3) (isConvexQ_eval 4))
        · exact isConvexQ_max5 (fun i => isConvexQ_eval i)
  refine convex_le_on_sSimplex hconv_s ?_ hs
  intro sk
  -- Reduce v₀ and w₀ by convexity!
  have hconv_v : IsConvexQ (fun v : Fin 2 → ℚ => num35 (sVert6 sk) (allocCell v w₀)) := by
    dsimp only [num35]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add
        (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
        (isConvexQ_const _))
        (isConvexQ_mul_nonneg (by norm_num)
          (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_const _)
            (isConvexQ_max (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
              (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)))
            (isConvexQ_max5 (fun i => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)))
            (isConvexQ_mul_nonneg (by norm_num)
              (isConvexQ_max5 (fun i => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))))
            (isConvexQ_const _))))
      (fun _ _ _ => by ring)
  refine convex_le_on_vSimplex (by norm_num) hconv_v ?_ hv₀.1 hv₀.2.1
  intro xb0
  have hconv_w : IsConvexQ (fun w : Fin 5 → ℚ => num35 (sVert6 sk) (allocCell (vVert (1 / 3) xb0) w)) := by
    dsimp only [num35]
    refine isConvexQ_sub_affine
      (isConvexQ_add (isConvexQ_add
        (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
        (isConvexQ_const _))
        (isConvexQ_mul_nonneg (by norm_num)
          (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_const _)
            (isConvexQ_max (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)
              (by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)))
            (isConvexQ_max5 (fun i => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _)))
            (isConvexQ_mul_nonneg (by norm_num)
              (isConvexQ_max5 (fun i => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))))
            (isConvexQ_const _))))
      (fun _ _ _ => by ring)
  refine convex_le_on_wSimplex (by norm_num) hconv_w ?_ hv₀.2.2.1 hv₀.2.2.2
  intro yc0
  rw [← hnum_iff (sVert6 sk) (sVert6_valid sk)]
  -- Permute sk to sv = sVert6To3 sk!
  let sv := sVert6To3 sk
  rcases sVert6_perm_wOpt sk (1 / 3) yc0 with ⟨yc0', hyc0'⟩
  have hperm_eq :
      mod9L35 (sVert6 sk) (vVert (1 / 3) xb0) (wVert (1 / 3) yc0)
        + (1 / 3) * exc1Lin35 (sVert6 sk) (vVert (1 / 3) xb0) (wVert (1 / 3) yc0)
      = mod9L35 (sVert3 sv) (vVert (1 / 3) xb0) (wVert (1 / 3) yc0')
        + (1 / 3) * exc1Lin35 (sVert3 sv) (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') := by
    have ha0 : ∀ i, allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i
        = allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') (sVert6Perm sk i) := fun i => by
      rw [allocCell_perm sk, hyc0']
    unfold mod9L35 exc1Lin35
    dsimp only
    have hsum1 : (∑ i : Fin 5, mod9Q (sVert6 sk) i * allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i)
        = ∑ i : Fin 5, mod9Q (sVert3 sv) i * allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i := by
      rw [← sum_fin5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i * allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i)]
      refine Finset.sum_congr rfl (fun i _ => by rw [mod9Q_sVert6 sk i, ha0 i])
    have hbr :
        max (mod9Q (sVert6 sk) 0 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) 0)
             + mod9Q (sVert6 sk) 1 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) 1)
             + mod9Q (sVert6 sk) 2 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) 2))
            (mod9Q (sVert6 sk) 3 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) 3)
             + mod9Q (sVert6 sk) 4 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) 4))
        = max (mod9Q (sVert3 sv) 0 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') 0)
             + mod9Q (sVert3 sv) 1 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') 1)
             + mod9Q (sVert3 sv) 2 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') 2))
            (mod9Q (sVert3 sv) 3 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') 3)
             + mod9Q (sVert3 sv) 4 * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') 4)) := by
      have hfn : ∀ i, mod9Q (sVert6 sk) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i)
          = mod9Q (sVert3 sv) (sVert6Perm sk i) * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') (sVert6Perm sk i)) :=
        fun i => by rw [mod9Q_sVert6 sk i, ha0 i]
      simp_rw [hfn]
      rw [(branch_sum_perm sk (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i))).1,
          (branch_sum_perm sk (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i))).2]
    have hm1 : max5 (fun i => mod9Q (sVert6 sk) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i))
        = max5 (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i)) := by
      have hfn : (fun i => mod9Q (sVert6 sk) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i))
          = (fun i => mod9Q (sVert3 sv) (sVert6Perm sk i) * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') (sVert6Perm sk i))) :=
        funext (fun i => by rw [mod9Q_sVert6 sk i, ha0 i])
      rw [hfn, max5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i * (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i))]
    have hm2 : max5 (fun i => 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i)
        = max5 (fun i => 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i) := by
      have hfn : (fun i => 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i)
          = (fun i => 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') (sVert6Perm sk i)) :=
        funext (fun i => by rw [ha0 i])
      rw [hfn, max5_perm (sVert6Perm sk) (fun i => 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') i)]
    rw [hsum1, hbr, hm1, hm2, mod9A3_sVert6 sk, mod9M3Tot_sVert6 sk]
  rw [hperm_eq]
  exact exc1Lin35_one_third_vert3 sv xb0 yc0'

/-- Integer kernel check for `H = {3, 5, 7}` `EXC_1^LIN` at `r = 1/14` (scaled by `18900`, bound `13570`). -/
private def checkExc1Lin357_int (sv : Fin 3) (xb0 xb1 : Fin 3) (yc0 yc1 : Fin 6) : Bool :=
  let s5 (i : Fin 5) : ℤ := 3 - allocOptInt xb0 yc0 i
  let s7 (i : Fin 5) : ℤ := 5 - allocOptInt xb1 yc1 i
  let s57 (i : Fin 5) : ℤ := s5 i * s7 i
  let L1350 : ℤ :=
    (∑ i : Fin 5, q90 sv i * (15 - s57 i))
    + a3_90 sv * 8 + (90 + m3Tot90 sv)
  let brCellA3 (f : Fin 5 → ℤ) : ℤ :=
    max (q90 sv 0 * f 0 + q90 sv 1 * f 1 + q90 sv 2 * f 2)
        (q90 sv 3 * f 3 + q90 sv 4 * f 4)
    + max5Int (fun i => q90 sv i * f i)
    + a3_90 sv * max5Int f
  let E1350 : ℤ :=
    brCellA3 s57
    + (∑ i : Fin 5, q90 sv i * s7 i)
    + (∑ i : Fin 5, q90 sv i * s5 i)
    + brCellA3 s7
    + brCellA3 s5
    + (90 + m3Tot90 sv)
  decide (14 * L1350 + E1350 ≤ 13570)

private lemma exc1Lin357_one_fourteenth_vert3 (sv : Fin 3) (xb0 xb1 : Fin 3) (yc0 yc1 : Fin 6) :
    mod9Case2_3 (sVert3 sv) (1 / 5) (vVert (1 / 3) xb0) (vVert (1 / 5) xb1)
        (wVert (1 / 3) yc0) (wVert (1 / 5) yc1)
      + (1 / 14) * exc1Lin357 (sVert3 sv) (vVert (1 / 3) xb0) (vVert (1 / 5) xb1)
        (wVert (1 / 3) yc0) (wVert (1 / 5) yc1) ≤ 1357 / 1890 := by
  have hchk : allFin 3 (fun a => allFin 3 (fun b0 => allFin 3 (fun b1 =>
      allFin 6 (fun c0 => allFin 6 (fun c1 => checkExc1Lin357_int a b0 b1 c0 c1))))) = true := by
    decide
  have htrue := of_decide_eq_true
    (allFin_true (allFin_true (allFin_true (allFin_true (allFin_true hchk sv) xb0) xb1) yc0) yc1)
  let s5 (i : Fin 5) : ℤ := 3 - allocOptInt xb0 yc0 i
  let s7 (i : Fin 5) : ℤ := 5 - allocOptInt xb1 yc1 i
  let s57 (i : Fin 5) : ℤ := s5 i * s7 i
  let brI (f : Fin 5 → ℤ) : ℤ :=
    max (q90 sv 0 * f 0 + q90 sv 1 * f 1 + q90 sv 2 * f 2)
        (q90 sv 3 * f 3 + q90 sv 4 * f 4)
    + max5Int (fun i => q90 sv i * f i)
    + a3_90 sv * max5Int f
  have hq : ((14 * ((∑ i : Fin 5, q90 sv i * (15 - s57 i)) + a3_90 sv * 8 + (90 + m3Tot90 sv))
      + (brI s57 + (∑ i : Fin 5, q90 sv i * s7 i) + (∑ i : Fin 5, q90 sv i * s5 i)
        + brI s7 + brI s5 + (90 + m3Tot90 sv)) : ℤ) : ℚ) ≤ (13570 : ℚ) := by
    exact_mod_cast htrue
  dsimp only [brI, s57, s5, s7] at hq
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sum, Int.cast_max,
    Int.cast_ofNat, max5Int_cast] at hq
  unfold mod9Case2_3 exc1Lin357
  dsimp only
  simp_rw [mod9Q_sVert3 sv, allocCell_vVert_wVert, mod9A3_sVert3 sv, mod9M3Tot_sVert3 sv]
  have hs5q : ∀ i : Fin 5, (1 : ℚ) - 1 / 3 * (allocOptInt xb0 yc0 i : ℚ) = (s5 i : ℚ) / 3 := by
    intro i; dsimp only [s5]; push_cast; ring
  have hs7q : ∀ i : Fin 5, (1 : ℚ) - 1 / 5 * (allocOptInt xb1 yc1 i : ℚ) = (s7 i : ℚ) / 5 := by
    intro i; dsimp only [s7]; push_cast; ring
  simp_rw [hs5q, hs7q]
  have hbr_rew : ∀ (D : ℚ) (f : Fin 5 → ℤ), (0 : ℚ) < D →
      (max ((q90 sv 0 : ℚ) / 90 * ((f 0 : ℚ) / D)
            + (q90 sv 1 : ℚ) / 90 * ((f 1 : ℚ) / D)
            + (q90 sv 2 : ℚ) / 90 * ((f 2 : ℚ) / D))
           ((q90 sv 3 : ℚ) / 90 * ((f 3 : ℚ) / D)
            + (q90 sv 4 : ℚ) / 90 * ((f 4 : ℚ) / D))
        + max5 (fun i => (q90 sv i : ℚ) / 90 * ((f i : ℚ) / D))
        + (a3_90 sv : ℚ) / 90 * max5 (fun i => (f i : ℚ) / D))
      = (max ((q90 sv 0 : ℚ) * (f 0 : ℚ) + (q90 sv 1 : ℚ) * (f 1 : ℚ) + (q90 sv 2 : ℚ) * (f 2 : ℚ))
             ((q90 sv 3 : ℚ) * (f 3 : ℚ) + (q90 sv 4 : ℚ) * (f 4 : ℚ))
        + max5 (fun i => (q90 sv i : ℚ) * (f i : ℚ))
        + (a3_90 sv : ℚ) * max5 (fun i => (f i : ℚ))) / (90 * D) := by
    intro D f hDpos
    have ha : (q90 sv 0 : ℚ) / 90 * ((f 0 : ℚ) / D)
        + (q90 sv 1 : ℚ) / 90 * ((f 1 : ℚ) / D)
        + (q90 sv 2 : ℚ) / 90 * ((f 2 : ℚ) / D)
        = ((q90 sv 0 : ℚ) * (f 0 : ℚ) + (q90 sv 1 : ℚ) * (f 1 : ℚ) + (q90 sv 2 : ℚ) * (f 2 : ℚ))
          * (90 * D)⁻¹ := by ring
    have hb : (q90 sv 3 : ℚ) / 90 * ((f 3 : ℚ) / D)
        + (q90 sv 4 : ℚ) / 90 * ((f 4 : ℚ) / D)
        = ((q90 sv 3 : ℚ) * (f 3 : ℚ) + (q90 sv 4 : ℚ) * (f 4 : ℚ)) * (90 * D)⁻¹ := by ring
    have hm1 : max ((q90 sv 0 : ℚ) / 90 * ((f 0 : ℚ) / D)
          + (q90 sv 1 : ℚ) / 90 * ((f 1 : ℚ) / D)
          + (q90 sv 2 : ℚ) / 90 * ((f 2 : ℚ) / D))
        ((q90 sv 3 : ℚ) / 90 * ((f 3 : ℚ) / D)
          + (q90 sv 4 : ℚ) / 90 * ((f 4 : ℚ) / D))
        = max ((q90 sv 0 : ℚ) * (f 0 : ℚ) + (q90 sv 1 : ℚ) * (f 1 : ℚ) + (q90 sv 2 : ℚ) * (f 2 : ℚ))
              ((q90 sv 3 : ℚ) * (f 3 : ℚ) + (q90 sv 4 : ℚ) * (f 4 : ℚ)) / (90 * D) := by
      rw [ha, hb, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (by positivity)), ← div_eq_mul_inv]
    have hm2 : max5 (fun i => (q90 sv i : ℚ) / 90 * ((f i : ℚ) / D))
        = max5 (fun i => (q90 sv i : ℚ) * (f i : ℚ)) / (90 * D) := by
      have hfn : (fun i => (q90 sv i : ℚ) / 90 * ((f i : ℚ) / D))
          = (fun i => ((q90 sv i : ℚ) * (f i : ℚ)) / (90 * D)) := by ext i; ring
      rw [hfn, max5_div_const_pos (by positivity)]
    have hm3 : max5 (fun i => (f i : ℚ) / D) = max5 (fun i => (f i : ℚ)) / D :=
      max5_div_const_pos hDpos
    rw [hm1, hm2, hm3]
    ring
  have hs57_fn : ∀ i : Fin 5, ((s5 i : ℚ) / 3) * ((s7 i : ℚ) / 5) = (s57 i : ℚ) / 15 := by
    intro i; dsimp only [s57]; push_cast; ring
  simp_rw [hs57_fn]
  have hL_sum :
      (∑ i : Fin 5, (q90 sv i : ℚ) / 90 * (1 - (s57 i : ℚ) / 15))
      = (∑ i : Fin 5, (q90 sv i : ℚ) * (15 - (s57 i : ℚ))) / 1350 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have ht5_sum : (1 / 3 : ℚ) * (∑ i : Fin 5, (q90 sv i : ℚ) / 90 * ((s7 i : ℚ) / 5))
      = (∑ i : Fin 5, (q90 sv i : ℚ) * (s7 i : ℚ)) / 1350 := by
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  have ht7_sum : (1 / 5 : ℚ) * (∑ i : Fin 5, (q90 sv i : ℚ) / 90 * ((s5 i : ℚ) / 3))
      = (∑ i : Fin 5, (q90 sv i : ℚ) * (s5 i : ℚ)) / 1350 := by
    rw [Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hL_sum, ht5_sum, ht7_sum,
      hbr_rew 15 s57 (by norm_num), hbr_rew 5 s7 (by norm_num), hbr_rew 3 s5 (by norm_num)]
  dsimp only [s57, s5, s7]
  push_cast at hq ⊢
  linarith

private lemma exc1Lin357_case2_bound {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 14)
    {s : Fin 5 → ℚ} {v₀ v₁ : Fin 2 → ℚ} {w₀ w₁ : Fin 5 → ℚ}
    (hs : Mod9CellWeights s) (hv₀ : ValidAlloc (1 / 3) v₀ w₀) (hv₁ : ValidAlloc (1 / 5) v₁ w₁) :
    mod9Case2_3 s (1 / 5) v₀ v₁ w₀ w₁ + r * exc1Lin357 s v₀ v₁ w₀ w₁
      ≤ 82 / 135 + (209 / 135) * r := by
  have haff : mod9Case2_3 s (1 / 5) v₀ v₁ w₀ w₁ + r * exc1Lin357 s v₀ v₁ w₀ w₁
      = mod9Case2_3 s (1 / 5) v₀ v₁ w₀ w₁ + exc1Lin357 s v₀ v₁ w₀ w₁ * r := by ring
  rw [haff]
  refine affine_le_on_Icc (by norm_num : (0 : ℚ) < 1 / 14) hr0 hr1 ?_ ?_
  · have h := mod9Case2_3_bound (by norm_num : (0 : ℚ) ≤ 1 / 5) (le_refl _) hs hv₀ hv₁
    linarith
  · have hgoal : (82 / 135 : ℚ) + (209 / 135) * (1 / 14) = 1357 / 1890 := by norm_num
    rw [hgoal, mul_comm (exc1Lin357 s v₀ v₁ w₀ w₁) (1 / 14)]
    -- Clear denominator M₃ > 0: convex in s, and coordinate-wise convex in v₀, w₀, v₁, w₁!
    let brN (x : Fin 5 → ℚ) (f : Fin 5 → ℚ) : ℚ :=
      max (x 0 * f 0 + x 1 * f 1 + x 2 * f 2) (x 3 * f 3 + x 4 * f 4)
      + max5 (fun i => x i * f i) + (1 / 18) * max5 f
    let num357 (x : Fin 5 → ℚ) (u₀ u₁ : Fin 5 → ℚ) : ℚ :=
      let s5 (i : Fin 5) : ℚ := 1 - u₀ i
      let s7 (i : Fin 5) : ℚ := 1 - u₁ i
      let s57 (i : Fin 5) : ℚ := s5 i * s7 i
      let m3N : ℚ := mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18
      (∑ i : Fin 5, x i * (1 - s57 i))
      + (1 / 18) * (1 / 3 + 1 / 5)
      + (1 / 15) * m3N
      + (1 / 14) * (brN x s57
        + (1 / 3) * (∑ i : Fin 5, x i * s7 i)
        + (1 / 5) * (∑ i : Fin 5, x i * s5 i)
        + (1 / 3) * brN x s7
        + (1 / 5) * brN x s5
        + (1 / 15) * m3N)
      - (1357 / 1890) * mod9M3 x
    have hnum_iff : ∀ (x : Fin 5 → ℚ) (hx : Mod9CellWeights x)
        (a0 a1 : Fin 2 → ℚ) (b0 b1 : Fin 5 → ℚ),
        mod9Case2_3 x (1 / 5) a0 a1 b0 b1 + (1 / 14) * exc1Lin357 x a0 a1 b0 b1 ≤ 1357 / 1890
        ↔ num357 x (allocCell a0 b0) (allocCell a1 b1) ≤ 0 := by
      intro x hx a0 a1 b0 b1
      have hmp := mod9M3_pos hx
      have hdiv_max : ∀ (f : Fin 5 → ℚ),
          max (f 0 / mod9M3 x + f 1 / mod9M3 x + f 2 / mod9M3 x)
              (f 3 / mod9M3 x + f 4 / mod9M3 x)
          = max (f 0 + f 1 + f 2) (f 3 + f 4) / mod9M3 x := by
        intro f
        have h1 : f 0 / mod9M3 x + f 1 / mod9M3 x + f 2 / mod9M3 x = (f 0 + f 1 + f 2) * (mod9M3 x)⁻¹ := by ring
        have h2 : f 3 / mod9M3 x + f 4 / mod9M3 x = (f 3 + f 4) * (mod9M3 x)⁻¹ := by ring
        rw [h1, h2, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hmp)), ← div_eq_mul_inv]
      have hbr_m : ∀ (f : Fin 5 → ℚ),
          (max (x 0 / mod9M3 x * f 0 + x 1 / mod9M3 x * f 1 + x 2 / mod9M3 x * f 2)
               (x 3 / mod9M3 x * f 3 + x 4 / mod9M3 x * f 4)
            + max5 (fun i => x i / mod9M3 x * f i)
            + (1 / 18) / mod9M3 x * max5 f) * mod9M3 x = brN x f := by
        intro f
        have hfa : ∀ i, x i / mod9M3 x * f i = (x i * f i) / mod9M3 x := fun i => by ring
        simp_rw [hfa]
        rw [hdiv_max (fun i => x i * f i), max5_div_const_pos hmp]
        dsimp only [brN]
        field_simp [ne_of_gt hmp]
      have hsum_m : ∀ (f : Fin 5 → ℚ),
          (∑ i : Fin 5, x i / mod9M3 x * f i) * mod9M3 x = ∑ i : Fin 5, x i * f i := by
        intro f; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by field_simp [ne_of_gt hmp])
      have htot_m : (1 + mod9M3Tot x) * mod9M3 x
          = mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18 := by
        unfold mod9M3Tot mod9Q mod9A3
        rw [hdiv_max x, max5_div_const_pos hmp]
        field_simp [ne_of_gt hmp]
        ring
      have hM : (mod9Case2_3 x (1 / 5) a0 a1 b0 b1 + (1 / 14) * exc1Lin357 x a0 a1 b0 b1) * mod9M3 x
          = num357 x (allocCell a0 b0) (allocCell a1 b1) + (1357 / 1890) * mod9M3 x := by
        unfold mod9Case2_3 exc1Lin357 num357 mod9Q mod9A3
        dsimp only
        have hs1 := hsum_m (fun i => 1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i))
        have hs2 := hsum_m (fun i => 1 - allocCell a1 b1 i)
        have hs3 := hsum_m (fun i => 1 - allocCell a0 b0 i)
        have hb1 := hbr_m (fun i => (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i))
        have hb2 := hbr_m (fun i => 1 - allocCell a1 b1 i)
        have hb3 := hbr_m (fun i => 1 - allocCell a0 b0 i)
        calc (_ + _) * mod9M3 x
            = (∑ i : Fin 5, x i / mod9M3 x * (1 - (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i))) * mod9M3 x
              + (1 / 18 / mod9M3 x * (1 / 3 + 1 / 5)) * mod9M3 x
              + (1 / 3 * (1 / 5)) * ((1 + mod9M3Tot x) * mod9M3 x)
              + (1 / 14) * (
                ((max (x 0 / mod9M3 x * ((1 - allocCell a0 b0 0) * (1 - allocCell a1 b1 0))
                      + x 1 / mod9M3 x * ((1 - allocCell a0 b0 1) * (1 - allocCell a1 b1 1))
                      + x 2 / mod9M3 x * ((1 - allocCell a0 b0 2) * (1 - allocCell a1 b1 2)))
                     (x 3 / mod9M3 x * ((1 - allocCell a0 b0 3) * (1 - allocCell a1 b1 3))
                      + x 4 / mod9M3 x * ((1 - allocCell a0 b0 4) * (1 - allocCell a1 b1 4)))
                  + max5 (fun i => x i / mod9M3 x * ((1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i)))
                  + 1 / 18 / mod9M3 x * max5 (fun i => (1 - allocCell a0 b0 i) * (1 - allocCell a1 b1 i))) * mod9M3 x)
                + (1 / 3) * ((∑ i : Fin 5, x i / mod9M3 x * (1 - allocCell a1 b1 i)) * mod9M3 x)
                + (1 / 5) * ((∑ i : Fin 5, x i / mod9M3 x * (1 - allocCell a0 b0 i)) * mod9M3 x)
                + (1 / 3) * ((max (x 0 / mod9M3 x * (1 - allocCell a1 b1 0) + x 1 / mod9M3 x * (1 - allocCell a1 b1 1) + x 2 / mod9M3 x * (1 - allocCell a1 b1 2))
                                  (x 3 / mod9M3 x * (1 - allocCell a1 b1 3) + x 4 / mod9M3 x * (1 - allocCell a1 b1 4))
                  + max5 (fun i => x i / mod9M3 x * (1 - allocCell a1 b1 i))
                  + 1 / 18 / mod9M3 x * max5 (fun i => 1 - allocCell a1 b1 i)) * mod9M3 x)
                + (1 / 5) * ((max (x 0 / mod9M3 x * (1 - allocCell a0 b0 0) + x 1 / mod9M3 x * (1 - allocCell a0 b0 1) + x 2 / mod9M3 x * (1 - allocCell a0 b0 2))
                                  (x 3 / mod9M3 x * (1 - allocCell a0 b0 3) + x 4 / mod9M3 x * (1 - allocCell a0 b0 4))
                  + max5 (fun i => x i / mod9M3 x * (1 - allocCell a0 b0 i))
                  + 1 / 18 / mod9M3 x * max5 (fun i => 1 - allocCell a0 b0 i)) * mod9M3 x)
                + (1 / 15) * ((1 + mod9M3Tot x) * mod9M3 x)) := by ring
          _ = _ := by
              rw [hs1, hs2, hs3, hb1, hb2, hb3, htot_m]
              field_simp [ne_of_gt hmp]
              ring
      constructor
      · intro h; have := mul_le_mul_of_nonneg_right h (le_of_lt hmp); linarith
      · intro h; exact le_of_mul_le_mul_right (by linarith) hmp
    rw [hnum_iff s hs]
    -- Helper: brN x f is convex in x for fixed f, and convex in affine f for fixed x!
    have hbrN_conv_x : ∀ (f : Fin 5 → ℚ), IsConvexQ (fun x : Fin 5 → ℚ => brN x f) := by
      intro f
      dsimp only [brN]
      refine isConvexQ_add (isConvexQ_add ?_ ?_) (isConvexQ_const _)
      · exact isConvexQ_max
          (isConvexQ_add (isConvexQ_add
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (f 0) (0 : Fin 5))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (f 1) (1 : Fin 5)))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (f 2) (2 : Fin 5)))
          (isConvexQ_add
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (f 3) (3 : Fin 5))
            (by simpa [mul_comm] using isConvexQ_mul_const_eval (f 4) (4 : Fin 5)))
      · exact isConvexQ_max5 (fun i => by simpa [mul_comm] using isConvexQ_mul_const_eval (f i) i)
    have hm3N_conv : IsConvexQ (fun x : Fin 5 → ℚ =>
        mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18) := by
      refine isConvexQ_add (isConvexQ_add (isConvexQ_add
        (isConvexQ_sum Finset.univ _ (fun i _ => isConvexQ_eval i)) ?_)
        (isConvexQ_max5 (fun i => isConvexQ_eval i))) (isConvexQ_const _)
      exact isConvexQ_max
        (isConvexQ_add (isConvexQ_add (isConvexQ_eval 0) (isConvexQ_eval 1)) (isConvexQ_eval 2))
        (isConvexQ_add (isConvexQ_eval 3) (isConvexQ_eval 4))
    -- Reduce s to sVert6 sk (build convexity piece by piece so elaboration is instant!)
    have hconv_s : IsConvexQ (fun x : Fin 5 → ℚ => num357 x (allocCell v₀ w₀) (allocCell v₁ w₁)) := by
      let s5 (i : Fin 5) : ℚ := 1 - allocCell v₀ w₀ i
      let s7 (i : Fin 5) : ℚ := 1 - allocCell v₁ w₁ i
      let s57 (i : Fin 5) : ℚ := s5 i * s7 i
      have hA : IsConvexQ (fun x : Fin 5 → ℚ => ∑ i : Fin 5, x i * (1 - s57 i)) :=
        isConvexQ_sum Finset.univ _ (fun i _ => by simpa [mul_comm] using isConvexQ_mul_const_eval (1 - s57 i) i)
      have hB : IsConvexQ (fun x : Fin 5 → ℚ => (1 / 15 : ℚ) * (mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18)) :=
        isConvexQ_mul_nonneg (by norm_num) hm3N_conv
      have hC1 : IsConvexQ (fun x : Fin 5 → ℚ => brN x s57) := hbrN_conv_x s57
      have hC2 : IsConvexQ (fun x : Fin 5 → ℚ => (1 / 3 : ℚ) * (∑ i : Fin 5, x i * s7 i)) :=
        isConvexQ_mul_nonneg (by norm_num)
          (isConvexQ_sum Finset.univ _ (fun i _ => by simpa [mul_comm] using isConvexQ_mul_const_eval (s7 i) i))
      have hC3 : IsConvexQ (fun x : Fin 5 → ℚ => (1 / 5 : ℚ) * (∑ i : Fin 5, x i * s5 i)) :=
        isConvexQ_mul_nonneg (by norm_num)
          (isConvexQ_sum Finset.univ _ (fun i _ => by simpa [mul_comm] using isConvexQ_mul_const_eval (s5 i) i))
      have hC4 : IsConvexQ (fun x : Fin 5 → ℚ => (1 / 3 : ℚ) * brN x s7) :=
        isConvexQ_mul_nonneg (by norm_num) (hbrN_conv_x s7)
      have hC5 : IsConvexQ (fun x : Fin 5 → ℚ => (1 / 5 : ℚ) * brN x s5) :=
        isConvexQ_mul_nonneg (by norm_num) (hbrN_conv_x s5)
      have hC : IsConvexQ (fun x : Fin 5 → ℚ => (1 / 14 : ℚ) *
          (brN x s57 + (1 / 3) * (∑ i : Fin 5, x i * s7 i) + (1 / 5) * (∑ i : Fin 5, x i * s5 i)
           + (1 / 3) * brN x s7 + (1 / 5) * brN x s5
           + (1 / 15) * (mod9M3 x + max (x 0 + x 1 + x 2) (x 3 + x 4) + max5 x + 1 / 18))) :=
        isConvexQ_mul_nonneg (by norm_num)
          (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add hC1 hC2) hC3) hC4) hC5) hB)
      exact isConvexQ_sub_affine
        (isConvexQ_add (isConvexQ_add (isConvexQ_add hA (isConvexQ_const _)) hB) hC)
        (fun x y t => by unfold mod9M3; simp only [Fin.sum_univ_five]; ring)
    refine convex_le_on_sSimplex hconv_s ?_ hs
    intro sk
    -- Helper: brN (sVert6 sk) f is convex whenever f i is affine in a variable (v or w)
    have hbrN_conv_aff : ∀ {α : Type} (f : Fin 5 → (α → ℚ) → ℚ),
        (∀ i a b t, f i (fun z => (1 - t) * a z + t * b z) = (1 - t) * f i a + t * f i b) →
        IsConvexQ (fun z : α → ℚ => brN (sVert6 sk) (fun i => f i z)) := by
      intro α f haff_f
      dsimp only [brN]
      have hflin : ∀ (c : ℚ) (i : Fin 5), IsConvexQ (fun z : α → ℚ => c * f i z) := by
        intro c i a b t _ _; dsimp only; rw [haff_f i a b t]; ring_nf; exact le_refl _
      refine isConvexQ_add (isConvexQ_add ?_ ?_) (isConvexQ_mul_nonneg (by norm_num) ?_)
      · exact isConvexQ_max
          (isConvexQ_add (isConvexQ_add (hflin _ 0) (hflin _ 1)) (hflin _ 2))
          (isConvexQ_add (hflin _ 3) (hflin _ 4))
      · exact isConvexQ_max5 (fun i => hflin _ i)
      · exact isConvexQ_max5 (fun i => by intro a b t _ _; rw [haff_f i a b t])
    -- Reduce v₀, w₀, v₁, w₁ sequentially!
    have hconv_v0 : IsConvexQ (fun v : Fin 2 → ℚ => num357 (sVert6 sk) (allocCell v w₀) (allocCell v₁ w₁)) := by
      dsimp only [num357]
      refine isConvexQ_sub_affine
        (isConvexQ_add (isConvexQ_add (isConvexQ_add
          (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
          (isConvexQ_const _)) (isConvexQ_const _))
          (isConvexQ_mul_nonneg (by norm_num)
            (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add
              (hbrN_conv_aff (α := Fin 2) (fun i v => (1 - allocCell v w₀ i) * (1 - allocCell v₁ w₁ i))
                (fun i a b t => by simp only [allocCell]; ring))
              (isConvexQ_const _))
              (isConvexQ_mul_nonneg (by norm_num)
                (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))))
              (isConvexQ_const _))
              (isConvexQ_mul_nonneg (by norm_num)
                (hbrN_conv_aff (α := Fin 2) (fun i v => 1 - allocCell v w₀ i) (fun i a b t => by simp only [allocCell]; ring))))
              (isConvexQ_const _))))
        (fun _ _ _ => by ring)
    refine convex_le_on_vSimplex (by norm_num) hconv_v0 ?_ hv₀.1 hv₀.2.1
    intro xb0
    have hconv_w0 : IsConvexQ (fun w : Fin 5 → ℚ =>
        num357 (sVert6 sk) (allocCell (vVert (1 / 3) xb0) w) (allocCell v₁ w₁)) := by
      dsimp only [num357]
      refine isConvexQ_sub_affine
        (isConvexQ_add (isConvexQ_add (isConvexQ_add
          (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
          (isConvexQ_const _)) (isConvexQ_const _))
          (isConvexQ_mul_nonneg (by norm_num)
            (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add
              (hbrN_conv_aff (α := Fin 5) (fun i w => (1 - allocCell (vVert (1 / 3) xb0) w i) * (1 - allocCell v₁ w₁ i))
                (fun i a b t => by simp only [allocCell]; ring))
              (isConvexQ_const _))
              (isConvexQ_mul_nonneg (by norm_num)
                (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))))
              (isConvexQ_const _))
              (isConvexQ_mul_nonneg (by norm_num)
                (hbrN_conv_aff (α := Fin 5) (fun i w => 1 - allocCell (vVert (1 / 3) xb0) w i) (fun i a b t => by simp only [allocCell]; ring))))
              (isConvexQ_const _))))
        (fun _ _ _ => by ring)
    refine convex_le_on_wSimplex (by norm_num) hconv_w0 ?_ hv₀.2.2.1 hv₀.2.2.2
    intro yc0
    have hconv_v1 : IsConvexQ (fun v : Fin 2 → ℚ =>
        num357 (sVert6 sk) (allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0)) (allocCell v w₁)) := by
      dsimp only [num357]
      refine isConvexQ_sub_affine
        (isConvexQ_add (isConvexQ_add (isConvexQ_add
          (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
          (isConvexQ_const _)) (isConvexQ_const _))
          (isConvexQ_mul_nonneg (by norm_num)
            (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add
              (hbrN_conv_aff (α := Fin 2) (fun i v => (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i) * (1 - allocCell v w₁ i))
                (fun i a b t => by simp only [allocCell]; ring))
              (isConvexQ_mul_nonneg (by norm_num)
                (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))))
              (isConvexQ_const _))
              (isConvexQ_mul_nonneg (by norm_num)
                (hbrN_conv_aff (α := Fin 2) (fun i v => 1 - allocCell v w₁ i) (fun i a b t => by simp only [allocCell]; ring))))
              (isConvexQ_const _))
              (isConvexQ_const _))))
        (fun _ _ _ => by ring)
    refine convex_le_on_vSimplex (by norm_num) hconv_v1 ?_ hv₁.1 hv₁.2.1
    intro xb1
    have hconv_w1 : IsConvexQ (fun w : Fin 5 → ℚ =>
        num357 (sVert6 sk) (allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0))
          (allocCell (vVert (1 / 5) xb1) w)) := by
      dsimp only [num357]
      refine isConvexQ_sub_affine
        (isConvexQ_add (isConvexQ_add (isConvexQ_add
          (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))
          (isConvexQ_const _)) (isConvexQ_const _))
          (isConvexQ_mul_nonneg (by norm_num)
            (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add (isConvexQ_add
              (hbrN_conv_aff (α := Fin 5) (fun i w => (1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i)
                  * (1 - allocCell (vVert (1 / 5) xb1) w i))
                (fun i a b t => by simp only [allocCell]; ring))
              (isConvexQ_mul_nonneg (by norm_num)
                (isConvexQ_sum Finset.univ _ (fun i _ => by unfold allocCell; intro a b t _ _; ring_nf; exact le_refl _))))
              (isConvexQ_const _))
              (isConvexQ_mul_nonneg (by norm_num)
                (hbrN_conv_aff (α := Fin 5) (fun i w => 1 - allocCell (vVert (1 / 5) xb1) w i) (fun i a b t => by simp only [allocCell]; ring))))
              (isConvexQ_const _))
              (isConvexQ_const _))))
        (fun _ _ _ => by ring)
    refine convex_le_on_wSimplex (by norm_num) hconv_w1 ?_ hv₁.2.2.1 hv₁.2.2.2
    intro yc1
    rw [← hnum_iff (sVert6 sk) (sVert6_valid sk)]
    let sv := sVert6To3 sk
    rcases sVert6_perm_wOpt sk (1 / 3) yc0 with ⟨yc0', hyc0'⟩
    rcases sVert6_perm_wOpt sk (1 / 5) yc1 with ⟨yc1', hyc1'⟩
    have hperm_eq :
        mod9Case2_3 (sVert6 sk) (1 / 5) (vVert (1 / 3) xb0) (vVert (1 / 5) xb1)
          (wVert (1 / 3) yc0) (wVert (1 / 5) yc1)
        + (1 / 14) * exc1Lin357 (sVert6 sk) (vVert (1 / 3) xb0) (vVert (1 / 5) xb1)
          (wVert (1 / 3) yc0) (wVert (1 / 5) yc1)
        = mod9Case2_3 (sVert3 sv) (1 / 5) (vVert (1 / 3) xb0) (vVert (1 / 5) xb1)
          (wVert (1 / 3) yc0') (wVert (1 / 5) yc1')
        + (1 / 14) * exc1Lin357 (sVert3 sv) (vVert (1 / 3) xb0) (vVert (1 / 5) xb1)
          (wVert (1 / 3) yc0') (wVert (1 / 5) yc1') := by
      have ha0 : ∀ i, allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) i
          = allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') (sVert6Perm sk i) := fun i => by
        rw [allocCell_perm sk, hyc0']
      have ha1 : ∀ i, allocCell (vVert (1 / 5) xb1) (wVert (1 / 5) yc1) i
          = allocCell (vVert (1 / 5) xb1) (wVert (1 / 5) yc1') (sVert6Perm sk i) := fun i => by
        rw [allocCell_perm sk, hyc1']
      have hsum_p : ∀ (f f' : Fin 5 → ℚ), (∀ i, f i = f' (sVert6Perm sk i)) →
          (∑ i : Fin 5, mod9Q (sVert6 sk) i * f i) = ∑ i : Fin 5, mod9Q (sVert3 sv) i * f' i := by
        intro f f' hf
        rw [← sum_fin5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i * f' i)]
        refine Finset.sum_congr rfl (fun i _ => by rw [mod9Q_sVert6 sk i, hf i])
      have hbr_p : ∀ (f f' : Fin 5 → ℚ), (∀ i, f i = f' (sVert6Perm sk i)) →
          max (mod9Q (sVert6 sk) 0 * f 0 + mod9Q (sVert6 sk) 1 * f 1 + mod9Q (sVert6 sk) 2 * f 2)
              (mod9Q (sVert6 sk) 3 * f 3 + mod9Q (sVert6 sk) 4 * f 4)
          = max (mod9Q (sVert3 sv) 0 * f' 0 + mod9Q (sVert3 sv) 1 * f' 1 + mod9Q (sVert3 sv) 2 * f' 2)
                (mod9Q (sVert3 sv) 3 * f' 3 + mod9Q (sVert3 sv) 4 * f' 4) := by
        intro f f' hf
        have hfn : ∀ i, mod9Q (sVert6 sk) i * f i = mod9Q (sVert3 sv) (sVert6Perm sk i) * f' (sVert6Perm sk i) :=
          fun i => by rw [mod9Q_sVert6 sk i, hf i]
        simp_rw [hfn]
        rw [(branch_sum_perm sk (fun i => mod9Q (sVert3 sv) i * f' i)).1,
            (branch_sum_perm sk (fun i => mod9Q (sVert3 sv) i * f' i)).2]
      have hm1_p : ∀ (f f' : Fin 5 → ℚ), (∀ i, f i = f' (sVert6Perm sk i)) →
          max5 (fun i => mod9Q (sVert6 sk) i * f i) = max5 (fun i => mod9Q (sVert3 sv) i * f' i) := by
        intro f f' hf
        have hfn : (fun i => mod9Q (sVert6 sk) i * f i)
            = (fun i => mod9Q (sVert3 sv) (sVert6Perm sk i) * f' (sVert6Perm sk i)) :=
          funext (fun i => by rw [mod9Q_sVert6 sk i, hf i])
        rw [hfn, max5_perm (sVert6Perm sk) (fun i => mod9Q (sVert3 sv) i * f' i)]
      have hm2_p : ∀ (f f' : Fin 5 → ℚ), (∀ i, f i = f' (sVert6Perm sk i)) →
          max5 f = max5 f' := by
        intro f f' hf
        have hfn : f = (fun i => f' (sVert6Perm sk i)) := funext hf
        rw [hfn, max5_perm (sVert6Perm sk) f']
      let g5 (j : Fin 5) : ℚ := 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0) j
      let g5' (j : Fin 5) : ℚ := 1 - allocCell (vVert (1 / 3) xb0) (wVert (1 / 3) yc0') j
      let g7 (j : Fin 5) : ℚ := 1 - allocCell (vVert (1 / 5) xb1) (wVert (1 / 5) yc1) j
      let g7' (j : Fin 5) : ℚ := 1 - allocCell (vVert (1 / 5) xb1) (wVert (1 / 5) yc1') j
      let g57 (j : Fin 5) : ℚ := g5 j * g7 j
      let g57' (j : Fin 5) : ℚ := g5' j * g7' j
      let g1m57 (j : Fin 5) : ℚ := 1 - g57 j
      let g1m57' (j : Fin 5) : ℚ := 1 - g57' j
      have hf5 : ∀ i, g5 i = g5' (sVert6Perm sk i) := fun i => by dsimp only [g5, g5']; rw [ha0 i]
      have hf7 : ∀ i, g7 i = g7' (sVert6Perm sk i) := fun i => by dsimp only [g7, g7']; rw [ha1 i]
      have hf57 : ∀ i, g57 i = g57' (sVert6Perm sk i) := fun i => by dsimp only [g57, g57']; rw [hf5 i, hf7 i]
      have hf1m57 : ∀ i, g1m57 i = g1m57' (sVert6Perm sk i) := fun i => by dsimp only [g1m57, g1m57']; rw [hf57 i]
      have hs1m57 := hsum_p g1m57 g1m57' hf1m57
      have hs7 := hsum_p g7 g7' hf7
      have hs5 := hsum_p g5 g5' hf5
      have hb57 := hbr_p g57 g57' hf57
      have hb7 := hbr_p g7 g7' hf7
      have hb5 := hbr_p g5 g5' hf5
      have hm1_57 := hm1_p g57 g57' hf57
      have hm1_7 := hm1_p g7 g7' hf7
      have hm1_5 := hm1_p g5 g5' hf5
      have hm2_57 := hm2_p g57 g57' hf57
      have hm2_7 := hm2_p g7 g7' hf7
      have hm2_5 := hm2_p g5 g5' hf5
      dsimp only [g1m57, g1m57', g57, g57', g7, g7', g5, g5'] at hs1m57 hs7 hs5 hb57 hb7 hb5 hm1_57 hm1_7 hm1_5 hm2_57 hm2_7 hm2_5
      unfold mod9Case2_3 exc1Lin357
      dsimp only
      rw [hs1m57, hs7, hs5, hb57, hb7, hb5, hm1_57, hm1_7, hm1_5, hm2_57, hm2_7, hm2_5,
          mod9A3_sVert6 sk, mod9M3Tot_sVert6 sk]
    rw [hperm_eq]
    exact exc1Lin357_one_fourteenth_vert3 sv xb0 xb1 yc0' yc1'

private theorem live_excess_coupling_proof : LiveExcessCouplingProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS d x
    have hnat := countHits_le_succ_proper S hS d x
    have hq : ((countHitsAtMod S d x : ℕ) : ℚ) ≤ 1 + ((countProperHitsAtMod S d x : ℕ) : ℚ) := by
      exact_mod_cast hnat
    exact max_le (Nat.cast_nonneg _) (by linarith)
  · intro r hr0 hr1
    refine ⟨by linarith, by linarith, ?_⟩
    intro s v₀ w₀ hs hv₀
    exact exc1Lin35_case2_bound hr0 hr1 hs hv₀
  · intro r hr0 hr1
    refine ⟨by linarith, by linarith, ?_⟩
    intro s v₀ v₁ w₀ w₁ hs hv₀ hv₁
    exact exc1Lin357_case2_bound hr0 hr1 hs hv₀ hv₁

-- ============================================================================
-- Part 4: 4-Line Rearrangement + AM-GM `PC_max` (`PairwiseCoprimeMaxProp`)
-- ============================================================================

private lemma finite_inv_sq_tail_le (B : ℕ) (F : Finset ℕ) (hB : 1 ≤ B)
    (hF : ∀ q ∈ F, B < q) :
    (∑ q ∈ F, (1 : ℚ) / ((q : ℚ) ^ 2)) ≤ 1 / (B : ℚ) := by
  let M : ℕ := F.sup id + B
  have hsub : F ⊆ Finset.Icc (B + 1) M := by
    intro q hq
    refine Finset.mem_Icc.mpr ⟨by have := hF q hq; omega, ?_⟩
    have hle : q ≤ F.sup id := Finset.le_sup (f := id) hq
    dsimp only [M]; omega
  have h1 : (∑ q ∈ F, (1 : ℚ) / ((q : ℚ) ^ 2))
      ≤ ∑ n ∈ Finset.Icc (B + 1) M, (1 : ℚ) / ((n : ℚ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 : (∑ n ∈ Finset.Icc (B + 1) M, (1 : ℚ) / ((n : ℚ) ^ 2))
      ≤ ∑ n ∈ Finset.Icc (B + 1) M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have hpos1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
    have hpos2 : (0 : ℚ) < (n : ℚ) := by linarith
    have hdiff : (1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ) = 1 / (((n : ℚ) - 1) * (n : ℚ)) := by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2) (by nlinarith)
  have htel : ∀ k : ℕ,
      (∑ n ∈ Finset.Icc (B + 1) (B + k), ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)))
      = 1 / (B : ℚ) - 1 / ((B + k : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero =>
      have hemp : Finset.Icc (B + 1) (B + 0) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]; simp
    | succ k ih =>
      have hsplit : Finset.Icc (B + 1) (B + (k + 1)) = insert (B + k + 1) (Finset.Icc (B + 1) (B + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : B + k + 1 ∉ Finset.Icc (B + 1) (B + k) := by simp
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      push_cast
      ring
  have hM_eq : M = B + F.sup id := by dsimp only [M]; omega
  have h3 : (∑ n ∈ Finset.Icc (B + 1) M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)))
      ≤ 1 / (B : ℚ) := by
    rw [hM_eq, htel (F.sup id)]
    have : (0 : ℚ) ≤ 1 / ((B + F.sup id : ℕ) : ℚ) := by positivity
    linarith
  exact le_trans h1 (le_trans h2 h3)

private lemma exactPrimePowerCap_le_two_primes (c₁ : ℕ → ℚ) (d q₁ q₂ : ℕ)
    (hc₁ : ∀ q, 0 ≤ c₁ q ∧ c₁ q ≤ 1) (hd : d ≠ 0)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (hd₁ : q₁ ∣ d) (hd₂ : q₂ ∣ d) :
    exactPrimePowerCap c₁ d ≤ c₁ q₁ * c₁ q₂ := by
  unfold exactPrimePowerCap
  have hm₁ : q₁ ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq₁, hd₁, hd⟩
  have hm₂ : q₂ ∈ d.primeFactors.erase q₁ := Finset.mem_erase.mpr ⟨hne.symm, Nat.mem_primeFactors.mpr ⟨hq₂, hd₂, hd⟩⟩
  rw [← Finset.mul_prod_erase _ _ hm₁, ← Finset.mul_prod_erase _ _ hm₂]
  have hterm_le1 : ∀ p ∈ d.primeFactors,
      0 ≤ c₁ p / (p : ℚ) ^ (d.factorization p - 1) ∧ c₁ p / (p : ℚ) ^ (d.factorization p - 1) ≤ 1 := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpow_ge1 : (1 : ℚ) ≤ (p : ℚ) ^ (d.factorization p - 1) := by
      have : 1 ≤ p ^ (d.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
      exact_mod_cast this
    refine ⟨div_nonneg (hc₁ p).1 (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith [(hc₁ p).2]
  have hrest_le1 : ∏ p ∈ (d.primeFactors.erase q₁).erase q₂, c₁ p / (p : ℚ) ^ (d.factorization p - 1) ≤ 1 := by
    have hsub : (d.primeFactors.erase q₁).erase q₂ ⊆ d.primeFactors :=
      Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ c₁ p / (p : ℚ) ^ (d.factorization p - 1)
          ∧ c₁ p / (p : ℚ) ^ (d.factorization p - 1) ≤ 1) →
        ∏ p ∈ s, c₁ p / (p : ℚ) ^ (d.factorization p - 1) ≤ 1 := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha' := hs a (Finset.mem_insert_self a s)
        have ih' := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        have hnn : 0 ≤ ∏ p ∈ s, c₁ p / (p : ℚ) ^ (d.factorization p - 1) :=
          Finset.prod_nonneg (fun p hp => (hs p (Finset.mem_insert_of_mem hp)).1)
        nlinarith
    exact hprod_le _ (fun p hp => hterm_le1 p (hsub hp))
  have hq1_le : c₁ q₁ / (q₁ : ℚ) ^ (d.factorization q₁ - 1) ≤ c₁ q₁ := by
    have h1 : (1 : ℚ) ≤ (q₁ : ℚ) ^ (d.factorization q₁ - 1) := by
      exact_mod_cast Nat.one_le_pow (d.factorization q₁ - 1) q₁ hq₁.pos
    exact div_le_self (hc₁ q₁).1 h1
  have hq2_le : c₁ q₂ / (q₂ : ℚ) ^ (d.factorization q₂ - 1) ≤ c₁ q₂ := by
    have h1 : (1 : ℚ) ≤ (q₂ : ℚ) ^ (d.factorization q₂ - 1) := by
      exact_mod_cast Nat.one_le_pow (d.factorization q₂ - 1) q₂ hq₂.pos
    exact div_le_self (hc₁ q₂).1 h1
  have h1_nn : 0 ≤ c₁ q₁ / (q₁ : ℚ) ^ (d.factorization q₁ - 1) := (hterm_le1 q₁ hm₁).1
  have h2_nn : 0 ≤ c₁ q₂ / (q₂ : ℚ) ^ (d.factorization q₂ - 1) :=
    (hterm_le1 q₂ (Nat.mem_primeFactors.mpr ⟨hq₂, hd₂, hd⟩)).1
  have hrest_nn : 0 ≤ ∏ p ∈ (d.primeFactors.erase q₁).erase q₂, c₁ p / (p : ℚ) ^ (d.factorization p - 1) :=
    Finset.prod_nonneg (fun p hp =>
      (hterm_le1 p (Finset.erase_subset _ _ (Finset.erase_subset _ _ hp))).1)
  have hstep1 : c₁ q₁ / (q₁ : ℚ) ^ (d.factorization q₁ - 1)
      * (c₁ q₂ / (q₂ : ℚ) ^ (d.factorization q₂ - 1)
        * ∏ p ∈ (d.primeFactors.erase q₁).erase q₂, c₁ p / (p : ℚ) ^ (d.factorization p - 1))
      ≤ c₁ q₁ / (q₁ : ℚ) ^ (d.factorization q₁ - 1) * (c₁ q₂ / (q₂ : ℚ) ^ (d.factorization q₂ - 1)) := by
    have : c₁ q₂ / (q₂ : ℚ) ^ (d.factorization q₂ - 1)
        * ∏ p ∈ (d.primeFactors.erase q₁).erase q₂, c₁ p / (p : ℚ) ^ (d.factorization p - 1)
        ≤ c₁ q₂ / (q₂ : ℚ) ^ (d.factorization q₂ - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_left this h1_nn
  exact le_trans hstep1 (mul_le_mul hq1_le hq2_le h2_nn (hc₁ q₁).1)

/-- Abstract consecutive pair sum on a list of rationals. -/
private def hiPairSumQ (c_cut : ℚ) : List ℚ → ℚ
  | [] => 0
  | [a] => a * c_cut
  | a :: b :: rest => a * b + hiPairSumQ c_cut rest

private lemma hiPairSum_eq_map (c₁ : ℕ → ℚ) (c_cut : ℚ) :
    ∀ L : List ℕ, hiPairSum c₁ c_cut L = hiPairSumQ c_cut (L.map c₁)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    simp only [hiPairSum, List.map_cons, hiPairSumQ, hiPairSum_eq_map c₁ c_cut rest]

/-- Multiset of all `2 * |P|` endpoints of a matching `P : List (ℚ × ℚ)`. -/
private def matchEndpoints (P : List (ℚ × ℚ)) : Multiset ℚ :=
  ((P.map Prod.fst : List ℚ) : Multiset ℚ) + ((P.map Prod.snd : List ℚ) : Multiset ℚ)

private def matchWeight (P : List (ℚ × ℚ)) : ℚ :=
  (P.map (fun p => p.1 * p.2)).sum

private lemma multiset_le_of_cons_le_cons {a : ℚ} {s t : Multiset ℚ}
    (h : a ::ₘ s ≤ a ::ₘ t) : s ≤ t := by
  rw [Multiset.le_iff_count] at h ⊢
  intro x
  have hx := h x
  by_cases hxa : x = a
  · subst hxa; simp only [Multiset.count_cons_self] at hx; omega
  · simp only [Multiset.count_cons_of_ne hxa] at hx; exact hx

private lemma matchEndpoints_cons (p : ℚ × ℚ) (P : List (ℚ × ℚ)) :
    matchEndpoints (p :: P) = p.1 ::ₘ p.2 ::ₘ matchEndpoints P := by
  unfold matchEndpoints
  simp only [List.map_cons, ← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
  exact Multiset.cons_swap _ _ _

private lemma matchWeight_cons (p : ℚ × ℚ) (P : List (ℚ × ℚ)) :
    matchWeight (p :: P) = p.1 * p.2 + matchWeight P := by
  simp [matchWeight]

private lemma matchWeight_le_half_sq_sum (P : List (ℚ × ℚ)) :
    matchWeight P ≤ (1 / 2) * ((matchEndpoints P).map (fun x => x ^ 2)).sum := by
  induction P with
  | nil => simp [matchWeight, matchEndpoints]
  | cons p P ih =>
    rw [matchWeight_cons, matchEndpoints_cons]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hamgm : p.1 * p.2 ≤ (1 / 2) * (p.1 ^ 2 + p.2 ^ 2) := by
      have : 0 ≤ (p.1 - p.2) ^ 2 := sq_nonneg _
      linarith
    linarith

private lemma multiset_sq_sum_mono {M₁ M₂ : Multiset ℚ} (hle : M₁ ≤ M₂) :
    (M₁.map (fun x => x ^ 2)).sum ≤ (M₂.map (fun x => x ^ 2)).sum := by
  rcases Multiset.le_iff_exists_add.mp hle with ⟨D, rfl⟩
  rw [Multiset.map_add, Multiset.sum_add]
  have hnn : 0 ≤ (D.map (fun x => x ^ 2)).sum := by
    refine Multiset.sum_nonneg ?_
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨x, _, rfl⟩
    exact sq_nonneg x
  linarith

/-- Extract a pair containing `x` from `P` when `x ∈ matchEndpoints P`. -/
private lemma extract_pair_with {x : ℚ} :
    ∀ (P : List (ℚ × ℚ)), x ∈ matchEndpoints P →
      ∃ (y : ℚ) (P' : List (ℚ × ℚ)),
        matchWeight P = x * y + matchWeight P'
        ∧ matchEndpoints P = x ::ₘ y ::ₘ matchEndpoints P'
  | [], hx => by simp [matchEndpoints] at hx
  | p :: P, hx => by
    rw [matchEndpoints_cons] at hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact ⟨p.2, P, matchWeight_cons p P, matchEndpoints_cons p P⟩
    · rcases Multiset.mem_cons.mp hx' with rfl | hx''
      · refine ⟨p.1, P, ?_, ?_⟩
        · rw [matchWeight_cons, mul_comm]
        · rw [matchEndpoints_cons, Multiset.cons_swap]
      · rcases extract_pair_with P hx'' with ⟨y, P', hw, he⟩
        refine ⟨y, p :: P', ?_, ?_⟩
        · rw [matchWeight_cons, matchWeight_cons, hw]; ring
        · rw [matchEndpoints_cons, matchEndpoints_cons, he]
          simp only [← Multiset.singleton_add]
          ac_rfl

/-- Unified 4-case Rearrangement + Cross-Pair + AM-GM Matching Theorem by induction on `L.length`! -/
private lemma rearrangement_amgm_matching (c_cut : ℚ) (hcut : 0 ≤ c_cut) :
    ∀ (n : ℕ) (L : List ℚ), L.length ≤ n →
      L.Pairwise (fun x y => y ≤ x) →
      (∀ x ∈ L, c_cut ≤ x) →
      ∀ (B_lo : Multiset ℚ), (∀ b ∈ B_lo, 0 ≤ b ∧ b ≤ c_cut) →
      ∀ (P : List (ℚ × ℚ)), matchEndpoints P ≤ (L : Multiset ℚ) + B_lo →
        matchWeight P ≤ hiPairSumQ c_cut L + (1 / 2) * (B_lo.map (fun b => b ^ 2)).sum := by
  intro n
  induction n with
  | zero =>
    intro L hlen _ _ B_lo _ P hsub
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL
    simp only [hiPairSumQ, Multiset.coe_nil, zero_add] at hsub ⊢
    exact le_trans (matchWeight_le_half_sq_sum P)
      (mul_le_mul_of_nonneg_left (multiset_sq_sum_mono hsub) (by norm_num))
  | succ n ih =>
    intro L hlen hpw hLge B_lo hBlo P hsub
    match L with
    | [] =>
      simp only [hiPairSumQ, Multiset.coe_nil, zero_add] at hsub ⊢
      exact le_trans (matchWeight_le_half_sq_sum P)
        (mul_le_mul_of_nonneg_left (multiset_sq_sum_mono hsub) (by norm_num))
    | [a] =>
      simp only [hiPairSumQ]
      have ha_ge : c_cut ≤ a := hLge a (by simp)
      have ha_nn : 0 ≤ a := le_trans hcut ha_ge
      by_cases hmem : a ∈ matchEndpoints P
      · rcases extract_pair_with P hmem with ⟨y, P', hw, he⟩
        rw [he] at hsub
        simp only [Multiset.coe_singleton, Multiset.singleton_add] at hsub
        have hsub' : y ::ₘ matchEndpoints P' ≤ B_lo := multiset_le_of_cons_le_cons hsub
        have hy_mem : y ∈ B_lo := Multiset.mem_of_le hsub' (Multiset.mem_cons_self y _)
        have hy_le : y ≤ c_cut := (hBlo y hy_mem).2
        have hP'_sub : matchEndpoints P' ≤ B_lo := le_trans (Multiset.le_cons_self _ _) hsub'
        have hP'_le : matchWeight P' ≤ (1 / 2) * (B_lo.map (fun b => b ^ 2)).sum :=
          le_trans (matchWeight_le_half_sq_sum P')
            (mul_le_mul_of_nonneg_left (multiset_sq_sum_mono hP'_sub) (by norm_num))
        rw [hw]
        have hay : a * y ≤ a * c_cut := mul_le_mul_of_nonneg_left hy_le ha_nn
        linarith
      · have hP_sub : matchEndpoints P ≤ B_lo := by
          rw [Multiset.le_iff_count] at hsub ⊢
          intro z
          by_cases hza : z = a
          · subst hza
            have hc0 : Multiset.count z (matchEndpoints P) = 0 := Multiset.count_eq_zero.mpr hmem
            rw [hc0]; exact Nat.zero_le _
          · have h1 := hsub z
            simp only [Multiset.coe_singleton, Multiset.singleton_add,
              Multiset.count_cons_of_ne hza] at h1
            exact h1
        have hP_le : matchWeight P ≤ (1 / 2) * (B_lo.map (fun b => b ^ 2)).sum :=
          le_trans (matchWeight_le_half_sq_sum P)
            (mul_le_mul_of_nonneg_left (multiset_sq_sum_mono hP_sub) (by norm_num))
        have hac : 0 ≤ a * c_cut := mul_nonneg ha_nn hcut
        linarith
    | a :: b :: rest =>
      simp only [hiPairSumQ]
      rcases List.pairwise_cons.mp hpw with ⟨ha_top, hpw_b⟩
      rcases List.pairwise_cons.mp hpw_b with ⟨hb_top, hpw_rest⟩
      have hba : b ≤ a := ha_top b (by simp)
      have ha_ge : c_cut ≤ a := hLge a (by simp)
      have hb_ge : c_cut ≤ b := hLge b (by simp)
      have ha_nn : 0 ≤ a := le_trans hcut ha_ge
      have hb_nn : 0 ≤ b := le_trans hcut hb_ge
      have hrest_le_b : ∀ z ∈ (rest : Multiset ℚ) + B_lo, z ≤ b := by
        intro z hz
        rcases Multiset.mem_add.mp hz with hzr | hzb
        · exact hb_top z (Multiset.mem_coe.mp hzr)
        · exact le_trans (hBlo z hzb).2 hb_ge
      have hrest_len : rest.length ≤ n := by simp at hlen; omega
      have hrest_ge : ∀ x ∈ rest, c_cut ≤ x := fun x hx => hLge x (by simp [hx])
      have hsub_cons : matchEndpoints P ≤ a ::ₘ b ::ₘ ((rest : Multiset ℚ) + B_lo) := by
        simpa only [← Multiset.cons_coe, Multiset.cons_add] using hsub
      by_cases ha_in : a ∈ matchEndpoints P
      · rcases extract_pair_with P ha_in with ⟨z₁, P₁, hw₁, he₁⟩
        rw [he₁] at hsub_cons
        have hsub₁ : z₁ ::ₘ matchEndpoints P₁ ≤ b ::ₘ ((rest : Multiset ℚ) + B_lo) :=
          multiset_le_of_cons_le_cons hsub_cons
        by_cases hzb : z₁ = b
        · -- Case 3: (a, b) is already a pair!
          subst hzb
          have hsub₂ : matchEndpoints P₁ ≤ (rest : Multiset ℚ) + B_lo :=
            multiset_le_of_cons_le_cons hsub₁
          have hih := ih rest hrest_len hpw_rest hrest_ge B_lo hBlo P₁ hsub₂
          rw [hw₁]; linarith
        · -- z₁ ≠ b, so z₁ ∈ rest + B_lo (hence z₁ ≤ b!)
          have hz1_mem : z₁ ∈ (rest : Multiset ℚ) + B_lo := by
            have hm := Multiset.mem_of_le hsub₁ (Multiset.mem_cons_self z₁ _)
            rcases Multiset.mem_cons.mp hm with rfl | hrest
            · exact absurd rfl hzb
            · exact hrest
          have hz1_le_b : z₁ ≤ b := hrest_le_b z₁ hz1_mem
          by_cases hb_in : b ∈ matchEndpoints P₁
          · -- Case 4: a paired with z₁, b paired with z₂ -> swap to (a, b) and (z₁, z₂)!
            rcases extract_pair_with P₁ hb_in with ⟨z₂, P₂, hw₂, he₂⟩
            rw [he₂] at hsub₁
            have hsub₂ : z₁ ::ₘ z₂ ::ₘ matchEndpoints P₂ ≤ (rest : Multiset ℚ) + B_lo := by
              rw [Multiset.cons_swap z₁ b] at hsub₁
              exact multiset_le_of_cons_le_cons hsub₁
            have hz2_mem : z₂ ∈ (rest : Multiset ℚ) + B_lo :=
              Multiset.mem_of_le hsub₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self z₂ _))
            have hz2_le_a : z₂ ≤ a := le_trans (hrest_le_b z₂ hz2_mem) hba
            have hswap_ep : matchEndpoints ((z₁, z₂) :: P₂) ≤ (rest : Multiset ℚ) + B_lo := by
              rw [matchEndpoints_cons]; exact hsub₂
            have hih := ih rest hrest_len hpw_rest hrest_ge B_lo hBlo ((z₁, z₂) :: P₂) hswap_ep
            rw [matchWeight_cons] at hih
            have hrearr : a * z₁ + b * z₂ ≤ a * b + z₁ * z₂ := by nlinarith
            rw [hw₁, hw₂]; linarith
          · -- Case 2a: a paired with z₁ ≤ b, b unused!
            have hsub₂ : matchEndpoints P₁ ≤ (rest : Multiset ℚ) + B_lo := by
              have hP1_le : matchEndpoints P₁ ≤ b ::ₘ ((rest : Multiset ℚ) + B_lo) :=
                le_trans (Multiset.le_cons_self _ _) hsub₁
              rw [Multiset.le_iff_count] at hP1_le ⊢
              intro z
              by_cases hz : z = b
              · subst hz
                rw [Multiset.count_eq_zero.mpr hb_in]; exact Nat.zero_le _
              · have h1 := hP1_le z
                rw [Multiset.count_cons_of_ne hz] at h1
                exact h1
            have hih := ih rest hrest_len hpw_rest hrest_ge B_lo hBlo P₁ hsub₂
            have haz : a * z₁ ≤ a * b := mul_le_mul_of_nonneg_left hz1_le_b ha_nn
            rw [hw₁]; linarith
      · -- a ∉ matchEndpoints P
        have hsub_noa : matchEndpoints P ≤ b ::ₘ ((rest : Multiset ℚ) + B_lo) := by
          rw [Multiset.le_iff_count] at hsub_cons ⊢
          intro z
          by_cases hza : z = a
          · subst hza; rw [Multiset.count_eq_zero.mpr ha_in]; exact Nat.zero_le _
          · have h1 := hsub_cons z; rw [Multiset.count_cons_of_ne hza] at h1; exact h1
        by_cases hb_in : b ∈ matchEndpoints P
        · -- Case 2b: b paired with z₂ ≤ b ≤ a, a unused!
          rcases extract_pair_with P hb_in with ⟨z₂, P₁, hw₁, he₁⟩
          rw [he₁] at hsub_noa
          have hsub₁ : z₂ ::ₘ matchEndpoints P₁ ≤ (rest : Multiset ℚ) + B_lo :=
            multiset_le_of_cons_le_cons hsub_noa
          have hz2_le_b : z₂ ≤ b := hrest_le_b z₂ (Multiset.mem_of_le hsub₁ (Multiset.mem_cons_self _ _))
          have hP1_sub : matchEndpoints P₁ ≤ (rest : Multiset ℚ) + B_lo :=
            le_trans (Multiset.le_cons_self _ _) hsub₁
          have hih := ih rest hrest_len hpw_rest hrest_ge B_lo hBlo P₁ hP1_sub
          have hbz : b * z₂ ≤ a * b := by nlinarith
          rw [hw₁]; linarith
        · -- Case 1: neither a nor b used!
          have hsub_none : matchEndpoints P ≤ (rest : Multiset ℚ) + B_lo := by
            rw [Multiset.le_iff_count] at hsub_noa ⊢
            intro z
            by_cases hzb : z = b
            · subst hzb; rw [Multiset.count_eq_zero.mpr hb_in]; exact Nat.zero_le _
            · have h1 := hsub_noa z; rw [Multiset.count_cons_of_ne hzb] at h1; exact h1
          have hih := ih rest hrest_len hpw_rest hrest_ge B_lo hBlo P hsub_none
          have hab : 0 ≤ a * b := mul_nonneg ha_nn hb_nn
          linarith

private theorem pairwise_coprime_max_proof : PairwiseCoprimeMaxProp := by
  refine ⟨finite_inv_sq_tail_le, exactPrimePowerCap_le_two_primes, ?_⟩
  intro B C c₁ Q_hi R cap hB hC hc₁ htail hQnodup hQpw hQmem hQfull hRcop hRomega hRcap
  dsimp only
  let Q_lo : Finset ℕ := (Finset.Icc 1 B).filter (fun q => q.Prime ∧ q ∉ Q_hi)
  let c_cut : ℚ := C / (B : ℚ)
  have hBpos : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr (by omega)
  have hcut_nn : 0 ≤ c_cut := div_nonneg hC (le_of_lt hBpos)
  -- Choose two distinct prime divisors (q₁ d, q₂ d) for each d ∈ R
  let pickPair (d : ℕ) : ℕ × ℕ :=
    if h : d ∈ R then
      let q₁ := (hRomega d h).choose
      let q₂ := (hRomega d h).choose_spec.choose
      (q₁, q₂)
    else (0, 0)
  have hpick_spec : ∀ d (hd : d ∈ R),
      (pickPair d).1.Prime ∧ (pickPair d).2.Prime ∧ (pickPair d).1 ≠ (pickPair d).2
      ∧ (pickPair d).1 ∣ d ∧ (pickPair d).2 ∣ d := by
    intro d hd
    simp only [pickPair, hd, ↓reduceDIte]
    exact (hRomega d hd).choose_spec.choose_spec
  -- Collect all primes chosen from R into a List (ℕ × ℕ), verify all 2*|R| primes are pairwise distinct!
  let Rlist : List ℕ := R.toList
  have hRnodup : Rlist.Nodup := Finset.nodup_toList R
  have hRmem_list : ∀ d, d ∈ Rlist ↔ d ∈ R := fun d => Finset.mem_toList
  let P_nat : List (ℕ × ℕ) := Rlist.map pickPair
  let ep_nat : List ℕ := P_nat.map Prod.fst ++ P_nat.map Prod.snd
  have hep_nodup : ep_nat.Nodup := by
    -- Every prime divides at most one d ∈ R (since R is pairwise coprime) and q₁ d ≠ q₂ d!
    have hdisj_d : ∀ {d₁ d₂ q : ℕ}, d₁ ∈ R → d₂ ∈ R → q.Prime → q ∣ d₁ → q ∣ d₂ → d₁ = d₂ := by
      intro d₁ d₂ q hd₁ hd₂ hq h1 h2
      by_contra hne
      have hcop := hRcop d₁ hd₁ d₂ hd₂ hne
      have hdvd1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd h1 h2
      exact hq.not_dvd_one hdvd1
    have hfst_nodup : (P_nat.map Prod.fst).Nodup := by
      rw [List.map_map]
      refine List.Nodup.map_on ?_ hRnodup
      intro d₁ hd₁ d₂ hd₂ heq
      have hs₁ := hpick_spec d₁ ((hRmem_list d₁).mp hd₁)
      have hs₂ := hpick_spec d₂ ((hRmem_list d₂).mp hd₂)
      dsimp only [Function.comp_apply] at heq
      exact hdisj_d ((hRmem_list d₁).mp hd₁) ((hRmem_list d₂).mp hd₂) hs₁.1 hs₁.2.2.2.1 (heq ▸ hs₂.2.2.2.1)
    have hsnd_nodup : (P_nat.map Prod.snd).Nodup := by
      rw [List.map_map]
      refine List.Nodup.map_on ?_ hRnodup
      intro d₁ hd₁ d₂ hd₂ heq
      have hs₁ := hpick_spec d₁ ((hRmem_list d₁).mp hd₁)
      have hs₂ := hpick_spec d₂ ((hRmem_list d₂).mp hd₂)
      dsimp only [Function.comp_apply] at heq
      exact hdisj_d ((hRmem_list d₁).mp hd₁) ((hRmem_list d₂).mp hd₂) hs₁.2.1 hs₁.2.2.2.2 (heq ▸ hs₂.2.2.2.2)
    refine List.nodup_append.mpr ⟨hfst_nodup, hsnd_nodup, ?_⟩
    intro q hq1 r hq2 heq
    subst heq
    rw [List.map_map] at hq1 hq2
    rcases List.mem_map.mp hq1 with ⟨d₁, hd₁, h1⟩
    rcases List.mem_map.mp hq2 with ⟨d₂, hd₂, h2⟩
    have hs₁ := hpick_spec d₁ ((hRmem_list d₁).mp hd₁)
    have hs₂ := hpick_spec d₂ ((hRmem_list d₂).mp hd₂)
    dsimp only [Function.comp_apply] at h1 h2
    have hdeq : d₁ = d₂ :=
      hdisj_d ((hRmem_list d₁).mp hd₁) ((hRmem_list d₂).mp hd₂) hs₁.1 hs₁.2.2.2.1 (h1.trans h2.symm ▸ hs₂.2.2.2.2)
    subst hdeq
    exact hs₁.2.2.1 (h1.trans h2.symm)
  -- Define F_tail = all chosen primes q > B (a Finset ℕ!), and B_lo_nat = Q_lo ∪ F_tail
  let ep_set : Finset ℕ := ep_nat.toFinset
  let F_tail : Finset ℕ := ep_set.filter (fun q => B < q)
  have hQhi_disj_lo : Disjoint Q_hi.toFinset Q_lo := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_filter.mp hq2).2.2 (List.mem_toFinset.mp hq1)
  have hQhi_disj_tail : Disjoint Q_hi.toFinset F_tail := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hle := (hQmem q (List.mem_toFinset.mp hq1)).2.1
    have hgt := (Finset.mem_filter.mp hq2).2
    omega
  have hQlo_disj_tail : Disjoint Q_lo F_tail := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2
    have hgt := (Finset.mem_filter.mp hq2).2
    omega
  have hep_sub_nat : (ep_nat : Multiset ℕ) ≤ (Q_hi : Multiset ℕ) + (Q_lo ∪ F_tail).val := by
    have h1 : (ep_nat : Multiset ℕ) = ep_set.val := by
      dsimp only [ep_set]
      rw [List.toFinset_val, hep_nodup.dedup]
    have h2 : (Q_hi : Multiset ℕ) = Q_hi.toFinset.val := by
      rw [List.toFinset_val, hQnodup.dedup]
    have hdisj : Disjoint Q_hi.toFinset (Q_lo ∪ F_tail) :=
      Finset.disjoint_union_right.mpr ⟨hQhi_disj_lo, hQhi_disj_tail⟩
    rw [h1, h2, ← Finset.disjUnion_val _ _ hdisj]
    refine Finset.val_le_iff.mpr ?_
    intro q hq
    rw [Finset.disjUnion_eq_union]
    have hq_prime : q.Prime := by
      have hm := List.mem_toFinset.mp hq
      rcases List.mem_append.mp hm with h1 | h2
      · rw [List.map_map] at h1
        rcases List.mem_map.mp h1 with ⟨d, hd, rfl⟩
        exact (hpick_spec d ((hRmem_list d).mp hd)).1
      · rw [List.map_map] at h2
        rcases List.mem_map.mp h2 with ⟨d, hd, rfl⟩
        exact (hpick_spec d ((hRmem_list d).mp hd)).2.1
    by_cases hgt : B < q
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hgt⟩))
    · by_cases hhi : q ∈ Q_hi
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hhi)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_le, by omega⟩, hq_prime, hhi⟩))
  -- Map to ℚ and apply our unified Rearrangement + AM-GM Matching Theorem!
  let P_Q : List (ℚ × ℚ) := P_nat.map (fun p => (c₁ p.1, c₁ p.2))
  let L_Q : List ℚ := Q_hi.map c₁
  let B_lo_Q : Multiset ℚ := ((Q_lo ∪ F_tail).val).map c₁
  have hmatch_sub : matchEndpoints P_Q ≤ (L_Q : Multiset ℚ) + B_lo_Q := by
    have h1 : matchEndpoints P_Q = (ep_nat : Multiset ℕ).map c₁ := by
      unfold matchEndpoints P_Q ep_nat
      rw [Multiset.map_coe, List.map_append, ← Multiset.coe_add]
      simp only [List.map_map]
      rfl
    have h2 : (L_Q : Multiset ℚ) + B_lo_Q = ((Q_hi : Multiset ℕ) + (Q_lo ∪ F_tail).val).map c₁ := by
      dsimp only [L_Q, B_lo_Q]
      rw [Multiset.map_add, Multiset.map_coe]
    rw [h1, h2]
    exact Multiset.map_le_map hep_sub_nat
  have hLpw : L_Q.Pairwise (fun x y => y ≤ x) := List.Pairwise.map c₁ (fun _ _ h => h) hQpw
  have hLge : ∀ x ∈ L_Q, c_cut ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    exact (hQmem q hq).2.2
  have hBlo_le : ∀ b ∈ B_lo_Q, 0 ≤ b ∧ b ≤ c_cut := by
    intro b hb
    rcases Multiset.mem_map.mp hb with ⟨q, hq, rfl⟩
    refine ⟨(hc₁ q).1, ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_def.mpr hq) with hlo | htl
    · have h1 := Finset.mem_filter.mp hlo
      by_contra hnot
      have hge : c_cut ≤ c₁ q := le_of_not_ge hnot
      exact h1.2.2 (hQfull q h1.2.1 (Finset.mem_Icc.mp h1.1).2 hge)
    · have hgt : B < q := (Finset.mem_filter.mp htl).2
      have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (by omega)
      calc c₁ q ≤ C / (q : ℚ) := htail q hgt
        _ ≤ C / (B : ℚ) := div_le_div_of_nonneg_left hC hBpos (by exact_mod_cast (le_of_lt hgt))
  have hmatch := rearrangement_amgm_matching c_cut hcut_nn L_Q.length L_Q (le_refl _) hLpw hLge B_lo_Q hBlo_le P_Q hmatch_sub
  -- Connect ∑ d ∈ R, cap d <= matchWeight P_Q!
  have hsum_le_mw : (∑ d ∈ R, cap d) ≤ matchWeight P_Q := by
    have h1 : (∑ d ∈ R, cap d) = (Rlist.map cap).sum := by
      change (R.val.map cap).sum = (Rlist.map cap).sum
      have hval : R.val = (Rlist : Multiset ℕ) := (Finset.coe_toList R).symm
      rw [hval, Multiset.map_coe, Multiset.sum_coe]
    have h2 : matchWeight P_Q = (Rlist.map (fun d => c₁ (pickPair d).1 * c₁ (pickPair d).2)).sum := by
      unfold matchWeight P_Q P_nat
      simp only [List.map_map]
      rfl
    rw [h1, h2]
    have hlist_le : ∀ (L : List ℕ), (∀ d ∈ L, cap d ≤ c₁ (pickPair d).1 * c₁ (pickPair d).2) →
        (L.map cap).sum ≤ (L.map (fun d => c₁ (pickPair d).1 * c₁ (pickPair d).2)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons d L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hL d (by simp)) (ih (fun x hx => hL x (by simp [hx])))
    refine hlist_le Rlist ?_
    intro d hd
    have hdR := (hRmem_list d).mp hd
    have hs := hpick_spec d hdR
    exact hRcap d hdR _ _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  -- Expand (B_lo_Q.map (·^2)).sum = ∑ q ∈ Q_lo, (c₁ q)^2 + ∑ q ∈ F_tail, (c₁ q)^2
  have hBlo_sq : (B_lo_Q.map (fun b => b ^ 2)).sum
      = (∑ q ∈ Q_lo, (c₁ q) ^ 2) + (∑ q ∈ F_tail, (c₁ q) ^ 2) := by
    dsimp only [B_lo_Q]
    rw [Multiset.map_map, ← Finset.sum_union hQlo_disj_tail]
    rfl
  -- Bound ∑ q ∈ F_tail, (c₁ q)^2 <= C^2 / B via finite_inv_sq_tail_le!
  have htail_sq : (∑ q ∈ F_tail, (c₁ q) ^ 2) ≤ C ^ 2 / (B : ℚ) := by
    have h1 : (∑ q ∈ F_tail, (c₁ q) ^ 2) ≤ ∑ q ∈ F_tail, (C ^ 2) * ((1 : ℚ) / ((q : ℚ) ^ 2)) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hgt : B < q := (Finset.mem_filter.mp hq).2
      have hle := htail q hgt
      have hnn := (hc₁ q).1
      have hsq : (c₁ q) ^ 2 ≤ (C / (q : ℚ)) ^ 2 := by nlinarith
      calc (c₁ q) ^ 2 ≤ (C / (q : ℚ)) ^ 2 := hsq
        _ = C ^ 2 * (1 / (q : ℚ) ^ 2) := by ring
    rw [← Finset.mul_sum] at h1
    have h2 := finite_inv_sq_tail_le B F_tail hB (fun q hq => (Finset.mem_filter.mp hq).2)
    have h3 : C ^ 2 * (∑ q ∈ F_tail, (1 : ℚ) / ((q : ℚ) ^ 2)) ≤ C ^ 2 * (1 / (B : ℚ)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
    calc (∑ q ∈ F_tail, (c₁ q) ^ 2) ≤ C ^ 2 * (1 / (B : ℚ)) := le_trans h1 h3
      _ = C ^ 2 / (B : ℚ) := by ring
  rw [← hiPairSum_eq_map c₁ c_cut Q_hi] at hmatch
  rw [hBlo_sq] at hmatch
  have hdiv2 : (1 / 2 : ℚ) * (C ^ 2 / (B : ℚ)) = C ^ 2 / (2 * (B : ℚ)) := by ring
  linarith

-- ============================================================================
-- Part 5: Shared-Modulus Prime Graph `G_sh(S)` Bridge (`SharedPrimeGraphProp`)
-- ============================================================================

private lemma odd_prime_ge_of_ne {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hne3 : q ≠ 3) (hne5 : q ≠ 5) : 7 ≤ q := by
  have h2 := hq.two_le
  have hne2 : q ≠ 2 := by
    rintro rfl
    rcases hodd with ⟨k, hk⟩; omega
  have hne4 : q ≠ 4 := by rintro rfl; norm_num at hq
  have hne6 : q ≠ 6 := by rintro rfl; norm_num at hq
  omega

private lemma coprime_prime_ne {p q d : ℕ} (hq : q.Prime) (hcop : Nat.Coprime p d) (hdvd : q ∣ d) :
    q ≠ p := by
  rintro rfl
  have h1 : q ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (dvd_refl q) hdvd
  exact hq.not_dvd_one h1

private lemma gsh_exclusion_bridge (S : List Row) (T : Finset ℕ) (d : ℕ)
    (hodd : ∀ c ∈ S, Odd c.2)
    (hd : IsExactRepeatedHFreeCofactor ({3, 5} ∪ T) S d) :
    (∃ q₁ q₂, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ∉ T ∧ q₂ ∉ T)
    ∧ ¬ IsVertexCoverOfGsh S T := by
  rcases hd with ⟨_, hcop, ⟨q₁, q₂, hq₁, hq₂, hne, hd₁, hd₂⟩,
    ⟨c₁, hc₁, c₂, hc₂, hcne, ⟨h₁, hm₁, _⟩, ⟨h₂, hm₂, _⟩⟩⟩
  have hq1_dvd1 : q₁ ∣ c₁.2 := dvd_trans hd₁ ⟨h₁, by rw [hm₁, mul_comm]⟩
  have hq1_dvd2 : q₁ ∣ c₂.2 := dvd_trans hd₁ ⟨h₂, by rw [hm₂, mul_comm]⟩
  have hq2_dvd1 : q₂ ∣ c₁.2 := dvd_trans hd₂ ⟨h₁, by rw [hm₁, mul_comm]⟩
  have hq2_dvd2 : q₂ ∣ c₂.2 := dvd_trans hd₂ ⟨h₂, by rw [hm₂, mul_comm]⟩
  have hq1_odd : Odd q₁ := Odd.of_dvd_nat (hodd c₁ hc₁) hq1_dvd1
  have hq2_odd : Odd q₂ := Odd.of_dvd_nat (hodd c₁ hc₁) hq2_dvd1
  have hq1_ge7 : 7 ≤ q₁ := odd_prime_ge_of_ne hq₁ hq1_odd
    (coprime_prime_ne hq₁ (hcop 3 (by simp)) hd₁)
    (coprime_prime_ne hq₁ (hcop 5 (by simp)) hd₁)
  have hq2_ge7 : 7 ≤ q₂ := odd_prime_ge_of_ne hq₂ hq2_odd
    (coprime_prime_ne hq₂ (hcop 3 (by simp)) hd₂)
    (coprime_prime_ne hq₂ (hcop 5 (by simp)) hd₂)
  have hq1_notT : q₁ ∉ T := fun hmem =>
    coprime_prime_ne hq₁ (hcop q₁ (Finset.mem_union_right _ hmem)) hd₁ rfl
  have hq2_notT : q₂ ∉ T := fun hmem =>
    coprime_prime_ne hq₂ (hcop q₂ (Finset.mem_union_right _ hmem)) hd₂ rfl
  have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  have hprod_gcd : q₁ * q₂ ∣ Nat.gcd c₁.2 c₂.2 :=
    hcop12.mul_dvd_of_dvd_of_dvd (Nat.dvd_gcd hq1_dvd1 hq1_dvd2) (Nat.dvd_gcd hq2_dvd1 hq2_dvd2)
  have hedge : SharedModPrimeEdge S q₁ q₂ :=
    ⟨hq₁, hq₂, hq1_ge7, hq2_ge7, hne, c₁, hc₁, c₂, hc₂, hcne, hprod_gcd⟩
  refine ⟨⟨q₁, q₂, hedge, hq1_notT, hq2_notT⟩, ?_⟩
  intro hvc
  rcases hvc q₁ q₂ hedge with h1 | h2
  · exact hq1_notT h1
  · exact hq2_notT h2

private lemma gsh7_exclusion_bridge (S : List Row) (T : Finset ℕ) (d : ℕ)
    (hodd : ∀ c ∈ S, Odd c.2)
    (hd : IsExactRepeatedHFreeCofactor ({3, 5, 7} ∪ T) S d) :
    ∃ q₁ q₂, SharedModPrimeEdge S q₁ q₂ ∧ 11 ≤ q₁ ∧ 11 ≤ q₂ ∧ q₁ ∉ T ∧ q₂ ∉ T := by
  have heq : ({3, 5, 7} ∪ T : Finset ℕ) = {3, 5} ∪ (insert 7 T) := by
    ext x; simp [or_left_comm]
  rw [heq] at hd
  rcases (gsh_exclusion_bridge S (insert 7 T) d hodd hd).1 with ⟨q₁, q₂, hedge, h1, h2⟩
  have hq1_ne7 : q₁ ≠ 7 := fun h => h1 (by simp [h])
  have hq2_ne7 : q₂ ≠ 7 := fun h => h2 (by simp [h])
  have hq1_ge11 : 11 ≤ q₁ := by
    have h7 := hedge.2.2.1
    have hp := hedge.1
    have hne8 : q₁ ≠ 8 := by rintro rfl; norm_num at hp
    have hne9 : q₁ ≠ 9 := by rintro rfl; norm_num at hp
    have hne10 : q₁ ≠ 10 := by rintro rfl; norm_num at hp
    omega
  have hq2_ge11 : 11 ≤ q₂ := by
    have h7 := hedge.2.2.2.1
    have hp := hedge.2.1
    have hne8 : q₂ ≠ 8 := by rintro rfl; norm_num at hp
    have hne9 : q₂ ≠ 9 := by rintro rfl; norm_num at hp
    have hne10 : q₂ ≠ 10 := by rintro rfl; norm_num at hp
    omega
  exact ⟨q₁, q₂, hedge, hq1_ge11, hq2_ge11,
    fun h => h1 (Finset.mem_insert_of_mem h), fun h => h2 (Finset.mem_insert_of_mem h)⟩

private theorem shared_prime_graph_proof : SharedPrimeGraphProp := by
  refine ⟨gsh_exclusion_bridge, gsh7_exclusion_bridge, ?_, ?_⟩
  · -- (5c) Complete singleton + reciprocal-sum transversal theorem
    intro S hodd hsingle hrec A hAprime hAvc
    have hsum_gt : (9 : ℚ) / 250 < ∑ p ∈ A, (1 : ℚ) / ((p : ℚ) - 2) := by
      by_cases h7 : 7 ∈ A
      · have hle : (1 : ℚ) / ((7 : ℚ) - 2) ≤ ∑ p ∈ A, (1 : ℚ) / ((p : ℚ) - 2) := by
          refine Finset.single_le_sum (f := fun p : ℕ => (1 : ℚ) / ((p : ℚ) - 2)) (fun p hp => ?_) h7
          have hp7 : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hAprime p hp).2
          have : (0 : ℚ) < (p : ℚ) - 2 := by linarith
          positivity
        linarith
      · by_contra hle
        push Not at hle
        have hA11 : ∀ p ∈ A, p.Prime ∧ 11 ≤ p := by
          intro p hp
          have hp' := hAprime p hp
          have hne7 : p ≠ 7 := fun h => h7 (h ▸ hp)
          have hne8 : p ≠ 8 := by rintro rfl; norm_num at hp'
          have hne9 : p ≠ 9 := by rintro rfl; norm_num at hp'
          have hne10 : p ≠ 10 := by rintro rfl; norm_num at hp'
          exact ⟨hp'.1, by omega⟩
        rcases hrec A hA11 hle with ⟨d, hd⟩
        exact (gsh_exclusion_bridge S A d hodd hd).2 hAvc
    refine ⟨?_, hsum_gt⟩
    by_contra hlt
    have hcard : A.card = 0 ∨ A.card = 1 := by omega
    rcases hcard with h0 | h1
    · have hemp : A = ∅ := Finset.card_eq_zero.mp h0
      subst hemp
      simp at hsum_gt
      norm_num at hsum_gt
    · rcases Finset.card_eq_one.mp h1 with ⟨p, rfl⟩
      have hp := hAprime p (Finset.mem_singleton_self p)
      by_cases hp30 : p ≤ 29
      · have hmem : p ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ) := by
          have h7 := hp.2
          have hpr := hp.1
          interval_cases p <;> simp_all <;> norm_num at hpr
        rcases hsingle p hmem with ⟨d, hd⟩
        have heq : ({3, 5, p} : Finset ℕ) = {3, 5} ∪ {p} := by ext x; simp
        rw [heq] at hd
        exact (gsh_exclusion_bridge S {p} d hodd hd).2 hAvc
      · have hne30 : p ≠ 30 := by rintro rfl; exact absurd hp.1 (by norm_num)
        have hp31 : 31 ≤ p := by omega
        have hpq : (31 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp31
        simp only [Finset.sum_singleton] at hsum_gt
        have hle : (1 : ℚ) / ((p : ℚ) - 2) ≤ 1 / 29 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
  · -- (5d) Explicit 2-modulus separation witness S₀ = [(0, 273), (0, 1001)]
    refine ⟨?_, fixture_gsh_nonvacuous_edge, ?_⟩
    · refine ⟨by decide, ?_, ⟨7, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩,
        (0, 273), by simp, (0, 1001), by simp, by decide, ?_, ?_⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> decide
      · refine ⟨3, by decide, ?_⟩
        intro p hp hdvd
        have h3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp hdvd
        simp [h3]
      · refine ⟨11, by decide, ?_⟩
        intro p hp hdvd
        have h11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp hdvd
        simp [h11]
    · rintro ⟨d, _, _, _, c₁, hc₁, c₂, hc₂, hne, ⟨h₁, hm₁, hh₁⟩, ⟨h₂, hm₂, hh₂⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁ hc₂
      have h11_not : ∀ h, (∀ p, p.Prime → p ∣ h → p ∈ ({3, 5} : Finset ℕ)) → ¬ 11 ∣ h := by
        intro h hh h11
        have hmem := hh 11 (by norm_num) h11
        simp at hmem
      have h11_dvd_d : ∀ h, 1001 = h * d → (∀ p, p.Prime → p ∣ h → p ∈ ({3, 5} : Finset ℕ)) → 11 ∣ d := by
        intro h hm hh
        have h11_prod : 11 ∣ h * d := by rw [← hm]; decide
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 11)).mp h11_prod with h11h | h11d
        · exact absurd h11h (h11_not h hh)
        · exact h11d
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact hne rfl
      · have h11d := h11_dvd_d h₂ hm₂ hh₂
        have h11_273 : 11 ∣ 273 := dvd_trans h11d ⟨h₁, by dsimp only at hm₁; rw [hm₁, mul_comm]⟩
        norm_num at h11_273
      · have h11d := h11_dvd_d h₁ hm₁ hh₁
        have h11_273 : 11 ∣ 273 := dvd_trans h11d ⟨h₂, by dsimp only at hm₂; rw [hm₂, mul_comm]⟩
        norm_num at h11_273
      · exact hne rfl

-- ============================================================================
-- Main Theorem Export (Matching `Challenge.lean` Exactly)
-- ============================================================================

theorem mod9_transversal_and_live_coupling :
    Mod9HeadPolytopeProp
    ∧ CompoundPoissonICXProp
    ∧ LiveExcessCouplingProp
    ∧ PairwiseCoprimeMaxProp
    ∧ SharedPrimeGraphProp :=
  ⟨mod9_head_polytope_proof,
   compound_poisson_icx_proof,
   live_excess_coupling_proof,
   pairwise_coprime_max_proof,
   shared_prime_graph_proof⟩

end E7
