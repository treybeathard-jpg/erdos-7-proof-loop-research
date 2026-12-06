module

public import Flights.FD121T3.M5Check

/-!
# M5: soundness of the list and vector operations of the checker (internal helper lemmas)

`ev f l = ∑_{(n,w) ∈ l} w · f n` (real valued). Every checker operation is shown to
over-approximate the corresponding exact operation for the relevant class of test functions:
* nonnegative test functions vanishing above `Nmax` (for operations that drop large states);
* antitone nonnegative test functions (for operations that move mass down).
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-- Real evaluation of a stored measure against a test function. -/
noncomputable def ev (f : ℕ → ℝ) (l : Meas) : ℝ := (l.map fun p => (p.2 : ℝ) * f p.1).sum

/-- Test functions for the stored law `ν`: antitone, nonnegative, vanishing above `Nmax`. -/
def Dec (f : ℕ → ℝ) : Prop := Antitone f ∧ (∀ n, 0 ≤ f n) ∧ ∀ n, Nmax < n → f n = 0

/-- Antitone nonnegative test functions. -/
def AntiNN (f : ℕ → ℝ) : Prop := Antitone f ∧ ∀ n, 0 ≤ f n

@[simp] lemma ev_nil (f : ℕ → ℝ) : ev f [] = 0 := rfl

@[simp] lemma ev_cons (f : ℕ → ℝ) (p : ℕ × ℕ) (l : Meas) :
    ev f (p :: l) = (p.2 : ℝ) * f p.1 + ev f l := by
  simp [ev]

lemma ev_append (f : ℕ → ℝ) (l1 l2 : Meas) : ev f (l1 ++ l2) = ev f l1 + ev f l2 := by
  simp [ev]

lemma ev_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (l : Meas) : 0 ≤ ev f l := by
  induction l with
  | nil => simp
  | cons p t ih => rw [ev_cons]; exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf _)) ih

lemma ev_mono {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (l : Meas) : ev f l ≤ ev g l := by
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [ev_cons, ev_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)) ih

lemma ev_const_mul (c : ℝ) (f : ℕ → ℝ) (l : Meas) : ev (fun n => c * f n) l = c * ev f l := by
  induction l with
  | nil => simp
  | cons p t ih => rw [ev_cons, ev_cons, ih]; ring

lemma ev_add (f g : ℕ → ℝ) (l : Meas) : ev (fun n => f n + g n) l = ev f l + ev g l := by
  induction l with
  | nil => simp
  | cons p t ih => rw [ev_cons, ev_cons, ev_cons, ih]; ring

/-! ## `cdiv` -/

lemma le_cdiv_mul (a b : ℕ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [mul_comm]
  omega

lemma div_le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast le_cdiv_mul a b hb

lemma S_pos : (0 : ℝ) < S := by unfold S; positivity

lemma S_pos' : 0 < S := by unfold S; positivity

/-! ## merge -/

lemma blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have : ¬ (Nat.blt a b = true) := by simp [h]
  rw [Nat.blt_eq] at this; omega

lemma ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have : ¬ (Nat.ble a b = true) := by simp [h]
  rw [Nat.ble_eq] at this; omega

lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.ble_eq.mp h

lemma blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.blt_eq.mp h

lemma mergeAdd_ev (f : ℕ → ℝ) (k : ℕ) (l1 l2 : Meas) :
    ev f (mergeAdd k l1 l2) = ev f l1 + ev f l2 := by
  induction k generalizing l1 l2 with
  | zero => exact ev_append f l1 l2
  | succ k ih =>
    cases l1 with
    | nil => simp [mergeAdd]
    | cons p1 t1 =>
      cases l2 with
      | nil => simp [mergeAdd]
      | cons p2 t2 =>
        have e : mergeAdd (k + 1) (p1 :: t1) (p2 :: t2) =
            cond (Nat.blt p1.1 p2.1) (p1 :: mergeAdd k t1 (p2 :: t2))
              (cond (Nat.blt p2.1 p1.1) (p2 :: mergeAdd k (p1 :: t1) t2)
                ((p1.1, p1.2 + p2.2) :: mergeAdd k t1 t2)) := rfl
        rw [e]
        cases h1 : Nat.blt p1.1 p2.1
        · cases h2 : Nat.blt p2.1 p1.1
          · simp only [cond_false, ev_cons, ih]
            have heq : p2.1 = p1.1 := le_antisymm (blt_false h1) (blt_false h2)
            rw [heq]; push_cast; ring
          · simp only [cond_false, cond_true, ev_cons, ih]; ring
        · simp only [cond_true, ev_cons, ih]; ring

lemma merge_ev (f : ℕ → ℝ) (l1 l2 : Meas) : ev f (merge l1 l2) = ev f l1 + ev f l2 :=
  mergeAdd_ev f _ l1 l2

/-! ## pushMul / pushAdd -/

lemma pushMul_ev {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfN : ∀ n, Nmax < n → f n = 0)
    (m x : ℕ) (l : Meas) :
    (x : ℝ) * ev (fun n => f (m * n)) l ≤ S * ev f (pushMul m x l) := by
  induction l with
  | nil => simp [pushMul]
  | cons p t ih =>
    have e : pushMul m x (p :: t) =
        cond (Nat.ble (m * p.1) Nmax) ((m * p.1, cdiv (p.2 * x) S) :: pushMul m x t)
          (pushMul m x t) := rfl
    rw [e, ev_cons, mul_add]
    cases h : Nat.ble (m * p.1) Nmax
    · have hlt : Nmax < m * p.1 := ble_false h
      simp only [cond_false, hfN _ hlt, mul_zero, zero_add]
      exact ih
    · simp only [cond_true, ev_cons, mul_add]
      refine add_le_add ?_ ih
      have hc : ((p.2 * x : ℕ) : ℝ) ≤ (cdiv (p.2 * x) S : ℝ) * S := by
        exact_mod_cast le_cdiv_mul _ _ S_pos'
      push_cast at hc
      have := hf0 (m * p.1)
      nlinarith

lemma pushAdd_ev {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfN : ∀ n, Nmax < n → f n = 0)
    (b x : ℕ) (l : Meas) :
    (x : ℝ) * ev (fun n => f (n + b)) l ≤ S * ev f (pushAdd b x l) := by
  induction l with
  | nil => simp [pushAdd]
  | cons p t ih =>
    have e : pushAdd b x (p :: t) =
        cond (Nat.ble (p.1 + b) Nmax) ((p.1 + b, cdiv (p.2 * x) S) :: pushAdd b x t)
          (pushAdd b x t) := rfl
    rw [e, ev_cons, mul_add]
    cases h : Nat.ble (p.1 + b) Nmax
    · have hlt : Nmax < p.1 + b := ble_false h
      simp only [cond_false, hfN _ hlt, mul_zero, zero_add]
      exact ih
    · simp only [cond_true, ev_cons, mul_add]
      refine add_le_add ?_ ih
      have hc : ((p.2 * x : ℕ) : ℝ) ≤ (cdiv (p.2 * x) S : ℝ) * S := by
        exact_mod_cast le_cdiv_mul _ _ S_pos'
      push_cast at hc
      have := hf0 (p.1 + b)
      nlinarith

/-! ## prune -/

lemma pruneAux_ev {f : ℕ → ℝ} (hf : AntiNN f) (l : Meas) :
    ev f l ≤ ((pruneAux l).1 : ℝ) * f 1 + ev f (pruneAux l).2 := by
  induction l with
  | nil => simp [pruneAux]
  | cons p t ih =>
    have e : pruneAux (p :: t) =
        cond (Nat.blt p.2 cut && Nat.ble 1 p.1) ((pruneAux t).1 + p.2, (pruneAux t).2)
          ((pruneAux t).1, p :: (pruneAux t).2) := rfl
    rw [e, ev_cons]
    cases h : (Nat.blt p.2 cut && Nat.ble 1 p.1)
    · simp only [cond_false, ev_cons]; linarith
    · simp only [cond_true]
      have h1 : 1 ≤ p.1 := by
        simp only [Bool.and_eq_true] at h
        exact Nat.ble_eq.mp h.2
      have := hf.1 h1
      push_cast
      nlinarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]

lemma prune_ev {f : ℕ → ℝ} (hf : AntiNN f) (l : Meas) : ev f l ≤ ev f (prune l) := by
  unfold prune
  rw [merge_ev, ev_cons, ev_nil, add_zero]
  exact pruneAux_ev hf l

/-! ## expand -/

lemma expandRaw_ev {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hfN : ∀ n, Nmax < n → f n = 0)
    (ν hs : Meas) :
    ev (fun a => ev (fun n => f ((1 + a) * n)) ν) hs ≤ S * ev f (expandRaw ν hs) := by
  induction hs with
  | nil => simp [expandRaw]
  | cons ax t ih =>
    have e : expandRaw ν (ax :: t) = merge (pushMul (1 + ax.1) ax.2 ν) (expandRaw ν t) := rfl
    rw [e, merge_ev, ev_cons, mul_add]
    exact add_le_add (pushMul_ev hf0 hfN _ _ ν) ih

lemma Dec.antiNN {f : ℕ → ℝ} (hf : Dec f) : AntiNN f := ⟨hf.1, hf.2.1⟩

lemma expand_ev {f : ℕ → ℝ} (hf : Dec f) (ν hs : Meas) :
    ev (fun a => ev (fun n => f ((1 + a) * n)) ν) hs ≤ S * ev f (expand ν hs) := by
  refine (expandRaw_ev hf.2.1 hf.2.2 ν hs).trans ?_
  exact mul_le_mul_of_nonneg_left (prune_ev hf.antiNN _) S_pos.le

lemma expandAdd_ev {f : ℕ → ℝ} (hf : Dec f) (ν hs : Meas) :
    ev (fun a => ev (fun n => f (n + a)) ν) hs ≤ S * ev f (expandAdd ν hs) := by
  unfold expandAdd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prune_ev hf.antiNN _) S_pos.le)
  induction hs with
  | nil => simp
  | cons ax t ih =>
    simp only
    rw [merge_ev, ev_cons, mul_add]
    exact add_le_add (pushAdd_ev hf.2.1 hf.2.2 _ _ ν) ih

/-! ## L values -/

lemma Lval_eq (ν : Meas) (T m : ℕ) :
    (Lval ν T m : ℝ) = ev (fun n => ((T + 1 - m * n : ℕ) : ℝ)) ν := by
  induction ν with
  | nil => simp [Lval]
  | cons p t ih =>
    have e : Lval (p :: t) T m = p.2 * (T + 1 - m * p.1) + Lval t T m := rfl
    rw [e, ev_cons, ← ih]
    push_cast
    ring

/-! ## The nine-state multiplier vector -/

/-- `∑_s w_s φ(s)` over the nine states. -/
noncomputable def evV (v : V) (φ : ℕ → ℝ) : ℝ :=
  v.w1 * φ 1 + v.w2 * φ 2 + v.w3 * φ 3 + v.w4 * φ 4 + v.w6 * φ 6 + v.w8 * φ 8 + v.w9 * φ 9 +
    v.w12 * φ 12 + v.w16 * φ 16

lemma evV_mono (v : V) {φ ψ : ℕ → ℝ} (h : ∀ n, φ n ≤ ψ n) : evV v φ ≤ evV v ψ := by
  unfold evV
  have := fun n (w : ℕ) => mul_le_mul_of_nonneg_left (h n) (Nat.cast_nonneg (α := ℝ) w)
  linarith [this 1 v.w1, this 2 v.w2, this 3 v.w3, this 4 v.w4, this 6 v.w6, this 8 v.w8,
    this 9 v.w9, this 12 v.w12, this 16 v.w16]

lemma evV_nonneg (v : V) {φ : ℕ → ℝ} (h : ∀ n, 0 ≤ φ n) : 0 ≤ evV v φ := by
  unfold evV
  have := fun n (w : ℕ) => mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (h n)
  linarith [this 1 v.w1, this 2 v.w2, this 3 v.w3, this 4 v.w4, this 6 v.w6, this 8 v.w8,
    this 9 v.w9, this 12 v.w12, this 16 v.w16]

lemma evV_unit (φ : ℕ → ℝ) : evV V.unit φ = S * φ 1 := by
  simp [evV, V.unit]

lemma dot_Lvec (v : V) (ν : Meas) (T : ℕ) :
    (V.dot v (Lvec ν T) : ℝ) = evV v (fun M => (Lval ν T M : ℝ)) := by
  simp [V.dot, Lvec, evV]

/-- `S · cdiv(e, S) ≥ e` in real form. -/
lemma cdivS (e : ℕ) : (e : ℝ) ≤ S * (cdiv e S : ℝ) := by
  have := le_cdiv_mul e S S_pos'
  rw [mul_comm]
  exact_mod_cast this

lemma V_step_ev {φ : ℕ → ℝ} (hφ : AntiNN φ) (a0 a1 a2 : ℕ) (v : V) :
    (a0 : ℝ) * evV v φ + a1 * evV v (fun M => φ (2 * M)) + a2 * evV v (fun M => φ (3 * M)) ≤
      S * evV (V.step a0 a1 a2 v) φ := by
  obtain ⟨hA, h0⟩ := hφ
  have c1 := cdivS (v.w1 * a0)
  have c2 := cdivS (v.w2 * a0 + v.w1 * a1)
  have c3 := cdivS (v.w3 * a0 + v.w1 * a2)
  have c4 := cdivS (v.w4 * a0 + v.w2 * a1)
  have c6 := cdivS (v.w6 * a0 + v.w3 * a1 + v.w2 * a2)
  have c8 := cdivS (v.w8 * a0 + v.w4 * a1)
  have c9 := cdivS (v.w9 * a0 + v.w3 * a2)
  have c12 := cdivS (v.w12 * a0 + v.w6 * a1 + v.w4 * a2)
  have c16 := cdivS (v.w16 * (a0 + a1 + a2) + (v.w8 + v.w9 + v.w12) * a1 +
    (v.w6 + v.w8 + v.w9 + v.w12) * a2)
  push_cast at c1 c2 c3 c4 c6 c8 c9 c12 c16
  have m1 := mul_le_mul_of_nonneg_right c1 (h0 1)
  have m2 := mul_le_mul_of_nonneg_right c2 (h0 2)
  have m3 := mul_le_mul_of_nonneg_right c3 (h0 3)
  have m4 := mul_le_mul_of_nonneg_right c4 (h0 4)
  have m6 := mul_le_mul_of_nonneg_right c6 (h0 6)
  have m8 := mul_le_mul_of_nonneg_right c8 (h0 8)
  have m9 := mul_le_mul_of_nonneg_right c9 (h0 9)
  have m12 := mul_le_mul_of_nonneg_right c12 (h0 12)
  have m16 := mul_le_mul_of_nonneg_right c16 (h0 16)
  -- capping inequalities `φ(t) ≤ φ(16)` for `t ≥ 16`
  have k18 : φ 18 ≤ φ 16 := hA (by norm_num)
  have k24 : φ 24 ≤ φ 16 := hA (by norm_num)
  have k27 : φ 27 ≤ φ 16 := hA (by norm_num)
  have k32 : φ 32 ≤ φ 16 := hA (by norm_num)
  have k36 : φ 36 ≤ φ 16 := hA (by norm_num)
  have k48 : φ 48 ≤ φ 16 := hA (by norm_num)
  have nn : ∀ x y : ℕ, (0 : ℝ) ≤ (x : ℝ) * y := fun x y => by positivity
  have p := fun (x y : ℕ) {s t : ℝ} (h : s ≤ t) => mul_le_mul_of_nonneg_left h (nn x y)
  have := p v.w9 a1 k18
  have := p v.w12 a1 k24
  have := p v.w16 a1 k32
  have := p v.w6 a2 k18
  have := p v.w8 a2 k24
  have := p v.w9 a2 k27
  have := p v.w12 a2 k36
  have := p v.w16 a2 k48
  simp only [evV, V.step, Nat.reduceMul]
  linarith

lemma materializeV_ev {f : ℕ → ℝ} (hf : Dec f) (ν : Meas) (v : V) :
    evV v (fun M => ev (fun n => f (M * n)) ν) ≤ S * ev f (materializeV ν v) := by
  unfold materializeV
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prune_ev hf.antiNN _) S_pos.le)
  simp only [merge_ev, mul_add, evV]
  have h := fun m x => pushMul_ev hf.2.1 hf.2.2 m x ν
  linarith [h 1 v.w1, h 2 v.w2, h 3 v.w3, h 4 v.w4, h 6 v.w6, h 8 v.w8, h 9 v.w9, h 12 v.w12,
    h 16 v.w16]

end M5

end SchroederCovering
