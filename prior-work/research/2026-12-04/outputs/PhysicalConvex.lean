import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PhysicalConvex

variable {τ ι η : Type*}

def hinge (d x : ℚ) : ℚ := max 0 (x - d)

theorem hinge_incr (d x y w : ℚ) (h : x ≤ y) (hw : 0 ≤ w) :
    hinge d (x+w) - hinge d x ≤ hinge d (y+w) - hinge d y := by
  unfold hinge
  rcases le_total d x with hx | hx
  · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith : x - d ≤ 0)]
    rcases le_total d y with hy | hy
    · rw [max_eq_right (by linarith : 0 ≤ y+w-d), max_eq_right (by linarith : 0 ≤ y-d)]
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    · rw [max_eq_left (by linarith : y-d ≤ 0)]
      exact sub_le_sub_right (max_le_max_left 0 (by linarith)) 0

theorem incr_nonneg (d x w : ℚ) (hw : 0 ≤ w) : 0 ≤ hinge d (x+w) - hinge d x :=
  sub_nonneg.mpr (max_le_max_left 0 (by linarith))

def score (w : τ → ℚ) (f : τ → ι → Bool) : List τ → ι → ℚ
  | [], _ => 0
  | i :: tail, x => (if f i x then w i else 0) + score w f tail x

def budget (d : ℚ) (w : τ → ℚ) (f : τ → ι → Bool) : List τ → ℚ → ι → ℚ
  | [], _, _ => 0
  | i :: tail, s, x => (if f i x then hinge d (s+w i) - hinge d s else 0) +
      budget d w f tail (s+w i) x

theorem score_le (d : ℚ) (w : τ → ℚ) (hw : ∀ i, 0 ≤ w i) (f : τ → ι → Bool)
    (rows : List τ) (x : ι) (s t : ℚ) (hst : s ≤ t) :
    hinge d (s+score w f rows x) - hinge d s ≤ budget d w f rows t x := by
  induction rows generalizing s t with
  | nil => simp [score, budget]
  | cons i tail ih =>
    cases hi : f i x with
    | false =>
      simpa [score, budget, hi] using ih s (t+w i) (by linarith [hw i])
    | true =>
      have hr := ih (s+w i) (t+w i) (by linarith)
      have hc := hinge_incr d s t (w i) hst (hw i)
      simp only [score, budget, hi, ite_true, ← add_assoc]
      linarith

theorem zero_when_off (d : ℚ) (w : τ → ℚ) (f : τ → ι → Bool)
    (rows : List τ) (s : ℚ) (x : ι) (h : ∀ i ∈ rows, f i x = false) :
    score w f rows x = 0 ∧ budget d w f rows s x = 0 := by
  induction rows generalizing s with
  | nil => simp [score, budget]
  | cons i tail ih =>
    obtain ⟨a,b⟩ := ih (s+w i) (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp [score, budget, h i List.mem_cons_self, a, b]

theorem nested_exact (d : ℚ) (w : τ → ℚ) (f : τ → ι → Bool)
    (rows : List τ) (nest : rows.Pairwise (fun i j => ∀ x, f j x = true → f i x = true))
    (s : ℚ) (x : ι) :
    hinge d (s+score w f rows x) - hinge d s = budget d w f rows s x := by
  induction rows generalizing s with
  | nil => simp [score,budget]
  | cons i tail ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp nest
    cases hi : f i x with
    | false =>
      have hh (j : τ) (hj : j ∈ tail) : f j x = false := by
        cases hc : f j x with
        | false => rfl
        | true => exact Bool.noConfusion (hi.symm.trans (h1 j hj x hc))
      obtain ⟨a,b⟩ := zero_when_off d w f tail (s+w i) x hh
      simp [score,budget,hi,a,b]
    | true =>
      have hr := ih h2 (s+w i)
      simp only [score,budget,hi,ite_true,← add_assoc]
      linarith

variable [Fintype ι] [Fintype η]

def expect (μ : ι → ℚ) (f : ι → ℚ) : ℚ := ∑ x, μ x * f x

def prob (μ : ι → ℚ) (f : ι → Bool) : ℚ := ∑ x, if f x then μ x else 0

theorem budget_cons (μ : ι → ℚ) (d : ℚ) (w : τ → ℚ) (f : τ → ι → Bool)
    (i : τ) (tail : List τ) (s : ℚ) :
    expect μ (budget d w f (i::tail) s) =
      prob μ (f i) * (hinge d (s+w i) - hinge d s) + expect μ (budget d w f tail (s+w i)) := by
  simp only [expect, budget, mul_add, Finset.sum_add_distrib, prob, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  cases f i x <;> simp

theorem budget_compare (μ : ι → ℚ) (ν : η → ℚ) (d : ℚ) (w : τ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (f : τ → ι → Bool) (g : τ → η → Bool)
    (rows : List τ) (h : ∀ i ∈ rows, prob μ (f i) ≤ prob ν (g i)) (s : ℚ) :
    expect μ (budget d w f rows s) ≤ expect ν (budget d w g rows s) := by
  induction rows generalizing s with
  | nil => simp [budget,expect]
  | cons i tail ih =>
    rw [budget_cons,budget_cons]
    exact add_le_add (mul_le_mul_of_nonneg_right (h i List.mem_cons_self) (incr_nonneg _ _ _ (hw i)))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (s+w i))

theorem centered (μ : ι → ℚ) (norm : (∑ x, μ x) = 1) (F : ι → ℚ) (c : ℚ) :
    expect μ (fun x => F x - c) = expect μ F - c := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, norm, one_mul]

/-- One coordinate replacement. The physical row events may have arbitrary dependence. -/
theorem replace_axis (μ : ι → ℚ) (ν : η → ℚ) (hμ : ∀ x, 0 ≤ μ x)
    (normμ : (∑ x, μ x) = 1) (normν : (∑ y, ν y) = 1)
    (d s : ℚ) (w : τ → ℚ) (hw : ∀ i, 0 ≤ w i) (f : τ → ι → Bool) (g : τ → η → Bool)
    (rows : List τ) (h : ∀ i ∈ rows, prob μ (f i) ≤ prob ν (g i))
    (nest : rows.Pairwise (fun i j => ∀ y, g j y = true → g i y = true)) :
    expect μ (fun x => hinge d (s+score w f rows x)) ≤
      expect ν (fun y => hinge d (s+score w g rows y)) := by
  have hb := budget_compare μ ν d w hw f g rows h s
  have h1 : expect μ (fun x => hinge d (s+score w f rows x)-hinge d s) ≤
      expect μ (budget d w f rows s) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (score_le d w hw f rows x s s le_rfl) (hμ x)
  have h2 : expect ν (fun y => hinge d (s+score w g rows y)-hinge d s) =
      expect ν (budget d w g rows s) := by
    apply congrArg (expect ν)
    funext y
    exact nested_exact d w g rows nest s y
  rw [centered μ normμ] at h1
  rw [centered ν normν] at h2
  linarith

end PhysicalConvex

#print axioms PhysicalConvex.replace_axis
