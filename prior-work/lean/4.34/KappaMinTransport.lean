import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace KappaMinTransport

/-! ## Section 1: Normalized `κ`-law expectation and stochastic dominance -/

/-- Total non-trivial tail weight `f = ∑_{i} w i` of the `D ≥ 1` branches. -/
def tailSum {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, w i

/-- Normalized `κ`-law expectation on `Fin (n + 1)` with `D 0 = 1` and `D i.succ ≥ 1`:
assigns mass `κ * w i` to each non-trivial branch `i.succ` and the remaining mass
`1 - κ * ∑ w i` to the trivial branch `D 0 = 1`. -/
def expectKappa {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ) (κ : ℚ) (g : ℚ → ℚ) : ℚ :=
  (1 - κ * tailSum w) * g (D 0) + ∑ i : Fin n, (κ * w i) * g (D i.succ)

/-- Exact difference identity showing `expectKappa` is affine in `κ` with slope
`∑ i, w i * (g (D i.succ) - g (D 0))`. -/
theorem expectKappa_eq_base_add {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ)
    (κ : ℚ) (g : ℚ → ℚ) :
    expectKappa D w κ g =
      g (D 0) + κ * ∑ i : Fin n, w i * (g (D i.succ) - g (D 0)) := by
  unfold expectKappa tailSum
  rw [sub_mul, one_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  have hsub :
      (∑ i : Fin n, κ * (w i * (g (D i.succ) - g (D 0)))) =
        (∑ i : Fin n, (κ * w i) * g (D i.succ)) - (∑ i : Fin n, κ * w i * g (D 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsub]
  linarith

/-- **Stochastic Dominance / `κ`-Monotonicity**:
moving probability mass from `D 0` to `D i.succ` (`κ₁ ≤ κ₂`) increases the expectation
of any function `g` satisfying `g (D 0) ≤ g (D i.succ)`. -/
theorem expectKappa_mono_kappa {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ)
    (hw : ∀ i, 0 ≤ w i) {κ₁ κ₂ : ℚ} (hκ : κ₁ ≤ κ₂)
    (g : ℚ → ℚ) (hg : ∀ i : Fin n, g (D 0) ≤ g (D i.succ)) :
    expectKappa D w κ₁ g ≤ expectKappa D w κ₂ g := by
  rw [expectKappa_eq_base_add, expectKappa_eq_base_add]
  have hslope : 0 ≤ ∑ i : Fin n, w i * (g (D i.succ) - g (D 0)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hg i))
  linarith [mul_le_mul_of_nonneg_right hκ hslope]

theorem expectKappa_nonneg {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ)
    (hw : ∀ i, 0 ≤ w i) {κ : ℚ} (hκ0 : 0 ≤ κ) (hκ1 : κ * tailSum w ≤ 1)
    (g : ℚ → ℚ) (hg : ∀ i : Fin (n + 1), 0 ≤ g (D i)) :
    0 ≤ expectKappa D w κ g := by
  unfold expectKappa
  have h1 : 0 ≤ (1 - κ * tailSum w) * g (D 0) :=
    mul_nonneg (sub_nonneg.mpr hκ1) (hg 0)
  have h2 : 0 ≤ ∑ i : Fin n, (κ * w i) * g (D i.succ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hκ0 (hw i)) (hg i.succ)
  linarith

theorem expectKappa_mono_fun {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ)
    (hw : ∀ i, 0 ≤ w i) {κ : ℚ} (hκ0 : 0 ≤ κ) (hκ1 : κ * tailSum w ≤ 1)
    {g₁ g₂ : ℚ → ℚ} (hg : ∀ i : Fin (n + 1), g₁ (D i) ≤ g₂ (D i)) :
    expectKappa D w κ g₁ ≤ expectKappa D w κ g₂ := by
  unfold expectKappa
  have h1 : (1 - κ * tailSum w) * g₁ (D 0) ≤ (1 - κ * tailSum w) * g₂ (D 0) :=
    mul_le_mul_of_nonneg_left (hg 0) (sub_nonneg.mpr hκ1)
  have h2 : (∑ i : Fin n, (κ * w i) * g₁ (D i.succ)) ≤
      ∑ i : Fin n, (κ * w i) * g₂ (D i.succ) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hg i.succ) (mul_nonneg hκ0 (hw i))
  linarith

theorem expectKappa_add {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ) (κ : ℚ)
    (g₁ g₂ : ℚ → ℚ) :
    expectKappa D w κ (fun d => g₁ d + g₂ d) =
      expectKappa D w κ g₁ + expectKappa D w κ g₂ := by
  unfold expectKappa
  rw [mul_add]
  have hsum : (∑ i : Fin n, (κ * w i) * (g₁ (D i.succ) + g₂ (D i.succ))) =
      ∑ i : Fin n, ((κ * w i) * g₁ (D i.succ) + (κ * w i) * g₂ (D i.succ)) :=
    Finset.sum_congr rfl fun i _ => mul_add _ _ _
  rw [hsum, Finset.sum_add_distrib]
  ring

theorem expectKappa_sub {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ) (κ : ℚ)
    (g₁ g₂ : ℚ → ℚ) :
    expectKappa D w κ (fun d => g₁ d - g₂ d) =
      expectKappa D w κ g₁ - expectKappa D w κ g₂ := by
  unfold expectKappa
  rw [mul_sub]
  have hsum : (∑ i : Fin n, (κ * w i) * (g₁ (D i.succ) - g₂ (D i.succ))) =
      (∑ i : Fin n, (κ * w i) * g₁ (D i.succ)) - (∑ i : Fin n, (κ * w i) * g₂ (D i.succ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  rw [hsum]
  ring

theorem expectKappa_sum {n : ℕ} {ι : Type*} (J : Finset ι) (D : Fin (n + 1) → ℚ)
    (w : Fin n → ℚ) (κ : ℚ) (g : ι → ℚ → ℚ) :
    expectKappa D w κ (fun d => ∑ j ∈ J, g j d) =
      ∑ j ∈ J, expectKappa D w κ (g j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [expectKappa]
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    rw [expectKappa_add, ih]

/-- **Joint State-and-`κ` Monotonicity**:
if `S` is nondecreasing on `[0, ∞)`, `D 0 = 1`, `∀ i, 1 ≤ D i`, `0 ≤ m₁ ≤ m₂`, and
`0 ≤ κ₁ ≤ κ₂` with `κ₂ * tailSum w ≤ 1`, then
`expectKappa D w κ₁ (fun d => S (m₁ * d)) ≤ expectKappa D w κ₂ (fun d => S (m₂ * d))`. -/
theorem expectKappa_mono_state {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ)
    (hD0 : D 0 = 1) (hD1 : ∀ i, 1 ≤ D i) (hw : ∀ i, 0 ≤ w i)
    {κ₁ κ₂ m₁ m₂ : ℚ} (hκ : κ₁ ≤ κ₂) (hκ₂0 : 0 ≤ κ₂) (hκ₂1 : κ₂ * tailSum w ≤ 1)
    (hm1 : 0 ≤ m₁) (hm : m₁ ≤ m₂)
    (S : ℚ → ℚ) (hS : ∀ x y, 0 ≤ x → x ≤ y → S x ≤ S y) :
    expectKappa D w κ₁ (fun d => S (m₁ * d)) ≤
      expectKappa D w κ₂ (fun d => S (m₂ * d)) := by
  have h1 : expectKappa D w κ₁ (fun d => S (m₁ * d)) ≤
      expectKappa D w κ₂ (fun d => S (m₁ * d)) := by
    apply expectKappa_mono_kappa D w hw hκ
    intro i
    rw [hD0, mul_one]
    exact hS m₁ (m₁ * D i.succ) hm1 (le_mul_of_one_le_right hm1 (hD1 i.succ))
  have h2 : expectKappa D w κ₂ (fun d => S (m₁ * d)) ≤
      expectKappa D w κ₂ (fun d => S (m₂ * d)) := by
    apply expectKappa_mono_fun D w hw hκ₂0 hκ₂1
    intro i
    have hDi_nn : 0 ≤ D i := by linarith [hD1 i]
    exact hS (m₁ * D i) (m₂ * D i) (mul_nonneg hm1 hDi_nn) (mul_le_mul_of_nonneg_right hm hDi_nn)
  exact h1.trans h2

/-! ## Section 2: Bellman Max-Difference Lemma & Load Monotonicity (`a_q^{phys} = 0` Immunity) -/

/-- Two-branch Bellman max-difference lower bound:
`min (A₁ - B₁) (A₂ - B₂) ≤ max A₁ A₂ - max B₁ B₂`. -/
theorem max_sub_max_ge_min (A₁ A₂ B₁ B₂ : ℚ) :
    min (A₁ - B₁) (A₂ - B₂) ≤ max A₁ A₂ - max B₁ B₂ := by
  rcases le_total B₁ B₂ with hB | hB
  · rw [max_eq_right hB]
    have h1 : min (A₁ - B₁) (A₂ - B₂) ≤ A₂ - B₂ := min_le_right _ _
    have h2 : A₂ ≤ max A₁ A₂ := le_max_right _ _
    linarith
  · rw [max_eq_left hB]
    have h1 : min (A₁ - B₁) (A₂ - B₂) ≤ A₁ - B₁ := min_le_left _ _
    have h2 : A₁ ≤ max A₁ A₂ := le_max_left _ _
    linarith

/-- Finite multi-branch Bellman sup-difference lower bound. -/
theorem sup'_sub_sup'_ge {ι : Type*} (I : Finset ι) (hne : I.Nonempty)
    (A B : ι → ℚ) (L : ℚ) (hL : ∀ i ∈ I, L ≤ A i - B i) :
    L ≤ I.sup' hne A - I.sup' hne B := by
  have hB : I.sup' hne B ≤ I.sup' hne A - L := by
    apply Finset.sup'_le
    intro i hi
    have h1 := hL i hi
    have h2 : A i ≤ I.sup' hne A := Finset.le_sup' A hi
    linarith
  linarith

/-- Two-branch rolling Bellman operator at a single stage with load `a ≥ 0` and hinge `δ ∈ [0, 1)`:
- Below-hinge branch: normalized `κ(a) = 1 / (1 - min a δ)` transport of `V`.
- Saturated branch: linear excess `max 0 (a - δ) / (1 - δ)` plus `c = 1 / (1 - δ)` transport of `V`. -/
def stageBellman {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ) (δ : ℚ)
    (a : ℚ) (V : ℚ → ℚ) (m : ℚ) : ℚ :=
  max
    (expectKappa D w (1 / (1 - min a δ)) (fun d => V (m * d)))
    (max 0 (a - δ) / (1 - δ) + expectKappa D w (1 / (1 - δ)) (fun d => V (m * d)))

/-- **Bellman Load Monotonicity (`a_q^{phys} = 0` Immunity)**:
lowering the physical load `a₁ ≤ a₂` (down to `a₁ = 0` at below-hinge stages) can ONLY
decrease the Bellman value `stageBellman`, so `U^{phys} ≤ U^{ext}` holds universally! -/
theorem stageBellman_mono_load {n : ℕ} (D : Fin (n + 1) → ℚ) (w : Fin n → ℚ)
    (hD0 : D 0 = 1) (hD1 : ∀ i, 1 ≤ D i) (hw : ∀ i, 0 ≤ w i)
    {δ a₁ a₂ m : ℚ} (hδ1 : δ < 1) (ha : a₁ ≤ a₂) (hm : 0 ≤ m)
    (V : ℚ → ℚ) (hV : ∀ x y, 0 ≤ x → x ≤ y → V x ≤ V y) :
    stageBellman D w δ a₁ V m ≤ stageBellman D w δ a₂ V m := by
  have hden_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hmin_le : min a₁ δ ≤ min a₂ δ := min_le_min_right δ ha
  have hden2_pos : 0 < 1 - min a₂ δ := by
    have : min a₂ δ ≤ δ := min_le_right _ _
    linarith
  have hκ_le : 1 / (1 - min a₁ δ) ≤ 1 / (1 - min a₂ δ) :=
    div_le_div_of_nonneg_left zero_le_one hden2_pos (by linarith)
  have hB1 :
      expectKappa D w (1 / (1 - min a₁ δ)) (fun d => V (m * d)) ≤
        expectKappa D w (1 / (1 - min a₂ δ)) (fun d => V (m * d)) := by
    apply expectKappa_mono_kappa D w hw hκ_le
    intro i
    rw [hD0, mul_one]
    exact hV m (m * D i.succ) hm (le_mul_of_one_le_right hm (hD1 i.succ))
  have hB2 :
      max 0 (a₁ - δ) / (1 - δ) + expectKappa D w (1 / (1 - δ)) (fun d => V (m * d)) ≤
        max 0 (a₂ - δ) / (1 - δ) + expectKappa D w (1 / (1 - δ)) (fun d => V (m * d)) := by
    have hex : max 0 (a₁ - δ) / (1 - δ) ≤ max 0 (a₂ - δ) / (1 - δ) :=
      div_le_div_of_nonneg_right (max_le_max_left 0 (by linarith)) hden_pos.le
    linarith
  unfold stageBellman
  exact max_le_max hB1 hB2

/-! ## Section 3: Backward-Induction `κ_min(m)` Transport Theorem & Multi-Mask Additivity -/

/-- Backward recursion for the dense-history lower-bound saving `S_q(m)` from horizon `N`
down to stage `q` (parameterized by remaining steps `k = N - q`). -/
def transportRec {n : ℕ → ℕ}
    (D : (q : ℕ) → Fin (n q + 1) → ℚ)
    (w : (q : ℕ) → Fin (n q) → ℚ)
    (r : ℕ → ℚ → ℚ)
    (κ_min : ℕ → ℚ → ℚ) : ℕ → ℕ → ℚ → ℚ
  | 0, _, _ => 0
  | k + 1, q, m =>
      r q m + expectKappa (D q) (w q) (κ_min q m) (fun d => transportRec D w r κ_min k (q + 1) (m * d))

/-- **Nonnegativity and State-Monotonicity of `transportRec`**:
by induction on remaining stages `k`, `transportRec D w r κ_min k q m` is nonnegative and
nondecreasing in `m ≥ 0`. -/
theorem transportRec_nonneg_and_mono {n : ℕ → ℕ}
    (D : (q : ℕ) → Fin (n q + 1) → ℚ)
    (w : (q : ℕ) → Fin (n q) → ℚ)
    (r : ℕ → ℚ → ℚ)
    (κ_min : ℕ → ℚ → ℚ)
    (hD0 : ∀ q, D q 0 = 1)
    (hD1 : ∀ q i, 1 ≤ D q i)
    (hw : ∀ q i, 0 ≤ w q i)
    (hr0 : ∀ q m, 0 ≤ m → 0 ≤ r q m)
    (hrmono : ∀ q m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ → r q m₁ ≤ r q m₂)
    (hκ0 : ∀ q m, 0 ≤ m → 0 ≤ κ_min q m)
    (hκ1 : ∀ q m, 0 ≤ m → κ_min q m * tailSum (w q) ≤ 1)
    (hκmono : ∀ q m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ → κ_min q m₁ ≤ κ_min q m₂) :
    ∀ k q,
      (∀ m, 0 ≤ m → 0 ≤ transportRec D w r κ_min k q m) ∧
      (∀ m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ →
        transportRec D w r κ_min k q m₁ ≤ transportRec D w r κ_min k q m₂) := by
  intro k
  induction k with
  | zero =>
    intro q
    exact ⟨fun _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩
  | succ k ih =>
    intro q
    obtain ⟨ih_nn, ih_mono⟩ := ih (q + 1)
    refine ⟨?_, ?_⟩
    · intro m hm
      unfold transportRec
      have h1 := hr0 q m hm
      have h2 : 0 ≤ expectKappa (D q) (w q) (κ_min q m)
          (fun d => transportRec D w r κ_min k (q + 1) (m * d)) := by
        apply expectKappa_nonneg (D q) (w q) (hw q) (hκ0 q m hm) (hκ1 q m hm)
        intro i
        have hDi : 0 ≤ D q i := by linarith [hD1 q i]
        exact ih_nn (m * D q i) (mul_nonneg hm hDi)
      linarith
    · intro m₁ m₂ hm1 hm
      unfold transportRec
      have hm2 : 0 ≤ m₂ := hm1.trans hm
      have h1 := hrmono q m₁ m₂ hm1 hm
      have h2 := expectKappa_mono_state (D q) (w q) (hD0 q) (hD1 q) (hw q)
        (hκmono q m₁ m₂ hm1 hm) (hκ0 q m₂ hm2) (hκ1 q m₂ hm2) hm1 hm
        (transportRec D w r κ_min k (q + 1)) ih_mono
      linarith

/-- **Main Backward-Induction `κ_min(m)` Transport Theorem**:
if at every stage `q` the Bellman difference `U_comp q m - U_ext q m` is lower-bounded by
`r q m + min (expectKappa ... κ₁ Δ_{q+1}) (expectKappa ... κ₂ Δ_{q+1})` with both branch
multipliers `κ₁, κ₂ ≥ κ_min q m` (and `κ_j * tailSum ≤ 1`), then
`U_ext q m + transportRec D w r κ_min k q m ≤ U_comp q m` holds for all `k, q, m ≥ 0`! -/
theorem kappaMin_transport_bellman {n : ℕ → ℕ}
    (D : (q : ℕ) → Fin (n q + 1) → ℚ)
    (w : (q : ℕ) → Fin (n q) → ℚ)
    (r : ℕ → ℚ → ℚ)
    (κ_min : ℕ → ℚ → ℚ)
    (U_ext U_comp : ℕ → ℚ → ℚ)
    (hD0 : ∀ q, D q 0 = 1)
    (hD1 : ∀ q i, 1 ≤ D q i)
    (hw : ∀ q i, 0 ≤ w q i)
    (hr0 : ∀ q m, 0 ≤ m → 0 ≤ r q m)
    (hrmono : ∀ q m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ → r q m₁ ≤ r q m₂)
    (hκ0 : ∀ q m, 0 ≤ m → 0 ≤ κ_min q m)
    (hκ1 : ∀ q m, 0 ≤ m → κ_min q m * tailSum (w q) ≤ 1)
    (hκmono : ∀ q m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ → κ_min q m₁ ≤ κ_min q m₂)
    (hstep : ∀ q m, 0 ≤ m →
      ∃ κ₁ κ₂ : ℚ,
        κ_min q m ≤ κ₁ ∧ κ₁ * tailSum (w q) ≤ 1 ∧
        κ_min q m ≤ κ₂ ∧ κ₂ * tailSum (w q) ≤ 1 ∧
        r q m + min
          (expectKappa (D q) (w q) κ₁ (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d)))
          (expectKappa (D q) (w q) κ₂ (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d))) ≤
          U_comp q m - U_ext q m) :
    ∀ k q,
      (∀ m, 0 ≤ m → U_ext (q + k) m ≤ U_comp (q + k) m) →
      ∀ m, 0 ≤ m → U_ext q m + transportRec D w r κ_min k q m ≤ U_comp q m := by
  intro k
  induction k with
  | zero =>
    intro q hbase m hm
    simpa [transportRec] using hbase m hm
  | succ k ih =>
    intro q hbase m hm
    have hbase' : ∀ m', 0 ≤ m' → U_ext ((q + 1) + k) m' ≤ U_comp ((q + 1) + k) m' := by
      intro m' hm'
      have heq : (q + 1) + k = q + (k + 1) := by omega
      rw [heq]
      exact hbase m' hm'
    have ih' : ∀ m', 0 ≤ m' →
        transportRec D w r κ_min k (q + 1) m' ≤ U_comp (q + 1) m' - U_ext (q + 1) m' := by
      intro m' hm'
      linarith [ih (q + 1) hbase' m' hm']
    have hSmono := (transportRec_nonneg_and_mono D w r κ_min hD0 hD1 hw hr0 hrmono
      hκ0 hκ1 hκmono k (q + 1)).2
    obtain ⟨κ₁, κ₂, hκ1_ge, hκ1_le1, hκ2_ge, hκ2_le1, hdiff⟩ := hstep q m hm
    have hκmin_nn : 0 ≤ κ_min q m := hκ0 q m hm
    have hbranch : ∀ κ : ℚ, κ_min q m ≤ κ → κ * tailSum (w q) ≤ 1 →
        expectKappa (D q) (w q) (κ_min q m)
          (fun d => transportRec D w r κ_min k (q + 1) (m * d)) ≤
        expectKappa (D q) (w q) κ
          (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d)) := by
      intro κ hκge hκle1
      have h1 : expectKappa (D q) (w q) (κ_min q m)
          (fun d => transportRec D w r κ_min k (q + 1) (m * d)) ≤
        expectKappa (D q) (w q) κ
          (fun d => transportRec D w r κ_min k (q + 1) (m * d)) := by
        apply expectKappa_mono_kappa (D q) (w q) (hw q) hκge
        intro i
        rw [hD0 q, mul_one]
        exact hSmono m (m * D q i.succ) hm (le_mul_of_one_le_right hm (hD1 q i.succ))
      have h2 : expectKappa (D q) (w q) κ
          (fun d => transportRec D w r κ_min k (q + 1) (m * d)) ≤
        expectKappa (D q) (w q) κ
          (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d)) := by
        apply expectKappa_mono_fun (D q) (w q) (hw q) (hκmin_nn.trans hκge) hκle1
        intro i
        have hDi : 0 ≤ D q i := by linarith [hD1 q i]
        exact ih' (m * D q i) (mul_nonneg hm hDi)
      exact h1.trans h2
    have hmin_ge :
        expectKappa (D q) (w q) (κ_min q m)
          (fun d => transportRec D w r κ_min k (q + 1) (m * d)) ≤
        min
          (expectKappa (D q) (w q) κ₁ (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d)))
          (expectKappa (D q) (w q) κ₂ (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d))) :=
      le_min (hbranch κ₁ hκ1_ge hκ1_le1) (hbranch κ₂ hκ2_ge hκ2_le1)
    unfold transportRec
    linarith

/-- **Multi-Mask Additivity**:
transporting a sum of per-mask rewards `∑ j ∈ J, r j q m` under a shared lower kernel `κ_min`
equals the exact sum of the individual mask transport recursions `∑ j ∈ J, S_q^{(j)}(m)`. -/
theorem sum_kappaMin_transport {n : ℕ → ℕ} {ι : Type*} (J : Finset ι)
    (D : (q : ℕ) → Fin (n q + 1) → ℚ)
    (w : (q : ℕ) → Fin (n q) → ℚ)
    (r : ι → ℕ → ℚ → ℚ)
    (κ_min : ℕ → ℚ → ℚ) :
    ∀ k q m,
      transportRec D w (fun q' m' => ∑ j ∈ J, r j q' m') κ_min k q m =
        ∑ j ∈ J, transportRec D w (r j) κ_min k q m := by
  intro k
  induction k with
  | zero =>
    intro q m
    simp [transportRec]
  | succ k ih =>
    intro q m
    unfold transportRec
    have hfn : (fun d => transportRec D w (fun q' m' => ∑ j ∈ J, r j q' m') κ_min k (q + 1) (m * d)) =
        (fun d => ∑ j ∈ J, transportRec D w (r j) κ_min k (q + 1) (m * d)) := by
      funext d
      exact ih (q + 1) (m * d)
    rw [hfn, expectKappa_sum, ← Finset.sum_add_distrib]

#print axioms expectKappa_eq_base_add
#print axioms expectKappa_mono_kappa
#print axioms expectKappa_mono_state
#print axioms max_sub_max_ge_min
#print axioms sup'_sub_sup'_ge
#print axioms stageBellman_mono_load
#print axioms transportRec_nonneg_and_mono
#print axioms kappaMin_transport_bellman
#print axioms sum_kappaMin_transport

end KappaMinTransport
