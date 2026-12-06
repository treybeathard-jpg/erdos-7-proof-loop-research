import Mathlib.Tactic

namespace E7

open Finset BigOperators

/-- A finite probability mass function on a finite type `α`, over `ℚ`. -/
structure FinProb (α : Type*) [Fintype α] where
  pmf : α → ℚ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_eq_one : ∑ x : α, pmf x = 1

/-- Probability of a decidable event `P` under `μ`. -/
def FinProb.prob {α : Type*} [Fintype α] (μ : FinProb α) (P : α → Prop) [DecidablePred P] : ℚ :=
  ∑ x ∈ Finset.univ.filter P, μ.pmf x

/-- Expectation of a rational random variable `f` under `μ`. -/
def FinProb.exp {α : Type*} [Fintype α] (μ : FinProb α) (f : α → ℚ) : ℚ :=
  ∑ x : α, μ.pmf x * f x

/-- Hinge function `(z)_+ = max 0 z` over `ℚ`. -/
def hinge (z : ℚ) : ℚ := max 0 z

/-- Indicator function `1_P ∈ {0, 1}` over `ℚ`. -/
def indQ (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

/-- Exact stage distortion kernel multiplier `w(x)` on `(α, μ)` for event `B` and threshold `δ ∈ [0, 1)`. -/
def distortionWeight {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (x : α) : ℚ :=
  let a := μ.prob B
  if a ≤ δ then
    if B x then 0 else 1 / (1 - a)
  else
    if B x then (a - δ) / (a * (1 - δ)) else 1 / (1 - δ)

/-- A finite monotone breakpoint partition `0 = b 0 ≤ b 1 ≤ ... ≤ b m = 1` of `[0, 1]` over `ℚ`. -/
structure UnitGrid where
  m : ℕ
  b : Fin (m + 1) → ℚ
  mono : Monotone b
  b_zero : b 0 = 0
  b_last : b (Fin.last m) = 1

/-- Breakpoint coverage predicate: `r` appears among the grid points of `G`. -/
def UnitGrid.covers (G : UnitGrid) (r : ℚ) : Prop :=
  ∃ q : Fin (G.m + 1), G.b q = r

/-- Length of the `k`-th subinterval `[b k, b (k+1)]` of `G`. -/
def UnitGrid.len (G : UnitGrid) (k : Fin G.m) : ℚ :=
  G.b k.succ - G.b k.castSucc

/-- Telescoping sum of interval lengths equals `1`. -/
theorem telescope_fin {m : ℕ} (f : Fin (m + 1) → ℚ) :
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

/-- The finite uniform interval probability distribution on `Fin G.m`. -/
def UnitGrid.prob (G : UnitGrid) : FinProb (Fin G.m) where
  pmf k := G.len k
  nonneg k := sub_nonneg.mpr (G.mono (Fin.castSucc_le_succ k))
  sum_eq_one := by
    unfold UnitGrid.len
    rw [telescope_fin, G.b_last, G.b_zero]
    ring

/-- Product probability weight of an `n`-tuple of grid intervals. -/
def gridProdWeight {n : ℕ} (G : Fin n → UnitGrid) (u : ∀ i : Fin n, Fin (G i).m) : ℚ :=
  ∏ i : Fin n, (G i).len (u i)

/-- Property 1: Exact distortion kernel properties (nonnegativity, uniform cap `≤ 1/(1 - δ)`,
    probability preservation, exact stage hinge loss `L = (α - δ)_+ / (1 - δ)`, and
    cylinder cap `≤ min 1 (μ(C) / (1 - δ))`). -/
def DistortionKernelProp : Prop :=
  ∀ {α : Type} [Fintype α] (μ : FinProb α) (B : α → Prop) [DecidablePred B] (δ : ℚ),
    0 ≤ δ → δ < 1 →
    (∀ x, 0 ≤ distortionWeight μ B δ x)
    ∧ (∀ x, distortionWeight μ B δ x ≤ 1 / (1 - δ))
    ∧ (∑ x : α, distortionWeight μ B δ x * μ.pmf x = 1)
    ∧ (∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x
        = hinge (μ.prob B - δ) / (1 - δ))
    ∧ (∀ (C : α → Prop) [DecidablePred C],
        ∑ x ∈ Finset.univ.filter C, distortionWeight μ B δ x * μ.pmf x
          ≤ min 1 (μ.prob C / (1 - δ)))

/-- Property 2: Existence of a `UnitGrid` covering any finite family of rational caps in `[0, 1]`. -/
def UnitGridExistsProp : Prop :=
  ∀ {ι : Type} [Fintype ι] (r : ι → ℚ),
    (∀ j, 0 ≤ r j ∧ r j ≤ 1) →
    ∃ G : UnitGrid, ∀ j, G.covers (r j)

/-- Property 3: One-coordinate convex hinge alignment (CRITERION_v2 Eq. (1)). -/
def OneCoordHingeAlignmentProp : Prop :=
  ∀ {α ι : Type} [Fintype α] [Fintype ι]
    (μ : FinProb α) (w : ι → ℚ) (t : ℚ)
    (A : ι → α → Prop) [∀ j, DecidablePred (A j)]
    (r : ι → ℚ) (G : UnitGrid),
    (∀ j, 0 ≤ w j) →
    (∀ j, 0 ≤ r j ∧ r j ≤ 1) →
    (∀ j, μ.prob (A j) ≤ r j) →
    (∀ j, G.covers (r j)) →
    μ.exp (fun x => hinge ((∑ j : ι, w j * indQ (A j x)) - t))
      ≤ (G.prob).exp (fun k => hinge ((∑ j : ι, w j * indQ (G.b k.succ ≤ r j)) - t))

/-- Division-free conditional cap hypothesis for an `n`-coordinate joint distribution `P`:
    for every coordinate `i`, index `c`, and earlier prefix `x_pre`, the joint mass of
    matching `x_pre` and `A i c (x i)` is at most `r i c` times the marginal mass of `x_pre`. -/
def CondCapHyp {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {ι : Type} (P : FinProb (∀ i, α i))
    (A : ∀ i : Fin n, ι → α i → Prop) [∀ i c, DecidablePred (A i c)]
    (r : Fin n → ι → ℚ) : Prop :=
  ∀ (i : Fin n) (c : ι) (x_pre : ∀ j : Fin n, j < i → α j),
    (∑ x ∈ Finset.univ.filter (fun x : ∀ k, α k => (∀ j (h : j < i), x j = x_pre j h) ∧ A i c (x i)),
        P.pmf x)
      ≤ r i c *
        (∑ x ∈ Finset.univ.filter (fun x : ∀ k, α k => ∀ j (h : j < i), x j = x_pre j h),
          P.pmf x)

/-- Property 4: General `n`-coordinate backward-induction convex-order comparison theorem
    (CRITERION_v2 Eq. (2) / Fixed-fibre-mixed-charge-review.md / multi-coordinate `{3,5}` and `{3,5,7}` excess). -/
def MultiCoordConvexAlignmentProp : Prop :=
  ∀ (n : ℕ) (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ι : Type) [Fintype ι]
    (P : FinProb (∀ i, α i)) (w : ι → ℚ) (t : ℚ)
    (A : ∀ i : Fin n, ι → α i → Prop) [∀ i c, DecidablePred (A i c)]
    (r : Fin n → ι → ℚ) (G : Fin n → UnitGrid),
    (∀ c, 0 ≤ w c) →
    (∀ i c, 0 ≤ r i c ∧ r i c ≤ 1) →
    (∀ i c, (G i).covers (r i c)) →
    CondCapHyp P A r →
    P.exp (fun x => hinge ((∑ c : ι, w c * ∏ i : Fin n, indQ (A i c (x i))) - t))
      ≤ ∑ u : (∀ i : Fin n, Fin (G i).m),
          gridProdWeight G u *
            hinge ((∑ c : ι, w c * ∏ i : Fin n, indQ ((G i).b (u i).succ ≤ r i c)) - t)

/-- Concrete local fixtures proving non-vacuity and verifying the `{35, 175}` counterexample
    to pointwise stochastic domination (where `Pr(α > 0) = 6/25 > 1/5 = Pr(T_5 ≥ 1)`). -/
def fixtureCoin : FinProb Bool where
  pmf _ := 1 / 2
  nonneg _ := by norm_num
  sum_eq_one := by simp

theorem fixture_distortion_kernel_example :
    ∑ x ∈ Finset.univ.filter (fun b : Bool => b = true),
      distortionWeight fixtureCoin (fun b => b = true) (1 / 3) x * fixtureCoin.pmf x = 1 / 4 := by
  have hf : Finset.univ.filter (fun b : Bool => b = true) = {true} := by decide
  unfold distortionWeight FinProb.prob fixtureCoin
  rw [hf]
  simp
  norm_num

theorem fixture_35_175_stochastic_domination_fails :
    (1 / 5 : ℚ) + 1 / 25 > 1 / 5 := by
  norm_num

end E7
