import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Exponential

namespace E7

open Finset BigOperators

/-! ## Shared Basic Types & Helpers (100% Self-Contained) -/

/-- A congruence class `(residue, modulus)` on `ℤ`. -/
abbrev Row := ℤ × ℕ

/-- Membership of `x : ℤ` in congruence class `(a, d)` (`d ∣ x - a`). -/
def InClass (c : Row) (x : ℤ) : Prop := (c.2 : ℤ) ∣ (x - c.1)

instance instDecidableInClass (c : Row) (x : ℤ) : Decidable (InClass c x) :=
  inferInstanceAs (Decidable ((c.2 : ℤ) ∣ (x - c.1)))

/-- Maximum of a `Fin 5 → ℚ` function. -/
def max5 (f : Fin 5 → ℚ) : ℚ :=
  max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))

/-- Mod-3 branch index (`0` for cells `{0,1,2}` in branch `R`, `1` for cells `{3,4}` in branch `B`). -/
def brOf (i : Fin 5) : Fin 2 :=
  if i.val < 3 then 0 else 1

/-! ## Part 1 Definitions: Mod-9 Continuous 5-Cell Polytope & Allocations -/

/-- Continuous Case 2 mod-9 unnormalized 5-cell survival weights `s : Fin 5 → ℚ`:
    each cell starts at `1/9` and pure `3^a` (`a ≥ 3`) removals `r_i = 1/9 - s_i ≥ 0`
    total at most `∑_{a ≥ 3} 3^{-a} = 1/18` (forcing `s_i ∈ [1/18, 1/9]` and `M₃ ∈ [1/2, 5/9]`). -/
def Mod9CellWeights (s : Fin 5 → ℚ) : Prop :=
  (∀ i : Fin 5, s i ≤ 1 / 9) ∧ (∑ i : Fin 5, (1 / 9 - s i)) ≤ 1 / 18

/-- Total surviving mod-9 mass `M₃ = ∑_{i=0}^4 s_i`. -/
def mod9M3 (s : Fin 5 → ℚ) : ℚ := ∑ i : Fin 5, s i

/-- Normalized mod-9 cell probability `q_i = s_i / M₃`. -/
def mod9Q (s : Fin 5 → ℚ) (i : Fin 5) : ℚ := s i / mod9M3 s

/-- Normalized `a ≥ 3` tail budget `a₃ = (1/18) / M₃`. -/
def mod9A3 (s : Fin 5 → ℚ) : ℚ := (1 / 18) / mod9M3 s

/-- Total mod-3/9/higher cylinder mass `m₃(s) = max(p_R, p_B) + max_i q_i + a₃`. -/
def mod9M3Tot (s : Fin 5 → ℚ) : ℚ :=
  max (mod9Q s 0 + mod9Q s 1 + mod9Q s 2) (mod9Q s 3 + mod9Q s 4)
    + max5 (mod9Q s) + mod9A3 s

/-- Continuous branch (`v : Fin 2 → ℚ`) and cell (`w : Fin 5 → ℚ`) allocation of budget `B`. -/
def ValidAlloc (B : ℚ) (v : Fin 2 → ℚ) (w : Fin 5 → ℚ) : Prop :=
  (∀ b : Fin 2, 0 ≤ v b) ∧ v 0 + v 1 ≤ B ∧ (∀ i : Fin 5, 0 ≤ w i) ∧ (∑ i : Fin 5, w i) ≤ B

/-- Combined `a = 1, 2` coverage `u_i = v_{br(i)} + w_i` on mod-9 cell `i`. -/
def allocCell (v : Fin 2 → ℚ) (w : Fin 5 → ℚ) (i : Fin 5) : ℚ :=
  v (brOf i) + w i

/-- Case 2 head-mixed bound for `H = {3, 5}` (`s_5 = 1/3`). -/
def mod9L35 (s : Fin 5 → ℚ) (v₀ : Fin 2 → ℚ) (w₀ : Fin 5 → ℚ) : ℚ :=
  (∑ i : Fin 5, mod9Q s i * allocCell v₀ w₀ i) + mod9A3 s * (1 / 3)

/-- Case 2 mod-9 + product-independence head-mixed bound for 3-prime heads `H = {3, 5, p}`
    (`s_5 = 1/3`, `s_p = s₁`). -/
def mod9Case2_3 (s : Fin 5 → ℚ) (s₁ : ℚ)
    (v₀ v₁ : Fin 2 → ℚ) (w₀ w₁ : Fin 5 → ℚ) : ℚ :=
  (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i)))
    + mod9A3 s * (1 / 3 + s₁)
    + (1 / 3 * s₁) * (1 + mod9M3Tot s)

/-- Case 2 mod-9 + product-independence multilinear 4-prime head bound `H = {3, 5, 7, p}`
    (`s_5 = 1/3`, `s_7 = 1/5`, `s_p = s₂`), expressed directly in cell coverages `α : Fin 3 → Fin 5 → ℚ`. -/
def mod9Case2_4Raw (s : Fin 5 → ℚ) (s₂ : ℚ) (α : Fin 3 → Fin 5 → ℚ) : ℚ :=
  let q := mod9Q s
  let a3 := mod9A3 s
  let p01 : ℚ := (1 / 3) * (1 / 5)
  let p02 : ℚ := (1 / 3) * s₂
  let p12 : ℚ := (1 / 5) * s₂
  let trip : ℚ := (1 / 3) * (1 / 5) * s₂
  let v12 : ℚ := ∑ i : Fin 5, q i * (1 - (1 - α 0 i) * (1 - α 1 i) * (1 - α 2 i))
  let discOf (ps : ℚ) (l : Fin 3) : ℚ :=
    ps * ((∑ i : Fin 5, q i * (1 - α l i))
          + max (q 0 * (1 - α l 0) + q 1 * (1 - α l 1) + q 2 * (1 - α l 2))
                (q 3 * (1 - α l 3) + q 4 * (1 - α l 4))
          + max5 (fun i => q i * (1 - α l i)))
  let base : ℚ :=
    a3 * (1 / 3 + 1 / 5 + s₂)
      + a3 * (p01 + p02 + p12)
      + trip * (1 + mod9M3Tot s)
  v12 + discOf p01 2 + discOf p02 1 + discOf p12 0 + base

/-- Case 2 4-prime bound evaluated at valid continuous allocations `(v_j, w_j)`. -/
def mod9Case2_4 (s : Fin 5 → ℚ) (s₂ : ℚ)
    (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ) : ℚ :=
  mod9Case2_4Raw s s₂ (fun j i =>
    match j with
    | ⟨0, _⟩ => allocCell v₀ w₀ i
    | ⟨1, _⟩ => allocCell v₁ w₁ i
    | ⟨2, _⟩ => allocCell v₂ w₂ i)

/-- Case 2 parametric transversal head bound for `H = {3, 5} ∪ T` with budget `σ` and
    non-3 mixed envelope `rem_non3`. -/
def mod9TransvCase2_35 (s : Fin 5 → ℚ) (σ rem_non3 : ℚ)
    (v₀ v₁ : Fin 2 → ℚ) (w₀ w₁ : Fin 5 → ℚ) : ℚ :=
  (∑ i : Fin 5, mod9Q s i * (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i)))
    + mod9A3 s * (1 / 3 + σ)
    + rem_non3 * (1 + mod9M3Tot s)

/-- Case 2 parametric transversal head bound for `H = {3, 5, 7} ∪ T` with budget `σ` and
    extra non-3 mixed envelope `rem_non3_T` (representing `(8/5)*(exp σ - 1) - σ`). -/
def mod9TransvCase2_357 (s : Fin 5 → ℚ) (σ rem_non3_T : ℚ)
    (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ) : ℚ :=
  (∑ i : Fin 5, mod9Q s i *
      (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
    + mod9A3 s * (1 / 3 + 1 / 5 + σ)
    + (1 / 15 + rem_non3_T) * (1 + mod9M3Tot s)

/-- Property 1: Complete Mod-9 + Product-Independence Head Polytope Bounds (Cases 0, 1, 2),
    including the 3-prime family `1/3 + (37/27) s₁`, 4-prime monotonicity & family
    `82/135 + (203/135) s₂` (`941/1215` at `p = 11`), Weierstrass & exponential product
    inequalities, and parametric transversal bounds for `{3, 5} ∪ T` and `{3, 5, 7} ∪ T`. -/
def Mod9HeadPolytopeProp : Prop :=
  -- (1a) 3-prime family H = {3, 5, p}: Case 0/1 pure-union & continuous Case 2 <= 1/3 + (37/27)*s₁
  (∀ (s₁ : ℚ), 0 ≤ s₁ → s₁ ≤ 1 / 5 →
      (3 / 5) * (1 / 3 + s₁) + (8 / 5) * (1 / 3 * s₁) ≤ 1 / 3 + (37 / 27) * s₁
      ∧ (9 / 11) * (1 / 3 + s₁) + (20 / 11) * (1 / 3 * s₁) ≤ 1 / 3 + (37 / 27) * s₁
      ∧ (∀ (s : Fin 5 → ℚ) (v₀ v₁ : Fin 2 → ℚ) (w₀ w₁ : Fin 5 → ℚ),
          Mod9CellWeights s → ValidAlloc (1 / 3) v₀ w₀ → ValidAlloc s₁ v₁ w₁ →
          mod9Case2_3 s s₁ v₀ v₁ w₀ w₁ ≤ 1 / 3 + (37 / 27) * s₁))
  -- Concrete 3-prime specializations matching CLAIM_V3.txt
  ∧ (1 / 3 + (37 / 27 : ℚ) * (1 / 5) = 82 / 135
      ∧ 1 / 3 + (37 / 27 : ℚ) * (1 / 9) = 118 / 243
      ∧ 1 / 3 + (37 / 27 : ℚ) * (1 / 11) = 136 / 297
      ∧ 1 / 3 + (37 / 27 : ℚ) * (1 / 15) = 172 / 405
      ∧ 1 / 3 + (37 / 27 : ℚ) * (1 / 17) = 190 / 459
      ∧ 1 / 3 + (37 / 27 : ℚ) * (1 / 21) = 226 / 567
      ∧ 1 / 3 + (37 / 27 : ℚ) * (1 / 27) = 280 / 729)
  -- (1b) 4-prime monotonicity & family H = {3, 5, 7, p}: <= 82/135 + (203/135)*s₂ (941/1215 at s₂=1/9)
  ∧ (∀ (s₂ : ℚ), 0 ≤ s₂ → s₂ ≤ 1 / 9 →
      let sumS : ℚ := 1 / 3 + 1 / 5 + s₂
      let non3 : ℚ := 1 / 15 + (1 / 3 + 1 / 5) * s₂ + (1 / 15) * s₂
      (3 / 5) * sumS + (8 / 5) * non3 ≤ 82 / 135 + (203 / 135) * s₂
      ∧ (9 / 11) * sumS + (20 / 11) * non3 ≤ 82 / 135 + (203 / 135) * s₂
      ∧ (∀ (s : Fin 5 → ℚ) (α β : Fin 3 → Fin 5 → ℚ),
          Mod9CellWeights s →
          (∀ j i, 0 ≤ α j i ∧ α j i ≤ β j i) →
          (∀ i, β 0 i ≤ 2 / 3 ∧ β 1 i ≤ 2 / 5 ∧ β 2 i ≤ 2 * s₂) →
          mod9Case2_4Raw s s₂ α ≤ mod9Case2_4Raw s s₂ β)
      ∧ (∀ (s : Fin 5 → ℚ) (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ),
          Mod9CellWeights s →
          ValidAlloc (1 / 3) v₀ w₀ → ValidAlloc (1 / 5) v₁ w₁ → ValidAlloc s₂ v₂ w₂ →
          mod9Case2_4 s s₂ v₀ v₁ v₂ w₀ w₁ w₂ ≤ 82 / 135 + (203 / 135) * s₂))
  ∧ (82 / 135 + (203 / 135 : ℚ) * (1 / 9) = 941 / 1215)
  -- (1c) Weierstrass, exponential product envelopes, and parametric transversal head bounds
  ∧ (∀ {ι : Type} [Fintype ι] (a : ι → ℚ),
      (∀ j, 0 ≤ a j ∧ a j ≤ 1) → 1 - ∑ j : ι, a j ≤ ∏ j : ι, (1 - a j))
  ∧ (∀ {ι : Type} [Fintype ι] (x : ι → ℝ) (σ : ℝ),
      (∀ j, 0 ≤ x j) → (∑ j : ι, x j) ≤ σ →
      (∏ j : ι, (1 + x j)) - 1 ≤ Real.exp σ - 1
      ∧ (∏ j : ι, (1 + x j)) - 1 - (∑ j : ι, x j) ≤ Real.exp σ - 1 - σ)
  ∧ (∀ (σ rem_non3 : ℚ), 0 ≤ σ → σ ≤ 1 / 5 → 0 ≤ rem_non3 →
      (3 / 5) * (1 / 3 + σ) + (8 / 5) * rem_non3 ≤ 1 / 3 + (19 / 27) * σ + 2 * rem_non3
      ∧ (9 / 11) * (1 / 3 + σ) + (20 / 11) * rem_non3 ≤ 1 / 3 + (19 / 27) * σ + 2 * rem_non3
      ∧ (∀ (s : Fin 5 → ℚ) (v₀ v₁ : Fin 2 → ℚ) (w₀ w₁ : Fin 5 → ℚ),
          Mod9CellWeights s → ValidAlloc (1 / 3) v₀ w₀ → ValidAlloc σ v₁ w₁ →
          mod9TransvCase2_35 s σ rem_non3 v₀ v₁ w₀ w₁
            ≤ 1 / 3 + (19 / 27) * σ + 2 * rem_non3))
  ∧ (∀ (σ rem_non3_T : ℚ), 0 ≤ σ → σ ≤ 1 / 10 → 0 ≤ rem_non3_T →
      (3 / 5) * (1 / 3 + 1 / 5 + σ) + (8 / 5) * (1 / 15 + rem_non3_T)
        ≤ 82 / 135 + (79 / 135) * σ + 2 * rem_non3_T
      ∧ (9 / 11) * (1 / 3 + 1 / 5 + σ) + (20 / 11) * (1 / 15 + rem_non3_T)
        ≤ 82 / 135 + (79 / 135) * σ + 2 * rem_non3_T
      ∧ (∀ (s : Fin 5 → ℚ) (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ),
          Mod9CellWeights s →
          ValidAlloc (1 / 3) v₀ w₀ → ValidAlloc (1 / 5) v₁ w₁ → ValidAlloc σ v₂ w₂ →
          mod9TransvCase2_357 s σ rem_non3_T v₀ v₁ v₂ w₀ w₁ w₂
            ≤ 82 / 135 + (79 / 135) * σ + 2 * rem_non3_T))

/-! ## Part 2 Definitions: Zero-Bloat Compound-Poisson `≤_icx` & Exact Rational Envelopes -/

/-- Exact rational Taylor geometric upper envelope for `exp(x)` (`0 ≤ x < N + 1`). -/
noncomputable def expUpperRat (x : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, x ^ n / (n.factorial : ℝ))
    + (x ^ N / (N.factorial : ℝ)) / (1 - x / ((N : ℝ) + 1))

/-- Exact rational alternating-series Leibniz upper envelope for `exp(-λ)` (`0 ≤ λ ≤ 1`). -/
noncomputable def expNegUpperRat (lam : ℝ) (M : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (2 * M + 1), (-lam) ^ n / (n.factorial : ℝ)

/-- Tail probability `P(T_p ≥ a)` for the prime-`p` geometric-shifted variable `T_p`. -/
noncomputable def tpTail (p a : ℕ) : ℝ :=
  if a = 0 then 1 else ((p : ℝ) - 1) / (((p : ℝ) - 2) * (p : ℝ) ^ a)

/-- Tail probability `P(B_p * G_p ≥ a)` for Bernoulli-geometric variable with `q_p = s_p (p₀ - 1)/p₀`
    and `G_p ~ Geom_1(1 - 1/p₀)`. -/
noncomputable def bpGpTail (p p₀ a : ℕ) : ℝ :=
  if a = 0 then 1 else ((1 : ℝ) / ((p : ℝ) - 2)) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ a)

/-- Discrete nondecreasing convexity on `ℕ`: nondecreasing and nondecreasing first differences. -/
def DiscreteIncrConvex (f : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, f n ≤ f (n + 1)) ∧ (∀ n : ℕ, f (n + 1) - f n ≤ f (n + 2) - f (n + 1))

/-- Property 2: Complete Zero-Bloat Compound-Poisson `≤_icx` Domination Engine:
    - Exact rational Taylor upper bound `exp(x) ≤ expUpperRat x N`,
    - Exact rational alternating Leibniz upper bound `exp(-λ) ≤ expNegUpperRat λ M`,
    - Exact Karamata tail domination `1 + T_p ≤_icx 1 + B_p G_p` for all `3 ≤ p₀ ≤ p`,
    - Exact `Bern(q) ≤_icx Poisson(q)` for all `q ∈ [0, 1]` and all discrete increasing-convex `f`,
    - Exact 3-line multiplicative discrete-convexity inequality `φ(wa) + φ(wb) ≤ φ(w) + φ(wab)`,
    - Exact compound-Poisson moments `E[Y_T] = exp(σ)` and `E[Y_T^3] = exp(σ(7p₀² - 2p₀ + 1)/(p₀ - 1)²)`,
    - Exact zero-truncation lower bound `∏_{i < r} (1 + G_i) ≥ 256` for all `r ≥ 8`. -/
def CompoundPoissonICXProp : Prop :=
  -- (2a) Exact rational Taylor & Leibniz exponential envelopes
  (∀ (N : ℕ) (x : ℝ), 0 ≤ x → x < (N : ℝ) + 1 → Real.exp x ≤ expUpperRat x N)
  ∧ (∀ (M : ℕ) (lam : ℝ), 0 ≤ lam → lam ≤ 1 → Real.exp (-lam) ≤ expNegUpperRat lam M)
  -- (2b) Exact Karamata tail domination 1 + T_p <=_icx 1 + B_p G_p for all 3 <= p₀ <= p
  ∧ (∀ (p p₀ : ℕ), 3 ≤ p₀ → p₀ ≤ p →
      let q_p : ℝ := (1 / ((p : ℝ) - 2)) * (((p₀ : ℝ) - 1) / (p₀ : ℝ))
      (0 < q_p ∧ q_p ≤ 1)
      ∧ (∑' a : ℕ, tpTail p (a + 1)) = 1 / ((p : ℝ) - 2)
      ∧ (∑' a : ℕ, bpGpTail p p₀ (a + 1)) = 1 / ((p : ℝ) - 2)
      ∧ (∀ k : ℕ, (∑' a : ℕ, tpTail p (k + a + 1)) ≤ ∑' a : ℕ, bpGpTail p p₀ (k + a + 1)))
  -- (2c) Bern(q) <=_icx Poisson(q) for every discrete nondecreasing convex f (summable against Poi(q))
  ∧ (∀ (q : ℝ) (f : ℕ → ℝ), 0 ≤ q → q ≤ 1 → DiscreteIncrConvex f →
      Summable (fun n : ℕ => Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * f n) →
      (1 - q) * f 0 + q * f 1 ≤ ∑' n : ℕ, Real.exp (-q) * (q ^ n / (n.factorial : ℝ)) * f n)
  -- (2d) Exact 3-line multiplicative discrete convexity: φ(wa) + φ(wb) <= φ(w) + φ(wab)
  ∧ (∀ (φ : ℝ → ℝ), ConvexOn ℝ (Set.Ici 0) φ → MonotoneOn φ (Set.Ici 0) →
      ∀ (w a b : ℝ), 0 ≤ w → 1 ≤ a → 1 ≤ b →
        φ (w * a) + φ (w * b) ≤ φ w + φ (w * a * b))
  -- (2e) Exact Compound-Poisson moments E[Y_T] = exp(σ) and E[Y_T^3]
  ∧ (∀ (p₀ : ℕ) (σ : ℝ), 3 ≤ p₀ → 0 ≤ σ →
      let lam : ℝ := σ * ((p₀ : ℝ) - 1) / (p₀ : ℝ)
      let e1G : ℝ := 1 + (p₀ : ℝ) / ((p₀ : ℝ) - 1)
      let e3G : ℝ := 1 + (p₀ : ℝ) * (7 * (p₀ : ℝ) ^ 2 - 2 * (p₀ : ℝ) + 1) / ((p₀ : ℝ) - 1) ^ 3
      (∑' a : ℕ, ((a + 2 : ℕ) : ℝ) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (a + 1))) = e1G
      ∧ (∑' a : ℕ, (((a + 2 : ℕ) : ℝ) ^ 3) * (((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (a + 1))) = e3G
      ∧ (∑' r : ℕ, Real.exp (-lam) * (lam ^ r / (r.factorial : ℝ)) * e1G ^ r) = Real.exp σ
      ∧ (∑' r : ℕ, Real.exp (-lam) * (lam ^ r / (r.factorial : ℝ)) * e3G ^ r)
          = Real.exp (σ * (7 * (p₀ : ℝ) ^ 2 - 2 * (p₀ : ℝ) + 1) / ((p₀ : ℝ) - 1) ^ 2))
  -- (2f) Exact zero-truncation bound for r >= 8 on {1..255}
  ∧ (∀ (r : ℕ), 8 ≤ r → ∀ (g : Fin r → ℕ), (∀ i, 2 ≤ g i) → 256 ≤ ∏ i : Fin r, g i)

/-! ## Part 3 Definitions: 1-Line Live-Excess Coupling Theorem (`EXC_1^LIN`) -/

/-- Number of rows in `S` whose modulus is a multiple of `d` that cover `x`. -/
def countHitsAtMod (S : List Row) (d : ℕ) (x : ℤ) : ℕ :=
  (S.filter (fun c => decide (d ∣ c.2 ∧ InClass c x))).length

/-- Number of rows in `S` whose modulus is a PROPER multiple of `d` (`c.2 ≠ d`) that cover `x`. -/
def countProperHitsAtMod (S : List Row) (d : ℕ) (x : ℤ) : ℕ :=
  (S.filter (fun c => decide (d ∣ c.2 ∧ c.2 ≠ d ∧ InClass c x))).length

/-- Case 2 `EXC_1^LIN(s, u_5)` live-excess bound for `H = {3, 5}`. -/
def exc1Lin35 (s : Fin 5 → ℚ) (v₀ : Fin 2 → ℚ) (w₀ : Fin 5 → ℚ) : ℚ :=
  let q := mod9Q s
  let a3 := mod9A3 s
  let s5 (i : Fin 5) : ℚ := 1 - allocCell v₀ w₀ i
  let t1 := max (q 0 * s5 0 + q 1 * s5 1 + q 2 * s5 2) (q 3 * s5 3 + q 4 * s5 4)
  let t2 := max5 (fun i => q i * s5 i)
  let t3 := a3 * max5 s5
  1 / 3 + t1 + t2 + t3 + (1 / 3) * mod9M3Tot s

/-- Case 2 `EXC_1^LIN(s, u_5, u_7)` live-excess bound for `H = {3, 5, 7}` (all 7 nonempty subsets). -/
def exc1Lin357 (s : Fin 5 → ℚ) (v₀ v₁ : Fin 2 → ℚ) (w₀ w₁ : Fin 5 → ℚ) : ℚ :=
  let q := mod9Q s
  let a3 := mod9A3 s
  let s5 (i : Fin 5) : ℚ := 1 - allocCell v₀ w₀ i
  let s7 (i : Fin 5) : ℚ := 1 - allocCell v₁ w₁ i
  let s57 (i : Fin 5) : ℚ := s5 i * s7 i
  let brCellA3 (f : Fin 5 → ℚ) : ℚ :=
    max (q 0 * f 0 + q 1 * f 1 + q 2 * f 2) (q 3 * f 3 + q 4 * f 4)
      + max5 (fun i => q i * f i)
      + a3 * max5 f
  brCellA3 s57
    + (1 / 3) * (∑ i : Fin 5, q i * s7 i)
    + (1 / 5) * (∑ i : Fin 5, q i * s5 i)
    + (1 / 3) * brCellA3 s7
    + (1 / 5) * brCellA3 s5
    + (1 / 15) * (1 + mod9M3Tot s)

/-- Property 3: 1-Line Live-Excess Coupling Theorem (`EXC_1^LIN`):
    - Pointwise `(N_d(x) - 1)_+ ≤ N_d^{proper}(x)` on any distinct-moduli list `S`,
    - Exact continuous bound `L_{35} + r * EXC_1^LIN ≤ 1/3 + (37/27) * r` for ALL Cases 0, 1, 2
      and ALL `r ∈ [0, 1/3]` (`-17.8%` vs `5/3`),
    - Exact continuous bound `L_{357} + r * EXC_1^LIN ≤ 82/135 + (209/135) * r` for ALL Cases 0, 1, 2
      and ALL `r ∈ [0, 1/14]` (`-29.6%` vs `11/5`). -/
def LiveExcessCouplingProp : Prop :=
  -- (3a) 1-line pointwise excess inequality on any distinct-moduli row list
  (∀ (S : List Row), S.Pairwise (fun a b => a.2 ≠ b.2) →
      ∀ (d : ℕ) (x : ℤ),
        max (0 : ℚ) ((countHitsAtMod S d x : ℚ) - 1) ≤ (countProperHitsAtMod S d x : ℚ))
  -- (3b) H = {3, 5}: ALL 3 cases (Case 0, Case 1, continuous Case 2) for ALL r in [0, 1/3]
  ∧ (∀ (r : ℚ), 0 ≤ r → r ≤ 1 / 3 →
      1 / 5 + (17 / 15) * r ≤ 1 / 3 + (37 / 27) * r
      ∧ 3 / 11 + (47 / 33) * r ≤ 1 / 3 + (37 / 27) * r
      ∧ (∀ (s : Fin 5 → ℚ) (v₀ : Fin 2 → ℚ) (w₀ : Fin 5 → ℚ),
          Mod9CellWeights s → ValidAlloc (1 / 3) v₀ w₀ →
          mod9L35 s v₀ w₀ + r * exc1Lin35 s v₀ w₀ ≤ 1 / 3 + (37 / 27) * r))
  -- (3c) H = {3, 5, 7}: ALL 3 cases (Case 0, Case 1, continuous Case 2) for ALL r in [0, 1/14]
  ∧ (∀ (r : ℚ), 0 ≤ r → r ≤ 1 / 14 →
      32 / 75 + (39 / 25) * r ≤ 82 / 135 + (209 / 135) * r
      ∧ 92 / 165 + (21 / 11) * r ≤ 82 / 135 + (209 / 135) * r
      ∧ (∀ (s : Fin 5 → ℚ) (v₀ v₁ : Fin 2 → ℚ) (w₀ w₁ : Fin 5 → ℚ),
          Mod9CellWeights s → ValidAlloc (1 / 3) v₀ w₀ → ValidAlloc (1 / 5) v₁ w₁ →
          mod9Case2_3 s (1 / 5) v₀ v₁ w₀ w₁ + r * exc1Lin357 s v₀ v₁ w₀ w₁
            ≤ 82 / 135 + (209 / 135) * r))

/-! ## Part 4 Definitions: 4-Line Rearrangement + AM-GM Pairwise-Coprime Bound (`PC_max`) -/

/-- Consecutive high-prime pairing sum `∑ c_{(2j-1)} c_{(2j)} + 1_{m odd} c_{(m)} c_cut`. -/
def hiPairSum (c₁ : ℕ → ℚ) (c_cut : ℚ) : List ℕ → ℚ
  | [] => 0
  | [a] => c₁ a * c_cut
  | a :: b :: rest => c₁ a * c₁ b + hiPairSum c₁ c_cut rest

/-- Exact prime-power Euler cap `∏_{p^e || d} c₁(p) / p^{e - 1}` of `d`. -/
noncomputable def exactPrimePowerCap (c₁ : ℕ → ℚ) (d : ℕ) : ℚ :=
  ∏ p ∈ d.primeFactors, c₁ p / (p : ℚ) ^ (d.factorization p - 1)

/-- Property 4: 4-Line Rearrangement + AM-GM Pairwise-Coprime Bound (`PC_max`):
    - Finite prime-square tail telescoping `∑_{q ∈ F, q > B} 1/q² ≤ 1/B`,
    - Exact prime-power cap dominance `exactPrimePowerCap c₁ d ≤ c₁ q₁ * c₁ q₂`,
    - Universal `PC_max` upper bound over ANY pairwise-coprime finite set `R` of integers with `ω(d) ≥ 2`. -/
def PairwiseCoprimeMaxProp : Prop :=
  -- (4a) Finite telescoping tail sum over ℚ
  (∀ (B : ℕ) (F : Finset ℕ), 1 ≤ B → (∀ q ∈ F, B < q) →
      (∑ q ∈ F, (1 : ℚ) / ((q : ℚ) ^ 2)) ≤ 1 / (B : ℚ))
  -- (4b) Prime-power cap dominance by any two distinct prime divisors
  ∧ (∀ (c₁ : ℕ → ℚ) (d q₁ q₂ : ℕ),
      (∀ q, 0 ≤ c₁ q ∧ c₁ q ≤ 1) →
      d ≠ 0 → q₁.Prime → q₂.Prime → q₁ ≠ q₂ → q₁ ∣ d → q₂ ∣ d →
      exactPrimePowerCap c₁ d ≤ c₁ q₁ * c₁ q₂)
  -- (4c) Complete Rearrangement + AM-GM PC_max theorem
  ∧ (∀ (B : ℕ) (C : ℚ) (c₁ : ℕ → ℚ) (Q_hi : List ℕ) (R : Finset ℕ) (cap : ℕ → ℚ),
      1 ≤ B → 0 ≤ C →
      (∀ q, 0 ≤ c₁ q ∧ c₁ q ≤ 1) →
      (∀ q, B < q → c₁ q ≤ C / (q : ℚ)) →
      Q_hi.Nodup →
      Q_hi.Pairwise (fun a b => c₁ b ≤ c₁ a) →
      (∀ q ∈ Q_hi, q.Prime ∧ q ≤ B ∧ C / (B : ℚ) ≤ c₁ q) →
      (∀ q, q.Prime → q ≤ B → C / (B : ℚ) ≤ c₁ q → q ∈ Q_hi) →
      (∀ d₁ ∈ R, ∀ d₂ ∈ R, d₁ ≠ d₂ → Nat.Coprime d₁ d₂) →
      (∀ d ∈ R, ∃ q₁ q₂, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ d ∧ q₂ ∣ d) →
      (∀ d ∈ R, ∀ q₁ q₂, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → q₁ ∣ d → q₂ ∣ d →
        cap d ≤ c₁ q₁ * c₁ q₂) →
      let Q_lo : Finset ℕ := (Finset.Icc 1 B).filter (fun q => q.Prime ∧ q ∉ Q_hi)
      (∑ d ∈ R, cap d)
        ≤ hiPairSum c₁ (C / (B : ℚ)) Q_hi
          + (1 / 2) * (∑ q ∈ Q_lo, (c₁ q) ^ 2)
          + C ^ 2 / (2 * (B : ℚ)))

/-! ## Part 5 Definitions: Shared-Modulus Prime Graph `G_sh(S)` Vertex-Cover Bridge -/

/-- Edge `{q₁, q₂}` in the Shared-Modulus Prime Graph `G_sh(S)` on `𝒫_{≥ 7}`:
    distinct primes `q₁, q₂ ≥ 7` with `q₁ * q₂ ∣ gcd(m₁, m₂)` for distinct moduli `m₁ ≠ m₂` in `S`. -/
def SharedModPrimeEdge (S : List Row) (q₁ q₂ : ℕ) : Prop :=
  q₁.Prime ∧ q₂.Prime ∧ 7 ≤ q₁ ∧ 7 ≤ q₂ ∧ q₁ ≠ q₂
    ∧ ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁.2 ≠ c₂.2 ∧ q₁ * q₂ ∣ Nat.gcd c₁.2 c₂.2

/-- Vertex cover predicate on `G_sh(S)`. -/
def IsVertexCoverOfGsh (S : List Row) (A : Finset ℕ) : Prop :=
  ∀ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ → q₁ ∈ A ∨ q₂ ∈ A

/-- Exact repeated `H`-free mixed cofactor `d ∈ ℛ_H(S)`: `d > 1`, `gcd(d, p) = 1` for all `p ∈ H`,
    `ω(d) ≥ 2`, and `d` is the EXACT `H`-free cofactor of two distinct moduli `m₁ = h₁ d ≠ m₂ = h₂ d`
    in `S` (with `h₁, h₂` both `H`-smooth). -/
def IsExactRepeatedHFreeCofactor (H : Finset ℕ) (S : List Row) (d : ℕ) : Prop :=
  1 < d
    ∧ (∀ p ∈ H, Nat.Coprime p d)
    ∧ (∃ q₁ q₂, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ d ∧ q₂ ∣ d)
    ∧ (∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁.2 ≠ c₂.2
        ∧ (∃ h₁, c₁.2 = h₁ * d ∧ ∀ p, p.Prime → p ∣ h₁ → p ∈ H)
        ∧ (∃ h₂, c₂.2 = h₂ * d ∧ ∀ p, p.Prime → p ∣ h₂ → p ∈ H))

/-- Property 5: Shared-Modulus Prime Graph `G_sh(S)` Vertex-Cover Bridge, Complete Transversal
    Reduction (`|A| ≥ 2` and `∑_{p ∈ A} 1/(p - 2) > 9/250`), and the 2-Modulus Separation Witness
    `S₀ = [(0, 273), (0, 1001)]` demonstrating why `G_sh(S)` (rather than `ℛ_{35}`) is essential. -/
def SharedPrimeGraphProp : Prop :=
  -- (5a) G_sh(S) vertex-cover exclusion from exact repeated ({3,5} ∪ T)-free cofactor
  (∀ (S : List Row) (T : Finset ℕ) (d : ℕ),
      (∀ c ∈ S, Odd c.2) →
      IsExactRepeatedHFreeCofactor ({3, 5} ∪ T) S d →
      (∃ q₁ q₂, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ∉ T ∧ q₂ ∉ T)
      ∧ ¬ IsVertexCoverOfGsh S T)
  -- (5b) Induced subgraph G_sh^{(7)}(S) exclusion from exact repeated ({3,5,7} ∪ T)-free cofactor
  ∧ (∀ (S : List Row) (T : Finset ℕ) (d : ℕ),
      (∀ c ∈ S, Odd c.2) →
      IsExactRepeatedHFreeCofactor ({3, 5, 7} ∪ T) S d →
      ∃ q₁ q₂, SharedModPrimeEdge S q₁ q₂ ∧ 11 ≤ q₁ ∧ 11 ≤ q₂ ∧ q₁ ∉ T ∧ q₂ ∉ T)
  -- (5c) Complete singleton + reciprocal-sum transversal theorem on G_sh(S)
  ∧ (∀ (S : List Row),
      (∀ c ∈ S, Odd c.2) →
      (∀ p ∈ ({7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
        ∃ d, IsExactRepeatedHFreeCofactor {3, 5, p} S d) →
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 11 ≤ p) →
        (∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 2)) ≤ 9 / 250 →
        ∃ d, IsExactRepeatedHFreeCofactor ({3, 5} ∪ T) S d) →
      ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ 7 ≤ p) → IsVertexCoverOfGsh S A →
        2 ≤ A.card ∧ (9 : ℚ) / 250 < ∑ p ∈ A, (1 : ℚ) / ((p : ℚ) - 2))
  -- (5d) Explicit 2-modulus separation witness: 91 ∈ ℛ_{3,5,11}(S₀) and (7,13) ∈ E(G_sh(S₀)),
  --      yet ℛ_{3,5}(S₀) = ∅!
  ∧ (IsExactRepeatedHFreeCofactor {3, 5, 11} [(0, 273), (0, 1001)] 91
      ∧ SharedModPrimeEdge [(0, 273), (0, 1001)] 7 13
      ∧ ¬ ∃ d : ℕ, IsExactRepeatedHFreeCofactor {3, 5} [(0, 273), (0, 1001)] d)

/-! ## Compiled Local Non-Vacuity & Sanity Fixtures -/

/-- Canonical `Case2_vB` vertex: `s = (1/9, 1/9, 1/9, 1/18, 1/9)` (`M₃ = 1/2`). -/
def fixtureVertVB (i : Fin 5) : ℚ :=
  if i = 3 then 1 / 18 else 1 / 9

theorem fixture_vert_vB_valid : Mod9CellWeights fixtureVertVB := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [fixtureVertVB]
  · norm_num [Fin.sum_univ_five, fixtureVertVB]

theorem fixture_mod9_357_attains_82_135 :
    let v₀ : Fin 2 → ℚ := fun b => if b = 0 then 1 / 3 else 0
    let w₀ : Fin 5 → ℚ := fun i => if i = 0 then 1 / 3 else 0
    let v₁ : Fin 2 → ℚ := fun b => if b = 0 then 1 / 5 else 0
    let w₁ : Fin 5 → ℚ := fun i => if i = 4 then 1 / 5 else 0
    ValidAlloc (1 / 3) v₀ w₀
    ∧ ValidAlloc (1 / 5) v₁ w₁
    ∧ mod9Case2_3 fixtureVertVB (1 / 5) v₀ v₁ w₀ w₁ = 82 / 135 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b; fin_cases b <;> norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_five]
  · intro b; fin_cases b <;> norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_five]
  · norm_num [mod9Case2_3, mod9Q, mod9M3, mod9A3, mod9M3Tot, max5, allocCell, brOf,
      fixtureVertVB, Fin.sum_univ_five]

theorem fixture_exc1_lin_35_attains_37_27 :
    let v₀ : Fin 2 → ℚ := fun b => if b = 0 then 1 / 3 else 0
    let w₀ : Fin 5 → ℚ := fun i => if i = 0 then 1 / 3 else 0
    mod9L35 fixtureVertVB v₀ w₀ = 1 / 3
    ∧ exc1Lin35 fixtureVertVB v₀ w₀ = 37 / 27 := by
  constructor <;>
    norm_num [mod9L35, exc1Lin35, mod9Q, mod9M3, mod9A3, mod9M3Tot, max5, allocCell, brOf,
      fixtureVertVB, Fin.sum_univ_five]

theorem fixture_pc_max_nonvacuous :
    hiPairSum (fun p => if p = 7 then 1 / 4 else if p = 11 then 1 / 8 else 1 / 16)
      (1 / 20) [7, 11, 13] = 1 / 32 + 1 / 320 := by
  norm_num [hiPairSum]

theorem fixture_gsh_nonvacuous_edge :
    SharedModPrimeEdge [(0, 273), (0, 1001)] 7 13 := by
  refine ⟨by norm_num, by norm_num, by decide, by decide, by decide,
    (0, 273), by simp, (0, 1001), by simp, by decide, by decide⟩

end E7
