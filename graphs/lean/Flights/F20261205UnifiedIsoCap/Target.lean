import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace E7

open Finset BigOperators

-- ============================================================================
-- Self-Contained Finitary Probability, Distortion Kernel & Case-2 Simplex Types
-- (Zero cross-flight imports; fully self-contained for CHECKER_POLICY v1.2)
-- ============================================================================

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

/-- Exact 1-step distortion kernel multiplier `w(x)` on `(α, μ)` for combined event `B`
    and constant threshold `δ ∈ [0, 1)`. -/
def distortionWeight {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (x : α) : ℚ :=
  let a := μ.prob B
  if a ≤ δ then
    if B x then 0 else 1 / (1 - a)
  else
    if B x then (a - δ) / (a * (1 - δ)) else 1 / (1 - δ)

/-- A finite monotone breakpoint partition `0 = b 0 ≤ b 1 ≤ ... ≤ b m = L` of `[0, L]` over `ℚ`. -/
structure IntervalGrid (L : ℚ) where
  m : ℕ
  b : Fin (m + 1) → ℚ
  mono : Monotone b
  b_zero : b 0 = 0
  b_last : b (Fin.last m) = L

/-- Length of the `k`-th subinterval `[b k, b (k+1)]` of `G`. -/
def IntervalGrid.len {L : ℚ} (G : IntervalGrid L) (k : Fin G.m) : ℚ :=
  G.b k.succ - G.b k.castSucc

/-- Breakpoint coverage predicate: `r` appears among the grid points of `G`. -/
def IntervalGrid.covers {L : ℚ} (G : IntervalGrid L) (r : ℚ) : Prop :=
  ∃ q : Fin (G.m + 1), G.b q = r

/-- Maximum of 5 rational numbers (used for Case-2 mod-9 `s_max`). -/
def max5 (f : Fin 5 → ℚ) : ℚ :=
  max (max (max (max (f 0) (f 1)) (f 2)) (f 3)) (f 4)

/-- Total Case-2 mod-9 live mass `M₃ = ∑_{i : Fin 5} s_i`. -/
def mod9M3 (s : Fin 5 → ℚ) : ℚ := ∑ i : Fin 5, s i

/-- Normalized Case-2 mod-9 cell weights `q_i = s_i / M₃`. -/
def mod9Q (s : Fin 5 → ℚ) (i : Fin 5) : ℚ := s i / mod9M3 s

/-- Unnormalized Case-2 mod-3 branch masses `s_R = s₀ + s₁ + s₂` and `s_B = s₃ + s₄`. -/
def mod9SR (s : Fin 5 → ℚ) : ℚ := s 0 + s 1 + s 2
def mod9SB (s : Fin 5 → ℚ) : ℚ := s 3 + s 4

/-- Normalized Case-2 mod-3 branch masses `q_R = s_R / M₃` and `q_B = s_B / M₃`. -/
def mod9QR (s : Fin 5 → ℚ) : ℚ := mod9SR s / mod9M3 s
def mod9QB (s : Fin 5 → ℚ) : ℚ := mod9SB s / mod9M3 s

/-- Continuous Case-2 5-cell mod-9 simplex:
    `s_i ∈ [1/18, 1/9]` for each live cell `i : Fin 5`, and total mass `M₃ ∈ [1/2, 5/9]`. -/
def Mod9CellWeights (s : Fin 5 → ℚ) : Prop :=
  (∀ i : Fin 5, (1 / 18 : ℚ) ≤ s i ∧ s i ≤ 1 / 9) ∧
  ((1 / 2 : ℚ) ≤ mod9M3 s ∧ mod9M3 s ≤ 5 / 9)

/-- The 6 extreme vertices of the Case-2 5-cell mod-9 polytope `Mod9CellWeights`:
    `0`: all `1/9` (`v_none`), `1..3`: one cell in branch `R` at `1/18` (`v_R` orbit),
    `4..5`: one cell in branch `B` at `1/18` (`v_B` orbit). -/
def sVert6 (k : Fin 6) (i : Fin 5) : ℚ :=
  match k.val with
  | 0 => 1 / 9
  | 1 => if i.val = 0 then 1 / 18 else 1 / 9
  | 2 => if i.val = 1 then 1 / 18 else 1 / 9
  | 3 => if i.val = 2 then 1 / 18 else 1 / 9
  | 4 => if i.val = 3 then 1 / 18 else 1 / 9
  | _ => if i.val = 4 then 1 / 18 else 1 / 9

/-- Discrete convexity of a rational function on `α → ℚ`. -/
def IsConvexQ {α : Type} (f : (α → ℚ) → ℚ) : Prop :=
  ∀ x y : α → ℚ, ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
    f (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * f x + t * f y

-- ============================================================================
-- Unified Iso-Cap Definitions
-- ============================================================================

/-- Non-convex per-bin Iso-Cap integrand:
    `f_p(y) := E_X[(y + X - 1 - K_p)_+] - L_H * (y - 1 - K_p)_+`. -/
def isoCapBinIntegrand {α : Type*} [Fintype α] (μX : FinProb α) (X : α → ℚ)
    (L_H K_p y : ℚ) : ℚ :=
  μX.exp (fun a => hinge (y + X a - 1 - K_p)) - L_H * hinge (y - 1 - K_p)

/-- Exact Iso-Cap remainder `ψ_Y(u) := (Y - 1 - K + u)_+ - (Y - 1 - K)_+`. -/
def isoCapRem (y K u : ℚ) : ℚ :=
  hinge (y - 1 - K + u) - hinge (y - 1 - K)

/-- Exact finite-truncation `X_H` hinge expectation formula via CDF and partial first-moment sums. -/
def exactCdfHingeExp {M : ℕ} (p : Fin (M + 1) → ℚ) (t : ℚ) : ℚ :=
  let EX : ℚ := ∑ k : Fin (M + 1), p k * (k.val : ℚ)
  let cdf : ℚ := ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => (k.val : ℚ) ≤ t), p k
  let csum : ℚ := ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) => (k.val : ℚ) ≤ t), p k * (k.val : ℚ)
  EX - t + t * cdf - csum

-- ============================================================================
-- Branch-Only Live-Shrunk Box Definitions (`BRANCH_LIVEBOX_THEOREM.md`)
-- ============================================================================

/-- Head prime cap `c_p = (p - 1) / (p - 2)` and branch-removal budget `s_p = 1 / (p - 2)`. -/
def headCap (p : ℕ) : ℚ := ((p : ℚ) - 1) / ((p : ℚ) - 2)
def headBudget (p : ℕ) : ℚ := 1 / ((p : ℚ) - 2)

/-- Exact finite-depth (`A ≥ 3`) Case-2 branch integral `Φ_A(s, s_br; m, t)`:
    integrates `(m * (1 + ∑_{a=1}^{A} 1_{w ≤ r_a}) - t)_+` over `[0, q_br]`,
    where `r_1 = q_br`, `r_2 = q_max`, and `r_a = c_3 / 3^a = 1 / (M₃ * 3^a)` for `3 ≤ a ≤ A`. -/
def branchPhiFin (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (m t : ℚ) : ℚ :=
  let M3 := mod9M3 s
  let q_br := s_br / M3
  let q_max := max5 s / M3
  let c3 := 1 / M3
  (q_br - q_max) * hinge (2 * m - t)
  + (q_max - c3 / 27) * hinge (3 * m - t)
  + (∑ a ∈ Finset.Ico 3 A, (c3 / (3 : ℚ) ^ a - c3 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
  + (c3 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t)

/-- `s`-independent constant part `C_A(m, t)` in the exact `M₃`-scaled identity
    `M₃ * Φ_A(s, s_br; m, t) = (2m - t)_+ * s_br + ((3m - t)_+ - (2m - t)_+) * s_max + C_A(m, t)`. -/
def branchPhiConst (A : ℕ) (m t : ℚ) : ℚ :=
  -(1 / 27 : ℚ) * hinge (3 * m - t)
  + (∑ a ∈ Finset.Ico 3 A, (1 / (3 : ℚ) ^ a - 1 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
  + (1 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t)

/-- Single-prime `T_p` factor weight at multiplicity `b : ℕ` (with `b = 0` carrying the
    branch-shrunk mass `1 - c_p/p - v_p`, and `b ≥ 1` carrying the disjoint `T_p = b` mass
    `c_p * (p^{-b} - p^{-(b+1)})` for `b < B` or `c_p * p^{-B}` at `b = B`). -/
def primeBranchFactor (p B : ℕ) (v : ℚ) (b : ℕ) : ℚ :=
  let cp := headCap p
  if b = 0 then 1 - cp / (p : ℚ) - v
  else if b < B then cp * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))
  else if b = B then cp / (p : ℚ) ^ B
  else 0

/-- Product weight `w(b; v) = ∏_{j : Fin k} primeBranchFactor (P j) B (v j) (b j)`. -/
def prodBranchWeight {k : ℕ} (P : Fin k → ℕ) (B : ℕ) (v : Fin k → ℚ) (b : Fin k → ℕ) : ℚ :=
  ∏ j : Fin k, primeBranchFactor (P j) B (v j) (b j)

/-- Exact total mass `M_br(s, v_R, v_B) = q_R * ∏ (1 - v_R j) + q_B * ∏ (1 - v_B j)`. -/
def branchTotalMass {k : ℕ} (s : Fin 5 → ℚ) (vR vB : Fin k → ℚ) : ℚ :=
  mod9QR s * (∏ j : Fin k, (1 - vR j)) + mod9QB s * (∏ j : Fin k, (1 - vB j))

/-- Exact zero-truncation closed-form first moment `E_{1, br}(s, v_R, v_B)` (`#41` Lock 1). -/
def branchExactE1 {k : ℕ} (P : Fin k → ℕ) (s : Fin 5 → ℚ) (vR vB : Fin k → ℚ) : ℚ :=
  let qR := mod9QR s
  let qB := mod9QB s
  let qmax := max5 s / mod9M3 s
  let c3 := 1 / mod9M3 s
  let PR := ∏ j : Fin k, (headCap (P j) - vR j)
  let PB := ∏ j : Fin k, (headCap (P j) - vB j)
  let PRB := ∏ j : Fin k, (headCap (P j) - max (vR j) (vB j))
  (2 * qR + qmax + c3 / 18) * PR
  + (2 * qB + qmax + c3 / 18) * (PB - PRB)
  + qB * PRB

/-- Coupled Branch-LiveBox single-threshold expectation:
    `w_R * Φ_A(s, s_R; m, t) + (w_B - w_RB) * Φ_A(s, s_B; m, t) + w_RB * q_B * (m - t)_+`. -/
def branchTerm {k : ℕ} (P : Fin k → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (vR vB : Fin k → ℚ) (b : Fin k → ℕ) (t : ℚ) : ℚ :=
  let m : ℚ := ∏ j : Fin k, (((b j + 1 : ℕ) : ℚ))
  let wR := prodBranchWeight P B vR b
  let wB := prodBranchWeight P B vB b
  let wRB := prodBranchWeight P B (fun j => max (vR j) (vB j)) b
  wR * branchPhiFin s (mod9SR s) A m t
  + (wB - wRB) * branchPhiFin s (mod9SB s) A m t
  + wRB * mod9QB s * hinge (m - t)

/-- Coupled Branch-LiveBox per-bin integrand `h_p(y)` on a finite nonnegative sub-probability `μ_br`:
    `∑_i w_i * (y + x_i - 1 - K_p)_+ - (M_br - (1 - L_H)) * (y - 1 - K_p)_+`. -/
def branchLiveBoxBinIntegrand {ι : Type*} [Fintype ι] (w x : ι → ℚ)
    (M_br L_H K_p y : ℚ) : ℚ :=
  (∑ i : ι, w i * hinge (y + x i - 1 - K_p)) - (M_br - (1 - L_H)) * hinge (y - 1 - K_p)

-- ============================================================================
-- Non-Vacuity Concrete Fixtures (Direct Witness Checks in `Target.lean`)
-- ============================================================================

/-- Concrete Case-2 vertex witness `v_B` (`s 3 = 1/18`, others `1/9`). -/
def fixtureVertVB : Fin 5 → ℚ := sVert6 4

lemma fixture_vertVB_valid : Mod9CellWeights fixtureVertVB := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [fixtureVertVB, sVert6]
  · norm_num [fixtureVertVB, sVert6, mod9M3, Fin.sum_univ_five]

lemma fixture_p5_disjoint : headCap 5 / 5 < 1 - headBudget 5 := by
  norm_num [headCap, headBudget]

-- ============================================================================
-- Target Proposition 1: Unified Iso-Cap Distortion Theorem (`UNIFIED_ISOCAP_THEOREM.md`)
-- ============================================================================

def UnifiedIsoCapProp : Prop :=
  -- (1a) 1-Step Combined-Event Iso-Cap Distortion Kernel & Uniform Cylinder Caps:
  (∀ {α : Type} [Fintype α] (μ : FinProb α)
      (E_all M_evt : α → Prop) [DecidablePred E_all] [DecidablePred M_evt]
      (p : ℕ) (γ : ℚ),
      3 ≤ p → 1 < γ → γ < (p : ℚ) →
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
          ≤ min 1 (γ / (p : ℚ) ^ a))) ∧
  -- (1b) Finite Convex-Combination e-Jensen Across e = 1..H_p (Handles Distinct Residues p^{e_1} ≠ p^{e_2}):
  (∀ (p H_p : ℕ) (K u α_bad : ℚ) (M : Fin H_p → ℚ),
      2 ≤ p →
      α_bad ≤ u / ((p : ℚ) - 1) + ∑ e : Fin H_p, M e / (p : ℚ) ^ (e.val + 1) →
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
          ≤ Y.exp (fun b => hinge (yval b - 1 - K + u)))) ∧
  -- (1c) Remainder Convexity ψ_Y, Fibre Integration on G_H ⊆ B_H, Global OBJ_IsoCap & EXC_1^LIN Cancellation:
  ((∀ y K : ℚ,
      isoCapRem y K 0 = 0 ∧
      (∀ u, 0 ≤ u → 0 ≤ isoCapRem y K u) ∧
      (∀ u₁ u₂, u₁ ≤ u₂ → isoCapRem y K u₁ ≤ isoCapRem y K u₂) ∧
      (∀ u₁ u₂ t, 0 ≤ t → t ≤ 1 →
        isoCapRem y K ((1 - t) * u₁ + t * u₂)
          ≤ (1 - t) * isoCapRem y K u₁ + t * isoCapRem y K u₂)) ∧
   (∀ {α : Type} [Fintype α] (ν : FinProb α) (G : α → Prop) [DecidablePred G]
      (y K : ℚ) (u : α → ℚ),
      (∀ x, 0 ≤ u x) →
      ∑ x ∈ Finset.univ.filter G, ν.pmf x * hinge (y - 1 - K + u x)
        ≤ ν.prob G * hinge (y - 1 - K) + ν.exp (fun x => isoCapRem y K (u x))) ∧
   (∀ {ι : Type} [Fintype ι] (c J A : ι → ℚ)
      (L_true L_H E_lin E_star pen J_DP r_max : ℚ),
      (∀ p, 0 ≤ c p) → (∀ p, 0 ≤ J p) →
      0 ≤ pen → 0 < r_max →
      (∑ p : ι, c p * J p) ≤ J_DP → J_DP < 1 →
      pen ≤ r_max * (1 - J_DP) →
      (∀ r, 0 ≤ r → r ≤ r_max → L_true + r * E_lin ≤ L_H + r * E_star) →
      1 ≤ L_true + (∑ p : ι, c p * ((1 - L_true) * J p + (A p - J p))) + pen * E_lin →
      1 ≤ L_H + (∑ p : ι, c p * (A p - L_H * J p)) + pen * E_star)) ∧
  -- (1d) Non-Convex f_p(y) Grid-Clamp Soundness, Exact CDF Hinge Formula, Cubic Hinge & #38 Lock 2 Tail Bounds:
  ((∀ {α : Type} [Fintype α] (μX : FinProb α) (X : α → ℚ) (L_H K_p : ℚ),
      (∀ a, 0 ≤ X a) → 0 ≤ L_H → L_H ≤ 1 → 0 ≤ K_p →
      (∀ y, (1 - L_H) * hinge (y - 1 - K_p) ≤ isoCapBinIntegrand μX X L_H K_p y) ∧
      (∀ y, 0 ≤ isoCapBinIntegrand μX X L_H K_p y) ∧
      (∀ y₁ y₂, y₁ ≤ y₂ → isoCapBinIntegrand μX X L_H K_p y₁ ≤ isoCapBinIntegrand μX X L_H K_p y₂) ∧
      (∀ y, 1 + K_p ≤ y →
        isoCapBinIntegrand μX X L_H K_p y = μX.exp X + (1 - L_H) * (y - 1 - K_p)) ∧
      (∀ G_max y, 1 + K_p ≤ G_max → G_max + 1 ≤ y →
        isoCapBinIntegrand μX X L_H K_p y - isoCapBinIntegrand μX X L_H K_p G_max
          ≤ (1 - L_H) * (y ^ 3 / (G_max + 1) ^ 2))) ∧
   (∀ (M : ℕ) (μX : FinProb (Fin (M + 1))) (t : ℚ),
      0 < t →
      μX.exp (fun k => hinge ((k.val : ℚ) - t)) = exactCdfHingeExp μX.pmf t) ∧
   (∀ (θ y x K : ℚ), 0 ≤ θ → θ ≤ 1 → 1 ≤ y → 0 ≤ x → 0 ≤ K →
      hinge (y + x - 1 - K) ≤ hinge (y - (1 - θ) * K) + hinge (x - θ * K)) ∧
   (∀ (z t : ℚ), 0 ≤ z → 0 < t → hinge (z - t) ≤ (4 / 27 : ℚ) * (z ^ 3 / t ^ 2)) ∧
   (10 * (3520 : ℕ) ^ 64 ≤ 37 * (3449 : ℕ) ^ 64 ∧
    10 * 2 * (7 * (2 ^ 24 : ℕ) ^ 2 - 2 * (2 ^ 24 : ℕ) + 1) * (2 ^ 24 : ℕ)
      ≤ 142 * (2 ^ 24 - 1 : ℕ) ^ 3) ∧
   (∀ (N : ℕ) (F : Finset ℕ), 2 ≤ N → (∀ q ∈ F, N < q) →
      ∑ q ∈ F, (1 : ℚ) / (((q : ℚ) - 1) ^ 3) ≤ 1 / (2 * ((N : ℚ) - 1) * (N : ℚ))))

-- ============================================================================
-- Target Proposition 2: 100%-Convex Branch-Only Live-Shrunk Box Theorem
-- (`BRANCH_LIVEBOX_THEOREM.md` + `#41` Locks 1–4)
-- ============================================================================

def BranchLiveBoxProp : Prop :=
  -- (2a) Exact Disjointness of T_p ≥ 1 and a = 1 Killing Zones + Conditional Cap < 1 for ALL p ≥ 5:
  (∀ (p : ℕ) (vR vB : ℚ), 5 ≤ p → 0 ≤ vR → 0 ≤ vB → vR + vB ≤ headBudget p →
      headCap p / (p : ℚ) < 1 - headBudget p ∧
      headCap p / (p : ℚ) < 1 - max vR vB ∧
      0 < 1 - max vR vB ∧
      headCap p / ((p : ℚ) * (1 - vR)) ≤ 2 / 5 ∧
      headCap p / ((p : ℚ) * (1 - vB)) ≤ 2 / 5) ∧
  -- (2b) Branch-Split Hinge Superadditivity & Exact 2-Branch FREE-Partition Interval Bound (ZERO TIED Assumption):
  ((∀ (m t z₁ z₂ : ℚ), 0 ≤ z₁ → 0 ≤ z₂ →
      (hinge (m + z₁ - t) - hinge (m - t)) + (hinge (m + z₂ - t) - hinge (m - t))
        ≤ hinge (m + (z₁ + z₂) - t) - hinge (m - t)) ∧
   (∀ {K : ℕ} (q_small q_big m t : ℚ)
      (mR mB rR rB r : Fin K → ℚ) (G : IntervalGrid q_big),
      0 ≤ q_small → q_small ≤ q_big → 0 ≤ m →
      (∀ a, 0 ≤ mR a ∧ 0 ≤ mB a ∧ mR a + mB a ≤ m) →
      (∀ a, rR a ≤ r a ∧ rB a ≤ r a) →
      G.covers q_small →
      (∑ k : Fin G.m, G.len k * hinge (m + (∑ a : Fin K, mR a * indQ (G.b k.succ ≤ rR a)) - t))
      + (∑ k ∈ Finset.univ.filter (fun k : Fin G.m => G.b k.succ ≤ q_small),
          G.len k * hinge (m + (∑ a : Fin K, mB a * indQ (G.b k.succ ≤ rB a)) - t))
        ≤ (∑ k : Fin G.m, G.len k * hinge (m * (1 + ∑ a : Fin K, indQ (G.b k.succ ≤ r a)) - t))
          + q_small * hinge (m - t))) ∧
  -- (2c) Case-2 Mod-9 Strict Ordering, Exact M₃-Scaled Φ_A Identity, Exact Total Mass M_br & Exact First Moment E_{1,br}:
  ((∀ s : Fin 5 → ℚ, Mod9CellWeights s →
      (5 / 18 : ℚ) ≤ mod9SR s ∧ mod9SR s ≤ 1 / 3 ∧
      (1 / 6 : ℚ) ≤ mod9SB s ∧ mod9SB s ≤ 2 / 9 ∧
      (1 / 10 : ℚ) ≤ max5 s ∧ max5 s ≤ 1 / 9 ∧
      (1 / 27 : ℚ) < max5 s ∧ max5 s < mod9SB s ∧ mod9SB s < mod9SR s ∧
      mod9QB s < mod9QR s) ∧
   (∀ (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (m t : ℚ),
      Mod9CellWeights s → max5 s ≤ s_br → 3 ≤ A → 0 ≤ m →
      (mod9M3 s * branchPhiFin s s_br A m t
        = hinge (2 * m - t) * s_br + (hinge (3 * m - t) - hinge (2 * m - t)) * max5 s
          + branchPhiConst A m t) ∧
      ((s_br / mod9M3 s) * hinge (m - t) ≤ branchPhiFin s s_br A m t) ∧
      (branchPhiFin s s_br A m 0
        = m * (2 * (s_br / mod9M3 s) + max5 s / mod9M3 s
               + (1 / mod9M3 s) * (1 / 18 - 1 / (2 * (3 : ℚ) ^ A))))) ∧
   (∀ {k : ℕ} (P : Fin k → ℕ) (A B : ℕ) (s : Fin 5 → ℚ) (vR vB : Fin k → ℚ),
      Mod9CellWeights s → 3 ≤ A → 1 ≤ B →
      (∀ j, 5 ≤ P j) → (∀ j, 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P j)) →
      let supp : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.range (B + 1))
      (∀ b ∈ supp,
        0 ≤ prodBranchWeight P B (fun j => max (vR j) (vB j)) b ∧
        prodBranchWeight P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight P B vB b ∧
        prodBranchWeight P B (fun j => max (vR j) (vB j)) b ≤ prodBranchWeight P B vR b) ∧
      (∑ b ∈ supp,
          (prodBranchWeight P B vR b * mod9QR s
           + (prodBranchWeight P B vB b - prodBranchWeight P B (fun j => max (vR j) (vB j)) b) * mod9QB s
           + prodBranchWeight P B (fun j => max (vR j) (vB j)) b * mod9QB s)
        = branchTotalMass s vR vB) ∧
      (∑ b ∈ supp, branchTerm P A B s vR vB b 0 ≤ branchExactE1 P s vR vB)) ∧
   -- Exact infinite-series real first moment matching #41 Lock 1 with EQUALITY:
   (∀ (p : ℕ) (v : ℝ), 5 ≤ p →
      (1 - ((headCap p : ℚ) : ℝ) / (p : ℝ) - v)
        + ∑' b : ℕ, (((b + 2 : ℕ) : ℝ) * (((headCap p : ℚ) : ℝ) * (1 / (p : ℝ) ^ (b + 1) - 1 / (p : ℝ) ^ (b + 2))))
        = ((headCap p : ℚ) : ℝ) - v) ∧
   (∀ (s : Fin 5 → ℚ) (s_br : ℚ), Mod9CellWeights s → max5 s ≤ s_br →
      let M3 : ℝ := (mod9M3 s : ℝ)
      let q_br : ℝ := (s_br : ℝ) / M3
      let q_max : ℝ := (max5 s : ℝ) / M3
      let c3 : ℝ := 1 / M3
      2 * (q_br - q_max) + 3 * (q_max - c3 / 27)
        + ∑' n : ℕ, (((n + 4 : ℕ) : ℝ) * (c3 / (3 : ℝ) ^ (n + 3) - c3 / (3 : ℝ) ^ (n + 4)))
        = 2 * q_br + q_max + c3 / 18)) ∧
  -- (2d) Exact Coordinate-Wise Convexity in (v_R, v_B), Quasiconvexity in s, & Coupled Clamp Cancellation:
  ((∀ {k : ℕ} (P : Fin k → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
      (vR vB : Fin k → ℚ) (b : Fin k → ℕ) (t J_base : ℚ) (j₀ : Fin k),
      Mod9CellWeights s → 3 ≤ A → 1 ≤ B →
      (∀ j, 5 ≤ P j) →
      (∀ j, 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P j)) →
      (∀ j, b j ≤ B) →
      -- Coordinate-wise convexity in `(vR j₀, vB j₀)` on the 3-vertex simplex:
      (∀ (uR uB : Fin 2 → ℚ) (lam : ℚ),
        0 ≤ lam → lam ≤ 1 →
        (∀ e : Fin 2, 0 ≤ uR e ∧ 0 ≤ uB e ∧ uR e + uB e ≤ headBudget (P j₀)) →
        branchTerm P A B s
            (Function.update vR j₀ ((1 - lam) * uR 0 + lam * uR 1))
            (Function.update vB j₀ ((1 - lam) * uB 0 + lam * uB 1)) b t
          ≤ (1 - lam) * branchTerm P A B s
              (Function.update vR j₀ (uR 0)) (Function.update vB j₀ (uB 0)) b t
            + lam * branchTerm P A B s
              (Function.update vR j₀ (uR 1)) (Function.update vB j₀ (uB 1)) b t) ∧
      -- Exact affinity of `-M_br * J_base` in `(vR j₀, vB j₀)`:
      (∀ (uR uB : Fin 2 → ℚ) (lam : ℚ),
        -(branchTotalMass s
            (Function.update vR j₀ ((1 - lam) * uR 0 + lam * uR 1))
            (Function.update vB j₀ ((1 - lam) * uB 0 + lam * uB 1)) * J_base)
          = (1 - lam) * (-(branchTotalMass s
              (Function.update vR j₀ (uR 0)) (Function.update vB j₀ (uB 0)) * J_base))
            + lam * (-(branchTotalMass s
              (Function.update vR j₀ (uR 1)) (Function.update vB j₀ (uB 1)) * J_base)))) ∧
   -- 3-corner simplex maximum theorem: any convex function on `{x ≥ 0, y ≥ 0, x + y ≤ S}`
   -- attains its maximum at the 3 corners `(0, 0)`, `(S, 0)`, `(0, S)`:
   (∀ (g : ℚ × ℚ → ℚ) (S : ℚ), 0 ≤ S →
      (∀ p₁ p₂ lam, 0 ≤ lam → lam ≤ 1 →
        0 ≤ p₁.1 → 0 ≤ p₁.2 → p₁.1 + p₁.2 ≤ S →
        0 ≤ p₂.1 → 0 ≤ p₂.2 → p₂.1 + p₂.2 ≤ S →
        g ((1 - lam) * p₁.1 + lam * p₂.1, (1 - lam) * p₁.2 + lam * p₂.2)
          ≤ (1 - lam) * g p₁ + lam * g p₂) →
      ∀ x y : ℚ, 0 ≤ x → 0 ≤ y → x + y ≤ S →
        g (x, y) ≤ max (g (0, 0)) (max (g (S, 0)) (g (0, S)))) ∧
   -- Quasiconvexity in `s`: `M₃ * (branchTerm - M_br * J_base)` is convex on `s : Fin 5 → ℚ`,
   -- hence any convex/linear-fractional sublevel bound on `Mod9CellWeights` is attained at `sVert6`:
   (∀ {k : ℕ} (P : Fin k → ℕ) (A B : ℕ) (vR vB : Fin k → ℚ)
      (b : Fin k → ℕ) (t J_base K_bd : ℚ),
      3 ≤ A → 1 ≤ B →
      (∀ j, 5 ≤ P j) → (∀ j, 0 ≤ vR j ∧ 0 ≤ vB j ∧ vR j + vB j ≤ headBudget (P j)) →
      (∀ j, b j ≤ B) →
      (∀ sk : Fin 6,
        branchTerm P A B (sVert6 sk) vR vB b t - branchTotalMass (sVert6 sk) vR vB * J_base ≤ K_bd) →
      ∀ s : Fin 5 → ℚ, Mod9CellWeights s →
        branchTerm P A B s vR vB b t - branchTotalMass s vR vB * J_base ≤ K_bd) ∧
   -- Coupled Iso-Cap inclusion `G_H ⊆ G_H^{br}` + Non-Convex Grid-Clamp Soundness (`M_br` cancels for `y ≥ 1 + K_p`!):
   ((∀ {α : Type} [Fintype α] (ν : FinProb α) (G Gbr : α → Prop)
      [DecidablePred G] [DecidablePred Gbr] (y K : ℚ) (X : α → ℚ),
      (∀ x, G x → Gbr x) → (∀ x, 0 ≤ X x) →
      ∑ x ∈ Finset.univ.filter G, ν.pmf x * hinge (y + X x - 1 - K)
        ≤ (∑ x ∈ Finset.univ.filter Gbr, ν.pmf x * hinge (y + X x - 1 - K))
          - (ν.prob Gbr - ν.prob G) * hinge (y - 1 - K)) ∧
    (∀ {ι : Type} [Fintype ι] (w x : ι → ℚ) (M_br L_H K_p : ℚ),
      (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ x i) →
      (∑ i : ι, w i = M_br) →
      0 ≤ L_H → L_H ≤ 1 → 1 - L_H ≤ M_br → 0 ≤ K_p →
      (∀ y, (1 - L_H) * hinge (y - 1 - K_p) ≤ branchLiveBoxBinIntegrand w x M_br L_H K_p y) ∧
      (∀ y, 0 ≤ branchLiveBoxBinIntegrand w x M_br L_H K_p y) ∧
      (∀ y₁ y₂, y₁ ≤ y₂ →
        branchLiveBoxBinIntegrand w x M_br L_H K_p y₁ ≤ branchLiveBoxBinIntegrand w x M_br L_H K_p y₂) ∧
      (∀ y, 1 + K_p ≤ y →
        branchLiveBoxBinIntegrand w x M_br L_H K_p y
          = (∑ i : ι, w i * x i) + (1 - L_H) * (y - 1 - K_p)) ∧
      (∀ G_max y, 1 + K_p ≤ G_max → G_max + 1 ≤ y →
        branchLiveBoxBinIntegrand w x M_br L_H K_p y - branchLiveBoxBinIntegrand w x M_br L_H K_p G_max
          ≤ (1 - L_H) * (y ^ 3 / (G_max + 1) ^ 2)))))

end E7
