import Mathlib.Tactic

namespace E7

open Finset BigOperators

-- ============================================================================
-- Self-Contained Finitary Probability & Hinge Definitions
-- (Zero cross-flight imports; strictly CHECKER_POLICY.md v1.2 compliant)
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

-- ============================================================================
-- Theorem XI (`TRIPLED_COFACTOR_THEOREM.md`) Definitions
-- ============================================================================

/-- `m`-multiplicity Branch-LiveBox per-bin integrand `h_p^{(m)}(y)`:
    `∑_i w_i * (m * (y - 1) + x_i - K_p)_+ - (M_br - (1 - L_H)) * (m * (y - 1) - K_p)_+`. -/
def multBranchBinIntegrand {ι : Type*} [Fintype ι] (w x : ι → ℚ)
    (m : ℕ) (M_br L_H K_p y : ℚ) : ℚ :=
  (∑ i : ι, w i * hinge ((m : ℚ) * (y - 1) + x i - K_p))
  - (M_br - (1 - L_H)) * hinge ((m : ℚ) * (y - 1) - K_p)

-- ============================================================================
-- Theorem XII (`CUBEFREE_COFACTOR_THEOREM.md`) Definitions
-- ============================================================================

/-- Cubefree Stage-`p` per-bin Iso-Cap integrand with factor `1 - 1/p^2`:
    `f_p^{cf}(y) := E_X[((1 - 1/p^2)(y - 1) + X - K_eff)_+] - L_H * ((1 - 1/p^2)(y - 1) - K_eff)_+`. -/
def cubefreeBinIntegrand {α : Type*} [Fintype α] (μX : FinProb α) (X : α → ℚ)
    (p : ℕ) (L_H K_eff y : ℚ) : ℚ :=
  let s : ℚ := 1 - 1 / (p : ℚ) ^ 2
  μX.exp (fun a => hinge (s * (y - 1) + X a - K_eff))
  - L_H * hinge (s * (y - 1) - K_eff)

/-- Exact 1-prime aligned weight indicator for exponent `e` (`e = 0` gives `1`; `e ≥ 1` gives `1_{u ≤ r e}`). -/
def expInd {H : ℕ} (r : Fin H → ℚ) (u : ℚ) (e : Fin (H + 1)) : ℚ :=
  if h : e.val = 0 then 1 else indQ (u ≤ r ⟨e.val - 1, by omega⟩)

/-- Exact full 1-prime aligned multiplicity `1 + T_i(u_i) = ∑_{e : Fin (H+1)} expInd r u e`. -/
def alignedFullCoord {H : ℕ} (r : Fin H → ℚ) (u : ℚ) : ℚ :=
  ∑ e : Fin (H + 1), expInd r u e

/-- Exact cubefree (`e ≤ 2`) 1-prime aligned multiplicity `1 + min(T_i(u_i), 2)`. -/
def alignedCfCoord {H : ℕ} (r : Fin H → ℚ) (u : ℚ) : ℚ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin (H + 1) => e.val ≤ 2), expInd r u e

/-- Non-cubefree predicate on a multi-index `e : ∀ i : Fin n, Fin (H i + 1)`:
    `∃ i, 3 ≤ (e i).val` (equivalently `¬ ∀ i, (e i).val ≤ 2`). -/
def IsCubefreeTuple {n : ℕ} {H : Fin n → ℕ} (e : ∀ i : Fin n, Fin (H i + 1)) : Prop :=
  ∀ i : Fin n, (e i).val ≤ 2

instance {n : ℕ} {H : Fin n → ℕ} : DecidablePred (@IsCubefreeTuple n H) :=
  fun _ => Fintype.decidableForallFintype

/-- Exact Option-indexed finite `e`-Jensen weights on `Option (Fin H)` for base `p`:
    `some e ↦ (p - 1) / p^{e + 1}` and `none ↦ 1 / p^H`. -/
def eWeight (p H : ℕ) : Option (Fin H) → ℚ
  | some e => ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)
  | none => 1 / (p : ℚ) ^ H

/-- Option-lifted count value (`some e ↦ f e`, `none ↦ 0`). -/
def optVal {H : ℕ} (f : Fin H → ℚ) : Option (Fin H) → ℚ
  | some e => f e
  | none => 0

-- ============================================================================
-- Non-Vacuity Concrete Witness Fixtures (Directly Verified in `Target.lean`)
-- ============================================================================

/-- Concrete Theorem XI witness (`m = 2, p = 11, H_p = 2`): weight sum = 1 and `2^3 = 8`. -/
lemma fixture_thm11_witness :
    ((∑ e : Fin 2, ∑ _j : Fin 2, ((11 : ℚ) - 1) / ((2 : ℚ) * (11 : ℚ) ^ (e.val + 1)))
      + 1 / (11 : ℚ) ^ 2 = 1)
    ∧ ((2 : ℕ) ^ 3 = 8) := by
  constructor
  · simp [Fin.sum_univ_two]; norm_num
  · norm_num

/-- Concrete Theorem XII witness (`p = 7, γ = 2`): exact cubefree moments `65/49` and `185/49`. -/
lemma fixture_thm12_witness :
    ((1 - (2 : ℚ) / 7) * 1 + (2 : ℚ) * (1 / 7 - 1 / 7 ^ 2) * 2 + ((2 : ℚ) / 7 ^ 2) * 3 = 65 / 49)
    ∧ ((1 - (2 : ℚ) / 7) * 1 ^ 3 + (2 : ℚ) * (1 / 7 - 1 / 7 ^ 2) * 2 ^ 3 + ((2 : ℚ) / 7 ^ 2) * 3 ^ 3 = 185 / 49) := by
  constructor <;> norm_num

-- ============================================================================
-- Target Proposition 1: Theorem XI — Forced Tripled Cofactor (`TRIPLED_COFACTOR_THEOREM.md`)
-- ============================================================================

def TripledCofactorProp : Prop :=
  -- (1a) Exact (e, j) m-partition convex-weight identity, scaled-threshold hinge Jensen,
  --      alignment rescaling, and Y-expectation domination:
  (∀ (m p H_p : ℕ) (K u α_bad : ℚ) (M : Fin H_p → Fin m → ℚ),
      1 ≤ m → 2 ≤ p →
      α_bad ≤ u / ((p : ℚ) - 1) + ∑ e : Fin H_p, (∑ j : Fin m, M e j) / (p : ℚ) ^ (e.val + 1) →
      ((∑ e : Fin H_p, ∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1)))
        + 1 / (p : ℚ) ^ H_p = 1) ∧
      (hinge (α_bad - K / ((p : ℚ) - 1))
        ≤ (1 / ((p : ℚ) - 1)) *
            ((∑ e : Fin H_p, ∑ j : Fin m,
                (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * hinge ((m : ℚ) * M e j + u - K))
             + (1 / (p : ℚ) ^ H_p) * hinge (u - K))) ∧
      (∀ z : ℚ, hinge ((m : ℚ) * z + u - K)
        = (m : ℚ) * hinge ((1 + z) - (1 + (K - u) / (m : ℚ)))) ∧
      (∀ {β : Type} [Fintype β] (Y : FinProb β) (yval : β → ℚ) (E_ej : Fin H_p → Fin m → ℚ),
        (∀ b, 1 ≤ yval b) →
        (∀ e j, E_ej e j ≤ Y.exp (fun b => hinge ((m : ℚ) * (yval b - 1) + u - K))) →
        (∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * E_ej e j)
          + (1 / (p : ℚ) ^ H_p) * hinge (u - K)
          ≤ Y.exp (fun b => hinge ((m : ℚ) * (yval b - 1) + u - K)))) ∧
  -- (1b) Composition with Branch-Only Live-Shrunk Box at threshold t = K_p - m(Y - 1),
  --      global J_base^{(m)} < 1 monotonicity, exact M_br cancellation & m*M_3/(G_max+1)^2 overflow:
  ((∀ {α : Type} [Fintype α] (ν : FinProb α) (G Gbr : α → Prop)
      [DecidablePred G] [DecidablePred Gbr] (m : ℕ) (y K : ℚ) (X : α → ℚ),
      (∀ x, G x → Gbr x) → (∀ x, 0 ≤ X x) →
      ∑ x ∈ Finset.univ.filter G, ν.pmf x * hinge ((m : ℚ) * (y - 1) + X x - K)
        ≤ (∑ x ∈ Finset.univ.filter Gbr, ν.pmf x * hinge ((m : ℚ) * (y - 1) + X x - K))
          - (ν.prob Gbr - ν.prob G) * hinge ((m : ℚ) * (y - 1) - K)) ∧
   (∀ {ι : Type} [Fintype ι] (c J_m A_m : ι → ℚ) (M_br L_true L_H : ℚ),
      (∀ p, 0 ≤ c p) → (∑ p : ι, c p * J_m p) < 1 → L_true ≤ L_H →
      1 ≤ L_true + ∑ p : ι, c p * (A_m p - (M_br - (1 - L_true)) * J_m p) →
      1 ≤ L_H + ∑ p : ι, c p * (A_m p - (M_br - (1 - L_H)) * J_m p)) ∧
   (∀ {ι : Type} [Fintype ι] (w x : ι → ℚ) (m : ℕ) (M_br L_H K_p : ℚ),
      1 ≤ m → (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ x i) → (∑ i : ι, w i = M_br) →
      0 ≤ L_H → L_H ≤ 1 → 1 - L_H ≤ M_br → 0 ≤ K_p →
      (∀ y, (1 - L_H) * hinge ((m : ℚ) * (y - 1) - K_p) ≤ multBranchBinIntegrand w x m M_br L_H K_p y) ∧
      (∀ y, 0 ≤ multBranchBinIntegrand w x m M_br L_H K_p y) ∧
      (∀ y₁ y₂, y₁ ≤ y₂ →
        multBranchBinIntegrand w x m M_br L_H K_p y₁ ≤ multBranchBinIntegrand w x m M_br L_H K_p y₂) ∧
      (∀ y, K_p ≤ (m : ℚ) * (y - 1) →
        multBranchBinIntegrand w x m M_br L_H K_p y
          = (∑ i : ι, w i * x i) + (1 - L_H) * ((m : ℚ) * (y - 1) - K_p)) ∧
      (∀ G_max y, 1 + K_p / (m : ℚ) ≤ G_max → G_max + 1 ≤ y →
        multBranchBinIntegrand w x m M_br L_H K_p y - multBranchBinIntegrand w x m M_br L_H K_p G_max
          ≤ (1 - L_H) * ((m : ℚ) * (y ^ 3 / (G_max + 1) ^ 2))))) ∧
  -- (1c) Exact m^3 tail scaling (m = 2 => 8x on tail_Y / term_Y / J_base) + non-vacuity witness:
  ((∀ (m : ℕ) (θ y x K : ℚ),
      1 ≤ m → 0 ≤ θ → θ < 1 → 1 ≤ y → 0 ≤ x → 0 < K →
      hinge ((m : ℚ) * (y - 1) + x - K)
        ≤ hinge ((m : ℚ) * y - (1 - θ) * K) + hinge (x - θ * K) ∧
      hinge ((m : ℚ) * y - (1 - θ) * K)
        ≤ (4 / 27 : ℚ) * (((m : ℚ) ^ 3 * y ^ 3) / (((1 - θ) * K) ^ 2))) ∧
   (((∑ e : Fin 2, ∑ _j : Fin 2, ((11 : ℚ) - 1) / ((2 : ℚ) * (11 : ℚ) ^ (e.val + 1)))
      + 1 / (11 : ℚ) ^ 2 = 1) ∧ ((2 : ℕ) ^ 3 = 8)))

-- ============================================================================
-- Target Proposition 2: Theorem XII — Forced Cubefree Cofactor (`CUBEFREE_COFACTOR_THEOREM.md`)
-- ============================================================================

def CubefreeCofactorProp : Prop :=
  -- (2a) 3-way η_p hinge split, Term A (e ∈ {1, 2}) cubefree Jensen, exact 1-prime cubefree moments,
  --      non-product I_ncf exact alignment identity (Y - Y_cf), (Y - Y_cf)^3 ≤ Y^3 - Y_cf^3, & Term C (e ≥ 3) Jensen:
  ((∀ (A B C η K : ℚ), 0 ≤ η → η < 1 → 0 ≤ K →
      hinge (A + B + C - K)
        ≤ hinge (A - (1 - η) * K)
          + hinge (B - (9 / 10 : ℚ) * η * K)
          + hinge (C - (1 / 10 : ℚ) * η * K)) ∧
   (∀ (p : ℕ) (M₁ M₂ u K_eff : ℚ), 2 ≤ p →
      (((p : ℚ) - 1) / (p : ℚ) + ((p : ℚ) - 1) / (p : ℚ) ^ 2 = 1 - 1 / (p : ℚ) ^ 2) ∧
      (hinge ((((p : ℚ) - 1) / (p : ℚ)) * M₁ + (((p : ℚ) - 1) / (p : ℚ) ^ 2) * M₂ + u - K_eff)
        ≤ ((p : ℚ) / ((p : ℚ) + 1)) * hinge ((1 - 1 / (p : ℚ) ^ 2) * M₁ + u - K_eff)
          + (1 / ((p : ℚ) + 1)) * hinge ((1 - 1 / (p : ℚ) ^ 2) * M₂ + u - K_eff))) ∧
   (∀ (q : ℕ) (γ : ℚ), 3 ≤ q →
      ((1 - γ / (q : ℚ)) * 1 + γ * (1 / (q : ℚ) - 1 / (q : ℚ) ^ 2) * 2 + (γ / (q : ℚ) ^ 2) * 3
        = 1 + γ * (1 / (q : ℚ) + 1 / (q : ℚ) ^ 2)) ∧
      ((1 - γ / (q : ℚ)) * 1 ^ 3 + γ * (1 / (q : ℚ) - 1 / (q : ℚ) ^ 2) * 2 ^ 3 + (γ / (q : ℚ) ^ 2) * 3 ^ 3
        = 1 + γ * (7 / (q : ℚ) + 19 / (q : ℚ) ^ 2))) ∧
   -- Exact non-product I_ncf = {∃ i, e_i ≥ 3} aligned sum equals Y_all - Y_cf identically:
   (∀ {n : ℕ} (H : Fin n → ℕ) (r : ∀ i : Fin n, Fin (H i) → ℚ) (u : Fin n → ℚ),
      (∑ e ∈ Finset.univ.filter (fun e : ∀ i : Fin n, Fin (H i + 1) => ¬ IsCubefreeTuple e),
          ∏ i : Fin n, expInd (r i) (u i) (e i))
        = (∏ i : Fin n, alignedFullCoord (r i) (u i))
          - (∏ i : Fin n, alignedCfCoord (r i) (u i))) ∧
   -- Pointwise cubic difference (Y - Y_cf)^3 ≤ Y^3 - Y_cf^3:
   (∀ (Y Y_cf : ℚ), 0 ≤ Y_cf → Y_cf ≤ Y → (Y - Y_cf) ^ 3 ≤ Y ^ 3 - Y_cf ^ 3) ∧
   -- Term C (e = 3..H_p) finite e-Jensen:
   (∀ (p H_p : ℕ) (N_hi : Fin (H_p - 2) → ℚ) (T_C : ℚ), 2 ≤ p →
      ((∑ k : Fin (H_p - 2), ((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1)) + 1 / (p : ℚ) ^ (H_p - 2) = 1) ∧
      (hinge ((∑ k : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 3)) * N_hi k) - T_C)
        ≤ (∑ k : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1)) * hinge ((1 / (p : ℚ) ^ 2) * N_hi k - T_C))
          + (1 / (p : ℚ) ^ (H_p - 2)) * hinge (-T_C)))) ∧
  -- (2b) Step-3 Piece-3 joint (e₁, e₂) coupling X_H(1 + Y/p^2), 4(1 + Y^3/p^6) bound,
  --      and full 0.45 / 0.45 / 0.10 tail + Lock 12-B Terminal Term-3b envelope:
  ((∀ (p H_p : ℕ) (N_pure : Fin H_p → ℚ) (N_hi : Fin (H_p - 2) → ℚ) (T : ℚ), 2 ≤ p →
      (∑ a : Option (Fin H_p), ∑ b : Option (Fin (H_p - 2)), eWeight p H_p a * eWeight p (H_p - 2) b = 1) ∧
      (hinge ((∑ e₁ : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e₁.val + 1)) * N_pure e₁)
              + (∑ e₂ : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (e₂.val + 3)) * N_hi e₂) - T)
        ≤ ∑ a : Option (Fin H_p), ∑ b : Option (Fin (H_p - 2)),
            (eWeight p H_p a * eWeight p (H_p - 2) b)
              * hinge (optVal N_pure a + (1 / (p : ℚ) ^ 2) * optVal N_hi b - T))) ∧
   (∀ (u v : ℚ), 0 ≤ u → 0 ≤ v → (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3)) ∧
   (∀ (p : ℕ) (Y_cf Y X : ℚ), 3 ≤ p → 1 ≤ Y_cf → Y_cf ≤ Y → 0 ≤ X →
      let Kp : ℚ := ((p : ℚ) - 1) / 2
      (2 / ((p : ℚ) - 1)) *
        hinge ((1 - 1 / (p : ℚ) ^ 2) * (Y_cf - 1)
               + (1 - 1 / (p : ℚ) ^ 2) * X * (Y - Y_cf)
               + X * (1 + (Y - 1) / (p : ℚ) ^ 2) - Kp)
        ≤ ((32 / 27 : ℚ) / (((p : ℚ) - 1) ^ 3)) *
            ((400 / 81 : ℚ) * (Y_cf ^ 3 + X ^ 3 * (Y ^ 3 - Y_cf ^ 3))
             + 400 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6))) ∧
   (∀ (p N_cut : ℕ) (X Y : ℚ), 1 ≤ N_cut → N_cut < p → 0 ≤ X → 0 ≤ Y →
      400 * X ^ 3 * (Y ^ 3 / (p : ℚ) ^ 6) ≤ (400 * X ^ 3 / (N_cut : ℚ) ^ 6) * Y ^ 3)) ∧
  -- (2c) Lock 12-A Dual Directed-Rounding Sign Monotonicity, Lock 12-C Head-Only J_base^{cf} &
  --      Cubefree Per-Bin Overflow Soundness + Concrete Non-Vacuity Witness:
  ((∀ (M3_cf_lo M3_cf_true M3_cf_up M3_true M3_up
       E1_cf_lo E1_cf_true E1_true E1_up
       c_cf_lo c_cf_true c_tot_true c_tot_up
       E3X α_ov β_B γ_tail δ_0 : ℚ),
      0 ≤ M3_cf_lo → M3_cf_lo ≤ M3_cf_true → M3_cf_true ≤ M3_cf_up →
      M3_cf_true ≤ M3_true → M3_true ≤ M3_up →
      0 ≤ E1_cf_lo → E1_cf_lo ≤ E1_cf_true → E1_cf_true ≤ E1_true → E1_true ≤ E1_up →
      0 ≤ c_cf_lo → c_cf_lo ≤ c_cf_true → c_cf_true ≤ c_tot_true → c_tot_true ≤ c_tot_up →
      1 ≤ E3X → 0 ≤ α_ov → 0 ≤ β_B → 0 ≤ γ_tail → 0 ≤ δ_0 →
      (α_ov * M3_cf_true ≤ α_ov * M3_cf_up) ∧
      (β_B * (M3_true - M3_cf_true) ≤ β_B * (M3_up - M3_cf_lo)) ∧
      (δ_0 * (E1_true - E1_cf_true) ≤ δ_0 * (E1_up - E1_cf_lo)) ∧
      (γ_tail * (M3_cf_true * c_cf_true + E3X * (M3_true * c_tot_true - M3_cf_true * c_cf_true))
        ≤ γ_tail * (E3X * M3_up * c_tot_up - (E3X - 1) * M3_cf_lo * c_cf_lo))) ∧
   (∀ {ι : Type} [Fintype ι] (c J A : ι → ℚ) (L_true L_H tail_cost : ℚ),
      (∀ p, 0 ≤ c p) → (∑ p : ι, c p * J p) < 1 → L_true ≤ L_H →
      1 ≤ L_true + (∑ p : ι, c p * (A p - L_true * J p)) + tail_cost →
      1 ≤ L_H + (∑ p : ι, c p * (A p - L_H * J p)) + tail_cost) ∧
   (∀ {α : Type} [Fintype α] (μX : FinProb α) (X : α → ℚ) (p : ℕ) (L_H K_eff : ℚ),
      3 ≤ p → (∀ a, 0 ≤ X a) → 0 ≤ L_H → L_H ≤ 1 → 0 ≤ K_eff →
      (∀ y, (1 - L_H) * hinge ((1 - 1 / (p : ℚ) ^ 2) * (y - 1) - K_eff)
        ≤ cubefreeBinIntegrand μX X p L_H K_eff y) ∧
      (∀ y, 0 ≤ cubefreeBinIntegrand μX X p L_H K_eff y) ∧
      (∀ y₁ y₂, y₁ ≤ y₂ →
        cubefreeBinIntegrand μX X p L_H K_eff y₁ ≤ cubefreeBinIntegrand μX X p L_H K_eff y₂) ∧
      (∀ G_max y, K_eff ≤ (1 - 1 / (p : ℚ) ^ 2) * (G_max - 1) → G_max + 1 ≤ y →
        cubefreeBinIntegrand μX X p L_H K_eff y - cubefreeBinIntegrand μX X p L_H K_eff G_max
          ≤ (1 - L_H) * (y ^ 3 / (G_max + 1) ^ 2))) ∧
   (((1 - (2 : ℚ) / 7) * 1 + (2 : ℚ) * (1 / 7 - 1 / 7 ^ 2) * 2 + ((2 : ℚ) / 7 ^ 2) * 3 = 65 / 49) ∧
    ((1 - (2 : ℚ) / 7) * 1 ^ 3 + (2 : ℚ) * (1 / 7 - 1 / 7 ^ 2) * 2 ^ 3 + ((2 : ℚ) / 7 ^ 2) * 3 ^ 3 = 185 / 49)))

end E7
