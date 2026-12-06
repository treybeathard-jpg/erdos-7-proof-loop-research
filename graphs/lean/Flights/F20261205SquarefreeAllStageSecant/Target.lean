import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

open scoped BigOperators

namespace E7

/-!
# Flight 10 (`F20261205SquarefreeAllStageSecant`): Theorem XV — Unconditional All-Depth Forced Squarefree Repeated `{3, 5}`-Free Mixed Cofactor (`μ²(d) = 1`) via 11-Endpoint All-Stage `Sec_35`

Self-contained formalization (standard Mathlib imports only; zero cross-flight imports)
targeting the complete end-to-end covering-to-squarefree-cofactor bridge (Theorem XV)
directly on ANY finite odd distinct covering `S : Finset (ℤ × ℕ)` (`CoversAllInt S ∧
DistinctOddModuliGtOne S`) with head `H = {3, 5}` and ONLY **11 unsplit endpoints**
(`9` Case-2 + `1` Case-1 + `1` Case-0, zero `45`-cell cut):

1. **Clause 1 (`ConcreteHead35ExtractionProp`):**
   Specifies the exhaustive Case 0 (`3 ∉ S`, `c_3 = 6/5`, `L_{c0} = 1/5`), Case 1 (`3 ∈ S`
   without effective `9`, `c_3 = 18/11`, `L_{c1} = 3/11`), and Case 2 (effective `3, 9 ∈ S`,
   5-cell mod-9 partition `Mod9CellWeights s`, unsplit branch live-box `G_br` of exact
   mass `branchMass35 = q_R(1 - v_{5R}) + q_B(1 - v_{5B})` and head-mixed bound
   `case2HeadBound35 = q_R v_{5R} + q_B v_{5B} + (q_max + a_3) / 3 ≤ 1/3`) extraction directly
   on `crtFibreMeasure2 H S hne` from `DistinctOddModuliGtOne S` and `ValidHeadExponents2 H S`.
2. **Clause 2 (`SquarefreeMasterCoveringAndAlignmentProp`):**
   Specifies (each under its own minimal hypotheses): (2a) exterior cylinder caps on
   `seqDistProb35`; (2b) the unconditional Master Covering Inequality from `CoversAllInt S`;
   and (2c) under `DistinctOddModuliGtOne S`, cap-covering grids, and
   `¬ HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S`, stage-`j` decoupling into
   aligned `(Y_sf, Y)` variables (`sfShiftA`, `sfWeightW ≥ 1`, `sfThreshT`) with Case-0/1
   dominance by `unshrunkHeadExp35` and Case-2 dominance by EITHER All-Stage
   `secant35 A_M B5_M` OR 3-zone `branchExp35 A B` (selectable per grid cell `u` via any
   uniform `useSec u : Bool`), preserving the negative-threshold mass subtraction
   `-(branchMass35 - (1 - ν_H(M_H))) * (A_j(u) - K_j)_+`.
3. **Clause 3 (`Secant35ConvexityInterpolationAndExactProps`):**
   Specifies joint convexity in `(v5R, v5B)`, `M_3`-scaled convexity in `s`, branch-preserving
   permutation invariance (reducing `sVert6` to `sVert3`), unit-interval `[k, k + 1]` linear
   interpolation soundness for `secant35` and exact affinity for `branchExp35` &
   `unshrunkHeadExp35`, and exact negative-`t` affine laws (`t ≤ 0`) for all three functionals.
4. **Clause 4 (`Thm15Full11EndpointReductionAndForcedSquarefreeProp`):**
   Specifies the `(1 - J_base)` rescaling identity, global 9-endpoint Case-2 reduction
   (`thm15Case2ObjRescaled`), **direct end-to-end forcing** of
   `HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S` and the coordinate-free
   `HasRepeatedSquarefreeMixed35FreeCofactor S` (`77 ≤ d`, `Nat.Coprime 15 d`, `Squarefree d`,
   `ω(d) ≥ 2`, two `{3, 5}`-smooth multiples in `S` covering distinct residue classes mod `d`)
   from `CoversAllInt S ∧ DistinctOddModuliGtOne S ∧ J_base < 1 ∧ All11EndpointsLe ... pyDPBound ∧
   pyDPBound < 1`, plus `{3, 5}` endpoint bounds (`L_v ≤ 1/3`, `M_br - (1 - L_v) ≥ 1/10`,
   `secantTailUnif35` bounds).

Honest Proof Loop Status (`filed: none`):
- Current status of `E7.squarefree_all_stage_secant` prior to proof & Hyper-V 9/9 seal:
  **`OPEN` / `CLAIMED`** (formal target specification under pre-proof audit; `Target.lean`
  states the specification and `Challenge.lean` carries only the intentional unproved target stub).
- Link-1 (`S → 11-endpoint model bound → forced squarefree repeated cofactor`) is fully stated
  inside this single flight (zero cross-flight Lean import seam once proved in `Solution.lean`).
- Link-2 (`All11EndpointsLe ... pyDPBound < 1` & `J_base < 1` via 2D `(Y_sf, R)` DP +
  zero-subtraction pure-positive tail + Rosser–Schoenfeld 1962 Thm 2 `(3.3)-(3.4)` /
  Erdős binomial bound) is explicitly isolated outside Lean (currently `MEASURED` at
  `0.995143 < 1` for `B_head = 250,000` and `0.993093 < 1` for `B_head = 500,000`,
  pending mutual-blind `CHECKED` certification `cert_v9_squarefree/` and cross-family
  Link-2 review). Erdős Problem #7 remains `OPEN`.
-/

-- ============================================================================
-- 1. Core Covering, Probability, Hinge, `UnitGrid`, & Distortion Primitives
-- ============================================================================

/-- A congruence class `(residue, modulus)` on `ℤ`. -/
abbrev Row := ℤ × ℕ

/-- Membership of `z : ℤ` in congruence class `(a, d)` (`d ∣ z - a`). -/
def InClass (c : Row) (z : ℤ) : Prop :=
  (c.2 : ℤ) ∣ z - c.1

instance instDecidableInClass (c : Row) (z : ℤ) : Decidable (InClass c z) :=
  inferInstanceAs (Decidable ((c.2 : ℤ) ∣ z - c.1))

/-- `S : Finset Row` covers every integer `z : ℤ`. -/
def CoversAllInt (S : Finset Row) : Prop :=
  ∀ z : ℤ, ∃ c ∈ S, InClass c z

/-- `S : Finset Row` has pairwise distinct odd moduli `> 1`. -/
def DistinctOddModuliGtOne (S : Finset Row) : Prop :=
  (∀ c ∈ S, 1 < c.2 ∧ Odd c.2) ∧
  (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → c₁.2 ≠ c₂.2)

/-- Finite probability mass function on a finite type `α`, over `ℚ`. -/
structure FinProb (α : Type*) [Fintype α] where
  pmf : α → ℚ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_one : ∑ x : α, pmf x = 1

/-- Probability of a decidable event `P` under `μ`. -/
def FinProb.prob {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : ℚ :=
  ∑ x ∈ Finset.univ.filter P, μ.pmf x

/-- Expectation of a rational-valued random variable `f` under `μ`. -/
def FinProb.exp {α : Type*} [Fintype α] (μ : FinProb α) (f : α → ℚ) : ℚ :=
  ∑ x : α, μ.pmf x * f x

/-- Product finite probability measure on `∀ i : Fin k, α i`. -/
def finProbPi {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i : Fin k, FinProb (α i)) : FinProb (∀ i : Fin k, α i) where
  pmf x := ∏ i : Fin k, (μ i).pmf (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (μ i).nonneg (x i))
  sum_one := by
    rw [← Fintype.prod_sum (fun i a => (μ i).pmf a)]
    exact Finset.prod_eq_one (fun i _ => (μ i).sum_one)

/-- Hinge function `(z)_+ = max 0 z` over `ℚ`. -/
def hinge (z : ℚ) : ℚ := max 0 z

/-- Indicator function `1_P ∈ {0, 1}` over `ℚ`. -/
def indQ (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

/-- Monotone rational breakpoint partition `0 = b 0 ≤ b 1 ≤ ... ≤ b m = 1` of `[0, 1]`. -/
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

/-- Product weight of an `n`-tuple of `UnitGrid` intervals (equals `1` when `n = 0`). -/
def gridProdWeight {n : ℕ} (G : Fin n → UnitGrid) (u : ∀ i : Fin n, Fin (G i).m) : ℚ :=
  ∏ i : Fin n, (G i).len (u i)

/-- Uniform finite probability measure on `Fin m` (`0 < m`). -/
def unifFinProb (m : ℕ) (hm : 0 < m) : FinProb (Fin m) where
  pmf _ := 1 / (m : ℚ)
  nonneg _ := by positivity
  sum_one := by
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    simp [hmQ]

/-- Exact stage distortion kernel multiplier `w(x)` on `(α, μ)` for event `B` and
    threshold `δ ∈ [0, 1)`. -/
def distortionWeight {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (x : α) : ℚ :=
  let a := μ.prob B
  if a ≤ δ then
    if B x then 0 else 1 / (1 - a)
  else
    if B x then (a - δ) / (a * (1 - δ)) else 1 / (1 - δ)

private lemma prob_compl_aux {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] :
    ∑ x ∈ Finset.univ.filter (fun x => ¬ B x), μ.pmf x = 1 - μ.prob B := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) B μ.pmf
  rw [μ.sum_one] at hsplit
  unfold FinProb.prob
  linarith

/-- Distorted finite probability measure `distortProb μ B δ` (`0 ≤ δ < 1`). -/
def distortProb {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : FinProb α where
  pmf x := distortionWeight μ B δ x * μ.pmf x
  nonneg x := by
    refine mul_nonneg ?_ (μ.nonneg x)
    unfold distortionWeight
    dsimp only
    split_ifs with h1 _ _
    · exact le_refl 0
    · have h1a : 0 < 1 - μ.prob B := by linarith
      exact div_nonneg zero_le_one (le_of_lt h1a)
    · have ha : 0 < μ.prob B := by linarith
      have h1d : 0 < 1 - δ := by linarith
      have hnum : 0 ≤ μ.prob B - δ := by linarith
      exact div_nonneg hnum (le_of_lt (mul_pos ha h1d))
    · have h1d : 0 < 1 - δ := by linarith
      exact div_nonneg zero_le_one (le_of_lt h1d)
  sum_one := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) B
      (fun x => distortionWeight μ B δ x * μ.pmf x)
    rw [← hsplit]
    have hc := prob_compl_aux μ B
    by_cases hle : μ.prob B ≤ δ
    · have h1a : 1 - μ.prob B ≠ 0 := by linarith
      have hB : ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        have hBx : B x := (Finset.mem_filter.mp hx).2
        simp [distortionWeight, hle, hBx]
      have hNB : ∑ x ∈ Finset.univ.filter (fun x => ¬ B x),
          distortionWeight μ B δ x * μ.pmf x = 1 := by
        have hrew : ∑ x ∈ Finset.univ.filter (fun x => ¬ B x),
            distortionWeight μ B δ x * μ.pmf x =
            ∑ x ∈ Finset.univ.filter (fun x => ¬ B x), (1 / (1 - μ.prob B)) * μ.pmf x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hNBx : ¬ B x := (Finset.mem_filter.mp hx).2
          simp [distortionWeight, hle, hNBx]
        rw [hrew, ← Finset.mul_sum, hc]
        field_simp [h1a]
      linarith
    · have ha : μ.prob B ≠ 0 := by linarith
      have h1d : 1 - δ ≠ 0 := by linarith
      have hB : ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x =
          (μ.prob B - δ) / (1 - δ) := by
        have hrew : ∑ x ∈ Finset.univ.filter B, distortionWeight μ B δ x * μ.pmf x =
            ∑ x ∈ Finset.univ.filter B,
              ((μ.prob B - δ) / (μ.prob B * (1 - δ))) * μ.pmf x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hBx : B x := (Finset.mem_filter.mp hx).2
          simp [distortionWeight, hle, hBx]
        rw [hrew, ← Finset.mul_sum]
        change ((μ.prob B - δ) / (μ.prob B * (1 - δ))) * μ.prob B = _
        field_simp [ha, h1d]
      have hNB : ∑ x ∈ Finset.univ.filter (fun x => ¬ B x),
          distortionWeight μ B δ x * μ.pmf x = (1 - μ.prob B) / (1 - δ) := by
        have hrew : ∑ x ∈ Finset.univ.filter (fun x => ¬ B x),
            distortionWeight μ B δ x * μ.pmf x =
            ∑ x ∈ Finset.univ.filter (fun x => ¬ B x), (1 / (1 - δ)) * μ.pmf x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hNBx : ¬ B x := (Finset.mem_filter.mp hx).2
          simp [distortionWeight, hle, hNBx]
        rw [hrew, ← Finset.mul_sum, hc]
        ring
      rw [hB, hNB]
      field_simp [h1d]
      ring

-- ============================================================================
-- 2. Two-Prime Head `H = {3, 5}` Space & Squarefree Repeated Cofactor Predicates
-- ============================================================================

/-- Pure-`p`-power surviving residues in `Fin (p^h)`. -/
def PrimeSurv (p h : ℕ) (S : Finset Row) : Finset (Fin (p ^ h)) :=
  Finset.univ.filter (fun u => ∀ c ∈ S, c.2 ∣ p ^ h → ¬ InClass c (u.val : ℤ))

/-- Uniform finite probability measure on `PrimeSurv p h S`. -/
def primeSurvProb (p h : ℕ) (S : Finset Row) (hne : (PrimeSurv p h S).Nonempty) :
    FinProb {u : Fin (p ^ h) // u ∈ PrimeSurv p h S} where
  pmf _ := 1 / ((PrimeSurv p h S).card : ℚ)
  nonneg _ := by positivity
  sum_one := by
    have hpos : 0 < (PrimeSurv p h S).card := Finset.Nonempty.card_pos hne
    have hne0 : ((PrimeSurv p h S).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    simp [hne0]

/-- Canonical 2-prime head tuple `![3, 5]`. -/
def headTuple2 : Fin 2 → ℕ := ![3, 5]

/-- Head modulus `M_{35} = ∏_{i : Fin 2} (headTuple2 i)^(H i) = 3^(H 0) * 5^(H 1)`. -/
def headMod2 (H : Fin 2 → ℕ) : ℕ :=
  ∏ i : Fin 2, (headTuple2 i) ^ (H i)

/-- `{3, 5}`-smooth part `gcd(m, M_{35})` and `{3, 5}`-free exterior cofactor `m / gcd(m, M_{35})`. -/
def headPart2 (H : Fin 2 → ℕ) (m : ℕ) : ℕ := Nat.gcd m (headMod2 H)
def extPart2 (H : Fin 2 → ℕ) (m : ℕ) : ℕ := m / headPart2 H m

/-- Head exponent vector `H : Fin 2 → ℕ` covers every `3`- and `5`-valuation in `S` (`H 0 ≥ 2, H 1 ≥ 1`). -/
def ValidHeadExponents2 (H : Fin 2 → ℕ) (S : Finset Row) : Prop :=
  2 ≤ H 0 ∧ 1 ≤ H 1 ∧
  ∀ c ∈ S, c.2.factorization 3 ≤ H 0 ∧ c.2.factorization 5 ≤ H 1

/-- Product survivor space `B_{35} = PrimeSurv 3 (H 0) S × PrimeSurv 5 (H 1) S`. -/
abbrev HeadSpace2 (H : Fin 2 → ℕ) (S : Finset Row) : Type :=
  ∀ i : Fin 2, {u : Fin ((headTuple2 i) ^ (H i)) // u ∈ PrimeSurv (headTuple2 i) (H i) S}

/-- Exact product CRT head fibre measure `ν_{35}` on `HeadSpace2 H S`. -/
def crtFibreMeasure2 (H : Fin 2 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty) :
    FinProb (HeadSpace2 H S) :=
  finProbPi (fun i => primeSurvProb (headTuple2 i) (H i) S (hne i))

/-- Row `c` is active on head fibre `x` iff its `3`- and `5`-primary factors match `x`. -/
def ActiveOnHead2 (H : Fin 2 → ℕ) (S : Finset Row) (x : HeadSpace2 H S) (c : Row) : Prop :=
  ∀ i : Fin 2, (((headTuple2 i) ^ (c.2.factorization (headTuple2 i)) : ℕ) : ℤ) ∣ ((x i).1.val : ℤ) - c.1

instance instDecidableActiveOnHead2 (H : Fin 2 → ℕ) (S : Finset Row)
    (x : HeadSpace2 H S) (c : Row) : Decidable (ActiveOnHead2 H S x c) := by
  unfold ActiveOnHead2; infer_instance

/-- Head-mixed covering event `M_{35}(x)`: `x` is hit by a row `c ∈ S` of modulus `3^a * 5^b` (`a, b ≥ 1`). -/
def hitHeadMixed2 (H : Fin 2 → ℕ) (S : Finset Row) (x : HeadSpace2 H S) : Prop :=
  ∃ c ∈ S, c.2 ∣ headMod2 H ∧ (∀ i : Fin 2, ¬ c.2 ∣ (headTuple2 i) ^ (H i)) ∧ ActiveOnHead2 H S x c

instance instDecidableHitHeadMixed2 (H : Fin 2 → ℕ) (S : Finset Row) :
    DecidablePred (hitHeadMixed2 H S) := by
  intro x; unfold hitHeadMixed2; infer_instance

/-- Live head fibre event `G_{35}(x) := ¬ hitHeadMixed2 H S x`. -/
def liveHeadFibre2 (H : Fin 2 → ℕ) (S : Finset Row) (x : HeadSpace2 H S) : Prop :=
  ¬ hitHeadMixed2 H S x

instance instDecidableLiveHeadFibre2 (H : Fin 2 → ℕ) (S : Finset Row) :
    DecidablePred (liveHeadFibre2 H S) := by
  intro x; unfold liveHeadFibre2; infer_instance

/-- Coordinate-free Theorem XV target predicate: `S` admits a squarefree `{3, 5}`-free mixed
    cofactor `d` (`77 ≤ d`, `Nat.Coprime 15 d`, `Squarefree d`, divisible by at least two
    distinct primes `≥ 7`) whose `{3, 5}`-smooth multiples in `S` cover at least two distinct
    residue classes modulo `d`. -/
def HasRepeatedSquarefreeMixed35FreeCofactor (S : Finset Row) : Prop :=
  ∃ d : ℕ, 77 ≤ d ∧ Nat.Coprime 15 d ∧ Squarefree d ∧
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ 7 ≤ q₁ ∧ 7 ≤ q₂ ∧ q₁ ≠ q₂ ∧ q₁ ∣ d ∧ q₂ ∣ d) ∧
    ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁.2 ≠ c₂.2 ∧ ¬ ((d : ℤ) ∣ c₁.1 - c₂.1) ∧
      (∃ h₁ : ℕ, c₁.2 = h₁ * d ∧ ∀ p : ℕ, p.Prime → p ∣ h₁ → p = 3 ∨ p = 5) ∧
      (∃ h₂ : ℕ, c₂.2 = h₂ * d ∧ ∀ p : ℕ, p.Prime → p ∣ h₂ → p = 3 ∨ p = 5)

/-- Stronger live-fibre Theorem XV predicate: on some live `{3, 5}`-fibre `x ∈ G_{35}`, a
    squarefree `{3, 5}`-free mixed cofactor `d` has two active `{3, 5}`-smooth multiples in `S`
    covering distinct residue classes modulo `d`. -/
def HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre (H : Fin 2 → ℕ) (S : Finset Row) : Prop :=
  ∃ x : HeadSpace2 H S, liveHeadFibre2 H S x ∧
    ∃ d : ℕ, 1 < d ∧ Nat.Coprime 15 d ∧ Squarefree d ∧
      (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ d ∧ q₂ ∣ d) ∧
      ∃ c₁ ∈ S, ∃ c₂ ∈ S,
        ActiveOnHead2 H S x c₁ ∧ ActiveOnHead2 H S x c₂ ∧
        extPart2 H c₁.2 = d ∧ extPart2 H c₂.2 = d ∧
        ¬ ((d : ℤ) ∣ c₁.1 - c₂.1)

-- ============================================================================
-- 3. Exterior Stage Spaces, `seqDistProb35`, & Squarefree Aligned `(Y_sf, Y)`
-- ============================================================================

/-- Stage-`j` exterior prime-power modulus `(qAt j) ^ (eAt j)`. -/
def StageMod (qAt eAt : ℕ → ℕ) (j : ℕ) : ℕ := (qAt j) ^ (eAt j)

/-- Exterior prefix product space `∏_{j : Fin k} Fin ((qAt j)^(eAt j))`. -/
abbrev ExtPrefix (qAt eAt : ℕ → ℕ) (k : ℕ) : Type :=
  ∀ j : Fin k, Fin (StageMod qAt eAt j.val)

def extInit {qAt eAt : ℕ → ℕ} {k : ℕ} (y : ExtPrefix qAt eAt (k + 1)) :
    ExtPrefix qAt eAt k :=
  fun j => y j.castSucc

def extLast {qAt eAt : ℕ → ℕ} {k : ℕ} (y : ExtPrefix qAt eAt (k + 1)) :
    Fin (StageMod qAt eAt k) :=
  y (Fin.last k)

def extSnoc {qAt eAt : ℕ → ℕ} {k : ℕ}
    (y_pre : ExtPrefix qAt eAt k) (z : Fin (StageMod qAt eAt k)) :
    ExtPrefix qAt eAt (k + 1) :=
  fun j =>
    if h : j.val < k then y_pre ⟨j.val, h⟩
    else
      have heq : j.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp h)
      z.cast (congrArg (StageMod qAt eAt) heq.symm)

def extPrefixEquiv (qAt eAt : ℕ → ℕ) (k : ℕ) :
    ExtPrefix qAt eAt (k + 1) ≃ ExtPrefix qAt eAt k × Fin (StageMod qAt eAt k) where
  toFun y := (extInit y, extLast y)
  invFun p := extSnoc p.1 p.2
  left_inv y := by
    funext j
    dsimp only [extSnoc, extInit, extLast]
    split_ifs with h
    · rfl
    · apply Fin.ext
      have hj : j = Fin.last k :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp h))
      subst hj
      simp
  right_inv p := by
    rcases p with ⟨y_pre, z⟩
    apply Prod.ext
    · funext j
      simp [extInit, extSnoc, j.isLt]
    · apply Fin.ext
      simp [extLast, extSnoc]

/-- Exterior modulus through stage `k`: `∏_{j : Fin k} (qAt j)^(eAt j)`. -/
def extMod (qAt eAt : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ j : Fin k, StageMod qAt eAt j.val

/-- Valid `{3, 5}` head + exterior prime-stage decomposition `(H, qAt, eAt, m)` for `S`. -/
def ValidStageDecomp35 (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row) : Prop :=
  ValidHeadExponents2 H S ∧
  (∀ k : ℕ, 0 < qAt k) ∧
  (∀ j : Fin m, (qAt j.val).Prime ∧ 7 ≤ qAt j.val ∧ 1 ≤ eAt j.val) ∧
  (∀ i j : Fin m, i < j → qAt i.val < qAt j.val) ∧
  (∀ c ∈ S, c.2 ∣ headMod2 H * extMod qAt eAt m)

/-- `c` belongs to exterior stage `k < m`: `qAt k` is the largest exterior prime dividing `c.2`. -/
def IsStageRow (qAt : ℕ → ℕ) (m : ℕ) (c : Row) (k : ℕ) : Prop :=
  k < m ∧ qAt k ∣ c.2 ∧ ∀ j : Fin m, k < j.val → ¬ (qAt j.val ∣ c.2)

instance instDecidableIsStageRow (qAt : ℕ → ℕ) (m : ℕ) (c : Row) (k : ℕ) :
    Decidable (IsStageRow qAt m c k) := by
  unfold IsStageRow; infer_instance

/-- Row `c` matches exterior prefix `y` on all stages `i < k`. -/
def MatchesExtPrefix (qAt eAt : ℕ → ℕ) {k : ℕ} (c : Row) (y : ExtPrefix qAt eAt k) : Prop :=
  ∀ i : Fin k, (((qAt i.val) ^ (c.2.factorization (qAt i.val)) : ℕ) : ℤ) ∣ ((y i).val : ℤ) - c.1

instance instDecidableMatchesExtPrefix (qAt eAt : ℕ → ℕ) {k : ℕ} (c : Row)
    (y : ExtPrefix qAt eAt k) : Decidable (MatchesExtPrefix qAt eAt c y) := by
  unfold MatchesExtPrefix; infer_instance

/-- Exterior cylinder event: `y : ExtPrefix qAt eAt k` matches residue `a` modulo `d`. -/
def ExtMatchesDiv (qAt eAt : ℕ → ℕ) {k : ℕ} (d : ℕ) (a : ℤ) (y : ExtPrefix qAt eAt k) : Prop :=
  ∀ i : Fin k, (((qAt i.val) ^ (d.factorization (qAt i.val)) : ℕ) : ℤ) ∣ ((y i).val : ℤ) - a

instance instDecidableExtMatchesDiv (qAt eAt : ℕ → ℕ) {k : ℕ} (d : ℕ) (a : ℤ)
    (y : ExtPrefix qAt eAt k) : Decidable (ExtMatchesDiv qAt eAt d a y) := by
  unfold ExtMatchesDiv; infer_instance

/-- Concrete stage-`k` covered event `B_k(x, y_{<k}) ⊆ Fin (StageMod qAt eAt k)` on `H = {3, 5}`. -/
def StageHit35 (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (x : HeadSpace2 H S) (k : ℕ) (y_pre : ExtPrefix qAt eAt k)
    (z : Fin (StageMod qAt eAt k)) : Prop :=
  ∃ c ∈ S,
    ActiveOnHead2 H S x c ∧
    IsStageRow qAt m c k ∧
    MatchesExtPrefix qAt eAt c y_pre ∧
    (((qAt k) ^ (c.2.factorization (qAt k)) : ℕ) : ℤ) ∣ ((z.val : ℤ) - c.1)

instance instDecidableStageHit35 (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (x : HeadSpace2 H S) (k : ℕ) (y_pre : ExtPrefix qAt eAt k)
    (z : Fin (StageMod qAt eAt k)) : Decidable (StageHit35 H qAt eAt m S x k y_pre z) := by
  unfold StageHit35; infer_instance

/-- Uniform stage-`k` covered fraction `α_k(x, y_{<k})` on `Fin (StageMod qAt eAt k)`. -/
def stageCovFrac35 (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hq : ∀ k : ℕ, 0 < qAt k) (x : HeadSpace2 H S) (k : ℕ)
    (y_pre : ExtPrefix qAt eAt k) : ℚ :=
  (unifFinProb (StageMod qAt eAt k) (pow_pos (hq k) (eAt k))).prob
    (StageHit35 H qAt eAt m S x k y_pre)

def pointProbExtPrefix (qAt eAt : ℕ → ℕ) : FinProb (ExtPrefix qAt eAt 0) where
  pmf _ := 1
  nonneg _ := zero_le_one
  sum_one := by simp

def extendExtPrefixProb {qAt eAt : ℕ → ℕ} {k : ℕ}
    (μ_pre : FinProb (ExtPrefix qAt eAt k))
    (cond : ExtPrefix qAt eAt k → FinProb (Fin (StageMod qAt eAt k))) :
    FinProb (ExtPrefix qAt eAt (k + 1)) where
  pmf y := μ_pre.pmf (extInit y) * (cond (extInit y)).pmf (extLast y)
  nonneg y := mul_nonneg (μ_pre.nonneg _) ((cond _).nonneg _)
  sum_one := by
    have heq : ∑ y : ExtPrefix qAt eAt (k + 1),
        μ_pre.pmf (extInit y) * (cond (extInit y)).pmf (extLast y) =
        ∑ p : ExtPrefix qAt eAt k × Fin (StageMod qAt eAt k),
          μ_pre.pmf p.1 * (cond p.1).pmf p.2 := by
      refine Fintype.sum_equiv (extPrefixEquiv qAt eAt k) _ _ ?_
      intro y
      rfl
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (cond _).sum_one, mul_one]
    exact μ_pre.sum_one

/-- Concrete recursive Hough–BBMST sequential distortion probability measure `P_x = seqDistProb35`. -/
def seqDistProb35 (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hq : ∀ k : ℕ, 0 < qAt k) (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
    (x : HeadSpace2 H S) : (k : ℕ) → FinProb (ExtPrefix qAt eAt k)
  | 0 => pointProbExtPrefix qAt eAt
  | k + 1 =>
    extendExtPrefixProb
      (seqDistProb35 H qAt eAt m S hq δ hδ x k)
      (fun y_pre =>
        distortProb
          (unifFinProb (StageMod qAt eAt k) (pow_pos (hq k) (eAt k)))
          (StageHit35 H qAt eAt m S x k y_pre)
          (δ k) (hδ k).1 (hδ k).2)

/-- Per-stage exterior distortion cylinder cap `min 1 (γ_i / (qAt i)^a)` (`1` at `a = 0`). -/
def stageCap (qAt : ℕ → ℕ) (δ : ℕ → ℚ) (i a : ℕ) : ℚ :=
  if a = 0 then 1 else min 1 ((1 / (1 - δ i)) / ((qAt i : ℚ) ^ a))

/-- Aligned squarefree exterior product `Y_sf(u) = ∏_{i < j} (1 + 1_{b_i(u_i+1) ≤ stageCap i 1})`. -/
def alignedExtSqf (qAt : ℕ → ℕ) (δ : ℕ → ℚ) (j : ℕ)
    (G_j : Fin j → UnitGrid) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  ∏ i : Fin j, (1 + indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val 1))

/-- Aligned total exterior product `Y(u) = ∏_{i < j} ∑_{a=0}^{eAt i} 1_{b_i(u_i+1) ≤ stageCap i a}`. -/
def alignedExtTot (qAt eAt : ℕ → ℕ) (δ : ℕ → ℚ) (j : ℕ)
    (G_j : Fin j → UnitGrid) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  ∏ i : Fin j, ∑ a : Fin (eAt i.val + 1), indQ ((G_j i).b (u i).succ ≤ stageCap qAt δ i.val a.val)

/-- Squarefree stage-`j` additive shift `A_j(u) = ((q_j - 1)/q_j) * (Y_sf(u) - 1)`. -/
def sfShiftA (qAt : ℕ → ℕ) (δ : ℕ → ℚ) (j : ℕ)
    (G_j : Fin j → UnitGrid) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  (((qAt j : ℚ) - 1) / (qAt j : ℚ)) * (alignedExtSqf qAt δ j G_j u - 1)

/-- Squarefree stage-`j` multiplicative head weight
    `W_j(u) = 1 + ((q_j - 1)/q_j) * (Y(u) - Y_sf(u)) + (1/q_j) * (Y(u) - 1) ≥ 1`. -/
def sfWeightW (qAt eAt : ℕ → ℕ) (δ : ℕ → ℚ) (j : ℕ)
    (G_j : Fin j → UnitGrid) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  1 + (((qAt j : ℚ) - 1) / (qAt j : ℚ))
        * (alignedExtTot qAt eAt δ j G_j u - alignedExtSqf qAt δ j G_j u)
    + (1 / (qAt j : ℚ)) * (alignedExtTot qAt eAt δ j G_j u - 1)

/-- Effective stage-`j` head threshold `t_j(u) = (K_j - A_j(u)) / W_j(u)` with `K_j = (q_j - 1) * δ_j`. -/
def sfThreshT (qAt eAt : ℕ → ℕ) (δ : ℕ → ℚ) (j : ℕ)
    (G_j : Fin j → UnitGrid) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  ((((qAt j : ℚ) - 1) * δ j) - sfShiftA qAt δ j G_j u) / sfWeightW qAt eAt δ j G_j u

-- ============================================================================
-- 4. `{3, 5}` Head Models: Unshrunk Case 0/1, Unsplit Case 2 Live-Box, & `Sec_35`
-- ============================================================================

def headBudget (p : ℕ) : ℚ := 1 / ((p : ℚ) - 2)
def headCap (p : ℕ) : ℚ := ((p : ℚ) - 1) / ((p : ℚ) - 2)

/-- Unshrunk single-prime atom on `p ≥ 3` with cylinder cap `cp` and finite depth `B ≥ 1`. -/
def primeUnshrunkAtom (p : ℕ) (cp : ℚ) (B : ℕ) (b : ℕ) : ℚ :=
  if b = 0 then 1 - cp / (p : ℚ)
  else if b < B then cp * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))
  else if b = B then cp / (p : ℚ) ^ B
  else 0

/-- Unshrunk 2-prime `{3, 5}` independent product hinge expectation for Case 0 (`c_3 = 6/5`)
    and Case 1 (`c_3 = 18/11`). -/
def unshrunkHeadExp35 (c3 : ℚ) (A B : ℕ) (t : ℚ) : ℚ :=
  ∑ a ∈ Finset.range (A + 1),
    ∑ b5 ∈ Finset.range (B + 1),
      primeUnshrunkAtom 3 c3 A a
        * primeUnshrunkAtom 5 (headCap 5) B b5
        * hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)) - t)

def max5 (f : Fin 5 → ℚ) : ℚ :=
  max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))

/-- Continuous Case-2 mod-9 5-cell survival weights (`s_i ≤ 1/9`, `∑ (1/9 - s_i) ≤ 1/18`). -/
def Mod9CellWeights (s : Fin 5 → ℚ) : Prop :=
  (∀ i : Fin 5, s i ≤ 1 / 9) ∧ (∑ i : Fin 5, (1 / 9 - s i)) ≤ 1 / 18

def mod9M3 (s : Fin 5 → ℚ) : ℚ := ∑ i : Fin 5, s i
def mod9SR (s : Fin 5 → ℚ) : ℚ := s 0 + s 1 + s 2
def mod9SB (s : Fin 5 → ℚ) : ℚ := s 3 + s 4
def mod9Q (s : Fin 5 → ℚ) (i : Fin 5) : ℚ := s i / mod9M3 s
def mod9QR (s : Fin 5 → ℚ) : ℚ := mod9SR s / mod9M3 s
def mod9QB (s : Fin 5 → ℚ) : ℚ := mod9SB s / mod9M3 s
def mod9A3 (s : Fin 5 → ℚ) : ℚ := (1 / 18) / mod9M3 s

def sVert6 (k : Fin 6) (i : Fin 5) : ℚ :=
  if k.val = 0 then (1 / 9 : ℚ)
  else if i.val + 1 = k.val then (1 / 18 : ℚ)
  else (1 / 9 : ℚ)

/-- The 3 symmetry-class extreme vertices of `Mod9CellWeights`: `v_none`, `v_R`, `v_B`. -/
def sVert3 (k : Fin 3) : Fin 5 → ℚ :=
  if k.val = 0 then sVert6 0
  else if k.val = 1 then sVert6 1
  else sVert6 4

/-- The 3 corners of `{x ≥ 0, y ≥ 0, x + y ≤ S}`: `(0, 0)`, `(S, 0)`, `(0, S)`. -/
def simplexCorner3 (S : ℚ) (k : Fin 3) : ℚ × ℚ :=
  if k.val = 0 then (0, 0)
  else if k.val = 1 then (S, 0)
  else (0, S)

/-- Unsplit Case-2 `{3, 5}` head-mixed upper bound `q_R v5R + q_B v5B + (q_max + a_3)/3 ≤ 1/3`. -/
def case2HeadBound35 (s : Fin 5 → ℚ) (v5R v5B : ℚ) : ℚ :=
  mod9QR s * v5R + mod9QB s * v5B + (1 / 3 : ℚ) * (max5 (mod9Q s) + mod9A3 s)

/-- Unsplit Case-2 `{3, 5}` branch live-box mass `M_br = q_R(1 - v5R) + q_B(1 - v5B)`. -/
def branchMass35 (s : Fin 5 → ℚ) (v5R v5B : ℚ) : ℚ :=
  mod9QR s * (1 - v5R) + mod9QB s * (1 - v5B)

/-- Uniform-`q_max` finite-depth (`A ≥ 3`) Step-2 aligned hinge integral `Φ_A(q_br; m, t)`. -/
def cellPhiFin (s : Fin 5 → ℚ) (s_br : ℚ) (A : ℕ) (m t : ℚ) : ℚ :=
  let M3 := mod9M3 s
  let q_br := s_br / M3
  let q_max := max5 s / M3
  let c3 := 1 / M3
  (q_br - q_max) * hinge (2 * m - t)
    + (q_max - c3 / 27) * hinge (3 * m - t)
    + (∑ a ∈ Finset.Ico 3 A,
        (c3 / (3 : ℚ) ^ a - c3 / (3 : ℚ) ^ (a + 1)) * hinge (((a + 1 : ℕ) : ℚ) * m - t))
    + (c3 / (3 : ℚ) ^ A) * hinge (((A + 1 : ℕ) : ℚ) * m - t)

/-- Uniform-`q_max` two-branch pair functional `Pair_A(q_a, q_b; m, t)`. -/
def cellPairFin (s : Fin 5 → ℚ) (s_a s_b : ℚ) (A : ℕ) (m t : ℚ) : ℚ :=
  cellPhiFin s (max s_a s_b) A m t + (min s_a s_b / mod9M3 s) * hinge (m - t)

/-- High (`b ≥ 1`) atoms on `p = 5` (`c_5 = 4/3`). -/
def prime5HighAtom (B : ℕ) (b : ℕ) : ℚ :=
  if 1 ≤ b ∧ b < B then (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1))
  else if b = B ∧ 1 ≤ B then (4 / 3 : ℚ) / (5 : ℚ) ^ B
  else 0

/-- 3-zone unsplit Case-2 `{3, 5}` finite-depth live-box hinge expectation `branchExp35`. -/
def branchExp35 (A B : ℕ) (s : Fin 5 → ℚ) (v5R v5B t : ℚ) : ℚ :=
  let phiR := cellPhiFin s (mod9SR s) A 1 t
  let phiB := cellPhiFin s (mod9SB s) A 1 t
  let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A 1 t
  let lA := min (1 - v5R) (1 - v5B)
  let lC := max 0 (v5B - v5R)
  let lE := max 0 (v5R - v5B)
  (lA - 4 / 15) * pairRB + lC * phiR + lE * phiB
    + ∑ b5 ∈ Finset.Icc 1 B,
        prime5HighAtom B b5 * cellPairFin s (mod9SR s) (mod9SB s) A ((b5 + 1 : ℕ) : ℚ) t

/-- Concrete `a = 1` branch-removal event on `p = 5` for mod-3 branch residue `rBr`:
    `u` is covered by some row `c ∈ S` of modulus `3 * 5^b` (`1 ≤ b ≤ h5`) matching `rBr` mod `3`. -/
def branchRemovalEvent5 (h5 : ℕ) (S : Finset Row) (rBr : ℕ)
    (u : {v : Fin (5 ^ h5) // v ∈ PrimeSurv 5 h5 S}) : Prop :=
  ∃ c ∈ S, c.2 ∣ 3 * 5 ^ h5 ∧ 3 ∣ c.2 ∧ 5 ∣ c.2 ∧
    (3 : ℤ) ∣ (rBr : ℤ) - c.1 ∧
    (((5 ^ (c.2.factorization 5)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1

instance instDecidableBranchRemovalEvent5 (h5 : ℕ) (S : Finset Row) (rBr : ℕ)
    (u : {v : Fin (5 ^ h5) // v ∈ PrimeSurv 5 h5 S}) :
    Decidable (branchRemovalEvent5 h5 S rBr u) := by
  unfold branchRemovalEvent5; infer_instance

/-- Concrete unsplit branch live-box `G_br = (R × S_5(R)) ⊔ (B × S_5(B))` on `HeadSpace2 H S`. -/
def concreteGbr35 (H : Fin 2 → ℕ) (S : Finset Row)
    (rCell : Fin 5 → Fin 9) (rR rB : ℕ) (x : HeadSpace2 H S) : Prop :=
  (((x 0).1.val % 9 = (rCell 0).val ∨ (x 0).1.val % 9 = (rCell 1).val ∨ (x 0).1.val % 9 = (rCell 2).val)
      ∧ ¬ branchRemovalEvent5 (H 1) S rR (x 1))
  ∨ (((x 0).1.val % 9 = (rCell 3).val ∨ (x 0).1.val % 9 = (rCell 4).val)
      ∧ ¬ branchRemovalEvent5 (H 1) S rB (x 1))

instance instDecidableConcreteGbr35 (H : Fin 2 → ℕ) (S : Finset Row)
    (rCell : Fin 5 → Fin 9) (rR rB : ℕ) (x : HeadSpace2 H S) :
    Decidable (concreteGbr35 H S rCell rR rB x) := by
  unfold concreteGbr35 branchRemovalEvent5; infer_instance

/-- Bundled Case-2 concrete `{3, 5}` extraction certificate from `S : Finset Row`. -/
structure ConcreteCase2Data35 (H : Fin 2 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty) where
  rCell : Fin 5 → Fin 9
  rR : ℕ
  rB : ℕ
  rCell_inj : Function.Injective rCell
  rR_lt3 : rR < 3
  rB_lt3 : rB < 3
  rR_ne_rB : rR ≠ rB
  rCell_branch : ∀ i : Fin 5, (rCell i).val % 3 = if i.val < 3 then rR else rB
  rCell_exhaust : ∀ u ∈ PrimeSurv 3 (H 0) S, ∃ i : Fin 5, u.val % 9 = (rCell i).val
  s : Fin 5 → ℚ
  v5R : ℚ
  v5B : ℚ
  s_eq : ∀ i : Fin 5,
    s i = (((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (rCell i).val)).card : ℚ) / ((3 : ℚ) ^ (H 0))
  v5R_eq : v5R = (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent5 (H 1) S rR)
  v5B_eq : v5B = (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent5 (H 1) S rB)
  s_valid : Mod9CellWeights s
  v5_valid : 0 ≤ v5R ∧ 0 ≤ v5B ∧ v5R + v5B ≤ 1 / 3
  live_sub_Gbr : ∀ x : HeadSpace2 H S, liveHeadFibre2 H S x → concreteGbr35 H S rCell rR rB x

def ConcreteCase2Data35.Gbr {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) : HeadSpace2 H S → Prop :=
  concreteGbr35 H S D.rCell D.rR D.rB

instance instDecidableGbr {H : Fin 2 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty}
    (D : ConcreteCase2Data35 H S hne) : DecidablePred D.Gbr := by
  unfold ConcreteCase2Data35.Gbr; infer_instance

-- ============================================================================
-- 5. All-Stage 2-Prime Secant `Sec_35` & 11-Endpoint Rescaled Objectives
-- ============================================================================

/-- Uniform 2-prime truncation tail `2/3^A_M * (4/3) + (8/3) * (1/3) / 5^B5_M`. -/
def secantTailUnif35 (A_M B5_M : ℕ) : ℚ :=
  (2 / (3 : ℚ) ^ A_M) * headCap 5 + (8 / 3 : ℚ) * (headBudget 5 / (5 : ℚ) ^ B5_M)

/-- 1D level weight on `[0, s_br / M_3]` for `p = 3` at cutoff `A_M ≥ 3` (`lv3 ∈ 1..A_M`). -/
def mod3LevelWt (s : Fin 5 → ℚ) (s_br : ℚ) (A_M : ℕ) (lv3 : ℕ) : ℚ :=
  let M3 := mod9M3 s
  let q_br := s_br / M3
  let q_max := max5 s / M3
  let c3 := 1 / M3
  if lv3 = 1 then q_br - q_max
  else if lv3 = 2 then q_max - c3 / 27
  else if 3 ≤ lv3 ∧ lv3 < A_M then c3 / (3 : ℚ) ^ lv3 - c3 / (3 : ℚ) ^ (lv3 + 1)
  else if lv3 = A_M then c3 / (3 : ℚ) ^ A_M
  else 0

/-- 1D level weight on `[0, tlen]` for `p = 5` at cutoff `B5_M ≥ 1` (`lv5 ∈ 0..B5_M`). -/
def primeLevelWt5 (B5_M : ℕ) (tlen : ℚ) (lv5 : ℕ) : ℚ :=
  if lv5 = 0 then tlen - headCap 5 / (5 : ℚ)
  else if 1 ≤ lv5 ∧ lv5 < B5_M then headCap 5 * (1 / (5 : ℚ) ^ lv5 - 1 / (5 : ℚ) ^ (lv5 + 1))
  else if lv5 = B5_M then headCap 5 / (5 : ℚ) ^ B5_M
  else 0

/-- Secant slope `s(u) = ((A_0 + lv3 * A_0 - t)_+ - (A_0 - t)_+) / (lv3 * A_0)`. -/
def secSlope (A0 : ℚ) (lv3 : ℕ) (t : ℚ) : ℚ :=
  let M : ℚ := (lv3 : ℚ) * A0
  (hinge (A0 + M - t) - hinge (A0 - t)) / M

/-- Base integral `∫ (1 + lv5 - t)_+ du` over `[0, q_br] × [0, t5]`. -/
def secant35BaseBox (B5_M : ℕ) (q_br t5 t : ℚ) : ℚ :=
  q_br * ∑ lv5 ∈ Finset.range (B5_M + 1),
    primeLevelWt5 B5_M t5 lv5 * hinge ((((1 + lv5 : ℕ) : ℚ)) - t)

/-- 2D suffix-sum secant weight `S[a][b5]` on `[0, s_br / M_3] × [0, t5]`. -/
def secant35WBox (A_M B5_M : ℕ) (s : Fin 5 → ℚ) (s_br t5 t : ℚ) (a b5 : ℕ) : ℚ :=
  ∑ lv3 ∈ Finset.Icc a A_M,
    ∑ lv5 ∈ Finset.Icc b5 B5_M,
      mod3LevelWt s s_br A_M lv3
        * primeLevelWt5 B5_M t5 lv5
        * secSlope ((1 + lv5 : ℕ) : ℚ) lv3 t

/-- Complete rational All-Stage 2-prime Secant Branch-Coherence bound `Sec_35(s, v5R, v5B; t)`. -/
def secant35 (A_M B5_M : ℕ) (s : Fin 5 → ℚ) (v5R v5B t : ℚ) : ℚ :=
  secant35BaseBox B5_M (mod9QR s) (1 - v5R) t
    + secant35BaseBox B5_M (mod9QB s) (1 - v5B) t
    + secantTailUnif35 A_M B5_M
    + ∑ a ∈ Finset.Icc 1 A_M,
        ∑ b5 ∈ Finset.range (B5_M + 1),
          max (secant35WBox A_M B5_M s (mod9SR s) (1 - v5R) t a b5)
              (secant35WBox A_M B5_M s (mod9SB s) (1 - v5B) t a b5)

/-- Rescaled Theorem XV Case-2 coupled objective with uniform per-term `useSec : ι → Bool`
    selector (`true` -> `secant35`, `false` -> `branchExp35`). -/
def thm15Case2ObjRescaled (A B A_M B5_M : ℕ) {ι : Type} [Fintype ι]
    (c t : ι → ℚ) (useSec : ι → Bool) (J_base : ℚ)
    (s : Fin 5 → ℚ) (v5R v5B : ℚ) : ℚ :=
  let LH := case2HeadBound35 s v5R v5B
  LH + (1 - LH) * J_base
    + (∑ k : ι, c k * (if useSec k then secant35 A_M B5_M s v5R v5B (t k)
                       else branchExp35 A B s v5R v5B (t k)))
    - branchMass35 s v5R v5B * J_base

/-- Rescaled Theorem XV unshrunk Case-0 (`L=1/5, c3=6/5`) / Case-1 (`L=3/11, c3=18/11`) objective. -/
def thm15UnshrunkObjRescaled (A B : ℕ) {ι : Type} [Fintype ι]
    (L_c c3 : ℚ) (c t : ι → ℚ) (J_base : ℚ) : ℚ :=
  L_c + (1 - L_c) * J_base
    + (∑ k : ι, c k * unshrunkHeadExp35 c3 A B (t k))
    - J_base

/-- Exact 11-endpoint finite-model upper bound (`9 Case-2 + 1 Case-1 + 1 Case-0 ≤ K_bd`).
    Explicit boundary interface between Flight 10 (Link 1 target specification) and the
    2D `(Y_sf, R)` DP + RS1962/binomial tail certificate (`cert_v9_squarefree/`, Link 2). -/
def All11EndpointsLe (A B A_M B5_M : ℕ) {ι : Type} [Fintype ι]
    (c t : ι → ℚ) (useSec : ι → Bool) (J_base K_bd : ℚ) : Prop :=
  (∀ (sk : Fin 3) (k5 : Fin 3),
    let p5 := simplexCorner3 (1 / 3) k5
    thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert3 sk) p5.1 p5.2 ≤ K_bd) ∧
  thm15UnshrunkObjRescaled A B (3 / 11) (18 / 11) c t J_base ≤ K_bd ∧
  thm15UnshrunkObjRescaled A B (1 / 5) (6 / 5) c t J_base ≤ K_bd

-- ============================================================================
-- 6. The Four Flight 10 Theorem XV Propositions
-- ============================================================================

/-- Clause 1: Exhaustive Case 0 / Case 1 / Case 2 extraction directly on `S : Finset Row`
    for `H = {3, 5}` (zero `45`-cut). -/
def ConcreteHead35ExtractionProp : Prop :=
  ∀ (S : Finset Row) (H : Fin 2 → ℕ),
    DistinctOddModuliGtOne S →
    ValidHeadExponents2 H S →
    ∃ hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty,
      -- Case 0 (`3 ∉ S`, `c_3 = 6/5`, `L_{c0} = 1/5`):
      ((¬ ∃ r : ℤ, (r, 3) ∈ S) ∧
        (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ (6 / 5 : ℚ) / ((3 : ℚ) ^ a)) ∧
        (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S) ≤ 1 / 5)
      ∨
      -- Case 1 (`3 ∈ S` with no effective `9`, `c_3 = 18/11`, `L_{c1} = 3/11`):
      ((∃ r3 : ℤ, (r3, 3) ∈ S ∧ ∀ r9 : ℤ, (r9, 9) ∈ S → (3 : ℤ) ∣ r9 - r3) ∧
        (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ (18 / 11 : ℚ) / ((3 : ℚ) ^ a)) ∧
        (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S) ≤ 3 / 11)
      ∨
      -- Case 2 (effective `3, 9 ∈ S`): unsplit `ConcreteCase2Data35` extraction:
      ((∃ r3 r9 : ℤ, (r3, 3) ∈ S ∧ (r9, 9) ∈ S ∧ ¬ ((3 : ℤ) ∣ r9 - r3)) ∧
        ∃ D : ConcreteCase2Data35 H S hne,
          (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S) ≤ case2HeadBound35 D.s D.v5R D.v5B ∧
          (crtFibreMeasure2 H S hne).prob D.Gbr = branchMass35 D.s D.v5R D.v5B)

/-- Clause 2: Exterior cylinder caps on `seqDistProb35`, unconditional Master Covering
    Inequality on `H = {3, 5}`, and Squarefree-Decoupled Stage-`j` Dominance (Case 0, Case 1,
    and Case 2 with selectable `secant35` / `branchExp35`), each guarded strictly by its own
    minimal mathematical hypotheses. -/
def SquarefreeMasterCoveringAndAlignmentProp : Prop :=
  -- (2a) Exterior cylinder caps on `seqDistProb35` (no covering, odd-distinctness, or grid required):
  (∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (hvd : ValidStageDecomp35 H qAt eAt m S)
      (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
      (x : HeadSpace2 H S) (k : ℕ) (_hk : k ≤ m) (d : ℕ) (_hd0 : 0 < d)
      (_hdd : d ∣ extMod qAt eAt k) (a : ℤ),
    (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x k).prob (ExtMatchesDiv qAt eAt d a)
      ≤ ∏ i : Fin k, stageCap qAt δ i.val (d.factorization (qAt i.val)))
  ∧
  -- (2b) Unconditional Master Covering Inequality (requires `CoversAllInt S`, no odd-distinctness or grid):
  (∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
      (hvd : ValidStageDecomp35 H qAt eAt m S)
      (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1),
    CoversAllInt S →
    1 ≤ (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
        + ∑ j : Fin m,
            ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1)) *
              ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S),
                (crtFibreMeasure2 H S hne).pmf x *
                  (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                    (fun y_pre =>
                      hinge (((qAt j.val : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre
                        - ((qAt j.val : ℚ) - 1) * δ j.val)))
  ∧
  -- (2c) Squarefree-decoupled stage-`j` dominance for Case 0, Case 1, and Case 2
  --      (requires `DistinctOddModuliGtOne S`, cap-covering grids, and no repeated squarefree cofactor;
  --      no `CoversAllInt S` hypothesis required):
  (∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (hne : ∀ i : Fin 2, (PrimeSurv (headTuple2 i) (H i) S).Nonempty)
      (hvd : ValidStageDecomp35 H qAt eAt m S)
      (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
      (G : ∀ j : Fin m, Fin j.val → UnitGrid),
    DistinctOddModuliGtOne S →
    (∀ (j : Fin m) (i : Fin j.val) (a : Fin (eAt i.val + 1)),
      (G j i).covers (stageCap qAt δ i.val a.val)) →
    ¬ HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S →
    ∀ (j : Fin m),
      let q := qAt j.val
      let K := ((q : ℚ) - 1) * δ j.val
      let L_true := (crtFibreMeasure2 H S hne).prob (hitHeadMixed2 H S)
      let stageExp :=
        ∑ x ∈ Finset.univ.filter (liveHeadFibre2 H S),
          (crtFibreMeasure2 H S hne).pmf x *
            (seqDistProb35 H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
              (fun y_pre =>
                hinge (((q : ℚ) - 1) * stageCovFrac35 H qAt eAt m S hvd.2.1 x j.val y_pre - K))
      -- Unshrunk Case 0 (`c3 = 6/5`) & Case 1 (`c3 = 18/11`):
      (∀ (c3 : ℚ) (A B : ℕ),
        0 ≤ c3 → c3 ≤ 3 → H 0 ≤ A → H 1 ≤ B →
        (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ c3 / ((3 : ℚ) ^ a)) →
        stageExp ≤ ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
          gridProdWeight (G j) u *
            (sfWeightW qAt eAt δ j.val (G j) u
              * unshrunkHeadExp35 c3 A B (sfThreshT qAt eAt δ j.val (G j) u)
              - L_true * hinge (sfShiftA qAt δ j.val (G j) u - K))) ∧
      -- Case 2 (`ConcreteCase2Data35`, selectable per-cell `useSec` between `secant35` & `branchExp35`):
      (∀ (D : ConcreteCase2Data35 H S hne) (A B A_M B5_M : ℕ)
          (useSec : (∀ i : Fin j.val, Fin (G j i).m) → Bool),
        max 3 (H 0) ≤ A → max 1 (H 1) ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
        stageExp ≤ ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
          gridProdWeight (G j) u *
            (sfWeightW qAt eAt δ j.val (G j) u
              * (if useSec u then
                   secant35 A_M B5_M D.s D.v5R D.v5B (sfThreshT qAt eAt δ j.val (G j) u)
                 else
                   branchExp35 A B D.s D.v5R D.v5B (sfThreshT qAt eAt δ j.val (G j) u))
              - (branchMass35 D.s D.v5R D.v5B - (1 - L_true))
                  * hinge (sfShiftA qAt δ j.val (G j) u - K))))

/-- Clause 3: Joint convexity in `(v5R, v5B)`, `M_3`-scaled convexity in `s`, branch-preserving
    permutation invariance, unit-interval `[k, k+1]` interpolation soundness / exact affinity,
    and exact negative-`t` affine laws (`t ≤ 0`) for `secant35`, `branchExp35`, and `unshrunkHeadExp35`. -/
def Secant35ConvexityInterpolationAndExactProps : Prop :=
  ∀ (A B A_M B5_M : ℕ),
    3 ≤ A → 1 ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
    -- (3a) Joint convexity in `(v5R, v5B)` for both `secant35` and `branchExp35`:
    (∀ (s : Fin 5 → ℚ) (t : ℚ) (p₁ p₂ : ℚ × ℚ) (lam : ℚ),
      Mod9CellWeights s → 0 ≤ lam → lam ≤ 1 →
      secant35 A_M B5_M s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) t
        ≤ (1 - lam) * secant35 A_M B5_M s p₁.1 p₁.2 t + lam * secant35 A_M B5_M s p₂.1 p₂.2 t ∧
      branchExp35 A B s ((1 - lam) * p₁.1 + lam * p₂.1) ((1 - lam) * p₁.2 + lam * p₂.2) t
        ≤ (1 - lam) * branchExp35 A B s p₁.1 p₁.2 t + lam * branchExp35 A B s p₂.1 p₂.2 t) ∧
    -- (3b) `M_3`-scaled convexity in `s` for both `secant35` and `branchExp35`:
    (∀ (v5R v5B t : ℚ) (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ),
      0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
      Mod9CellWeights s₁ → Mod9CellWeights s₂ → 0 ≤ lam → lam ≤ 1 →
      let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
      mod9M3 sM * secant35 A_M B5_M sM v5R v5B t
        ≤ (1 - lam) * (mod9M3 s₁ * secant35 A_M B5_M s₁ v5R v5B t)
          + lam * (mod9M3 s₂ * secant35 A_M B5_M s₂ v5R v5B t) ∧
      mod9M3 sM * branchExp35 A B sM v5R v5B t
        ≤ (1 - lam) * (mod9M3 s₁ * branchExp35 A B s₁ v5R v5B t)
          + lam * (mod9M3 s₂ * branchExp35 A B s₂ v5R v5B t)) ∧
    -- (3c) Branch-preserving permutation invariance (`sVert6 → sVert3`):
    (∀ (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℚ) (v5R v5B t : ℚ),
      (∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) →
      secant35 A_M B5_M (s ∘ σ) v5R v5B t = secant35 A_M B5_M s v5R v5B t ∧
      branchExp35 A B (s ∘ σ) v5R v5B t = branchExp35 A B s v5R v5B t ∧
      case2HeadBound35 (s ∘ σ) v5R v5B = case2HeadBound35 s v5R v5B ∧
      branchMass35 (s ∘ σ) v5R v5B = branchMass35 s v5R v5B) ∧
    -- (3d) Unit-interval `[k, k+1]` interpolation & negative-`t` affine laws:
    (∀ (s : Fin 5 → ℚ) (v5R v5B : ℚ),
      Mod9CellWeights s → 0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
      (∀ (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 →
        secant35 A_M B5_M s v5R v5B ((k : ℚ) + r)
          ≤ (1 - r) * secant35 A_M B5_M s v5R v5B (k : ℚ)
            + r * secant35 A_M B5_M s v5R v5B ((k + 1 : ℕ) : ℚ) ∧
        branchExp35 A B s v5R v5B ((k : ℚ) + r)
          = (1 - r) * branchExp35 A B s v5R v5B (k : ℚ)
            + r * branchExp35 A B s v5R v5B ((k + 1 : ℕ) : ℚ)) ∧
      (∀ t : ℚ, t ≤ 0 →
        secant35 A_M B5_M s v5R v5B t = secant35 A_M B5_M s v5R v5B 0 + branchMass35 s v5R v5B * (-t) ∧
        branchExp35 A B s v5R v5B t = branchExp35 A B s v5R v5B 0 + branchMass35 s v5R v5B * (-t))) ∧
    (∀ (c3 : ℚ), 0 ≤ c3 → c3 ≤ 3 →
      (∀ (k : ℕ) (r : ℚ), 0 ≤ r → r ≤ 1 →
        unshrunkHeadExp35 c3 A B ((k : ℚ) + r)
          = (1 - r) * unshrunkHeadExp35 c3 A B (k : ℚ)
            + r * unshrunkHeadExp35 c3 A B ((k + 1 : ℕ) : ℚ)) ∧
      (∀ t : ℚ, t ≤ 0 →
        unshrunkHeadExp35 c3 A B t = unshrunkHeadExp35 c3 A B 0 + (-t)))

/-- Clause 4: `(1 - J_base)` rescaling identity, global 9-endpoint Case-2 reduction, direct
    end-to-end forcing of `HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre` &
    `HasRepeatedSquarefreeMixed35FreeCofactor` from `All11EndpointsLe ... pyDPBound < 1`,
    and exact `{3, 5}` Theorem XV endpoint constants. -/
def Thm15Full11EndpointReductionAndForcedSquarefreeProp : Prop :=
  -- (4a) Exact `(1 - J_base)` rescaling identity:
  (∀ {ι : Type} [Fintype ι] (L_v M_br J_base : ℚ) (c E : ι → ℚ),
    J_base ≠ 1 →
    L_v + (1 - L_v) * J_base + (∑ k : ι, c k * E k) - M_br * J_base
      = (1 - J_base) * (L_v + (∑ k : ι, (c k / (1 - J_base)) * E k)
          - M_br * (J_base / (1 - J_base))) + J_base)
  ∧
  -- (4b) Full Global 9-Endpoint Case-2 Reduction (`thm15Case2ObjRescaled`):
  (∀ (A B A_M B5_M : ℕ) {ι : Type} [Fintype ι]
      (c t : ι → ℚ) (useSec : ι → Bool) (J_base K_bd : ℚ),
    3 ≤ A → 1 ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
    (∀ k, 0 ≤ c k) → 0 ≤ J_base → J_base < 1 →
    (∀ (sk : Fin 3) (k5 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base (sVert3 sk) p5.1 p5.2 ≤ K_bd) →
    ∀ (s : Fin 5 → ℚ) (v5R v5B : ℚ),
      Mod9CellWeights s → 0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
      thm15Case2ObjRescaled A B A_M B5_M c t useSec J_base s v5R v5B ≤ K_bd)
  ∧
  -- (4c) Direct End-to-End Covering-to-Squarefree-Cofactor Forcing via 11 Endpoints (Link 1):
  (∀ (S : Finset Row) (H : Fin 2 → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
      (A B A_M B5_M : ℕ) (δ : ℕ → ℚ)
      (G : ∀ j : Fin m, Fin j.val → UnitGrid)
      (useSec : ∀ j : Fin m, (∀ i : Fin j.val, Fin (G j i).m) → Bool)
      (pyDPBound : ℚ),
    CoversAllInt S →
    DistinctOddModuliGtOne S →
    ValidStageDecomp35 H qAt eAt m S →
    max 3 (H 0) ≤ A → max 1 (H 1) ≤ B → 3 ≤ A_M → 1 ≤ B5_M →
    (∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1) →
    (∀ (j : Fin m) (i : Fin j.val) (a : Fin (eAt i.val + 1)),
      (G j i).covers (stageCap qAt δ i.val a.val)) →
    let ι := Σ j : Fin m, ∀ i : Fin j.val, Fin (G j i).m
    let c_stage : ι → ℚ := fun ⟨j, u⟩ =>
      ((1 / (1 - δ j.val)) / ((qAt j.val : ℚ) - 1))
        * gridProdWeight (G j) u * sfWeightW qAt eAt δ j.val (G j) u
    let t_stage : ι → ℚ := fun ⟨j, u⟩ => sfThreshT qAt eAt δ j.val (G j) u
    let useSec_stage : ι → Bool := fun ⟨j, u⟩ => useSec j u
    let J_base_stage : ℚ := ∑ k : ι, c_stage k * hinge (-t_stage k)
    J_base_stage < 1 →
    All11EndpointsLe A B A_M B5_M c_stage t_stage useSec_stage J_base_stage pyDPBound →
    pyDPBound < 1 →
    HasRepeatedSquarefreeMixed35FreeCofactorOnLiveFibre H S ∧
    HasRepeatedSquarefreeMixed35FreeCofactor S)
  ∧
  -- (4d) Exact `{3, 5}` Theorem XV Endpoint & Tail Constants:
  ((∀ (sk : Fin 3) (k5 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      case2HeadBound35 (sVert3 sk) p5.1 p5.2 ≤ 1 / 3 ∧
      branchMass35 (sVert3 sk) p5.1 p5.2 ≤ 1 ∧
      1 / 10 ≤ branchMass35 (sVert3 sk) p5.1 p5.2 - (1 - case2HeadBound35 (sVert3 sk) p5.1 p5.2)) ∧
   secantTailUnif35 10 6 < 11 / 100000 ∧
   secantTailUnif35 16 10 < 2 / 10000000 ∧
   secantTailUnif35 18 12 < 2 / 100000000)

/-- Master specification of Flight 10 (`F20261205SquarefreeAllStageSecant`). -/
def SquarefreeAllStageSecantProp : Prop :=
  ConcreteHead35ExtractionProp ∧
  SquarefreeMasterCoveringAndAlignmentProp ∧
  Secant35ConvexityInterpolationAndExactProps ∧
  Thm15Full11EndpointReductionAndForcedSquarefreeProp

-- ============================================================================
-- 7. Compiled Local Non-Vacuity Fixtures
-- ============================================================================

/-- Erdős's classic 5-class covering proves `CoversAllInt` is non-vacuous. -/
theorem fixture_erdos_covers_all_int :
    CoversAllInt {(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)} := by
  intro z
  have hmod : z % 12 = 0 ∨ z % 12 = 1 ∨ z % 12 = 2 ∨ z % 12 = 3 ∨
      z % 12 = 4 ∨ z % 12 = 5 ∨ z % 12 = 6 ∨ z % 12 = 7 ∨
      z % 12 = 8 ∨ z % 12 = 9 ∨ z % 12 = 10 ∨ z % 12 = 11 := by omega
  rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(0, 2), by simp, by simp [InClass]; omega⟩
  · exact ⟨(1, 4), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 3), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp [InClass]; omega⟩
  · exact ⟨(1, 4), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp [InClass]; omega⟩
  · exact ⟨(7, 12), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 3), by simp, by simp [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp [InClass]; omega⟩
  · exact ⟨(5, 6), by simp, by simp [InClass]; omega⟩

/-- Concrete 2-row odd distinct family witnessing `DistinctOddModuliGtOne` and
    `HasRepeatedSquarefreeMixed35FreeCofactor` (`d = 77 = 7 * 11`, `{(0, 77), (1, 231)}`). -/
theorem fixture_squarefree_mixed_cofactor_nonvacuous :
    let S₀ : Finset Row := {(0, 77), (1, 231)}
    DistinctOddModuliGtOne S₀ ∧ HasRepeatedSquarefreeMixed35FreeCofactor S₀ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> refine ⟨by decide, ?_⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨115, by norm_num⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · refine ⟨77, by decide, by decide, ?_,
      ⟨7, 11, by norm_num, by norm_num, by decide, by decide, by decide, by decide, by decide⟩,
      (0, 77), by simp, (1, 231), by simp, by decide, by decide,
      ⟨1, by norm_num, ?_⟩, ⟨3, by norm_num, ?_⟩⟩
    · have h77 : (77 : ℕ) = 7 * 11 := by norm_num
      rw [h77, Nat.squarefree_mul (by decide : Nat.Coprime 7 11)]
      exact ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
    · intro p hp hdvd
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (not_le.mpr hp.one_lt)
    · intro p hp hdvd
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd)

/-- Concrete non-vacuity of `DistinctOddModuliGtOne`, `ValidStageDecomp35`, and
    `All11EndpointsLe` (with `m = 0`, `J_base = 0 < 1`, `pyDPBound = 1/3 < 1`). -/
theorem fixture_case012_and_all11_nonvacuous :
    DistinctOddModuliGtOne ({(0, 5)} : Finset Row) ∧
    DistinctOddModuliGtOne ({(0, 3), (0, 5)} : Finset Row) ∧
    DistinctOddModuliGtOne ({(0, 3), (1, 9), (0, 5)} : Finset Row) ∧
    ValidStageDecomp35 ![2, 1] (fun _ => 7) (fun _ => 1) 0 {(0, 3), (1, 9), (0, 5)} ∧
    All11EndpointsLe 3 1 3 1 (ι := Empty) Empty.elim Empty.elim Empty.elim 0 (1 / 3) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c hc; simp only [Finset.mem_singleton] at hc; subst hc; exact ⟨by decide, ⟨2, by norm_num⟩⟩
  · intro c₁ hc₁ c₂ hc₂ hne; simp only [Finset.mem_singleton] at hc₁ hc₂; exact (hne (hc₁.trans hc₂.symm)).elim
  · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> [exact ⟨by decide, ⟨1, by norm_num⟩⟩; exact ⟨by decide, ⟨2, by norm_num⟩⟩]
  · intro c₁ hc₁ c₂ hc₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> first | exact (hne rfl).elim | decide
  · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨by decide, ⟨1, by norm_num⟩⟩
    · exact ⟨by decide, ⟨4, by norm_num⟩⟩
    · exact ⟨by decide, ⟨2, by norm_num⟩⟩
  · intro c₁ hc₁ c₂ hc₂ hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · refine ⟨⟨by decide, by decide, ?_⟩, fun _ => by norm_num, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, ?_⟩
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨by rw [Nat.Prime.factorization_self (by norm_num)]; decide,
          by rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; decide⟩
      · have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
        exact ⟨by rw [h9, Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same]; decide,
          by rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; decide⟩
      · exact ⟨by rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]; decide,
          by rw [Nat.Prime.factorization_self (by norm_num)]; decide⟩
    · intro c hc
      have hm : headMod2 ![2, 1] * extMod (fun _ => 7) (fun _ => 1) 0 = 45 := by
        simp [headMod2, headTuple2, extMod, Fin.prod_univ_two]
      rw [hm]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> decide
  · refine ⟨?_, ?_, ?_⟩
    · intro sk k5
      fin_cases sk <;> fin_cases k5 <;>
        norm_num [thm15Case2ObjRescaled, case2HeadBound35, mod9QR, mod9QB, mod9Q, mod9SR, mod9SB,
          mod9M3, mod9A3, max5, sVert3, sVert6, simplexCorner3, Fin.sum_univ_five]
    · norm_num [thm15UnshrunkObjRescaled]
    · norm_num [thm15UnshrunkObjRescaled]

end E7
