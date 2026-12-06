import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Exponential

open scoped BigOperators

namespace E7

/-!
# Flight 8 (`F20261205EndToEndCovering`): End-to-End Covering-to-`G_sh(S)` Closure Bridge

Formalizes the complete bridge directly from a concrete finite odd distinct covering
`S : Finset (ℤ × ℕ)` (`CoversAllInt S ∧ DistinctOddModuliGtOne S`) to the concrete
shared-modulus prime graph `G_sh(S)` (`SharedModPrimeEdge S q₁ q₂` / `GshEdges S`)
and the unique surviving size-2 vertex cover `{11, 13}`, together with the remaining
structural links identified in the Wave-5 adversarial audit (`B1`, `B3` extraction, `B4`,
`B5`, `B6`, `B8`):

1. **Head Survivor Density, CRT Cylinder Caps, Concrete `Mod9CellWeights` & `4/15` Extraction,
   & Canonical Stage Decomposition** (`HeadSurvivorAndCanonDecompProp`):
   directly from `DistinctOddModuliGtOne S`, derives `(p - 2) * p^h + 1 ≤ (p - 1) * |PrimeSurv p h S|`,
   exact CRT cylinder caps `≤ headCap (P i) / (P i)^e`, per-prime total budgets `≤ 1 / (p - 2)`
   (`≤ 4/15` for `5^1` and `≤ 1/15` for `5^b, b ≥ 2`), concrete Case-2 `Mod9CellWeights` extraction
   from `PrimeSurv 3 h S`, and canonical stage decomposition existence.
2. **Concrete Recursive Sequential Distortion Measure (`P_x = seqDistProb`) & Unconditional
   Master Covering Inequality** (`SeqDistMeasureAndMasterCoveringProp`):
   constructs `seqDistProb` recursively on `ExtPrefix qAt eAt k`, proves exact multiplicative
   exterior cylinder caps (`CondCapHyp` on `P_x`), and derives the unconditional global Master
   Covering Inequality directly from `CoversAllInt S`.
3. **No-Repeated-Mixed-Cofactor Consequence, `e`-Jensen, & Full Convex-Order Decoupling**
   (`NoRepeatDecoupledMasterProp`):
   under `¬ HasRepeatedMixedCofactorOnLiveFibre`, proves the exact pure + unit-multiplicity
   mixed stage-`j` density bound, `e`-Jensen + multi-coordinate convex alignment decoupling
   `1 ≤ CoupledMasterRHS`, and pure head-excess domination on `G_H` by `alignedHeadProd`.
4. **Concrete `G_sh(S)` Equivalence & Direct Covering-to-Edge Forcing**
   (`ConcreteGshEquivAndEdgeForcingProp`):
   proves `IsVertexCoverOfGsh S A ↔ ∀ e ∈ GshEdges S, ∃ q ∈ e, q ∈ A`, the unbroken chain
   `HasRepeatedMixedCofactorOnLiveFibre → IsExactRepeatedHFreeCofactor → SharedModPrimeEdge`,
   and that `CoversAllInt S ∧ DistinctOddModuliGtOne S ∧ HeadDistortionClosed P S` forces a
   concrete avoiding edge `SharedModPrimeEdge S q₁ q₂` with `q₁, q₂ ∉ Set.range P`.
5. **End-to-End Unique `{11, 13}` Concrete Vertex-Cover Closure Directly on `S`**
   (`EndToEndUnique1113ClosureProp`):
   from `CoversAllInt S ∧ DistinctOddModuliGtOne S` plus the explicitly named 15 explicit
   4-prime heads (14 V4 + `{3,5,11,17}` V6) and 7 V4 reciprocal-sum tail closure hypotheses
   (`V4V6HeadClosures S`), proves directly on `S` that every vertex cover `A` of `G_sh(S)`
   satisfies `2 ≤ A.card`, `A.card = 2 → A = {11, 13}`, and `¬({11, 13} ⊆ A) → 3 ≤ A.card`
   (plus the `43/500` reciprocal-sum bound and conditional `τ(G_sh(S)) ≥ 3` upgrade).
6. **Parametric `{3, 5, p₁} ∪ T` Transversal Head Bound & Finite-`T` Compound-Poisson `≤_icx`**
   (`ParametricTransversal35p1Prop`):
   proves the `{5, p₁} ∪ T` exponential product envelope, `mod9M3Tot s ≤ 1`, the exact
   3-vertex × `{0,1}^3` × `{0..4}^3` reduction for `mod9TransvCase2_35p1` (all `p₁ ≥ 7`),
   multi-factor independent product `≤_icx` closure, and exact finite-`T` Compound-Poisson
   superposition `∑ c_i = r` identity.
7. **Summed-Objective 81-Vertex `V4_LB` Unsplit Reduction (`{11, 19}` & `{13, 17}`) & Exact
   `(1 - J_hi)` Rescaling Identity** (`V4LiveBoxAndRescalingProp`):
   proves the exact algebraic rescaling linking `L + (1 - L) J_hi + ∑ c_k E_k - M_br J_hi`
   to `(1 - J_hi) * (L + ∑ (c_k / (1 - J_hi)) E_k - M_br (J_hi / (1 - J_hi))) + J_hi`,
   and the full global 81-endpoint reduction for `V4_LB` (`w_0 = 0`, full `1/3` unsplit on
   any cell `y_5 ∈ Fin 5`, all `P 0 ≥ 11, P 1 ≥ 13`, `0 ≤ J_hi < 1`).

Honest Proof Loop Status & Dependency Ledger:
- Target status of `E7.end_to_end_covering_to_gsh_closure` once proved in `Solution.lean`
  and Hyper-V 9/9 sealed: **`LEAN`** (pure Lean kernel, standard axioms only), certifying ONLY
  the conditional Lean implication (`EndToEndCoveringBridgeProp`) taking `V4V6HeadClosures S`
  as an explicit hypothesis.
- Explicit `B3` boundary & composite status: `V4V6HeadClosures S` assumes `CoupledMasterRHS < 1`
  on concrete `S : Finset Row`, whereas the external scale-`10^30` zero-float V4 certificates
  and V6 `E7-SAT-11-17` certificate (both canonically labeled **`MEASURED`**: multi-family exact
  arithmetic replication with `0` `OBJ_int` leaks and `tool_events=0`, pending Strict-Blind V7;
  using Rosser–Schoenfeld (1962), p. 69, Theorem 2 (3.3)–(3.4), DOI `10.1215/ijm/1255631807`,
  and Corollary 1 (3.5) + Theorem 1 (3.2) for `x ≥ 2^22`) certify the global DP upper bound
  `OBJ_int < 10^30`.
- Even after a Hyper-V 9/9 `PASS` on Flight 8, the full covering claim on concrete `S`
  remains conditional on a separately identified, independently reviewed prose bridge deriving
  `V4V6HeadClosures S` from `CoversAllInt S ∧ DistinctOddModuliGtOne S` plus the V4/V6
  certificate bounds (Case 0/1/2 and Subcase A/B `45 = 9·5` branch-shrunk head bounds
  `ν_H(M_H) ≤ L_v` and `G_H ⊆ G_H^{(45)}`, with `Mod9CellWeights`, `w_0 ≤ 4/15`, `1/(p - 2)`,
  and `1/15` extracted directly from `S` in Clause 1 here, and finite-depth convex box reductions
  formalized in Flights 4, 5, 7, and Clauses 6–7 here).
- Composite status remains `CLAIMED` (target composite label **`PROVED (computer-assisted)`**
  once the Strict-Blind V7 certificate and prose bridge are closed and independently audited).

100% self-contained (standard Mathlib imports only; zero cross-flight imports).
-/

-- ============================================================================
-- 1. Core Probability, Hinge, `UnitGrid`, & Distortion Kernel Primitives
-- ============================================================================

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

/-- Increasing convex order `X ≤_icx Y` on finite probability spaces (over all hinge thresholds `t : ℚ`). -/
def IcxLe {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinProb α) (X : α → ℚ) (ν : FinProb β) (Y : β → ℚ) : Prop :=
  ∀ t : ℚ, μ.exp (fun a => hinge (X a - t)) ≤ ν.exp (fun b => hinge (Y b - t))

/-- Poisson weight `e^{-λ} λ^r / r!` used in finite-`T` Compound-Poisson superposition. -/
noncomputable def cpWt (lam : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ r / (r.factorial : ℝ)

/-- Real-valued expectation of `f` under a finite rational probability measure `μ`. -/
def FinProb.expR {α : Type*} [Fintype α] (μ : FinProb α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (μ.pmf x : ℝ) * f x

/-- `r`-fold i.i.d. multiplicative jump expectation `E[f(∏_{s < r} J_s)]` for jump law `(μ_J, J)`. -/
def iidProdExpR {α : Type*} [Fintype α] (μ_J : FinProb α) (J : α → ℚ) (r : ℕ) (f : ℚ → ℝ) : ℝ :=
  (finProbPi (fun _ : Fin r => μ_J)).expR (fun a => f (∏ s : Fin r, J (a s)))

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

/-- Product weight of an `n`-tuple of `UnitGrid` intervals. -/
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

private lemma prob_le_one_aux {α : Type*} [Fintype α] (μ : FinProb α)
    (B : α → Prop) [DecidablePred B] : μ.prob B ≤ 1 := by
  unfold FinProb.prob
  calc ∑ x ∈ Finset.univ.filter B, μ.pmf x
      ≤ ∑ x : α, μ.pmf x := Finset.sum_le_univ_sum_of_nonneg μ.nonneg
    _ = 1 := μ.sum_one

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
-- 2. Concrete Coverings, Shared-Modulus Prime Graph `G_sh(S)`, & CRT Spaces
-- ============================================================================

/-- A congruence class `(residue, modulus)` on `ℤ`. -/
abbrev Row := ℤ × ℕ

/-- Membership of `x : ℤ` in congruence class `(a, d)` (`d ∣ x - a`). -/
def InClass (c : Row) (x : ℤ) : Prop := (c.2 : ℤ) ∣ (x - c.1)

instance instDecidableInClass (c : Row) (x : ℤ) : Decidable (InClass c x) :=
  inferInstanceAs (Decidable ((c.2 : ℤ) ∣ (x - c.1)))

/-- `S : Finset Row` covers every integer `x : ℤ`. -/
def CoversAllInt (S : Finset Row) : Prop :=
  ∀ x : ℤ, ∃ c ∈ S, InClass c x

/-- `S : Finset Row` has strictly distinct odd moduli `> 1`. -/
def DistinctOddModuliGtOne (S : Finset Row) : Prop :=
  (∀ c ∈ S, 1 < c.2 ∧ Odd c.2) ∧
  (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → c₁.2 ≠ c₂.2)

/-- Concrete edge `{q₁, q₂}` in the Shared-Modulus Prime Graph `G_sh(S)` on `𝒫_{≥ 7}`:
    distinct primes `q₁, q₂ ≥ 7` with `q₁ * q₂ ∣ Nat.gcd c₁.2 c₂.2` for two rows `c₁, c₂ ∈ S`
    with distinct moduli `c₁.2 ≠ c₂.2`. -/
def SharedModPrimeEdge (S : Finset Row) (q₁ q₂ : ℕ) : Prop :=
  q₁.Prime ∧ q₂.Prime ∧ 7 ≤ q₁ ∧ 7 ≤ q₂ ∧ q₁ ≠ q₂ ∧
  ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁.2 ≠ c₂.2 ∧ q₁ * q₂ ∣ Nat.gcd c₁.2 c₂.2

/-- All prime factors `≥ 7` dividing some modulus in `S`. -/
def coveringPrimesGe7 (S : Finset Row) : Finset ℕ :=
  (S.biUnion (fun c => c.2.primeFactors)).filter (fun p => 7 ≤ p)

/-- Concrete finite edge set of `G_sh(S)` as 2-element sets `{q₁, q₂}` of primes `≥ 7`. -/
noncomputable def GshEdges (S : Finset Row) : Finset (Finset ℕ) :=
  by
    classical
    exact ((coveringPrimesGe7 S).powersetCard 2).filter (fun e =>
      ∃ q₁ q₂ : ℕ, e = {q₁, q₂} ∧ SharedModPrimeEdge S q₁ q₂)

/-- Vertex-cover predicate on the concrete graph `G_sh(S)`. -/
def IsVertexCoverOfGsh (S : Finset Row) (A : Finset ℕ) : Prop :=
  ∀ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ → q₁ ∈ A ∨ q₂ ∈ A

/-- Exact repeated `H`-free mixed cofactor `d ∈ ℛ_H(S)`: `1 < d`, coprime to every `p ∈ H`,
    divisible by at least two distinct primes, occurring as the exact `H`-free cofactor of
    two distinct moduli `c₁.2 ≠ c₂.2` in `S`. -/
def IsExactRepeatedHFreeCofactor (H : Finset ℕ) (S : Finset Row) (d : ℕ) : Prop :=
  1 < d ∧
  (∀ p ∈ H, Nat.Coprime p d) ∧
  (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ q₁ ∣ d ∧ q₂ ∣ d) ∧
  (∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁.2 ≠ c₂.2 ∧
    (∃ h₁ : ℕ, c₁.2 = h₁ * d ∧ ∀ p, p.Prime → p ∣ h₁ → p ∈ H) ∧
    (∃ h₂ : ℕ, c₂.2 = h₂ * d ∧ ∀ p, p.Prime → p ∣ h₂ → p ∈ H))

/-- Validity of a finite tuple of distinct odd head primes `P : Fin n → ℕ`. -/
def ValidHeadPrimes {n : ℕ} (P : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, (P i).Prime ∧ Odd (P i)) ∧ Function.Injective P

/-- Head modulus `M_H = ∏ i, (P i) ^ (H i)`. -/
def headMod {n : ℕ} (P H : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (P i) ^ (H i)

/-- Head-supported part of `m` against `(P, H)`. -/
def headPart {n : ℕ} (P H : Fin n → ℕ) (m : ℕ) : ℕ :=
  Nat.gcd m (headMod P H)

/-- Exterior cofactor of `m` against `(P, H)`. -/
def extPart {n : ℕ} (P H : Fin n → ℕ) (m : ℕ) : ℕ :=
  m / headPart P H m

/-- Head prime cylinder cap factor `c_p = (p - 1) / (p - 2)`. -/
def headCap (p : ℕ) : ℚ := ((p : ℚ) - 1) / ((p : ℚ) - 2)

/-- Per-prime head budget `s_p = 1 / (p - 2)`. -/
def headBudget (p : ℕ) : ℚ := 1 / ((p : ℚ) - 2)

/-- Per-prime head cap at exponent `a` (`1` for `a = 0`, `min 1 (headCap (P i) / (P i)^a)` for `a ≥ 1`). -/
def headCapAt {n : ℕ} (P : Fin n → ℕ) (i : Fin n) (a : ℕ) : ℚ :=
  if a = 0 then 1 else min 1 (headCap (P i) / ((P i : ℚ) ^ a))

/-- Pure-`p` survivors in `Fin (p ^ h)`: residues not hit by any row `c ∈ S` with `c.2 ∣ p ^ h`. -/
def PrimeSurv (p h : ℕ) (S : Finset Row) : Finset (Fin (p ^ h)) :=
  Finset.univ.filter (fun u => ∀ c ∈ S, c.2 ∣ p ^ h → ¬ InClass c (u.val : ℤ))

/-- Uniform single-prime survivor measure `ν_p` on `{u // u ∈ PrimeSurv p h S}`. -/
def primeSurvProb (p h : ℕ) (S : Finset Row) (hne : (PrimeSurv p h S).Nonempty) :
    FinProb {u : Fin (p ^ h) // u ∈ PrimeSurv p h S} where
  pmf _ := 1 / ((PrimeSurv p h S).card : ℚ)
  nonneg _ := by positivity
  sum_one := by
    have hpos : 0 < (PrimeSurv p h S).card := hne.card_pos
    have hneQ : ((PrimeSurv p h S).card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    simp [hneQ]

/-- Head CRT survivor product space `B_H = ∏_{i : Fin n} PrimeSurv (P i) (H i) S`. -/
abbrev HeadSpace {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row) : Type :=
  ∀ i : Fin n, {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S}

/-- Uniform CRT product probability measure `ν_H` on `HeadSpace P H S`. -/
def crtFibreMeasure {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty) :
    FinProb (HeadSpace P H S) where
  pmf _ := ∏ i : Fin n, (1 / ((PrimeSurv (P i) (H i) S).card : ℚ))
  nonneg _ := Finset.prod_nonneg (fun i _ => by positivity)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_coe, nsmul_eq_mul, Nat.cast_prod]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one ?_
    intro i _
    have hpos : 0 < (PrimeSurv (P i) (H i) S).card := (hne i).card_pos
    have hneQ : ((PrimeSurv (P i) (H i) S).card : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    field_simp [hneQ]

/-- Row `c` is active on head CRT fibre `x` (matches `x i` modulo `(P i)^(v_{P i}(c.2))` for every `i`). -/
def ActiveOnHead {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) (c : Row) : Prop :=
  ∀ i : Fin n, (((P i) ^ (c.2.factorization (P i)) : ℕ) : ℤ) ∣ ((x i).1.val : ℤ) - c.1

instance instDecidableActiveOnHead {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) (c : Row) : Decidable (ActiveOnHead P H S x c) := by
  unfold ActiveOnHead
  infer_instance

/-- Head-mixed covered event `M_H`: `x` is covered by some head-mixed row `c ∈ S`
    (`c.2 ∣ headMod P H`, not dividing any single `(P i)^(H i)`). -/
def hitHeadMixed {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) : Prop :=
  ∃ c ∈ S, c.2 ∣ headMod P H ∧ (∀ i : Fin n, ¬ (c.2 ∣ (P i) ^ (H i))) ∧ ActiveOnHead P H S x c

instance instDecidableHitHeadMixed {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) : Decidable (hitHeadMixed P H S x) := by
  unfold hitHeadMixed
  infer_instance

/-- Live head survivor fibre `G_H = B_H \ M_H`. -/
def liveHeadFibre {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) : Prop :=
  ¬ hitHeadMixed P H S x

instance instDecidableLiveHeadFibre {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) : Decidable (liveHeadFibre P H S x) := by
  unfold liveHeadFibre
  infer_instance

-- ============================================================================
-- 3. Exterior Stage Spaces, Recursive Sequential Distortion `seqDistProb`,
--    and Concrete `CoupledMasterRHS`
-- ============================================================================

/-- Stage-`j` exterior prime-power modulus `(qAt j) ^ (eAt j)`. -/
def StageMod (qAt eAt : ℕ → ℕ) (j : ℕ) : ℕ := (qAt j) ^ (eAt j)

/-- Exterior prefix product space `∏_{j : Fin k} Fin ((qAt j)^(eAt j))`. -/
abbrev ExtPrefix (qAt eAt : ℕ → ℕ) (k : ℕ) : Type :=
  ∀ j : Fin k, Fin (StageMod qAt eAt j.val)

/-- Drop the last coordinate of an exterior prefix of length `k + 1`. -/
def extInit {qAt eAt : ℕ → ℕ} {k : ℕ} (y : ExtPrefix qAt eAt (k + 1)) :
    ExtPrefix qAt eAt k :=
  fun j => y j.castSucc

/-- Last coordinate of an exterior prefix of length `k + 1`. -/
def extLast {qAt eAt : ℕ → ℕ} {k : ℕ} (y : ExtPrefix qAt eAt (k + 1)) :
    Fin (StageMod qAt eAt k) :=
  y (Fin.last k)

/-- Append a stage-`k` coordinate to an exterior prefix of length `k`. -/
def extSnoc {qAt eAt : ℕ → ℕ} {k : ℕ}
    (y_pre : ExtPrefix qAt eAt k) (z : Fin (StageMod qAt eAt k)) :
    ExtPrefix qAt eAt (k + 1) :=
  fun j =>
    if h : j.val < k then y_pre ⟨j.val, h⟩
    else
      have heq : j.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp h)
      z.cast (congrArg (StageMod qAt eAt) heq.symm)

/-- Truncate an exterior prefix of length `m` to its first `k ≤ m` coordinates. -/
def extTrunc {qAt eAt : ℕ → ℕ} {m : ℕ} (k : ℕ) (hk : k ≤ m)
    (y : ExtPrefix qAt eAt m) : ExtPrefix qAt eAt k :=
  fun j => y ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Equivalence `ExtPrefix qAt eAt (k + 1) ≃ ExtPrefix qAt eAt k × Fin (StageMod qAt eAt k)`. -/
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

/-- Validity of a head/exterior prime-stage decomposition `(P, H, qAt, eAt, m)` for `S`. -/
def ValidStageDecomp {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) : Prop :=
  ValidHeadPrimes P ∧
  (∀ k : ℕ, 0 < qAt k) ∧
  (∀ j : Fin m, (qAt j.val).Prime ∧ Odd (qAt j.val) ∧ 1 ≤ eAt j.val ∧ qAt j.val ∉ Set.range P) ∧
  (∀ i j : Fin m, i < j → qAt i.val < qAt j.val) ∧
  (∀ c ∈ S, c.2 ∣ headMod P H * extMod qAt eAt m)

/-- `c` belongs to stage `k < m`: `qAt k` is the largest exterior stage prime dividing `c.2`. -/
def IsStageRow (qAt : ℕ → ℕ) (m : ℕ) (c : Row) (k : ℕ) : Prop :=
  k < m ∧ qAt k ∣ c.2 ∧ ∀ j : Fin m, k < j.val → ¬ (qAt j.val ∣ c.2)

instance instDecidableIsStageRow (qAt : ℕ → ℕ) (m : ℕ) (c : Row) (k : ℕ) :
    Decidable (IsStageRow qAt m c k) := by
  unfold IsStageRow
  infer_instance

/-- Row `c` matches exterior prefix `y` on all stages `i < k`. -/
def MatchesExtPrefix (qAt eAt : ℕ → ℕ) {k : ℕ} (c : Row) (y : ExtPrefix qAt eAt k) : Prop :=
  ∀ i : Fin k, (((qAt i.val) ^ (c.2.factorization (qAt i.val)) : ℕ) : ℤ) ∣ ((y i).val : ℤ) - c.1

instance instDecidableMatchesExtPrefix (qAt eAt : ℕ → ℕ) {k : ℕ} (c : Row)
    (y : ExtPrefix qAt eAt k) : Decidable (MatchesExtPrefix qAt eAt c y) := by
  unfold MatchesExtPrefix
  infer_instance

/-- Exterior cylinder event: `y : ExtPrefix qAt eAt k` matches residue `a` modulo `d`. -/
def ExtMatchesDiv (qAt eAt : ℕ → ℕ) {k : ℕ} (d : ℕ) (a : ℤ) (y : ExtPrefix qAt eAt k) : Prop :=
  ∀ i : Fin k, (((qAt i.val) ^ (d.factorization (qAt i.val)) : ℕ) : ℤ) ∣ ((y i).val : ℤ) - a

instance instDecidableExtMatchesDiv (qAt eAt : ℕ → ℕ) {k : ℕ} (d : ℕ) (a : ℤ)
    (y : ExtPrefix qAt eAt k) : Decidable (ExtMatchesDiv qAt eAt d a y) := by
  unfold ExtMatchesDiv
  infer_instance

/-- Concrete stage-`k` covered event `B_k(x, y_{<k}) ⊆ Fin (StageMod qAt eAt k)`. -/
def StageHit {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (x : HeadSpace P H S) (k : ℕ)
    (y_pre : ExtPrefix qAt eAt k) (z : Fin (StageMod qAt eAt k)) : Prop :=
  ∃ c ∈ S,
    ActiveOnHead P H S x c ∧
    IsStageRow qAt m c k ∧
    MatchesExtPrefix qAt eAt c y_pre ∧
    (((qAt k) ^ (c.2.factorization (qAt k)) : ℕ) : ℤ) ∣ ((z.val : ℤ) - c.1)

instance instDecidableStageHit {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (x : HeadSpace P H S) (k : ℕ)
    (y_pre : ExtPrefix qAt eAt k) (z : Fin (StageMod qAt eAt k)) :
    Decidable (StageHit P H qAt eAt m S x k y_pre z) := by
  unfold StageHit
  infer_instance

/-- Uniform stage-`k` covered fraction `α_k(x, y_{<k})` on `Fin (StageMod qAt eAt k)`. -/
def stageCovFrac {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (hq : ∀ k : ℕ, 0 < qAt k)
    (x : HeadSpace P H S) (k : ℕ) (y_pre : ExtPrefix qAt eAt k) : ℚ :=
  (unifFinProb (StageMod qAt eAt k) (pow_pos (hq k) (eAt k))).prob
    (StageHit P H qAt eAt m S x k y_pre)

/-- Point-mass probability measure on the empty exterior prefix `ExtPrefix qAt eAt 0`. -/
def pointProbExtPrefix (qAt eAt : ℕ → ℕ) : FinProb (ExtPrefix qAt eAt 0) where
  pmf _ := 1
  nonneg _ := zero_le_one
  sum_one := by simp

/-- One-step Markov kernel extension from `ExtPrefix qAt eAt k` to `ExtPrefix qAt eAt (k + 1)`. -/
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

/-- Concrete recursive Hough–BBMST sequential distortion probability measure `P_x = seqDistProb`
    on `ExtPrefix qAt eAt k`. -/
def seqDistProb {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (hq : ∀ k : ℕ, 0 < qAt k)
    (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
    (x : HeadSpace P H S) :
    (k : ℕ) → FinProb (ExtPrefix qAt eAt k)
  | 0 => pointProbExtPrefix qAt eAt
  | k + 1 =>
    extendExtPrefixProb
      (seqDistProb P H qAt eAt m S hq δ hδ x k)
      (fun y_pre =>
        distortProb
          (unifFinProb (StageMod qAt eAt k) (pow_pos (hq k) (eAt k)))
          (StageHit P H qAt eAt m S x k y_pre)
          (δ k) (hδ k).1 (hδ k).2)

/-- `S` has a repeated `P`-free mixed exterior cofactor on some live head fibre `x ∈ G_H`. -/
def HasRepeatedMixedCofactorOnLiveFibre {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row) : Prop :=
  ∃ x : HeadSpace P H S, liveHeadFibre P H S x ∧
    ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁.2 ≠ c₂.2 ∧
      ActiveOnHead P H S x c₁ ∧ ActiveOnHead P H S x c₂ ∧
      extPart P H c₁.2 = extPart P H c₂.2 ∧
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
        q₁ ∉ Set.range P ∧ q₂ ∉ Set.range P ∧ q₁ * q₂ ∣ extPart P H c₁.2

/-- Exact count `N_{q^e}(x)` of active pure-`(qAt j)^e`-cofactor rows on head fibre `x`. -/
def pureStageCount {n : ℕ} (P H : Fin n → ℕ) (qAt : ℕ → ℕ) (S : Finset Row)
    (x : HeadSpace P H S) (j e : ℕ) : ℕ :=
  (S.filter (fun c => ActiveOnHead P H S x c ∧ extPart P H c.2 = (qAt j) ^ e)).card

/-- Exact finite set of distinct mixed exterior cofactors `d' > 1` (`d' ∣ extMod qAt eAt j`)
    appearing in stage-`j` active rows of exact `(qAt j)`-valuation `e` on `(x, y_pre)`. -/
def mixedStageCofactors {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ)
    (S : Finset Row) (x : HeadSpace P H S) (j : ℕ)
    (y_pre : ExtPrefix qAt eAt j) (e : ℕ) : Finset ℕ :=
  (S.filter (fun c =>
      ActiveOnHead P H S x c ∧
      MatchesExtPrefix qAt eAt c y_pre ∧
      ((qAt j) ^ e ∣ extPart P H c.2) ∧
      1 < extPart P H c.2 / (qAt j) ^ e ∧
      (extPart P H c.2 / (qAt j) ^ e) ∣ extMod qAt eAt j)).image
    (fun c => extPart P H c.2 / (qAt j) ^ e)

/-- Per-stage exterior distortion cylinder cap `min 1 (γ_i / (qAt i)^a)` (`1` at `a = 0`). -/
def stageCap (qAt : ℕ → ℕ) (δ : ℕ → ℚ) (i a : ℕ) : ℚ :=
  if a = 0 then 1 else min 1 ((1 / (1 - δ i)) / ((qAt i : ℚ) ^ a))

/-- Single-prime aligned factor `1 + T_i(u_i) = ∑_{a=0}^{e_i} 1_{b_i(u_i + 1) ≤ r_i(a)}`. -/
def alignedFactor (G_i : UnitGrid) (e_i : ℕ) (r_i : ℕ → ℚ) (u_i : Fin G_i.m) : ℚ :=
  ∑ a : Fin (e_i + 1), indQ (G_i.b u_i.succ ≤ r_i a.val)

/-- Independent aligned exterior product `Y_j(u) = ∏_{i : Fin j} (1 + T_i(u_i))`. -/
def alignedExtProd (qAt eAt : ℕ → ℕ) (δ : ℕ → ℚ) (j : ℕ)
    (G_j : Fin j → UnitGrid) (u : ∀ i : Fin j, Fin (G_j i).m) : ℚ :=
  ∏ i : Fin j, alignedFactor (G_j i) (eAt i.val) (stageCap qAt δ i.val) (u i)

/-- Independent aligned head product `X_H(v) = ∏_{i : Fin n} (1 + T_i^H(v_i))`. -/
def alignedHeadProd {n : ℕ} (P H : Fin n → ℕ)
    (G_H : Fin n → UnitGrid) (v : ∀ i : Fin n, Fin (G_H i).m) : ℚ :=
  ∏ i : Fin n, alignedFactor (G_H i) (H i) (headCapAt P i) (v i)

/-- Concrete decoupled Hough–BBMST Master Covering RHS directly on `S : Finset Row`.
    Depends ONLY on head-mixed rows, pure `q^e` counts `pureStageCount`, and the
    independent exterior product `Y_j(u)` — never references `G_sh(S)` or repeated mixed cofactors. -/
def CoupledMasterRHS {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ)
    (S : Finset Row) (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty)
    (δ : ℕ → ℚ) (G : ∀ j : Fin m, Fin j.val → UnitGrid) : ℚ :=
  (crtFibreMeasure P H S hne).prob (hitHeadMixed P H S)
    + ∑ j : Fin m,
        let q := qAt j.val
        let γ := 1 / (1 - δ j.val)
        let K := ((q : ℚ) - 1) * δ j.val
        ∑ e ∈ Finset.Icc 1 (eAt j.val),
          (γ / (q : ℚ) ^ e) *
            ∑ u : (∀ i : Fin j.val, Fin (G j i).m),
              gridProdWeight (G j) u *
                ∑ x ∈ Finset.univ.filter (liveHeadFibre P H S),
                  (crtFibreMeasure P H S hne).pmf x *
                    hinge ((pureStageCount P H qAt S x j.val e : ℚ)
                      + alignedExtProd qAt eAt δ j.val (G j) u - (K + 1))

/-- Head tuple `P` is distortion-closed on `S` if some valid stage decomposition,
    distortion schedule `δ ∈ [0, 1)`, and cap-covering `UnitGrid`s achieve
    `CoupledMasterRHS < 1` (purely an upper bound on the concrete head-mixed + pure-cofactor
    + independent-`Y` rational sum). -/
def HeadDistortionClosed {n : ℕ} (P : Fin n → ℕ) (S : Finset Row) : Prop :=
  ∃ (H : Fin n → ℕ) (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty)
    (m : ℕ) (qAt eAt : ℕ → ℕ) (δ : ℕ → ℚ)
    (G : ∀ j : Fin m, Fin j.val → UnitGrid),
    ValidStageDecomp P H qAt eAt m S ∧
    (∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1) ∧
    (∀ (j : Fin m) (i : Fin j.val) (a : Fin (eAt i.val + 1)),
      (G j i).covers (stageCap qAt δ i.val a.val)) ∧
    CoupledMasterRHS P H qAt eAt m S hne δ G < 1

-- ============================================================================
-- 4. Canonical `{3, 5} ∪ T` Head Tuples & Explicit V4 + V6 Closure Bundle
-- ============================================================================

/-- Sorted canonical list of head primes `{3, 5} ∪ T`. -/
def headList35 (T : Finset ℕ) : List ℕ :=
  (insert 3 (insert 5 T)).sort (· ≤ ·)

/-- Canonical head prime tuple `Fin |{3, 5} ∪ T| → ℕ` for `{3, 5} ∪ T`. -/
def headTuple35 (T : Finset ℕ) : Fin (headList35 T).length → ℕ :=
  fun i => (headList35 T).get i

/-- The exact 15 explicit prime pairs `(p₁, p₂)` closed `< 1` by V4 (14 pairs) and
    V6 Theorem XIII (`(11, 17)`). -/
def v4v6ExplicitPairs : Finset (ℕ × ℕ) :=
  {(7, 11), (7, 13), (7, 17), (7, 19), (7, 23),
   (11, 17), (11, 19), (11, 23), (11, 29), (11, 31),
   (13, 17), (13, 19), (13, 23),
   (17, 19), (17, 23)}

/-- Reciprocal-sum tail closure predicate for `{3, 5} ∪ base ∪ T` (`T ⊆ 𝒫_{≥ pMin}`,
    `∑_{p ∈ T} 1 / (p - 2) ≤ budget`). -/
def RecipTailClosed (S : Finset Row) (base : Finset ℕ) (pMin : ℕ) (budget : ℚ) : Prop :=
  ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ pMin ≤ p) →
    (∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 2)) ≤ budget →
    HeadDistortionClosed (headTuple35 (base ∪ T)) S

/-- Complete explicit V4 + V6 head-closure certificate bundle on `S`:
    15 explicit 4-prime heads (14 V4 + `{3, 5, 11, 17}` V6) + 7 V4 reciprocal-sum tails. -/
def V4V6HeadClosures (S : Finset Row) : Prop :=
  (∀ ab ∈ v4v6ExplicitPairs, HeadDistortionClosed (headTuple35 {ab.1, ab.2}) S) ∧
  RecipTailClosed S {7} 29 (21 / 500) ∧
  RecipTailClosed S {11} 37 (29 / 1000) ∧
  RecipTailClosed S {13} 29 (19 / 500) ∧
  RecipTailClosed S {17} 29 (19 / 500) ∧
  RecipTailClosed S {19} 23 (6 / 125) ∧
  RecipTailClosed S {23} 29 (19 / 500) ∧
  RecipTailClosed S ∅ 29 (2 / 25)

-- ============================================================================
-- 5. Mod-9 Polytope, Parametric `{3, 5, p₁} ∪ T` Transversal, & `V4_LB` 81-Endpoint Box
-- ============================================================================

def max5 (f : Fin 5 → ℚ) : ℚ :=
  max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))

def brOf (i : Fin 5) : Fin 2 :=
  if i.val < 3 then 0 else 1

/-- Continuous Case-2 mod-9 5-cell survival weights (`s_i ≤ 1/9`, `∑ (1/9 - s_i) ≤ 1/18`). -/
def Mod9CellWeights (s : Fin 5 → ℚ) : Prop :=
  (∀ i : Fin 5, s i ≤ 1 / 9) ∧ (∑ i : Fin 5, (1 / 9 - s i)) ≤ 1 / 18

def mod9M3 (s : Fin 5 → ℚ) : ℚ := ∑ i : Fin 5, s i
def mod9SR (s : Fin 5 → ℚ) : ℚ := s 0 + s 1 + s 2
def mod9SB (s : Fin 5 → ℚ) : ℚ := s 3 + s 4
def mod9Q (s : Fin 5 → ℚ) (i : Fin 5) : ℚ := s i / mod9M3 s
def mod9A3 (s : Fin 5 → ℚ) : ℚ := (1 / 18) / mod9M3 s

def mod9M3Tot (s : Fin 5 → ℚ) : ℚ :=
  max (mod9Q s 0 + mod9Q s 1 + mod9Q s 2) (mod9Q s 3 + mod9Q s 4)
    + max5 (mod9Q s) + mod9A3 s

def ValidAlloc (B : ℚ) (v : Fin 2 → ℚ) (w : Fin 5 → ℚ) : Prop :=
  (∀ b : Fin 2, 0 ≤ v b) ∧ v 0 + v 1 ≤ B ∧ (∀ i : Fin 5, 0 ≤ w i) ∧ (∑ i : Fin 5, w i) ≤ B

def allocCell (v : Fin 2 → ℚ) (w : Fin 5 → ℚ) (i : Fin 5) : ℚ :=
  v (brOf i) + w i

/-- The 3 symmetry-class extreme vertices of `Mod9CellWeights` (`MOD9_CASE2_VERTS`):
    `0` = `v_none` (all `1/9`), `1` = `v_R` (cell `0` at `1/18`), `2` = `v_B` (cell `3` at `1/18`). -/
def mod9Vert3 (k : Fin 3) (i : Fin 5) : ℚ :=
  if k.val = 0 then (1 / 9 : ℚ)
  else if k.val = 1 then (if i.val = 0 then (1 / 18 : ℚ) else (1 / 9 : ℚ))
  else (if i.val = 3 then (1 / 18 : ℚ) else (1 / 9 : ℚ))

/-- Discrete branch corner placing all budget `B` on branch `b : Fin 2`. -/
def brCorner (B : ℚ) (b : Fin 2) : Fin 2 → ℚ :=
  fun b' => if b' = b then B else 0

/-- Discrete cell corner placing all budget `B` on cell `c : Fin 5`. -/
def cellCorner (B : ℚ) (c : Fin 5) : Fin 5 → ℚ :=
  fun i => if i = c then B else 0

/-- The 3 corners of the 2D simplex `{x ≥ 0, y ≥ 0, x + y ≤ S}`. -/
def simplexCorner3 (S : ℚ) (k : Fin 3) : ℚ × ℚ :=
  if k.val = 0 then (0, 0)
  else if k.val = 1 then (S, 0)
  else (0, S)

/-- Parametric Case-2 transversal head bound for `H = {3, 5, p₁} ∪ T`
    (`s_5 = 1/3`, `s_{p₁} = s₁`, transversal budget `σ`, extra non-3 envelope `rem_non3_T`). -/
def mod9TransvCase2_35p1 (s : Fin 5 → ℚ) (s₁ σ rem_non3_T : ℚ)
    (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ) : ℚ :=
  (∑ i : Fin 5, mod9Q s i *
      (1 - (1 - allocCell v₀ w₀ i) * (1 - allocCell v₁ w₁ i) * (1 - allocCell v₂ w₂ i)))
    + mod9A3 s * (1 / 3 + s₁ + σ)
    + (1 / 3 * s₁ + rem_non3_T) * (1 + mod9M3Tot s)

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

/-- Finite-depth (`B ≥ 1`) branch-shrunk single-prime atom on `p ≥ 5` with removal `v`. -/
def primeBranchAtom (p B : ℕ) (v : ℚ) (b : ℕ) : ℚ :=
  if b = 0 then 1 - headCap p / (p : ℚ) - v
  else if b < B then headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))
  else if b = B then headCap p / (p : ℚ) ^ B
  else 0

def prodBranchWeight12 (P : Fin 2 → ℕ) (B : ℕ) (v : Fin 2 → ℚ) (b : Fin 2 → ℕ) : ℚ :=
  ∏ j : Fin 2, primeBranchAtom (P j) B (v j) (b j)

/-- High (`b ≥ 1`) atoms on `p = 5` (`c_5 = 4/3`). -/
def prime5HighAtom (B : ℕ) (b : ℕ) : ℚ :=
  if 1 ≤ b ∧ b < B then (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1))
  else if b = B ∧ 1 ≤ B then (4 / 3 : ℚ) / (5 : ℚ) ^ B
  else 0

/-- Branch-only (`w_0 = 0`) 3-zone linear combination `Z_3(v_{5,R}, v_{5,B})` for `V4_LB`. -/
def v4LBZone3 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t v5R v5B : ℚ) : ℚ :=
  let phiR := cellPhiFin s (mod9SR s) A m t
  let phiB := cellPhiFin s (mod9SB s) A m t
  let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
  let lA := min (1 - v5R) (1 - v5B)
  let lC := max 0 (v5B - v5R)
  let lE := max 0 (v5R - v5B)
  (lA - 4 / 15) * (wRB * pairRB + wRo * phiR + wBo * phiB)
    + lC * ((wRB + wRo) * phiR)
    + lE * ((wRB + wBo) * phiB)

/-- Branch-only (`w_0 = 0`) total surviving box mass `M_br(s, v)`. -/
def v4LBMbr (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  (mod9SR s / mod9M3 s) * (1 - v5R) * (1 - vR12 0) * (1 - vR12 1)
    + (mod9SB s / mod9M3 s) * (1 - v5B) * (1 - vB12 0) * (1 - vB12 1)

/-- Branch-only (`w_0 = 0`) finite-depth hinge expectation `E_{br}[(X - t)_+]`. -/
def v4LBExp (P : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ) : ℚ :=
  let vMax : Fin 2 → ℚ := fun j => max (vR12 j) (vB12 j)
  let supp : Finset (Fin 2 → ℕ) :=
    Fintype.piFinset (fun _ : Fin 2 => Finset.range (B + 1))
  ∑ b12 ∈ supp,
    let m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
    let wR := prodBranchWeight12 P B vR12 b12
    let wB := prodBranchWeight12 P B vB12 b12
    let wRB := prodBranchWeight12 P B vMax b12
    let wRo := wR - wRB
    let wBo := wB - wRB
    v4LBZone3 s A wRB wRo wBo m12 t v5R v5B
      + ∑ b5 ∈ Finset.Icc 1 B,
          prime5HighAtom B b5 *
            (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
              + wRo * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
              + wBo * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)

/-- Unsplit 4-prime Case-2 `L_H` atom for `V4_LB` (`{11, 19}` & `{13, 17}`):
    full `1/3` weight on ANY single cell `y5 ∈ Fin 5` (matching `CLAIM_V4.txt` `V4_LB`). -/
def v4LBLHAtom (P : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) (y5 y1 y2 : Fin 5) : ℚ :=
  let s0 : ℚ := 1 / 3
  let s1 : ℚ := headBudget (P 0)
  let s2 : ℚ := headBudget (P 1)
  let q := mod9Q s
  let a3 := mod9A3 s
  let p01 := s0 * s1
  let p02 := s0 * s2
  let p12 := s1 * s2
  let trip := s0 * s1 * s2
  let cov0 (i : Fin 5) : ℚ :=
    (if i.val < 3 then v5R else v5B) + (if i = y5 then s0 else 0)
  let cov1 (i : Fin 5) : ℚ :=
    (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then s1 else 0)
  let cov2 (i : Fin 5) : ℚ :=
    (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then s2 else 0)
  let v12 := ∑ i : Fin 5, q i * (1 - (1 - cov0 i) * (1 - cov1 i) * (1 - cov2 i))
  let discOf (ps : ℚ) (covL : Fin 5 → ℚ) : ℚ :=
    ps * ((∑ i : Fin 5, q i * (1 - covL i))
          + max (q 0 * (1 - covL 0) + q 1 * (1 - covL 1) + q 2 * (1 - covL 2))
                (q 3 * (1 - covL 3) + q 4 * (1 - covL 4))
          + max5 (fun i => q i * (1 - covL i)))
  let base :=
    a3 * (s0 + s1 + s2) + a3 * (p01 + p02 + p12) + trip * (1 + mod9M3Tot s)
  v12 + discOf p01 cov2 + discOf p02 cov1 + discOf p12 cov0 + base

/-- Unsplit `V4_LB` Case-2 `L_H` maximum over all `(y5, y1, y2) ∈ Fin 5 × Fin 5 × Fin 5`. -/
def v4LBLHUnsplit (P : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  let cfgs : Finset (Fin 5 × Fin 5 × Fin 5) := Finset.univ
  cfgs.sup' Finset.univ_nonempty (fun cfg =>
    v4LBLHAtom P s v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)

/-- Full rescaled coupled `V4_LB` objective (`L_H + (1 - L_H) J_hi + ∑ c_k E_br - M_br J_hi`). -/
def v4LBFullObjRescaled (P : Fin 2 → ℕ) (A B : ℕ) {ι : Type} [Fintype ι]
    (c t : ι → ℚ) (J_hi : ℚ)
    (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  let LH := v4LBLHUnsplit P s v5R v5B vR12 vB12
  LH + (1 - LH) * J_hi
    + (∑ k : ι, c k * v4LBExp P A B s v5R v5B vR12 vB12 (t k))
    - v4LBMbr s v5R v5B vR12 vB12 * J_hi

-- ============================================================================
-- 6. The Seven End-to-End Covering-to-Edge Bridge Propositions
-- ============================================================================

/-- Clause 1: Automatic `PrimeSurv` nonemptiness & density `(p - 2)/(p - 1)`, exact CRT
    cylinder caps `≤ headCap (P i) / (P i)^e`, per-prime total budgets (`1/(p-2)`, `4/15`,
    `1/15`), concrete Case-2 `Mod9CellWeights` extraction from `S`, and canonical stage
    decomposition existence. -/
def HeadSurvivorAndCanonDecompProp : Prop :=
  (∀ (S : Finset Row), DistinctOddModuliGtOne S →
    ∀ (p h : ℕ), p.Prime → Odd p →
      (p - 2) * p ^ h + 1 ≤ (p - 1) * (PrimeSurv p h S).card ∧
      (PrimeSurv p h S).Nonempty ∧
      ((p : ℚ) - 2) / ((p : ℚ) - 1) < ((PrimeSurv p h S).card : ℚ) / ((p : ℚ) ^ h))
  ∧ (∀ {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row)
        (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty),
      ValidHeadPrimes P →
      DistinctOddModuliGtOne S →
      ∀ (i : Fin n) (e : ℕ) (_he : e ≤ H i) (r : ℤ),
        (crtFibreMeasure P H S hne).prob
          (fun x => (((P i) ^ e : ℕ) : ℤ) ∣ ((x i).1.val : ℤ) - r)
          ≤ headCapAt P i e)
  ∧ (∀ (S : Finset Row), DistinctOddModuliGtOne S →
      ∀ (p h : ℕ), p.Prime → 5 ≤ p →
        ∀ (hne : (PrimeSurv p h S).Nonempty) (a : ℕ → ℤ),
          (∑ e ∈ Finset.Icc 1 h,
            (primeSurvProb p h S hne).prob
              (fun u => ((p ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e))
            ≤ headBudget p)
  ∧ (∀ (S : Finset Row), DistinctOddModuliGtOne S →
      ∀ (h : ℕ), 1 ≤ h →
        ∀ (hne : (PrimeSurv 5 h S).Nonempty) (a : ℕ → ℤ),
          (primeSurvProb 5 h S hne).prob (fun u => (5 : ℤ) ∣ (u.1.val : ℤ) - a 1) ≤ 4 / 15 ∧
          (∑ e ∈ Finset.Icc 2 h,
            (primeSurvProb 5 h S hne).prob
              (fun u => ((5 ^ e : ℕ) : ℤ) ∣ (u.1.val : ℤ) - a e)) ≤ 1 / 15)
  ∧ (∀ (S : Finset Row), DistinctOddModuliGtOne S →
      ∀ (h : ℕ), 2 ≤ h →
        ∀ (r : Fin 5 → Fin 9), Function.Injective r →
          (∀ c ∈ S, (c.2 = 3 ∨ c.2 = 9) → ∀ i : Fin 5, ¬ InClass c ((r i).val : ℤ)) →
          Mod9CellWeights (fun i =>
            (((PrimeSurv 3 h S).filter (fun u => u.val % 9 = (r i).val)).card : ℚ)
              / ((3 : ℚ) ^ h)))
  ∧ (∀ {n : ℕ} (P : Fin n → ℕ) (S : Finset Row),
      ValidHeadPrimes P →
      DistinctOddModuliGtOne S →
      ∃ (H : Fin n → ℕ) (m : ℕ) (qAt eAt : ℕ → ℕ),
        ValidStageDecomp P H qAt eAt m S ∧
        (3 ∈ Set.range P → 5 ∈ Set.range P → ∀ j : Fin m, 7 ≤ qAt j.val))

/-- Clause 2: Exact multiplicative exterior cylinder cap under `seqDistProb = P_x` and the
    unconditional Global Master Covering Inequality directly from `CoversAllInt S`. -/
def SeqDistMeasureAndMasterCoveringProp : Prop :=
  ∀ {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty)
    (hvd : ValidStageDecomp P H qAt eAt m S)
    (δ : ℕ → ℚ) (hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1),
    CoversAllInt S →
    DistinctOddModuliGtOne S →
    (∀ (x : HeadSpace P H S) (k : ℕ) (_hk : k ≤ m) (d : ℕ) (_hd0 : 0 < d)
        (_hdd : d ∣ extMod qAt eAt k) (a : ℤ),
      (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x k).prob (ExtMatchesDiv qAt eAt d a)
        ≤ ∏ i : Fin k, stageCap qAt δ i.val (d.factorization (qAt i.val)))
    ∧ (1 ≤ (crtFibreMeasure P H S hne).prob (hitHeadMixed P H S)
        + ∑ x ∈ Finset.univ.filter (liveHeadFibre P H S),
            (crtFibreMeasure P H S hne).pmf x *
              ∑ j : Fin m,
                (seqDistProb P H qAt eAt m S hvd.2.1 δ hδ x j.val).exp
                  (fun y_pre =>
                    hinge (stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre - δ j.val)
                      / (1 - δ j.val)))

/-- Clause 3: Under `¬ HasRepeatedMixedCofactorOnLiveFibre`, exact pure + unit-multiplicity
    mixed stage-`j` density bound, `e`-Jensen + convex-order decoupling `1 ≤ CoupledMasterRHS`,
    and pure head-excess domination on `G_H` by `alignedHeadProd`. -/
def NoRepeatDecoupledMasterProp : Prop :=
  ∀ {n : ℕ} (P H : Fin n → ℕ) (qAt eAt : ℕ → ℕ) (m : ℕ) (S : Finset Row)
    (hne : ∀ i : Fin n, (PrimeSurv (P i) (H i) S).Nonempty)
    (hvd : ValidStageDecomp P H qAt eAt m S)
    (δ : ℕ → ℚ) (_hδ : ∀ k : ℕ, 0 ≤ δ k ∧ δ k < 1)
    (G : ∀ j : Fin m, Fin j.val → UnitGrid),
    CoversAllInt S →
    DistinctOddModuliGtOne S →
    (∀ (j : Fin m) (i : Fin j.val) (a : Fin (eAt i.val + 1)),
      (G j i).covers (stageCap qAt δ i.val a.val)) →
    ((¬ HasRepeatedMixedCofactorOnLiveFibre P H S →
      (∀ (x : HeadSpace P H S), liveHeadFibre P H S x →
        ∀ (j : Fin m) (y_pre : ExtPrefix qAt eAt j.val),
          stageCovFrac P H qAt eAt m S hvd.2.1 x j.val y_pre
            ≤ ∑ e ∈ Finset.Icc 1 (eAt j.val),
                ((pureStageCount P H qAt S x j.val e : ℚ)
                  + ((mixedStageCofactors P H qAt eAt S x j.val y_pre e).card : ℚ))
                / ((qAt j.val : ℚ) ^ e))
      ∧ 1 ≤ CoupledMasterRHS P H qAt eAt m S hne δ G))
    ∧ (∀ (G_H : Fin n → UnitGrid),
        (∀ (i : Fin n) (a : Fin (H i + 1)), (G_H i).covers (headCapAt P i a.val)) →
        ∀ (j : Fin m) (e : ℕ), e ∈ Finset.Icc 1 (eAt j.val) → ∀ t : ℚ,
          ∑ x ∈ Finset.univ.filter (liveHeadFibre P H S),
            (crtFibreMeasure P H S hne).pmf x *
              hinge ((pureStageCount P H qAt S x j.val e : ℚ) - t)
            ≤ ∑ v : (∀ i : Fin n, Fin (G_H i).m),
                gridProdWeight G_H v * hinge (alignedHeadProd P H G_H v - t))

/-- Clause 4: Concrete `GshEdges` finiteness equivalence, the explicitly linked chain
    `HasRepeatedMixedCofactorOnLiveFibre → IsExactRepeatedHFreeCofactor → SharedModPrimeEdge`,
    and direct forcing of a concrete avoiding edge from `CoversAllInt S ∧ HeadDistortionClosed P S`. -/
def ConcreteGshEquivAndEdgeForcingProp : Prop :=
  (∀ (S : Finset Row) (A : Finset ℕ),
    (∀ c ∈ S, 1 < c.2) →
    (∀ e ∈ GshEdges S, e.card = 2 ∧ ∀ q ∈ e, q.Prime ∧ 7 ≤ q) ∧
    (IsVertexCoverOfGsh S A ↔ ∀ e ∈ GshEdges S, ∃ q ∈ e, q ∈ A))
  ∧ (∀ {n : ℕ} (P : Fin n → ℕ) (S : Finset Row) (d : ℕ),
      ValidHeadPrimes P →
      3 ∈ Set.range P → 5 ∈ Set.range P →
      DistinctOddModuliGtOne S →
      IsExactRepeatedHFreeCofactor (Finset.univ.image P) S d →
      ∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ∉ Set.range P ∧ q₂ ∉ Set.range P)
  ∧ (∀ {n : ℕ} (P H : Fin n → ℕ) (S : Finset Row),
      ValidHeadPrimes P →
      3 ∈ Set.range P → 5 ∈ Set.range P →
      DistinctOddModuliGtOne S →
      (∀ c ∈ S, ∀ i : Fin n, c.2.factorization (P i) ≤ H i) →
      HasRepeatedMixedCofactorOnLiveFibre P H S →
      ∃ d : ℕ, IsExactRepeatedHFreeCofactor (Finset.univ.image P) S d)
  ∧ (∀ {n : ℕ} (P : Fin n → ℕ) (S : Finset Row),
      ValidHeadPrimes P →
      3 ∈ Set.range P → 5 ∈ Set.range P →
      CoversAllInt S →
      DistinctOddModuliGtOne S →
      HeadDistortionClosed P S →
      (∃ d : ℕ, IsExactRepeatedHFreeCofactor (Finset.univ.image P) S d) ∧
      (∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧ q₁ ∉ Set.range P ∧ q₂ ∉ Set.range P))

/-- Clause 5: End-to-End Unique `{11, 13}` Concrete Vertex-Cover Closure directly on
    `S : Finset Row` with `CoversAllInt S ∧ DistinctOddModuliGtOne S` and `V4V6HeadClosures S`
    (plus the `43/500` reciprocal-sum lower bound and `{11, 13}` → `τ ≥ 3` upgrade). -/
def EndToEndUnique1113ClosureProp : Prop :=
  ∀ (S : Finset Row),
    CoversAllInt S →
    DistinctOddModuliGtOne S →
    V4V6HeadClosures S →
    (∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime → 7 ≤ p₁ → 7 ≤ p₂ →
        ({p₁, p₂} : Finset ℕ) ≠ {11, 13} →
        (∃ q₁ q₂ : ℕ, SharedModPrimeEdge S q₁ q₂ ∧
            q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₂ ≠ p₁ ∧ q₂ ≠ p₂) ∧
        (∃ e ∈ GshEdges S, ∀ q ∈ e, q ≠ p₁ ∧ q ≠ p₂))
    ∧ (∀ A : Finset ℕ, IsVertexCoverOfGsh S A →
        2 ≤ A.card ∧
        (A.card = 2 → A = {11, 13}) ∧
        (¬ (({11, 13} : Finset ℕ) ⊆ A) → 3 ≤ A.card))
    ∧ (RecipTailClosed S ∅ 11 (43 / 500) →
        ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ 7 ≤ p) → IsVertexCoverOfGsh S A →
          (43 : ℚ) / 500 < ∑ p ∈ A, (1 : ℚ) / ((p : ℚ) - 2))
    ∧ (HeadDistortionClosed (headTuple35 {11, 13}) S →
        ∀ A : Finset ℕ, IsVertexCoverOfGsh S A → 3 ≤ A.card)

/-- Clause 6: Parametric `{3, 5, p₁} ∪ T` transversal head-bound reduction closing all 5 V4
    transversal bases `p₁ ∈ {11, 13, 17, 19, 23}` (and every `p₁ ≥ 7`), `{5, p₁} ∪ T`
    exponential product envelope, `mod9M3Tot s ≤ 1`, multi-factor independent product `≤_icx`
    closure, and exact finite-`T` Compound-Poisson superposition identity. -/
def ParametricTransversal35p1Prop : Prop :=
  (∀ {ι : Type} [Fintype ι] (s₀ s₁ σ : ℝ) (x : ι → ℝ),
    0 ≤ s₀ → 0 ≤ s₁ → (∀ j, 0 ≤ x j) → (∑ j : ι, x j) ≤ σ →
    (1 + s₀) * (1 + s₁) * (∏ j : ι, (1 + x j)) - 1 - (s₀ + s₁ + ∑ j : ι, x j)
      ≤ s₀ * s₁ + ((1 + s₀) * (1 + s₁) * (Real.exp σ - 1) - σ))
  ∧ (∀ s : Fin 5 → ℚ, Mod9CellWeights s → mod9M3Tot s ≤ 1)
  ∧ (∀ (s₁ σ rem_non3_T K_bd : ℚ),
      0 ≤ s₁ → s₁ ≤ 1 / 2 → 0 ≤ σ → σ ≤ 1 / 2 → 0 ≤ rem_non3_T →
      (∀ (vk : Fin 3) (b0 b1 b2 : Fin 2) (c0 c1 c2 : Fin 5),
        mod9TransvCase2_35p1 (mod9Vert3 vk) s₁ σ rem_non3_T
          (brCorner (1 / 3) b0) (brCorner s₁ b1) (brCorner σ b2)
          (cellCorner (1 / 3) c0) (cellCorner s₁ c1) (cellCorner σ c2) ≤ K_bd) →
      ∀ (s : Fin 5 → ℚ) (v₀ v₁ v₂ : Fin 2 → ℚ) (w₀ w₁ w₂ : Fin 5 → ℚ),
        Mod9CellWeights s →
        ValidAlloc (1 / 3) v₀ w₀ → ValidAlloc s₁ v₁ w₁ → ValidAlloc σ v₂ w₂ →
        mod9TransvCase2_35p1 s s₁ σ rem_non3_T v₀ v₁ v₂ w₀ w₁ w₂ ≤ K_bd)
  ∧ (∀ (k : ℕ) (α β : Fin k → Type) [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
        (μ : ∀ i, FinProb (α i)) (ν : ∀ i, FinProb (β i))
        (X : ∀ i, α i → ℚ) (Y : ∀ i, β i → ℚ),
      (∀ i a, 0 ≤ X i a) → (∀ i b, 0 ≤ Y i b) →
      (∀ i, IcxLe (μ i) (X i) (ν i) (Y i)) →
      IcxLe (finProbPi μ) (fun a => ∏ i : Fin k, X i (a i))
            (finProbPi ν) (fun b => ∏ i : Fin k, Y i (b i)))
  ∧ (∀ {α : Type} [Fintype α] (μ_J : FinProb α) (J : α → ℚ) (f : ℚ → ℝ)
        (k : ℕ) (lam : Fin k → ℝ) (r : ℕ),
      (∀ i : Fin k, 0 ≤ lam i) →
      ∑ c ∈ (Finset.univ : Finset (Fin k → Fin (r + 1))).filter
              (fun c => (∑ i : Fin k, (c i).val) = r),
        (∏ i : Fin k, cpWt (lam i) (c i).val) *
          (finProbPi (fun i : Fin k => finProbPi (fun _ : Fin (c i).val => μ_J))).expR
            (fun a => f (∏ i : Fin k, ∏ s : Fin (c i).val, J (a i s)))
        = cpWt (∑ i : Fin k, lam i) r * iidProdExpR μ_J J r f)

/-- Clause 7: Exact `(1 - J_hi)` rescaling identity (`B8`) and full global 81-endpoint
    summed-objective `V4_LB` unsplit reduction (`B5`, covering `{11, 19}` & `{13, 17}`
    and every `P 0 ≥ 11, P 1 ≥ 13`, `0 ≤ J_hi < 1`). -/
def V4LiveBoxAndRescalingProp : Prop :=
  (∀ {ι : Type} [Fintype ι] (L_v M_br J_hi : ℚ) (c E : ι → ℚ),
    J_hi ≠ 1 →
    L_v + (1 - L_v) * J_hi + (∑ k : ι, c k * E k) - M_br * J_hi
      = (1 - J_hi) * (L_v + (∑ k : ι, (c k / (1 - J_hi)) * E k)
          - M_br * (J_hi / (1 - J_hi))) + J_hi)
  ∧ (∀ (P : Fin 2 → ℕ) (A B : ℕ) {ι : Type} [Fintype ι]
        (c t : ι → ℚ) (J_hi K_bd : ℚ),
      3 ≤ A → 1 ≤ B → 11 ≤ P 0 → 13 ≤ P 1 →
      (∀ k, 0 ≤ c k) → 0 ≤ J_hi → J_hi < 1 →
      (∀ (vk : Fin 3) (k5 k1 k2 : Fin 3),
        let p5 := simplexCorner3 (1 / 3) k5
        let p1 := simplexCorner3 (headBudget (P 0)) k1
        let p2 := simplexCorner3 (headBudget (P 1)) k2
        v4LBFullObjRescaled P A B c t J_hi (mod9Vert3 vk) p5.1 p5.2
          (fun j => if j = 0 then p1.1 else p2.1)
          (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) →
      ∀ (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ),
        Mod9CellWeights s →
        0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
        (∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P j)) →
        v4LBFullObjRescaled P A B c t J_hi s v5R v5B vR12 vB12 ≤ K_bd)

/-- Master specification of Flight 8 (`F20261205EndToEndCovering`). -/
def EndToEndCoveringBridgeProp : Prop :=
  HeadSurvivorAndCanonDecompProp ∧
  SeqDistMeasureAndMasterCoveringProp ∧
  NoRepeatDecoupledMasterProp ∧
  ConcreteGshEquivAndEdgeForcingProp ∧
  EndToEndUnique1113ClosureProp ∧
  ParametricTransversal35p1Prop ∧
  V4LiveBoxAndRescalingProp

-- ============================================================================
-- 7. Compiled Local Non-Vacuity & Sanity Fixtures
--    (Note: exhibiting a single `S` satisfying BOTH `CoversAllInt S` and
--    `DistinctOddModuliGtOne S` would refute Erdős Problem #7 itself; therefore
--    separate witnesses for `CoversAllInt`, `DistinctOddModuliGtOne ∧ SharedModPrimeEdge`,
--    and `DistinctOddModuliGtOne ∧ HeadDistortionClosed` are the sharpest possible
--    non-vacuity fixtures.)
-- ============================================================================

/-- Erdős's classic 5-class covering proves `CoversAllInt` is non-vacuous. -/
theorem fixture_erdos_covers_all_int :
    CoversAllInt {(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)} := by
  intro x
  have hmod : x % 12 = 0 ∨ x % 12 = 1 ∨ x % 12 = 2 ∨ x % 12 = 3 ∨
      x % 12 = 4 ∨ x % 12 = 5 ∨ x % 12 = 6 ∨ x % 12 = 7 ∨
      x % 12 = 8 ∨ x % 12 = 9 ∨ x % 12 = 10 ∨ x % 12 = 11 := by omega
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

/-- Concrete 2-row odd distinct family witnessing `DistinctOddModuliGtOne`,
    `SharedModPrimeEdge`, and `IsExactRepeatedHFreeCofactor`. -/
theorem fixture_distinct_odd_and_gsh_edge :
    let S₀ : Finset Row := {(0, 273), (0, 1001)}
    DistinctOddModuliGtOne S₀ ∧
    SharedModPrimeEdge S₀ 7 13 ∧
    IsExactRepeatedHFreeCofactor {3, 5, 11} S₀ 91 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> refine ⟨by decide, ?_⟩
    · exact ⟨136, by norm_num⟩
    · exact ⟨500, by norm_num⟩
  · intro c₁ hc₁ c₂ hc₂ hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim
  · exact ⟨by norm_num, by norm_num, by decide, by decide, by decide,
      (0, 273), by simp, (0, 1001), by simp, by decide, by decide⟩
  · refine ⟨by decide, ?_, ⟨7, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩,
      (0, 273), by simp, (0, 1001), by simp, by decide,
      ⟨3, by norm_num, ?_⟩, ⟨11, by norm_num, ?_⟩⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    · intro p hp hdvd
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd
      simp [hp3]
    · intro p hp hdvd
      have hp11 : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd
      simp [hp11]

/-- Explicit non-vacuity of `HeadDistortionClosed`: on `S_toy = {(0, 3), (0, 5), (1, 15), (0, 7)}`
    with `P = ![3, 5]`, `H = ![1, 1]`, `qAt 0 = 7`, `eAt 0 = 1`, `δ 0 = 1/12`, `CoupledMasterRHS < 1`. -/
def fixtureToyS : Finset Row := {(0, 3), (0, 5), (1, 15), (0, 7)}
def fixtureToyP : Fin 2 → ℕ := ![3, 5]
def fixtureToyH : Fin 2 → ℕ := ![1, 1]
def fixtureToyQ : ℕ → ℕ := fun k => if k = 0 then 7 else 1
def fixtureToyE : ℕ → ℕ := fun _ => 1
def fixtureToyDelta : ℕ → ℚ := fun k => if k = 0 then 1 / 12 else 0
def fixtureToyGrid : ∀ j : Fin 1, Fin j.val → UnitGrid
  | ⟨0, _⟩ => fun i => Fin.elim0 i

theorem fixture_head_distortion_closed_nonvacuous :
    DistinctOddModuliGtOne fixtureToyS ∧
    HeadDistortionClosed fixtureToyP fixtureToyS := by
  have hS : DistinctOddModuliGtOne fixtureToyS := by
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
      · exact ⟨7, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    · intro c₁ hc₁ c₂ hc₂ hne
      simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  refine ⟨hS, ?_⟩
  have hne : ∀ i : Fin 2, (PrimeSurv (fixtureToyP i) (fixtureToyH i) fixtureToyS).Nonempty := by
    intro i
    fin_cases i
    · refine ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro c hc hdvd
      simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [fixtureToyP, fixtureToyH, InClass] at hdvd ⊢
    · refine ⟨⟨1, by decide⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro c hc hdvd
      simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [fixtureToyP, fixtureToyH, InClass] at hdvd ⊢
  refine ⟨fixtureToyH, hne, 1, fixtureToyQ, fixtureToyE, fixtureToyDelta, fixtureToyGrid,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨by norm_num [fixtureToyP], ⟨1, by norm_num [fixtureToyP]⟩⟩
      · exact ⟨by norm_num [fixtureToyP], ⟨2, by norm_num [fixtureToyP]⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [fixtureToyP] at hij ⊢
    · intro k
      unfold fixtureToyQ
      split_ifs <;> decide
    · intro j
      fin_cases j
      refine ⟨by norm_num [fixtureToyQ], ⟨3, by norm_num [fixtureToyQ]⟩, by decide, ?_⟩
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [fixtureToyP, fixtureToyQ] at hi
    · intro i j hij
      fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
    · intro c hc
      have hprod : headMod fixtureToyP fixtureToyH * extMod fixtureToyQ fixtureToyE 1 = 105 := by
        simp [headMod, extMod, StageMod, fixtureToyP, fixtureToyH, fixtureToyQ, fixtureToyE,
          Fin.prod_univ_two]
      rw [hprod]
      simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide
  · intro k
    unfold fixtureToyDelta
    split_ifs <;> norm_num
  · intro j i; fin_cases j; exact Fin.elim0 i
  · unfold CoupledMasterRHS
    have hcard0 : (PrimeSurv (fixtureToyP 0) (fixtureToyH 0) fixtureToyS).card = 2 := by
      change (PrimeSurv 3 1 fixtureToyS).card = 2
      decide
    have hcard1 : (PrimeSurv (fixtureToyP 1) (fixtureToyH 1) fixtureToyS).card = 4 := by
      change (PrimeSurv 5 1 fixtureToyS).card = 4
      decide
    have hpmf : ∀ x : HeadSpace fixtureToyP fixtureToyH fixtureToyS,
        (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x = 1 / 8 := by
      intro x
      simp [crtFibreMeasure, Fin.prod_univ_two, hcard0, hcard1]
      norm_num
    have hhead : (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).prob
        (hitHeadMixed fixtureToyP fixtureToyH fixtureToyS) ≤ 1 / 2 := by
      unfold FinProb.prob
      have hsub : Finset.univ.filter (hitHeadMixed fixtureToyP fixtureToyH fixtureToyS) ⊆
          Finset.univ.filter (fun x : HeadSpace fixtureToyP fixtureToyH fixtureToyS =>
            (x 0).1.val = 1) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨c, hcS, hdvd, hnp, hact⟩
        simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hcS
        have hc15 : c = (1, 15) := by
          rcases hcS with rfl | rfl | rfl | rfl
          · exact (hnp 0 (by simp [fixtureToyP, fixtureToyH])).elim
          · exact (hnp 1 (by simp [fixtureToyP, fixtureToyH])).elim
          · rfl
          · exfalso
            have hm : headMod fixtureToyP fixtureToyH = 15 := by
              simp [headMod, fixtureToyP, fixtureToyH, Fin.prod_univ_two]
            rw [hm] at hdvd
            exact absurd hdvd (by decide)
        subst hc15
        have h0 := hact 0
        have hf0 : (15 : ℕ).factorization 3 = 1 := by
          have : (15 : ℕ) = 3 * 5 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num),
            Finsupp.add_apply, Nat.Prime.factorization_self (by norm_num),
            Nat.factorization_eq_zero_of_not_dvd (by decide)]
        simp only [fixtureToyP, Matrix.cons_val_zero, hf0, pow_one] at h0
        have hlt : (x 0).1.val < 3 := (x 0).1.isLt
        omega
      calc ∑ x ∈ Finset.univ.filter (hitHeadMixed fixtureToyP fixtureToyH fixtureToyS),
              (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x
          ≤ ∑ x ∈ Finset.univ.filter (fun x : HeadSpace fixtureToyP fixtureToyH fixtureToyS =>
              (x 0).1.val = 1),
              (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun x _ _ => (crtFibreMeasure _ _ _ _).nonneg x)
        _ = (Finset.univ.filter (fun x : HeadSpace fixtureToyP fixtureToyH fixtureToyS =>
              (x 0).1.val = 1)).card * (1 / 8 : ℚ) := by
            simp [hpmf]
        _ ≤ 4 * (1 / 8 : ℚ) := by
            have hinj : Function.Injective
                (fun x : {x : HeadSpace fixtureToyP fixtureToyH fixtureToyS // (x 0).1.val = 1} =>
                  x.1 1) := by
              intro a b hab
              apply Subtype.ext
              funext i
              fin_cases i
              · apply Subtype.ext; apply Fin.ext; exact a.2.trans b.2.symm
              · exact hab
            have hle := Fintype.card_le_of_injective _ hinj
            rw [Fintype.card_subtype, Fintype.card_coe, hcard1] at hle
            have hleQ : ((Finset.univ.filter (fun x : HeadSpace fixtureToyP fixtureToyH fixtureToyS =>
                (x 0).1.val = 1)).card : ℚ) ≤ 4 := by exact_mod_cast hle
            linarith
        _ = 1 / 2 := by norm_num
    have hpure : ∀ x : HeadSpace fixtureToyP fixtureToyH fixtureToyS,
        pureStageCount fixtureToyP fixtureToyH fixtureToyQ fixtureToyS x 0 1 ≤ 1 := by
      intro x
      unfold pureStageCount
      have hsub : fixtureToyS.filter (fun c =>
          ActiveOnHead fixtureToyP fixtureToyH fixtureToyS x c ∧
          extPart fixtureToyP fixtureToyH c.2 = fixtureToyQ 0 ^ 1) ⊆ {(0, 7)} := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcS, _, hcExt⟩
        have hm : headMod fixtureToyP fixtureToyH = 15 := by
          simp [headMod, fixtureToyP, fixtureToyH, Fin.prod_univ_two]
        simp only [fixtureToyS, Finset.mem_insert, Finset.mem_singleton] at hcS
        rcases hcS with rfl | rfl | rfl | rfl
        · exfalso; simp [extPart, headPart, hm, fixtureToyQ] at hcExt
        · exfalso; simp [extPart, headPart, hm, fixtureToyQ] at hcExt
        · exfalso; simp [extPart, headPart, hm, fixtureToyQ] at hcExt
        · simp
      exact (Finset.card_le_card hsub).trans (by simp)
    have hstage :
        (∑ j : Fin 1,
          let q := fixtureToyQ j.val
          let γ := 1 / (1 - fixtureToyDelta j.val)
          let K := ((q : ℚ) - 1) * fixtureToyDelta j.val
          ∑ e ∈ Finset.Icc 1 (fixtureToyE j.val),
            (γ / (q : ℚ) ^ e) *
              ∑ u : (∀ i : Fin j.val, Fin (fixtureToyGrid j i).m),
                gridProdWeight (fixtureToyGrid j) u *
                  ∑ x ∈ Finset.univ.filter (liveHeadFibre fixtureToyP fixtureToyH fixtureToyS),
                    (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x *
                      hinge ((pureStageCount fixtureToyP fixtureToyH fixtureToyQ fixtureToyS x j.val e : ℚ)
                        + alignedExtProd fixtureToyQ fixtureToyE fixtureToyDelta j.val (fixtureToyGrid j) u
                        - (K + 1))) ≤ 6 / 77 := by
      simp only [Fin.sum_univ_one, Fin.val_zero, fixtureToyQ, fixtureToyE, fixtureToyDelta,
        ↓reduceIte, Finset.Icc_self, Finset.sum_singleton, pow_one]
      let u0 : (∀ i : Fin 0, Fin (fixtureToyGrid 0 i).m) := fun i => Fin.elim0 i
      have huniv0 : ∀ f : (∀ i : Fin 0, Fin (fixtureToyGrid 0 i).m) → ℚ,
          (∑ u : (∀ i : Fin 0, Fin (fixtureToyGrid 0 i).m), f u) = f u0 := by
        intro f
        have huniq : (Finset.univ : Finset (∀ i : Fin 0, Fin (fixtureToyGrid 0 i).m)) = {u0} := by
          ext u
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim u u0
        rw [huniq, Finset.sum_singleton]
      rw [huniv0]
      simp only [gridProdWeight, alignedExtProd, Finset.univ_eq_empty, Finset.prod_empty,
        one_mul, Nat.cast_ofNat]
      have hinner :
          ∑ x ∈ Finset.univ.filter (liveHeadFibre fixtureToyP fixtureToyH fixtureToyS),
            (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x *
              hinge ((pureStageCount fixtureToyP fixtureToyH fixtureToyQ fixtureToyS x 0 1 : ℚ)
                + 1 - (((7 : ℚ) - 1) * (1 / 12) + 1)) ≤ 1 / 2 := by
        calc ∑ x ∈ Finset.univ.filter (liveHeadFibre fixtureToyP fixtureToyH fixtureToyS),
                (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x *
                  hinge ((pureStageCount fixtureToyP fixtureToyH fixtureToyQ fixtureToyS x 0 1 : ℚ)
                    + 1 - (((7 : ℚ) - 1) * (1 / 12) + 1))
            ≤ ∑ x ∈ Finset.univ.filter (liveHeadFibre fixtureToyP fixtureToyH fixtureToyS),
                (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).pmf x * (1 / 2 : ℚ) := by
              refine Finset.sum_le_sum ?_
              intro x _
              refine mul_le_mul_of_nonneg_left ?_ ((crtFibreMeasure _ _ _ _).nonneg x)
              have hp1 : (pureStageCount fixtureToyP fixtureToyH fixtureToyQ fixtureToyS x 0 1 : ℚ) ≤ 1 := by
                exact_mod_cast hpure x
              unfold hinge
              exact max_le (by norm_num) (by linarith)
          _ = (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne).prob
                (liveHeadFibre fixtureToyP fixtureToyH fixtureToyS) * (1 / 2 : ℚ) := by
              rw [← Finset.sum_mul]; rfl
          _ ≤ 1 * (1 / 2 : ℚ) := by
              have hle1 := prob_le_one_aux (crtFibreMeasure fixtureToyP fixtureToyH fixtureToyS hne)
                (liveHeadFibre fixtureToyP fixtureToyH fixtureToyS)
              linarith
          _ = 1 / 2 := by norm_num
      have hfac : (1 / (1 - (1 / 12 : ℚ))) / (7 : ℚ) = 12 / 77 := by norm_num
      rw [hfac]
      linarith
    linarith

/-- Sanity check on `v4v6ExplicitPairs`: exactly 15 pairs and `(11, 13)` is excluded. -/
theorem fixture_v4v6_explicit_pairs_sanity :
    v4v6ExplicitPairs.card = 15 ∧ (11, 13) ∉ v4v6ExplicitPairs := by
  decide

end E7
