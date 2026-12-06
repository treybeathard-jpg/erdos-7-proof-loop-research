import Mathlib.Tactic

open scoped BigOperators

namespace E7

/-!
# Flight 9 (`F20261205CoveringToCell45AndSecant7`): Concrete Covering-to-`45`-LiveBox Bridge (`B3`) & Theorem XIV Secant Stage-7 Reduction

Self-contained formalization (`import Mathlib.Tactic` only; zero cross-flight imports)
targeting the concrete `B3` covering-to-live-box bridge and Theorem XIV Secant Stage-7 reduction
for exception-free `τ(G_sh(S)) ≥ 3`:

1. **Part A (`B3` — Direct Extraction & Head/Live-Box Bounds on Concrete `S : Finset (ℤ × ℕ)`):**
   Starting directly from ANY concrete finite family `S : Finset (ℤ × ℕ)` satisfying
   `DistinctOddModuliGtOne S` and primes `p₁ ≥ 11, p₂ ≥ 13, p₁ ≠ p₂` (covering `{11, 13}`,
   `{11, 17}`, `{13, 17}`, `{11, 19}`):
   - Performs the exhaustive **Case 0** (`3 ∉ S`, `c_3 = 6/5`, `L_c0`), **Case 1** (`3 ∈ S` with
     `9 ∉ S` or redundant `9`, `c_3 = 18/11`, `L_c1`), and **Case 2** (effective `3, 9 ∈ S`,
     exact 5-cell mod-9 partition `rCell : Fin 5 → Fin 9` with `Mod9CellWeights s`) split directly
     on `S`, together with the exhaustive **Subcase A / Subcase B** split on modulus `45 = 9·5`.
   - Proves directly on `crtFibreMeasure P H S` that:
     * Case 0: `prob (hitHeadMixed P H S) ≤ case0HeadBound p₁ p₂` (`223/495` at `{11, 13}`) and
       `c_3 = 6/5` cylinder caps + unshrunk head-excess dominance;
     * Case 1: `prob (hitHeadMixed P H S) ≤ case1HeadBound p₁ p₂` (`637/1089` at `{11, 13}`) and
       `c_3 = 18/11` cylinder caps + unshrunk head-excess dominance;
     * Case 2: `prob (hitHeadMixed P H S) ≤ v4LBLHUnsplit ...` (unsplit `V4_LB`),
       `prob (hitHeadMixed P H S) ≤ cell45LHSubA ...` (Subcase A) or `≤ cell45LHSubB ...`
       (Subcase B), AND `liveHeadFibre P H S ⊆ G45` with exact mass
       `prob G45 = cell45TotalMass s v5R v5B w0 vR12 vB12` (`M_br0 ≥ 1 - L_H(S)`) and exact
       5-zone finite-depth `cell45Exp` & first-moment `cell45ExactE1` dominance on `crtFibreMeasure`.
2. **Part B (Theorem XIV Secant Branch-Coherence at Stage `p = 7` & 299-Endpoint Reduction):**
   - **Lemma XIV.1:** Direct concrete dominance on `S` (`DistinctOddModuliGtOne S`) for every
     exterior prime `q ∉ {3, 5, p₁, p₂}` (specifically `q = 7`): branch-exclusivity of every
     `a ≥ 1` modulus, `g_R - g_{Rcut}` split on `G_R^{(45)}`, uniform truncation tail
     `secantTailUnif`, pointwise 1-line secant convexity `(A_0 + Z - t)_+ ≤ (A_0 - t)_+ + s(u) Z`,
     exact `secantStage7` dominance for arbitrary finite `H`, and exact `e`-Jensen reduction
     over pure powers `7^e` (`e = 1 .. H_7`, `K_7 ≥ 0`, stage-7 `J_base = 0`).
   - **Lemma XIV.2:** Exact joint convexity of `secantStage7` in `(v5R, v5B, w0)` and in
     `(vR12 j, vB12 j)`, secant-slope monotonicity `0 ≤ s_1 ≤ s_2` yielding `M_3`-scaled convexity
     of `mod9M3 s * secantStage7` in `s`, and branch-preserving permutation invariance.
   - **Full 299-Endpoint (`216 SubB + 81 SubA + 1 Case1 + 1 Case0`) Global Reduction + Rescaling:**
     Exact `(1 - J_base)` rescaling identity including stage-7 secant weight `c_7 ≥ 0`, full
     216-endpoint Subcase-B & 81-endpoint Subcase-A reductions, and unified 299-endpoint closure
     directly on concrete `S : Finset Row`.

Honest Proof Loop Status & Explicit Two-Link Discharge of `V4V6HeadClosures S` / `HeadDistortionClosed`:
- Current status of `E7.covering_to_cell45_and_secant7` prior to proof & Hyper-V 9/9 seal:
  **`OPEN` / `CLAIMED`** (formal target specification under pre-proof audit).
- Discharging Flight 8's concrete `V4V6HeadClosures S` / `HeadDistortionClosed` hypotheses decomposes
  into **exactly two explicitly named links**, leaving ZERO unlabelled gap between Lean and Python:
  1. **Link 1 (`B3`: `S → model head bound`, proved inside Flight 9 `Clause 4d`):**
     Directly from any concrete `S : Finset Row` (`DistinctOddModuliGtOne S`) and any finite
     exterior stage family `ι` + stage `q = 7`, `coupledMasterSum4 p₁ p₂ H S hne ... ≤ K_bd`
     whenever `All299EndpointsLe ... K_bd` holds (`216 SubB + 81 SubA + 1 Case1 + 1 Case0`).
  2. **Link 2 (Exact Lean-to-Python Boundary Link — explicitly isolated outside Lean):**
     `CoupledMasterRHS(S) ≤ Python DP upper bound (grid-clamped finite-prime recursion + Rosser–Schoenfeld 1962 Theorem 2 (3.3)–(3.4) tail) < 1`,
     supplied by the `MEASURED` `cert_v7_tau3/` finite-model certificate (one-sided strict-blind
     two-family parity: 100% blind zero-tool OpenAI `gpt-6.2-astra` + Gemini primary, `31/31`
     exact bit-parity, `13/13` mutations caught; `H = {3, 5, 11, 13}`), the `MEASURED` V4/V6
     finite-model certificates, and Rosser–Schoenfeld (1962), p. 69, Theorem 2 (3.3)–(3.4)
     (DOI `10.1215/ijm/1255631807`, plus Corollary 1 (3.5) and Theorem 1 (3.2) for `x ≥ 2^22`).
- Combining Flight 9 (once sealed `LEAN`) with Flights 1–8 (`LEAN`) and Link 2 (`MEASURED`
  finite-model Python DP certificates + RS1962 analytic tail) targets
  **`PROVED (computer-assisted)`** for exception-free `τ(G_sh(S)) ≥ 3` (composite headline
  remains `CLAIMED` until sealed).
-/

-- ============================================================================
-- 1. Core Concrete Covering, Probability, Hinge, & Head-Fibre Primitives
-- ============================================================================

abbrev Row := ℤ × ℕ

def InClass (c : Row) (z : ℤ) : Prop :=
  (c.2 : ℤ) ∣ z - c.1

instance (c : Row) (z : ℤ) : Decidable (InClass c z) := by
  unfold InClass; infer_instance

/-- Finite family `S` has pairwise distinct odd moduli `> 1`. -/
def DistinctOddModuliGtOne (S : Finset Row) : Prop :=
  (∀ c ∈ S, 1 < c.2 ∧ Odd c.2) ∧
  (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → c₁.2 ≠ c₂.2)

/-- Finite probability mass function on a finite type `α`, over `ℚ`. -/
structure FinProb (α : Type*) [Fintype α] where
  pmf : α → ℚ
  nonneg : ∀ x, 0 ≤ pmf x
  sum_one : ∑ x : α, pmf x = 1

def FinProb.prob {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : ℚ :=
  ∑ x ∈ Finset.univ.filter P, μ.pmf x

def FinProb.exp {α : Type*} [Fintype α] (μ : FinProb α) (f : α → ℚ) : ℚ :=
  ∑ x : α, μ.pmf x * f x

def finProbPi {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i : Fin k, FinProb (α i)) : FinProb (∀ i : Fin k, α i) where
  pmf x := ∏ i : Fin k, (μ i).pmf (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (μ i).nonneg (x i))
  sum_one := by
    rw [← Fintype.prod_sum (fun i a => (μ i).pmf a)]
    exact Finset.prod_eq_one (fun i _ => (μ i).sum_one)

def hinge (z : ℚ) : ℚ := max 0 z

def indQ (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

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

/-- Canonical 4-prime head tuple `![3, 5, p₁, p₂]`. -/
def headTuple4 (p₁ p₂ : ℕ) : Fin 4 → ℕ := ![3, 5, p₁, p₂]

/-- Trailing pair `![p₁, p₂]` for the 4-prime head `{3, 5, p₁, p₂}`. -/
def tailPair (p₁ p₂ : ℕ) : Fin 2 → ℕ := ![p₁, p₂]

/-- Validity of `(p₁, p₂)` for the 4-prime head `{3, 5, p₁, p₂}` (`p₁ ≥ 11, p₂ ≥ 13, p₁ ≠ p₂`). -/
def ValidTailPair (p₁ p₂ : ℕ) : Prop :=
  p₁.Prime ∧ p₂.Prime ∧ 11 ≤ p₁ ∧ 13 ≤ p₂ ∧ p₁ ≠ p₂

/-- Head modulus `M_H = ∏_{i : Fin 4} (P i)^(H i)`. -/
def headMod4 (P H : Fin 4 → ℕ) : ℕ :=
  ∏ i : Fin 4, (P i) ^ (H i)

/-- Head-smooth part `gcd(m, M_H)` and exterior cofactor `m / gcd(m, M_H)`. -/
def headPart4 (P H : Fin 4 → ℕ) (m : ℕ) : ℕ := Nat.gcd m (headMod4 P H)
def extPart4 (P H : Fin 4 → ℕ) (m : ℕ) : ℕ := m / headPart4 P H m

/-- Head exponent vector `H` covers every `P i`-valuation appearing in `S` (with `H 0 ≥ 2, H j ≥ 1`). -/
def ValidHeadExponents4 (P H : Fin 4 → ℕ) (S : Finset Row) : Prop :=
  2 ≤ H 0 ∧ 1 ≤ H 1 ∧ 1 ≤ H 2 ∧ 1 ≤ H 3 ∧
  ∀ c ∈ S, ∀ i : Fin 4, c.2.factorization (P i) ≤ H i

/-- Product survivor space `B_H = ∏_{i : Fin 4} PrimeSurv (P i) (H i) S`. -/
abbrev HeadSpace4 (P H : Fin 4 → ℕ) (S : Finset Row) :=
  ∀ i : Fin 4, {u : Fin ((P i) ^ (H i)) // u ∈ PrimeSurv (P i) (H i) S}

/-- Exact product CRT head fibre measure `ν_H` on `HeadSpace4 P H S`. -/
def crtFibreMeasure4 (P H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (P i) (H i) S).Nonempty) :
    FinProb (HeadSpace4 P H S) :=
  finProbPi (fun i => primeSurvProb (P i) (H i) S (hne i))

/-- Row `c` is active on head fibre `x` iff every `P i`-primary factor of `c.2` matches `x i`. -/
def ActiveOnHead4 (P H : Fin 4 → ℕ) (S : Finset Row) (x : HeadSpace4 P H S) (c : Row) : Prop :=
  ∀ i : Fin 4, (((P i) ^ (c.2.factorization (P i)) : ℕ) : ℤ) ∣ ((x i).1.val : ℤ) - c.1

instance (P H : Fin 4 → ℕ) (S : Finset Row) (x : HeadSpace4 P H S) (c : Row) :
    Decidable (ActiveOnHead4 P H S x c) := by
  unfold ActiveOnHead4; infer_instance

/-- Head-mixed covering event `M_H(x)` on `HeadSpace4 P H S`. -/
def hitHeadMixed4 (P H : Fin 4 → ℕ) (S : Finset Row) (x : HeadSpace4 P H S) : Prop :=
  ∃ c ∈ S, c.2 ∣ headMod4 P H ∧ (∀ i : Fin 4, ¬ c.2 ∣ (P i) ^ (H i)) ∧ ActiveOnHead4 P H S x c

instance (P H : Fin 4 → ℕ) (S : Finset Row) : DecidablePred (hitHeadMixed4 P H S) := by
  intro x; unfold hitHeadMixed4; infer_instance

/-- Live head fibre event `G_H(x) := ¬ hitHeadMixed4 P H S x`. -/
def liveHeadFibre4 (P H : Fin 4 → ℕ) (S : Finset Row) (x : HeadSpace4 P H S) : Prop :=
  ¬ hitHeadMixed4 P H S x

instance (P H : Fin 4 → ℕ) (S : Finset Row) : DecidablePred (liveHeadFibre4 P H S) := by
  intro x; unfold liveHeadFibre4; infer_instance

/-- Exact count `N_{q^e}(x)` of active pure-`q^e`-cofactor rows on head fibre `x`. -/
def pureStageCount4 (P H : Fin 4 → ℕ) (q : ℕ) (S : Finset Row)
    (x : HeadSpace4 P H S) (e : ℕ) : ℕ :=
  (S.filter (fun c => ActiveOnHead4 P H S x c ∧ extPart4 P H c.2 = q ^ e)).card

-- ============================================================================
-- 2. Head Budgets, Case 0 / Case 1 Bounds, & Mod-9 Case-2 Polytope
-- ============================================================================

def headBudget (p : ℕ) : ℚ := 1 / ((p : ℚ) - 2)
def headCap (p : ℕ) : ℚ := ((p : ℚ) - 1) / ((p : ℚ) - 2)

/-- Case 0 (`3 ∉ S`, `c_3 = 6/5`) exact union head bound `L_c0(p₁, p₂)` (`223/495` at `{11, 13}`). -/
def case0HeadBound (p₁ p₂ : ℕ) : ℚ :=
  let s0 : ℚ := 1 / 3
  let s1 : ℚ := headBudget p₁
  let s2 : ℚ := headBudget p₂
  (3 / 5 : ℚ) * (s0 + s1 + s2) + (8 / 5 : ℚ) * (s0 * s1 + s0 * s2 + s1 * s2 + s0 * s1 * s2)

/-- Case 1 (`3 ∈ S`, no effective `9`, `c_3 = 18/11`) exact union head bound `L_c1(p₁, p₂)` (`637/1089` at `{11, 13}`). -/
def case1HeadBound (p₁ p₂ : ℕ) : ℚ :=
  let s0 : ℚ := 1 / 3
  let s1 : ℚ := headBudget p₁
  let s2 : ℚ := headBudget p₂
  (9 / 11 : ℚ) * (s0 + s1 + s2) + (20 / 11 : ℚ) * (s0 * s1 + s0 * s2 + s1 * s2 + s0 * s1 * s2)

/-- Unshrunk single-prime atom on `p ≥ 3` with cylinder cap `cp` and finite depth `B ≥ 1`. -/
def primeUnshrunkAtom (p : ℕ) (cp : ℚ) (B : ℕ) (b : ℕ) : ℚ :=
  if b = 0 then 1 - cp / (p : ℚ)
  else if b < B then cp * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))
  else if b = B then cp / (p : ℚ) ^ B
  else 0

/-- Unshrunk 4-prime independent product hinge expectation for Case 0 (`c_3 = 6/5`) & Case 1 (`c_3 = 18/11`). -/
def unshrunkHeadExp (P_tail : Fin 2 → ℕ) (c3 : ℚ) (A B : ℕ) (t : ℚ) : ℚ :=
  ∑ a ∈ Finset.range (A + 1),
    ∑ b5 ∈ Finset.range (B + 1),
      ∑ b1 ∈ Finset.range (B + 1),
        ∑ b2 ∈ Finset.range (B + 1),
          primeUnshrunkAtom 3 c3 A a
            * primeUnshrunkAtom 5 (headCap 5) B b5
            * primeUnshrunkAtom (P_tail 0) (headCap (P_tail 0)) B b1
            * primeUnshrunkAtom (P_tail 1) (headCap (P_tail 1)) B b2
            * hinge ((((a + 1 : ℕ) : ℚ) * ((b5 + 1 : ℕ) : ℚ)
                * ((b1 + 1 : ℕ) : ℚ) * ((b2 + 1 : ℕ) : ℚ)) - t)

def max5 (f : Fin 5 → ℚ) : ℚ :=
  max (f 0) (max (f 1) (max (f 2) (max (f 3) (f 4))))

/-- Continuous Case-2 mod-9 5-cell survival weights (`s_i ≤ 1/9`, `∑ (1/9 - s_i) ≤ 1/18`). -/
def Mod9CellWeights (s : Fin 5 → ℚ) : Prop :=
  (∀ i : Fin 5, s i ≤ 1 / 9) ∧ (∑ i : Fin 5, (1 / 9 - s i)) ≤ 1 / 18

def mod9M3 (s : Fin 5 → ℚ) : ℚ := ∑ i : Fin 5, s i
def mod9SR (s : Fin 5 → ℚ) : ℚ := s 0 + s 1 + s 2
def mod9SRcut (s : Fin 5 → ℚ) : ℚ := s 1 + s 2
def mod9SB (s : Fin 5 → ℚ) : ℚ := s 3 + s 4
def mod9Q (s : Fin 5 → ℚ) (i : Fin 5) : ℚ := s i / mod9M3 s
def mod9QR (s : Fin 5 → ℚ) : ℚ := mod9SR s / mod9M3 s
def mod9QRcut (s : Fin 5 → ℚ) : ℚ := mod9SRcut s / mod9M3 s
def mod9QB (s : Fin 5 → ℚ) : ℚ := mod9SB s / mod9M3 s
def mod9A3 (s : Fin 5 → ℚ) : ℚ := (1 / 18) / mod9M3 s

def mod9M3Tot (s : Fin 5 → ℚ) : ℚ :=
  max (mod9QR s) (mod9QB s) + max5 (mod9Q s) + mod9A3 s

def sVert6 (k : Fin 6) (i : Fin 5) : ℚ :=
  if k.val = 0 then (1 / 9 : ℚ)
  else if i.val + 1 = k.val then (1 / 18 : ℚ)
  else (1 / 9 : ℚ)

def sVert4 (k : Fin 4) : Fin 5 → ℚ :=
  if k.val = 0 then sVert6 0
  else if k.val = 1 then sVert6 1
  else if k.val = 2 then sVert6 2
  else sVert6 4

def sVert3 (k : Fin 3) : Fin 5 → ℚ :=
  if k.val = 0 then sVert6 0
  else if k.val = 1 then sVert6 1
  else sVert6 4

def simplexCorner3 (S : ℚ) (k : Fin 3) : ℚ × ℚ :=
  if k.val = 0 then (0, 0)
  else if k.val = 1 then (S, 0)
  else (0, S)

-- ============================================================================
-- 3. Case-2 `45`-LiveBox Head Bounds (`SubA`, `SubB`, `V4_LB`), 5-Zone Excess,
--    and Concrete `45`-Live-Box Set `G45`
-- ============================================================================

def cellV12PlusDisc (p₁ p₂ : ℕ) (q : Fin 5 → ℚ) (cov : Fin 5 → Fin 3 → ℚ) : ℚ :=
  let s0 : ℚ := 1 / 3
  let s1 : ℚ := headBudget p₁
  let s2 : ℚ := headBudget p₂
  let discOf (l : Fin 3) : ℚ :=
    (∑ i : Fin 5, q i * (1 - cov i l))
      + max (q 0 * (1 - cov 0 l) + q 1 * (1 - cov 1 l) + q 2 * (1 - cov 2 l))
            (q 3 * (1 - cov 3 l) + q 4 * (1 - cov 4 l))
      + max5 (fun i => q i * (1 - cov i l))
  (∑ i : Fin 5, q i * (1 - (1 - cov i 0) * (1 - cov i 1) * (1 - cov i 2)))
    + (s0 * s1) * discOf 2
    + (s0 * s2) * discOf 1
    + (s1 * s2) * discOf 0

def cell45CovMatrix (P_tail : Fin 2 → ℕ) (v5R v5B w_main : ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (y5_main y5_hi y1 y2 : Fin 5) (i : Fin 5) (j : Fin 3) : ℚ :=
  if j = 0 then
    (if i.val < 3 then v5R else v5B)
      + (if i = y5_main then w_main else 0)
      + (if i = y5_hi then (1 / 15 : ℚ) else 0)
  else if j = 1 then
    (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P_tail 0) else 0)
  else
    (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P_tail 1) else 0)

def cell45LHBase (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ) : ℚ :=
  let s0 : ℚ := 1 / 3
  let s1 : ℚ := headBudget (P_tail 0)
  let s2 : ℚ := headBudget (P_tail 1)
  mod9A3 s * (s0 + s1 + s2)
    + mod9A3 s * (s0 * s1 + s0 * s2 + s1 * s2)
    + (s0 * s1 * s2) * (1 + mod9M3Tot s)

def cell45LHAtom (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ) (v5R v5B w_main : ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (y5_main y5_hi y1 y2 : Fin 5) : ℚ :=
  cellV12PlusDisc (P_tail 0) (P_tail 1) (mod9Q s)
    (cell45CovMatrix P_tail v5R v5B w_main vR12 vB12 y5_main y5_hi y1 y2)
    + cell45LHBase P_tail s

def cell45LHSubB (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ)
    (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  (Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5)).sup' Finset.univ_nonempty (fun cfg =>
    cell45LHAtom P_tail s v5R v5B w0 vR12 vB12 0 cfg.1 cfg.2.1 cfg.2.2)

def cell45LHSubA (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ) (v5R v5B : ℚ)
    (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  (Finset.univ : Finset (Bool × Fin 5 × Fin 5 × Fin 5)).sup' Finset.univ_nonempty (fun cfg =>
    cell45LHAtom P_tail s v5R v5B (4 / 15) vR12 vB12
      (if cfg.1 then 3 else 4) cfg.2.1 cfg.2.2.1 cfg.2.2.2)

def v4LBLHCovMatrix (P_tail : Fin 2 → ℕ) (v5R v5B : ℚ)
    (vR12 vB12 : Fin 2 → ℚ) (y5 y1 y2 : Fin 5) (i : Fin 5) (j : Fin 3) : ℚ :=
  if j = 0 then
    (if i.val < 3 then v5R else v5B) + (if i = y5 then (1 / 3 : ℚ) else 0)
  else if j = 1 then
    (if i.val < 3 then vR12 0 else vB12 0) + (if i = y1 then headBudget (P_tail 0) else 0)
  else
    (if i.val < 3 then vR12 1 else vB12 1) + (if i = y2 then headBudget (P_tail 1) else 0)

def v4LBLHUnsplit (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ) (v5R v5B : ℚ)
    (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  (Finset.univ : Finset (Fin 5 × Fin 5 × Fin 5)).sup' Finset.univ_nonempty (fun cfg =>
    cellV12PlusDisc (P_tail 0) (P_tail 1) (mod9Q s)
      (v4LBLHCovMatrix P_tail v5R v5B vR12 vB12 cfg.1 cfg.2.1 cfg.2.2)
    + cell45LHBase P_tail s)

def tRcut (v5R w0 : ℚ) : ℚ := 1 - v5R - w0
def tRtop (v5R : ℚ) : ℚ := 1 - v5R
def tBtop (v5B : ℚ) : ℚ := 1 - v5B

def zoneLenA (v5R v5B w0 : ℚ) : ℚ := min (tRcut v5R w0) (tBtop v5B)
def zoneLenB (v5R v5B w0 : ℚ) : ℚ := max 0 (min (tRtop v5R) (tBtop v5B) - tRcut v5R w0)
def zoneLenC (v5R v5B w0 : ℚ) : ℚ := max 0 (tRcut v5R w0 - tBtop v5B)
def zoneLenD (v5R v5B w0 : ℚ) : ℚ := max 0 (tRtop v5R - max (tBtop v5B) (tRcut v5R w0))
def zoneLenE (v5R v5B : ℚ) : ℚ := max 0 (tBtop v5B - tRtop v5R)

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

def cellPairFin (s : Fin 5 → ℚ) (s_a s_b : ℚ) (A : ℕ) (m t : ℚ) : ℚ :=
  cellPhiFin s (max s_a s_b) A m t + (min s_a s_b / mod9M3 s) * hinge (m - t)

def cellPhi1 (s : Fin 5 → ℚ) (s_br : ℚ) : ℚ :=
  2 * (s_br / mod9M3 s) + max5 s / mod9M3 s + 1 / (18 * mod9M3 s)

def cellPair1 (s : Fin 5 → ℚ) (s_a s_b : ℚ) : ℚ :=
  cellPhi1 s (max s_a s_b) + min s_a s_b / mod9M3 s

def primeBranchAtom (p B : ℕ) (v : ℚ) (b : ℕ) : ℚ :=
  if b = 0 then 1 - headCap p / (p : ℚ) - v
  else if b < B then headCap p * (1 / (p : ℚ) ^ b - 1 / (p : ℚ) ^ (b + 1))
  else if b = B then headCap p / (p : ℚ) ^ B
  else 0

def prodBranchWeight12 (P_tail : Fin 2 → ℕ) (B : ℕ) (v : Fin 2 → ℚ) (b : Fin 2 → ℕ) : ℚ :=
  ∏ j : Fin 2, primeBranchAtom (P_tail j) B (v j) (b j)

def prime5HighAtom (B : ℕ) (b : ℕ) : ℚ :=
  if 1 ≤ b ∧ b < B then (4 / 3 : ℚ) * (1 / (5 : ℚ) ^ b - 1 / (5 : ℚ) ^ (b + 1))
  else if b = B ∧ 1 ≤ B then (4 / 3 : ℚ) / (5 : ℚ) ^ B
  else 0

def cell45Zone5 (s : Fin 5 → ℚ) (A : ℕ) (wRB wRo wBo m t v5R v5B w0 : ℚ) : ℚ :=
  let phiR := cellPhiFin s (mod9SR s) A m t
  let phiRc := cellPhiFin s (mod9SRcut s) A m t
  let phiB := cellPhiFin s (mod9SB s) A m t
  let pairRB := cellPairFin s (mod9SR s) (mod9SB s) A m t
  let pairRcB := cellPairFin s (mod9SRcut s) (mod9SB s) A m t
  zoneLenA v5R v5B w0 * (wRB * pairRB + wRo * phiR + wBo * phiB)
    + zoneLenB v5R v5B w0 * (wRB * pairRcB + wRo * phiRc + wBo * phiB)
    + zoneLenC v5R v5B w0 * ((wRB + wRo) * phiR)
    + zoneLenD v5R v5B w0 * ((wRB + wRo) * phiRc)
    + zoneLenE v5R v5B * ((wRB + wBo) * phiB)

def cell45Term (P_tail : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (b12 : Fin 2 → ℕ) (t : ℚ) : ℚ :=
  let wR := prodBranchWeight12 P_tail B vR12 b12
  let wB := prodBranchWeight12 P_tail B vB12 b12
  let wRB := prodBranchWeight12 P_tail B (fun j => max (vR12 j) (vB12 j)) b12
  let wRo := wR - wRB
  let wBo := wB - wRB
  let m12 : ℚ := ((b12 0 + 1 : ℕ) : ℚ) * ((b12 1 + 1 : ℕ) : ℚ)
  let cA1 := wRB * cellPairFin s (mod9SR s) (mod9SB s) A m12 t
             + wRo * cellPhiFin s (mod9SR s) A m12 t
             + wBo * cellPhiFin s (mod9SB s) A m12 t
  (cell45Zone5 s A wRB wRo wBo m12 t v5R v5B w0 - (4 / 15 : ℚ) * cA1)
    + ∑ b5 ∈ Finset.Icc 1 B,
        prime5HighAtom B b5 *
          (wRB * cellPairFin s (mod9SR s) (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + wRo * cellPhiFin s (mod9SR s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t
           + wBo * cellPhiFin s (mod9SB s) A (m12 * ((b5 + 1 : ℕ) : ℚ)) t)

def cell45Exp (P_tail : Fin 2 → ℕ) (A B : ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ) : ℚ :=
  ∑ b12 ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (B + 1)),
    cell45Term P_tail A B s v5R v5B w0 vR12 vB12 b12 t

def cell45TotalMass (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  (mod9QR s * (1 - v5R) - (s 0 / mod9M3 s) * w0) * (1 - vR12 0) * (1 - vR12 1)
    + mod9QB s * (1 - v5B) * (1 - vB12 0) * (1 - vB12 1)

def cell45ExactE1 (P_tail : Fin 2 → ℕ) (s : Fin 5 → ℚ)
    (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  let eR := (headCap (P_tail 0) - vR12 0) * (headCap (P_tail 1) - vR12 1)
  let eB := (headCap (P_tail 0) - vB12 0) * (headCap (P_tail 1) - vB12 1)
  let eRB := (headCap (P_tail 0) - max (vR12 0) (vB12 0)) * (headCap (P_tail 1) - max (vR12 1) (vB12 1))
  let eRo := eR - eRB
  let eBo := eB - eRB
  (zoneLenA v5R v5B w0 + 1 / 3) *
      (eRB * cellPair1 s (mod9SR s) (mod9SB s) + eRo * cellPhi1 s (mod9SR s) + eBo * cellPhi1 s (mod9SB s))
    + zoneLenB v5R v5B w0 *
      (eRB * cellPair1 s (mod9SRcut s) (mod9SB s) + eRo * cellPhi1 s (mod9SRcut s) + eBo * cellPhi1 s (mod9SB s))
    + zoneLenC v5R v5B w0 * eR * cellPhi1 s (mod9SR s)
    + zoneLenD v5R v5B w0 * eR * cellPhi1 s (mod9SRcut s)
    + zoneLenE v5R v5B * eB * cellPhi1 s (mod9SB s)

/-- Concrete `a = 1` branch-removal event on prime coordinate `p` for mod-3 branch residue `rBr`:
    `u` is covered by some row `c ∈ S` of modulus `3 * p^b` (`1 ≤ b ≤ h`) matching `rBr` mod `3`. -/
def branchRemovalEvent (p h : ℕ) (S : Finset Row) (rBr : ℕ)
    (u : {v : Fin (p ^ h) // v ∈ PrimeSurv p h S}) : Prop :=
  ∃ c ∈ S, c.2 ∣ 3 * p ^ h ∧ 3 ∣ c.2 ∧ p ∣ c.2 ∧
    (3 : ℤ) ∣ (rBr : ℤ) - c.1 ∧
    (((p ^ (c.2.factorization p)) : ℕ) : ℤ) ∣ (u.1.val : ℤ) - c.1

instance (p h : ℕ) (S : Finset Row) (rBr : ℕ)
    (u : {v : Fin (p ^ h) // v ∈ PrimeSurv p h S}) :
    Decidable (branchRemovalEvent p h S rBr u) := by
  unfold branchRemovalEvent; infer_instance

/-- Concrete modulus-45 removal event on coordinate `5` for cell residue `r0 : Fin 9`:
    `u` is covered by a row `c ∈ S` with `c.2 = 45` hitting cell `r0` mod `9`. -/
def cell45RemovalEvent (h5 : ℕ) (S : Finset Row) (r0 : Fin 9)
    (u : {v : Fin (5 ^ h5) // v ∈ PrimeSurv 5 h5 S}) : Prop :=
  ∃ c ∈ S, c.2 = 45 ∧ (9 : ℤ) ∣ (r0.val : ℤ) - c.1 ∧ (5 : ℤ) ∣ (u.1.val : ℤ) - c.1

instance (h5 : ℕ) (S : Finset Row) (r0 : Fin 9)
    (u : {v : Fin (5 ^ h5) // v ∈ PrimeSurv 5 h5 S}) :
    Decidable (cell45RemovalEvent h5 S r0 u) := by
  unfold cell45RemovalEvent; infer_instance

/-- Concrete `45`-live-box event `G_H^{(45)}` on `HeadSpace4 (headTuple4 p₁ p₂) H S` built directly
    from the rows of `S` via `branchRemovalEvent` and `cell45RemovalEvent`. -/
def concreteG45 (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (S : Finset Row)
    (rCell : Fin 5 → Fin 9) (rR rB : ℕ)
    (x : HeadSpace4 (headTuple4 p₁ p₂) H S) : Prop :=
  (((x 0).1.val % 9 = (rCell 0).val ∨ (x 0).1.val % 9 = (rCell 1).val ∨ (x 0).1.val % 9 = (rCell 2).val)
      ∧ ¬ branchRemovalEvent 5 (H 1) S rR (x 1)
      ∧ ¬ branchRemovalEvent p₁ (H 2) S rR (x 2)
      ∧ ¬ branchRemovalEvent p₂ (H 3) S rR (x 3)
      ∧ ¬ ((x 0).1.val % 9 = (rCell 0).val ∧ cell45RemovalEvent (H 1) S (rCell 0) (x 1)))
  ∨ (((x 0).1.val % 9 = (rCell 3).val ∨ (x 0).1.val % 9 = (rCell 4).val)
      ∧ ¬ branchRemovalEvent 5 (H 1) S rB (x 1)
      ∧ ¬ branchRemovalEvent p₁ (H 2) S rB (x 2)
      ∧ ¬ branchRemovalEvent p₂ (H 3) S rB (x 3))

instance (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (S : Finset Row)
    (rCell : Fin 5 → Fin 9) (rR rB : ℕ)
    (x : HeadSpace4 (headTuple4 p₁ p₂) H S) :
    Decidable (concreteG45 p₁ p₂ H S rCell rR rB x) := by
  unfold concreteG45 branchRemovalEvent cell45RemovalEvent; infer_instance

/-- Bundled Case-2 concrete extraction certificate from `S : Finset Row`: every cell weight `s_i`
    and every removal probability `(v5R, v5B, w0, vR12, vB12)` is tied directly to the actual
    congruence rows of `S`. -/
structure ConcreteCase2Data (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty) where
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
  w0 : ℚ
  vR12 : Fin 2 → ℚ
  vB12 : Fin 2 → ℚ
  s_eq : ∀ i : Fin 5,
    s i = (((PrimeSurv 3 (H 0) S).filter (fun u => u.val % 9 = (rCell i).val)).card : ℚ) / ((3 : ℚ) ^ (H 0))
  v5R_eq : v5R = (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent 5 (H 1) S rR)
  v5B_eq : v5B = (primeSurvProb 5 (H 1) S (hne 1)).prob (branchRemovalEvent 5 (H 1) S rB)
  w0_eq : w0 = (primeSurvProb 5 (H 1) S (hne 1)).prob
    (fun u => cell45RemovalEvent (H 1) S (rCell 0) u ∧ ¬ branchRemovalEvent 5 (H 1) S rR u)
  vR12_0_eq : vR12 0 = (primeSurvProb p₁ (H 2) S (hne 2)).prob (branchRemovalEvent p₁ (H 2) S rR)
  vB12_0_eq : vB12 0 = (primeSurvProb p₁ (H 2) S (hne 2)).prob (branchRemovalEvent p₁ (H 2) S rB)
  vR12_1_eq : vR12 1 = (primeSurvProb p₂ (H 3) S (hne 3)).prob (branchRemovalEvent p₂ (H 3) S rR)
  vB12_1_eq : vB12 1 = (primeSurvProb p₂ (H 3) S (hne 3)).prob (branchRemovalEvent p₂ (H 3) S rB)
  s_valid : Mod9CellWeights s
  v5_valid : 0 ≤ v5R ∧ 0 ≤ v5B ∧ v5R + v5B ≤ 1 / 3
  w0_valid : 0 ≤ w0 ∧ w0 ≤ 4 / 15
  v12_valid : ∀ j : Fin 2, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (tailPair p₁ p₂ j)
  live_sub_G45 : ∀ x : HeadSpace4 (headTuple4 p₁ p₂) H S,
    liveHeadFibre4 (headTuple4 p₁ p₂) H S x →
    concreteG45 p₁ p₂ H S rCell rR rB x

/-- Concrete `45`-live-box event `D.G45` bundled with its `DecidablePred` instance. -/
def ConcreteCase2Data.G45 {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) :
    HeadSpace4 (headTuple4 p₁ p₂) H S → Prop :=
  concreteG45 p₁ p₂ H S D.rCell D.rR D.rB

instance {p₁ p₂ : ℕ} {H : Fin 4 → ℕ} {S : Finset Row}
    {hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty}
    (D : ConcreteCase2Data p₁ p₂ H S hne) : DecidablePred D.G45 := by
  unfold ConcreteCase2Data.G45; infer_instance

-- ============================================================================
-- 4. Theorem XIV Secant Branch-Coherence Stage-7 Primitives (Exact `CLAIM_V7_BLIND.txt`)
-- ============================================================================

/-- Exact uniform truncation tail `TAIL_UNIF_Q` for cutoffs `(A_M, B5_M, B1_M, B2_M)`
    (matching `CLAIM_V7_BLIND.txt` §2 Helper 2D bit-for-bit). -/
def secantTailUnif (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ) : ℚ :=
  let c5 := headCap 5
  let c1 := headCap (P_tail 0)
  let c2 := headCap (P_tail 1)
  (2 / (3 : ℚ) ^ A_M) * c5 * c1 * c2
    + (8 / 3 : ℚ) * (headBudget 5 / (5 : ℚ) ^ B5_M) * c1 * c2
    + (8 / 3 : ℚ) * (headBudget (P_tail 0) / ((P_tail 0 : ℚ) ^ B1_M)) * c5 * c2
    + (8 / 3 : ℚ) * (headBudget (P_tail 1) / ((P_tail 1 : ℚ) ^ B2_M)) * c5 * c1

/-- Exact 1D level weight on `[0, s_br / M_3]` for `p = 3` at cutoff `A_M ≥ 3` (`lv3 ∈ 1..A_M`). -/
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

/-- Exact 1D level weight on `[0, tlen]` for `p ≥ 5` at cutoff `B_M ≥ 1` (`lv ∈ 0..B_M`). -/
def primeLevelWt (p B_M : ℕ) (tlen : ℚ) (lv : ℕ) : ℚ :=
  if lv = 0 then tlen - headCap p / (p : ℚ)
  else if 1 ≤ lv ∧ lv < B_M then headCap p * (1 / (p : ℚ) ^ lv - 1 / (p : ℚ) ^ (lv + 1))
  else if lv = B_M then headCap p / (p : ℚ) ^ B_M
  else 0

/-- Base non-3 level product `A_0(lv5, lv1, lv2) = (1 + lv5)(1 + lv1)(1 + lv2)`. -/
def boxA0 (lv5 lv1 lv2 : ℕ) : ℚ :=
  ((1 + lv5 : ℕ) : ℚ) * ((1 + lv1 : ℕ) : ℚ) * ((1 + lv2 : ℕ) : ℚ)

/-- Exact secant slope `s(u) = ((A_0 + lv3 * A_0 - t)_+ - (A_0 - t)_+) / (lv3 * A_0)`. -/
def secSlope (A0 : ℚ) (lv3 : ℕ) (t : ℚ) : ℚ :=
  let M : ℚ := (lv3 : ℚ) * A0
  (hinge (A0 + M - t) - hinge (A0 - t)) / M

/-- Base integral `∫ (A_0 - t)_+ du` over a 4D product box `[0, q_br] × [0, t5] × [0, t1] × [0, t2]`. -/
def secantBaseBox (P_tail : Fin 2 → ℕ) (B5_M B1_M B2_M : ℕ)
    (q_br t5 t1 t2 t : ℚ) : ℚ :=
  q_br *
    (∑ lv5 ∈ Finset.range (B5_M + 1),
      ∑ lv1 ∈ Finset.range (B1_M + 1),
        ∑ lv2 ∈ Finset.range (B2_M + 1),
          primeLevelWt 5 B5_M t5 lv5
            * primeLevelWt (P_tail 0) B1_M t1 lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2
            * hinge (boxA0 lv5 lv1 lv2 - t))

/-- Base integral on the `w_0` Cell-0-cut slice `[0, q_Rcut] × (tRcut, tRtop] × [0, t1] × [0, t2]`. -/
def secantBaseRcutSlice (P_tail : Fin 2 → ℕ) (B1_M B2_M : ℕ)
    (q_rcut w0 t1 t2 t : ℚ) : ℚ :=
  q_rcut * w0 *
    (∑ lv1 ∈ Finset.range (B1_M + 1),
      ∑ lv2 ∈ Finset.range (B2_M + 1),
        primeLevelWt (P_tail 0) B1_M t1 lv1
          * primeLevelWt (P_tail 1) B2_M t2 lv2
          * hinge (boxA0 0 lv1 lv2 - t))

/-- 4D suffix-sum secant weight `S[a][b5][b1][b2]` on a 4D product box. -/
def secantWBox (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (s_br t5 t1 t2 t : ℚ) (a b5 b1 b2 : ℕ) : ℚ :=
  ∑ lv3 ∈ Finset.Icc a A_M,
    ∑ lv5 ∈ Finset.Icc b5 B5_M,
      ∑ lv1 ∈ Finset.Icc b1 B1_M,
        ∑ lv2 ∈ Finset.Icc b2 B2_M,
          mod3LevelWt s s_br A_M lv3
            * primeLevelWt 5 B5_M t5 lv5
            * primeLevelWt (P_tail 0) B1_M t1 lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2
            * secSlope (boxA0 lv5 lv1 lv2) lv3 t

/-- 4D suffix-sum secant weight on the `w_0` Cell-0-cut slice (`lv5 = 0` identically). -/
def secantWRcutSlice (P_tail : Fin 2 → ℕ) (A_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (w0 t1 t2 t : ℚ) (a b5 b1 b2 : ℕ) : ℚ :=
  if b5 = 0 then
    w0 * ∑ lv3 ∈ Finset.Icc a A_M,
      ∑ lv1 ∈ Finset.Icc b1 B1_M,
        ∑ lv2 ∈ Finset.Icc b2 B2_M,
          mod3LevelWt s (mod9SRcut s) A_M lv3
            * primeLevelWt (P_tail 0) B1_M t1 lv1
            * primeLevelWt (P_tail 1) B2_M t2 lv2
            * secSlope (boxA0 0 lv1 lv2) lv3 t
  else 0

/-- Total Branch-`R` secant weight `W_R(a, b5, b1, b2)` on `U_R^{(45)}`. -/
def secantWR (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (v5R w0 : ℚ) (vR12 : Fin 2 → ℚ) (t : ℚ) (a b5 b1 b2 : ℕ) : ℚ :=
  secantWBox P_tail A_M B5_M B1_M B2_M s (mod9SR s) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t a b5 b1 b2
    + secantWRcutSlice P_tail A_M B1_M B2_M s w0 (1 - vR12 0) (1 - vR12 1) t a b5 b1 b2

/-- Total Branch-`B` secant weight `W_B(a, b5, b1, b2)` on `U_B`. -/
def secantWB (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (v5B : ℚ) (vB12 : Fin 2 → ℚ) (t : ℚ) (a b5 b1 b2 : ℕ) : ℚ :=
  secantWBox P_tail A_M B5_M B1_M B2_M s (mod9SB s) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t a b5 b1 b2

/-- Complete exact rational Theorem XIV 3-Line Secant Branch-Coherence bound `Sec_45(s, v, w_0; t)`. -/
def secantStage7 (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ)
    (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (t : ℚ) : ℚ :=
  secantBaseBox P_tail B5_M B1_M B2_M (mod9QR s) (1 - v5R - w0) (1 - vR12 0) (1 - vR12 1) t
    + secantBaseRcutSlice P_tail B1_M B2_M (mod9QRcut s) w0 (1 - vR12 0) (1 - vR12 1) t
    + secantBaseBox P_tail B5_M B1_M B2_M (mod9QB s) (1 - v5B) (1 - vB12 0) (1 - vB12 1) t
    + secantTailUnif P_tail A_M B5_M B1_M B2_M
    + ∑ a ∈ Finset.Icc 1 A_M,
        ∑ b5 ∈ Finset.range (B5_M + 1),
          ∑ b1 ∈ Finset.range (B1_M + 1),
            ∑ b2 ∈ Finset.range (B2_M + 1),
              max (secantWR P_tail A_M B5_M B1_M B2_M s v5R w0 vR12 t a b5 b1 b2)
                  (secantWB P_tail A_M B5_M B1_M B2_M s v5B vB12 t a b5 b1 b2)

/-- Full rescaled Theorem XIV Subcase-B coupled objective (`L_H + (1 - L_H) J_base + c7 Sec_7 + ∑ c_k E_k - M_br J_base`). -/
def thm14FullObjSubBRescaled (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ)
    {ι : Type} [Fintype ι] (c7 K7 : ℚ) (c t : ι → ℚ) (J_base : ℚ)
    (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  let LH := cell45LHSubB P_tail s v5R v5B w0 vR12 vB12
  LH + (1 - LH) * J_base
    + c7 * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0 vR12 vB12 K7
    + (∑ k : ι, c k * cell45Exp P_tail A B s v5R v5B w0 vR12 vB12 (t k))
    - cell45TotalMass s v5R v5B w0 vR12 vB12 * J_base

/-- Full rescaled Theorem XIV Subcase-A coupled objective (`w_0 = 0`). -/
def thm14FullObjSubARescaled (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ)
    {ι : Type} [Fintype ι] (c7 K7 : ℚ) (c t : ι → ℚ) (J_base : ℚ)
    (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ) : ℚ :=
  let LH := cell45LHSubA P_tail s v5R v5B vR12 vB12
  LH + (1 - LH) * J_base
    + c7 * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B 0 vR12 vB12 K7
    + (∑ k : ι, c k * cell45Exp P_tail A B s v5R v5B 0 vR12 vB12 (t k))
    - cell45TotalMass s v5R v5B 0 vR12 vB12 * J_base

/-- Full rescaled unshrunk Case-0 / Case-1 objective (`M_br = 1`, `c_3 ∈ {6/5, 18/11}`). -/
def thm14UnshrunkObjRescaled (P_tail : Fin 2 → ℕ) (A B : ℕ)
    {ι : Type} [Fintype ι] (L_c c3 c7 K7 : ℚ) (c t : ι → ℚ) (J_base : ℚ) : ℚ :=
  L_c + (1 - L_c) * J_base
    + c7 * unshrunkHeadExp P_tail c3 A B K7
    + (∑ k : ι, c k * unshrunkHeadExp P_tail c3 A B (t k))
    - J_base

-- ============================================================================
-- 5. The Four Flight 9 Bridge & Theorem XIV Propositions
-- ============================================================================

/-- Clause 1 (`B3` — Exhaustive Case 0 / Case 1 / Case 2 + Subcase A / Subcase B Extraction
    and Concrete Head-Mixed Upper Bounds Directly on `S : Finset Row`). -/
def ConcreteCase012ExtractionProp : Prop :=
  ∀ (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ),
    DistinctOddModuliGtOne S →
    ValidTailPair p₁ p₂ →
    ValidHeadExponents4 (headTuple4 p₁ p₂) H S →
    ∃ hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty,
      let P := headTuple4 p₁ p₂
      let P_tail := tailPair p₁ p₂
      -- Case 0 (`3 ∉ S`, `c_3 = 6/5`):
      ((¬ ∃ r : ℤ, (r, 3) ∈ S) ∧
        (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ (6 / 5 : ℚ) / ((3 : ℚ) ^ a)) ∧
        (crtFibreMeasure4 P H S hne).prob (hitHeadMixed4 P H S) ≤ case0HeadBound p₁ p₂ ∧
        (∀ (q : ℕ) (e : ℕ) (A B : ℕ) (t : ℚ),
          q.Prime → Odd q → q ∉ ({3, 5, p₁, p₂} : Finset ℕ) → 1 ≤ e →
          H 0 ≤ A → max (H 1) (max (H 2) (H 3)) ≤ B →
          ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
              (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t)
            ≤ unshrunkHeadExp P_tail (6 / 5) A B t))
      ∨
      -- Case 1 (`3 ∈ S` with no effective `9`, `c_3 = 18/11`):
      ((∃ r3 : ℤ, (r3, 3) ∈ S ∧ ∀ r9 : ℤ, (r9, 9) ∈ S → (3 : ℤ) ∣ r9 - r3) ∧
        (∀ a : ℕ, 1 ≤ a → a ≤ H 0 → ∀ r : ℤ,
          (primeSurvProb 3 (H 0) S (hne 0)).prob (fun u => ((3 ^ a : ℕ) : ℤ) ∣ (u.1.val : ℤ) - r)
            ≤ (18 / 11 : ℚ) / ((3 : ℚ) ^ a)) ∧
        (crtFibreMeasure4 P H S hne).prob (hitHeadMixed4 P H S) ≤ case1HeadBound p₁ p₂ ∧
        (∀ (q : ℕ) (e : ℕ) (A B : ℕ) (t : ℚ),
          q.Prime → Odd q → q ∉ ({3, 5, p₁, p₂} : Finset ℕ) → 1 ≤ e →
          H 0 ≤ A → max (H 1) (max (H 2) (H 3)) ≤ B →
          ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
              (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t)
            ≤ unshrunkHeadExp P_tail (18 / 11) A B t))
      ∨
      -- Case 2 (effective `3, 9 ∈ S`): exact `ConcreteCase2Data` extraction, Unsplit `V4_LB`,
      -- Subcase A / Subcase B head bounds, `liveHeadFibre ⊆ G45`, and exact mass `M_br0`:
      ((∃ r3 r9 : ℤ, (r3, 3) ∈ S ∧ (r9, 9) ∈ S ∧ ¬ ((3 : ℤ) ∣ r9 - r3)) ∧
        ∃ D : ConcreteCase2Data p₁ p₂ H S hne,
          (crtFibreMeasure4 P H S hne).prob (hitHeadMixed4 P H S)
            ≤ v4LBLHUnsplit P_tail D.s D.v5R D.v5B D.vR12 D.vB12 ∧
          (crtFibreMeasure4 P H S hne).prob D.G45
            = cell45TotalMass D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 ∧
          (((∀ c ∈ S, c.2 = 45 → ∀ i : Fin 3, ¬ ((9 : ℤ) ∣ ((D.rCell ⟨i.val, by omega⟩).val : ℤ) - c.1)) ∧
            D.w0 = 0 ∧
            (crtFibreMeasure4 P H S hne).prob (hitHeadMixed4 P H S)
              ≤ cell45LHSubA P_tail D.s D.v5R D.v5B D.vR12 D.vB12) ∨
           ((∃ c ∈ S, c.2 = 45 ∧ (9 : ℤ) ∣ ((D.rCell 0).val : ℤ) - c.1) ∧
            (crtFibreMeasure4 P H S hne).prob (hitHeadMixed4 P H S)
              ≤ cell45LHSubB P_tail D.s D.v5R D.v5B D.w0 D.vR12 D.vB12)))

/-- Clause 2 (Part A.2 + Part B Lemma XIV.1 — Standalone Branch-Exclusivity, Branch-Cut
    Decomposition, Pointwise Secant Convexity & Monotonicity, Concrete 5-Zone `45`-LiveBox
    Dominance, Exact `E1_br0`, 3-Line Secant Branch-Coherence Dominance Directly on `S`,
    and Stage-7 `7^e` `e`-Jensen Reduction). -/
def ConcreteLiveBoxAndSecant7DominanceProp : Prop :=
  -- (2a) Standalone Lemma XIV.1 branch-exclusivity, `g_R - g_{Rcut}` branch-cut decomposition,
  --      pointwise 1-line secant convexity, & secant-slope monotonicity `0 ≤ s_1 ≤ s_2`:
  ((∀ (rR rB : ℕ) (c : Row), rR < 3 → rB < 3 → rR ≠ rB → 3 ∣ c.2 →
      ¬ ((3 : ℤ) ∣ (rR : ℤ) - c.1 ∧ (3 : ℤ) ∣ (rB : ℤ) - c.1)) ∧
   (∀ (s : Fin 5 → ℚ) (A_M : ℕ), Mod9CellWeights s → 3 ≤ A_M →
      (1 / 27 : ℚ) < max5 s ∧ max5 s < mod9SRcut s ∧ mod9SRcut s < mod9SR s ∧
      mod3LevelWt s (mod9SR s) A_M 1 - mod3LevelWt s (mod9SRcut s) A_M 1 = s 0 / mod9M3 s ∧
      ∀ lv3 : ℕ, 2 ≤ lv3 → mod3LevelWt s (mod9SR s) A_M lv3 = mod3LevelWt s (mod9SRcut s) A_M lv3) ∧
   (∀ (A0 t : ℚ), 0 < A0 →
      (∀ (lv3 : ℕ) (Z : ℚ), 1 ≤ lv3 → 0 ≤ Z → Z ≤ (lv3 : ℚ) * A0 →
        hinge (A0 + Z - t) ≤ hinge (A0 - t) + secSlope A0 lv3 t * Z) ∧
      (0 ≤ secSlope A0 1 t ∧ secSlope A0 1 t ≤ secSlope A0 2 t)))
  ∧
  -- (2b) Concrete Case-2 5-Zone `45`-LiveBox & Theorem XIV Lemma XIV.1 Dominance directly on `S`:
  (∀ (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
      (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
      (D : ConcreteCase2Data p₁ p₂ H S hne),
    DistinctOddModuliGtOne S →
    ValidTailPair p₁ p₂ →
    ValidHeadExponents4 (headTuple4 p₁ p₂) H S →
    let P := headTuple4 p₁ p₂
    let P_tail := tailPair p₁ p₂
    (∀ (q : ℕ) (e : ℕ) (t : ℚ),
      q.Prime → Odd q → q ∉ ({3, 5, p₁, p₂} : Finset ℕ) → 1 ≤ e →
      -- Exact 5-Zone `45`-LiveBox Dominance & `E1_br0`:
      (∀ (A B : ℕ), max 3 (H 0) ≤ A → max 1 (max (H 1) (max (H 2) (H 3))) ≤ B →
        (∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
            (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t))
          ≤ (∑ x ∈ Finset.univ.filter D.G45,
              (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t)) ∧
        (∑ x ∈ Finset.univ.filter D.G45,
            (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t))
          ≤ cell45Exp P_tail A B D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 t ∧
        (∑ x ∈ Finset.univ.filter D.G45,
            (crtFibreMeasure4 P H S hne).pmf x * (pureStageCount4 P H q S x e : ℚ))
          ≤ cell45ExactE1 P_tail D.s D.v5R D.v5B D.w0 D.vR12 D.vB12) ∧
      -- Theorem XIV Lemma XIV.1: 3-Line Secant Branch-Coherence Dominance (arbitrary finite `H`!):
      (∀ (A_M B5_M B1_M B2_M : ℕ),
        3 ≤ A_M → 1 ≤ B5_M → 1 ≤ B1_M → 1 ≤ B2_M →
        (∑ x ∈ Finset.univ.filter D.G45,
            (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H q S x e : ℚ) - t))
          ≤ secantStage7 P_tail A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 t)) ∧
    -- Exact Stage-7 `7^e` `e`-Jensen Reduction (`K_7 ≥ 0`, `γ_7 ≥ 0`, `∑ 6/7^e < 1`, stage-7 `J_base = 0`):
    (∀ (H_7 A_M B5_M B1_M B2_M : ℕ) (γ_7 K_7 : ℚ),
      3 ≤ A_M → 1 ≤ B5_M → 1 ≤ B1_M → 1 ≤ B2_M → 0 ≤ γ_7 → 0 ≤ K_7 →
      (γ_7 / 6) * (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
          (∑ x ∈ Finset.univ.filter D.G45,
            (crtFibreMeasure4 P H S hne).pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K_7)))
        ≤ (γ_7 / 6) * secantStage7 P_tail A_M B5_M B1_M B2_M D.s D.v5R D.v5B D.w0 D.vR12 D.vB12 K_7))

/-- Clause 3 (Part B Lemma XIV.2 — Exact Joint Convexity of `secantStage7` in `(v5R, v5B, w0)`
    and `(vR12 j, vB12 j)`, `M_3`-Scaled Convexity in `s`, and Permutation Symmetry). -/
def Secant7ConvexityAndQuasiconvexityProp : Prop :=
  ∀ (P_tail : Fin 2 → ℕ) (A_M B5_M B1_M B2_M : ℕ) (t : ℚ),
    11 ≤ P_tail 0 → 13 ≤ P_tail 1 →
    3 ≤ A_M → 1 ≤ B5_M → 1 ≤ B1_M → 1 ≤ B2_M →
    -- Joint convexity in `(v5R, v5B, w0)`:
    (∀ (s : Fin 5 → ℚ) (vR12 vB12 : Fin 2 → ℚ) (p₁ p₂ : ℚ × ℚ × ℚ) (lam : ℚ),
      Mod9CellWeights s → 0 ≤ lam → lam ≤ 1 →
      secantStage7 P_tail A_M B5_M B1_M B2_M s
          ((1 - lam) * p₁.1 + lam * p₂.1)
          ((1 - lam) * p₁.2.1 + lam * p₂.2.1)
          ((1 - lam) * p₁.2.2 + lam * p₂.2.2) vR12 vB12 t
        ≤ (1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s p₁.1 p₁.2.1 p₁.2.2 vR12 vB12 t
          + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s p₂.1 p₂.2.1 p₂.2.2 vR12 vB12 t) ∧
    -- Joint convexity in `(vR12 j₀, vB12 j₀)`:
    (∀ (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (j₀ : Fin 2)
        (p₁ p₂ : ℚ × ℚ) (lam : ℚ),
      Mod9CellWeights s → 0 ≤ lam → lam ≤ 1 →
      secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0
          (Function.update vR12 j₀ ((1 - lam) * p₁.1 + lam * p₂.1))
          (Function.update vB12 j₀ ((1 - lam) * p₁.2 + lam * p₂.2)) t
        ≤ (1 - lam) * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0
            (Function.update vR12 j₀ p₁.1) (Function.update vB12 j₀ p₁.2) t
          + lam * secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0
            (Function.update vR12 j₀ p₂.1) (Function.update vB12 j₀ p₂.2) t) ∧
    -- `M_3`-scaled convexity in `s` (`s_2 ≥ s_1 ≥ 0` quasiconvexity):
    (∀ (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ) (s₁ s₂ : Fin 5 → ℚ) (lam : ℚ),
      0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 → 0 ≤ w0 → w0 ≤ 4 / 15 →
      (∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j)) →
      Mod9CellWeights s₁ → Mod9CellWeights s₂ → 0 ≤ lam → lam ≤ 1 →
      let sM : Fin 5 → ℚ := fun i => (1 - lam) * s₁ i + lam * s₂ i
      mod9M3 sM * secantStage7 P_tail A_M B5_M B1_M B2_M sM v5R v5B w0 vR12 vB12 t
        ≤ (1 - lam) * (mod9M3 s₁ * secantStage7 P_tail A_M B5_M B1_M B2_M s₁ v5R v5B w0 vR12 vB12 t)
          + lam * (mod9M3 s₂ * secantStage7 P_tail A_M B5_M B1_M B2_M s₂ v5R v5B w0 vR12 vB12 t)) ∧
    -- Exact branch-preserving permutation invariance (`sVert6 → sVert4` SubB, `sVert6 → sVert3` SubA):
    (∀ (σ : Equiv.Perm (Fin 5)) (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ),
      (∀ i : Fin 5, (σ i).val < 3 ↔ i.val < 3) →
      (σ 0 = 0 →
        secantStage7 P_tail A_M B5_M B1_M B2_M (s ∘ σ) v5R v5B w0 vR12 vB12 t
          = secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B w0 vR12 vB12 t) ∧
      (secantStage7 P_tail A_M B5_M B1_M B2_M (s ∘ σ) v5R v5B 0 vR12 vB12 t
          = secantStage7 P_tail A_M B5_M B1_M B2_M s v5R v5B 0 vR12 vB12 t))

/-- Concrete `CoupledMasterRHS`-form sum directly on `S : Finset Row` for 4-prime head
    `headTuple4 p₁ p₂ = (3, 5, p₁, p₂)` (matching Flight 8's `CoupledMasterRHS` term-for-term
    when `qAt 0 = 7` and `ι` indexes the remaining exterior-stage `(j ≥ 1, e, u)` terms). -/
def coupledMasterSum4 (p₁ p₂ : ℕ) (H : Fin 4 → ℕ) (S : Finset Row)
    (hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty)
    {ι : Type} [Fintype ι] (q_k e_k : ι → ℕ) (H_7 : ℕ) (γ_7 K7 : ℚ) (c t : ι → ℚ) : ℚ :=
  let P := headTuple4 p₁ p₂
  let μ := crtFibreMeasure4 P H S hne
  μ.prob (hitHeadMixed4 P H S)
    + (γ_7 / 6) * (∑ e ∈ Finset.Icc 1 H_7, ((6 : ℚ) / (7 : ℚ) ^ e) *
        ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
          μ.pmf x * hinge ((pureStageCount4 P H 7 S x e : ℚ) - K7))
    + (∑ k : ι, c k *
        ∑ x ∈ Finset.univ.filter (liveHeadFibre4 P H S),
          μ.pmf x * hinge ((pureStageCount4 P H (q_k k) S x (e_k k) : ℚ) - t k))

/-- Exact 299-endpoint finite-model upper bound (`216 SubB + 81 SubA + 1 Case1 + 1 Case0 ≤ K_bd`).
    Explicit boundary interface between:
    - **Link 1 (`B3`: `S → model head bound`, proved inside Flight 9 Clause 4d):**
      `All299EndpointsLe ... K_bd → coupledMasterSum4 p₁ p₂ H S hne ... ≤ K_bd`; and
    - **Link 2 (Exact Lean-to-Python Boundary Link):**
      `CoupledMasterRHS(S) ≤ Python DP upper bound (grid-clamped finite-prime recursion + Rosser–Schoenfeld 1962 Thm 2 (3.3)–(3.4) tail) < 1`,
      discharging Flight 8's `V4V6HeadClosures S` / `HeadDistortionClosed`. -/
def All299EndpointsLe (p₁ p₂ A B A_M B5_M B1_M B2_M : ℕ) {ι : Type} [Fintype ι]
    (γ_7 K7 : ℚ) (c t : ι → ℚ) (J_base K_bd : ℚ) : Prop :=
  let P_tail := tailPair p₁ p₂
  (∀ (sk : Fin 4) (k5 k1 k2 : Fin 3) (kw : Fin 2),
    let p5 := simplexCorner3 (1 / 3) k5
    let p1 := simplexCorner3 (headBudget p₁) k1
    let p2 := simplexCorner3 (headBudget p₂) k2
    let w0 : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
    thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M (γ_7 / 6) K7 c t J_base
      (sVert4 sk) p5.1 p5.2 w0
      (fun j => if j = 0 then p1.1 else p2.1)
      (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) ∧
  (∀ (sk : Fin 3) (k5 k1 k2 : Fin 3),
    let p5 := simplexCorner3 (1 / 3) k5
    let p1 := simplexCorner3 (headBudget p₁) k1
    let p2 := simplexCorner3 (headBudget p₂) k2
    thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M (γ_7 / 6) K7 c t J_base
      (sVert3 sk) p5.1 p5.2
      (fun j => if j = 0 then p1.1 else p2.1)
      (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) ∧
  thm14UnshrunkObjRescaled P_tail A B (case1HeadBound p₁ p₂) (18 / 11) (γ_7 / 6) K7 c t J_base ≤ K_bd ∧
  thm14UnshrunkObjRescaled P_tail A B (case0HeadBound p₁ p₂) (6 / 5) (γ_7 / 6) K7 c t J_base ≤ K_bd

/-- Clause 4 (Part B Full 299-Endpoint Reduction: `216 SubB + 81 SubA + 1 Case1 + 1 Case0`,
    Exact `(1 - J_base)` Rescaling, Direct Concrete-`S` Link-1 (`B3`) Closure against the
    Link-2 Python DP + RS1962 Boundary `All299EndpointsLe`, & `{11, 13}` Constants). -/
def Thm14Full299EndpointReductionProp : Prop :=
  -- (4a) Exact `(1 - J_base)` rescaling identity with stage-7 secant weight `c7`:
  (∀ {ι : Type} [Fintype ι] (L_v Sec_7 M_br J_base c7 : ℚ) (c E : ι → ℚ),
    J_base ≠ 1 →
    L_v + (1 - L_v) * J_base + c7 * Sec_7 + (∑ k : ι, c k * E k) - M_br * J_base
      = (1 - J_base) * (L_v + (c7 / (1 - J_base)) * Sec_7
          + (∑ k : ι, (c k / (1 - J_base)) * E k) - M_br * (J_base / (1 - J_base))) + J_base)
  ∧
  -- (4b) Full Global 216-Endpoint Subcase-B Reduction (`thm14FullObjSubBRescaled`):
  (∀ (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ) {ι : Type} [Fintype ι]
      (c7 K7 : ℚ) (c t : ι → ℚ) (J_base K_bd : ℚ),
    3 ≤ A → 1 ≤ B → 3 ≤ A_M → 1 ≤ B5_M → 1 ≤ B1_M → 1 ≤ B2_M →
    11 ≤ P_tail 0 → 13 ≤ P_tail 1 →
    0 ≤ c7 → (∀ k, 0 ≤ c k) → 0 ≤ J_base → J_base < 1 →
    (∀ (sk : Fin 4) (k5 k1 k2 : Fin 3) (kw : Fin 2),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
      let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
      let w0 : ℚ := if kw.val = 0 then 0 else (4 / 15 : ℚ)
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        (sVert4 sk) p5.1 p5.2 w0
        (fun j => if j = 0 then p1.1 else p2.1)
        (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) →
    ∀ (s : Fin 5 → ℚ) (v5R v5B w0 : ℚ) (vR12 vB12 : Fin 2 → ℚ),
      Mod9CellWeights s →
      0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 → 0 ≤ w0 → w0 ≤ 4 / 15 →
      (∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j)) →
      thm14FullObjSubBRescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s v5R v5B w0 vR12 vB12 ≤ K_bd)
  ∧
  -- (4c) Full Global 81-Endpoint Subcase-A Reduction (`thm14FullObjSubARescaled`):
  (∀ (P_tail : Fin 2 → ℕ) (A B A_M B5_M B1_M B2_M : ℕ) {ι : Type} [Fintype ι]
      (c7 K7 : ℚ) (c t : ι → ℚ) (J_base K_bd : ℚ),
    3 ≤ A → 1 ≤ B → 3 ≤ A_M → 1 ≤ B5_M → 1 ≤ B1_M → 1 ≤ B2_M →
    11 ≤ P_tail 0 → 13 ≤ P_tail 1 →
    0 ≤ c7 → (∀ k, 0 ≤ c k) → 0 ≤ J_base → J_base < 1 →
    (∀ (sk : Fin 3) (k5 k1 k2 : Fin 3),
      let p5 := simplexCorner3 (1 / 3) k5
      let p1 := simplexCorner3 (headBudget (P_tail 0)) k1
      let p2 := simplexCorner3 (headBudget (P_tail 1)) k2
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        (sVert3 sk) p5.1 p5.2
        (fun j => if j = 0 then p1.1 else p2.1)
        (fun j => if j = 0 then p1.2 else p2.2) ≤ K_bd) →
    ∀ (s : Fin 5 → ℚ) (v5R v5B : ℚ) (vR12 vB12 : Fin 2 → ℚ),
      Mod9CellWeights s →
      0 ≤ v5R → 0 ≤ v5B → v5R + v5B ≤ 1 / 3 →
      (∀ j, 0 ≤ vR12 j ∧ 0 ≤ vB12 j ∧ vR12 j + vB12 j ≤ headBudget (P_tail j)) →
      thm14FullObjSubARescaled P_tail A B A_M B5_M B1_M B2_M c7 K7 c t J_base
        s v5R v5B vR12 vB12 ≤ K_bd)
  ∧
  -- (4d) Link 1 (`B3`: `S → model head bound`, proved in Flight 9) against Link 2
  --      (`CoupledMasterRHS(S) ≤ Python DP upper bound (grid-clamped finite-prime recursion
  --      + RS1962 Thm 2 (3.3)–(3.4) tail)` via `All299EndpointsLe ... pyDPBound`):
  (∀ (S : Finset Row) (p₁ p₂ : ℕ) (H : Fin 4 → ℕ)
      (A B A_M B5_M B1_M B2_M : ℕ) {ι : Type} [Fintype ι]
      (q_k : ι → ℕ) (e_k : ι → ℕ) (H_7 : ℕ) (γ_7 K7 : ℚ) (c t : ι → ℚ) (pyDPBound : ℚ),
    DistinctOddModuliGtOne S →
    ValidTailPair p₁ p₂ →
    ValidHeadExponents4 (headTuple4 p₁ p₂) H S →
    max 3 (H 0) ≤ A → max 1 (max (H 1) (max (H 2) (H 3))) ≤ B →
    3 ≤ A_M → 1 ≤ B5_M → 1 ≤ B1_M → 1 ≤ B2_M →
    0 ≤ γ_7 → 0 ≤ K7 → (∀ k, 0 ≤ c k) →
    (∑ k : ι, c k * hinge (-t k)) < 1 →
    (∀ k : ι, (q_k k).Prime ∧ Odd (q_k k) ∧ q_k k ∉ ({3, 5, p₁, p₂} : Finset ℕ) ∧ 1 ≤ e_k k) →
    All299EndpointsLe p₁ p₂ A B A_M B5_M B1_M B2_M γ_7 K7 c t
      (∑ k : ι, c k * hinge (-t k)) pyDPBound →
    ∃ hne : ∀ i : Fin 4, (PrimeSurv (headTuple4 p₁ p₂ i) (H i) S).Nonempty,
      coupledMasterSum4 p₁ p₂ H S hne q_k e_k H_7 γ_7 K7 c t ≤ pyDPBound)
  ∧
  -- (4e) Exact `{3, 5, 11, 13}` Theorem XIV constants (`223/495`, `637/1089`, `TAIL_UNIF_Q < 6e-7`):
  (case0HeadBound 11 13 = 223 / 495 ∧
   case1HeadBound 11 13 = 637 / 1089 ∧
   secantTailUnif (tailPair 11 13) 16 10 6 6 < 6 / 10000000)

/-- Master specification of Flight 9 (`F20261205CoveringToCell45AndSecant7`). -/
def CoveringToCell45AndSecant7Prop : Prop :=
  ConcreteCase012ExtractionProp ∧
  ConcreteLiveBoxAndSecant7DominanceProp ∧
  Secant7ConvexityAndQuasiconvexityProp ∧
  Thm14Full299EndpointReductionProp

-- ============================================================================
-- 6. Compiled Local Non-Vacuity Fixtures (Case 0, Case 1, Case 2 SubA & SubB)
-- ============================================================================

/-- Concrete families witnessing non-vacuity of `DistinctOddModuliGtOne`, `ValidTailPair 11 13`,
    and all four case regimes (`Case 0`, `Case 1`, `Case 2 Subcase A`, `Case 2 Subcase B`). -/
theorem fixture_case012_subAB_nonvacuous :
    ValidTailPair 11 13 ∧
    DistinctOddModuliGtOne ({(0, 5), (0, 15)} : Finset Row) ∧
    DistinctOddModuliGtOne ({(0, 3), (0, 5)} : Finset Row) ∧
    DistinctOddModuliGtOne ({(0, 3), (1, 9), (0, 5)} : Finset Row) ∧
    DistinctOddModuliGtOne ({(0, 3), (1, 9), (0, 5), (2, 45)} : Finset Row) := by
  refine ⟨⟨by norm_num, by norm_num, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> [exact ⟨by decide, ⟨2, by norm_num⟩⟩; exact ⟨by decide, ⟨7, by norm_num⟩⟩]
    · intro c1 h1 c2 h2 hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact (hne rfl).elim | decide
  · refine ⟨?_, ?_⟩
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> [exact ⟨by decide, ⟨1, by norm_num⟩⟩; exact ⟨by decide, ⟨2, by norm_num⟩⟩]
    · intro c1 h1 c2 h2 hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact (hne rfl).elim | decide
  · refine ⟨?_, ?_⟩
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨by decide, ⟨1, by norm_num⟩⟩
      · exact ⟨by decide, ⟨4, by norm_num⟩⟩
      · exact ⟨by decide, ⟨2, by norm_num⟩⟩
    · intro c1 h1 c2 h2 hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
  · refine ⟨?_, ?_⟩
    · intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨by decide, ⟨1, by norm_num⟩⟩
      · exact ⟨by decide, ⟨4, by norm_num⟩⟩
      · exact ⟨by decide, ⟨2, by norm_num⟩⟩
      · exact ⟨by decide, ⟨22, by norm_num⟩⟩
    · intro c1 h1 c2 h2 hne; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide

end E7
