module

public import Mathlib

/-!
# Stage 1 statement package (STATEMENTS ONLY — no target is proved here)

Source brief: `ARISTOTLE_BRIEF_2026-10-03.md` (unchanged). Method attributed to
M. Schroeder, Zenodo 22760638.

Toolchain: Lean `v4.28.0`, Mathlib tag `v4.28.0`
(commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`).

Every claim below is a `def … : Prop`. None of `T1Statement`, `T2Statement`,
`T3Statement`, `M2Statement`, `M2FiniteStatement`, `M3Criterion`, … is asserted or proved.
The only `theorem`s in this file are sanity controls about the *definitions*
(the classical covering with moduli 2,3,4,6,12 is accepted; dropping `m > 1` or
distinctness-by-modulus makes the target statements false). They are not target results.

There is no `axiom`, `sorry`, `admit` or `native_decide` in this file.
See `STATEMENT_REVIEW.md` for the quantifier-by-quantifier reading and the audit.
-/

@[expose] public section

namespace SchroederCovering

/-! ## 1. Finite congruence families and coverings -/

/-- A finite *indexed* family of congruence classes `x ≡ a i (mod m i)`, `i : Fin size`.
Indexing (rather than a set of pairs) means distinctness is a property of the map `m`,
so it cannot be lost by identifying equal pairs. -/
structure CongruenceFamily where
  /-- number of classes -/
  size : ℕ
  /-- residues -/
  a : Fin size → ℤ
  /-- moduli -/
  m : Fin size → ℕ

namespace CongruenceFamily

variable (F : CongruenceFamily)

/-- Every modulus exceeds 1. -/
def ModuliGtOne : Prop := ∀ i, 1 < F.m i

/-- Distinct **moduli**: `i ≠ j → m i ≠ m j` (not merely distinct pairs `(a i, m i)`). -/
def DistinctModuli : Prop := Function.Injective F.m

/-- Every modulus is odd. -/
def OddModuli : Prop := ∀ i, Odd (F.m i)

/-- The family covers `ℤ`: every integer lies in at least one class. -/
def Covers : Prop := ∀ x : ℤ, ∃ i, x ≡ F.a i [ZMOD (F.m i : ℤ)]

/-- A covering with distinct moduli, all `> 1`. -/
def IsDistinctCovering : Prop := F.ModuliGtOne ∧ F.DistinctModuli ∧ F.Covers

/-- An odd distinct covering. -/
def IsOddDistinctCovering : Prop := F.IsDistinctCovering ∧ F.OddModuli

/-- All-modulus restriction: **no** modulus is divisible by `d`. -/
def NoModulusDivisibleBy (d : ℕ) : Prop := ∀ i, ¬ d ∣ F.m i

/-- T3 restriction, for **every** modulus: `¬ 15 ∣ m i ∧ ¬ 27 ∣ m i`
(not the weaker `¬ (15 ∣ m i ∧ 27 ∣ m i)`). -/
def NoModulusDivisibleBy15Or27 : Prop := ∀ i, ¬ 15 ∣ F.m i ∧ ¬ 27 ∣ F.m i

end CongruenceFamily

open CongruenceFamily

/-- **T1 (proposed, unproved).** No odd distinct covering has every modulus not divisible by 9. -/
def T1Statement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.DistinctModuli → F.OddModuli →
    F.NoModulusDivisibleBy 9 → ¬ F.Covers

/-- **T2 (proposed, unproved).** No odd distinct covering has every modulus not divisible by 5. -/
def T2Statement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.DistinctModuli → F.OddModuli →
    F.NoModulusDivisibleBy 5 → ¬ F.Covers

/-- **T3 (proposed, unproved).** No odd distinct covering has every modulus divisible by
neither 15 nor 27. -/
def T3Statement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.DistinctModuli → F.OddModuli →
    F.NoModulusDivisibleBy15Or27 → ¬ F.Covers

/-! ### Sanity controls on the definitions (not target results) -/

/-- The classical covering `{0 mod 2, 0 mod 3, 1 mod 4, 5 mod 6, 7 mod 12}`. -/
def sanityCovering : CongruenceFamily where
  size := 5
  a := ![0, 0, 1, 5, 7]
  m := ![2, 3, 4, 6, 12]

/-- Positive control: the definitions accept the classical distinct covering. -/
theorem sanityCovering_isDistinctCovering : sanityCovering.IsDistinctCovering := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · show Function.Injective (![2, 3, 4, 6, 12] : Fin 5 → ℕ); decide
  · intro x
    simp only [sanityCovering, Int.ModEq, Fin.exists_fin_succ, Fin.exists_fin_zero]
    simp
    omega

/-- The sanity covering is not odd, so it does not bear on T1–T3. -/
theorem sanityCovering_not_odd : ¬ sanityCovering.OddModuli := by
  intro h
  have := h ⟨0, by decide⟩
  revert this
  decide

/-- The one-class family `{0 mod 1}`: covers, odd, distinct, satisfies all restrictions. -/
def modOneFamily : CongruenceFamily where
  size := 1
  a := ![0]
  m := ![1]

/-- Shows the hypothesis `ModuliGtOne` is load-bearing: without it T1 would be false. -/
theorem T1_without_gtOne_false :
    ¬ (∀ F : CongruenceFamily, F.DistinctModuli → F.OddModuli →
        F.NoModulusDivisibleBy 9 → ¬ F.Covers) := by
  intro h
  refine h modOneFamily ?_ ?_ ?_ ?_
  · intro i j _; exact Subsingleton.elim (α := Fin 1) i j
  · intro i; fin_cases i; decide
  · intro i; fin_cases i; decide
  · intro x; exact ⟨⟨0, by decide⟩, by simp [modOneFamily, Int.ModEq]⟩

/-- `{0 mod 3, 1 mod 3, 2 mod 3}`: distinct *pairs* but repeated modulus. -/
def repeatedModulusFamily : CongruenceFamily where
  size := 3
  a := ![0, 1, 2]
  m := ![3, 3, 3]

/-- Shows distinctness **by modulus** is load-bearing: with only distinct residue/modulus
pairs, all three of T1, T2, T3 would be false (`{0,1,2 mod 3}` covers, is odd, and has no
modulus divisible by 5, 9, 15 or 27). -/
theorem T123_with_distinct_pairs_only_false :
    repeatedModulusFamily.ModuliGtOne ∧ repeatedModulusFamily.OddModuli ∧
    repeatedModulusFamily.NoModulusDivisibleBy 9 ∧
    repeatedModulusFamily.NoModulusDivisibleBy 5 ∧
    repeatedModulusFamily.NoModulusDivisibleBy15Or27 ∧
    Function.Injective (fun i => (repeatedModulusFamily.a i, repeatedModulusFamily.m i)) ∧
    repeatedModulusFamily.Covers := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · decide
  · intro x
    simp only [repeatedModulusFamily, Int.ModEq, Fin.exists_fin_succ, Fin.exists_fin_zero]
    simp
    omega

/-- Non-vacuity: the T1/T2/T3 hypotheses (other than covering) are jointly satisfiable,
e.g. by `{0 mod 3, 0 mod 7}` (which of course does not cover). -/
def smallOddFamily : CongruenceFamily where
  size := 2
  a := ![0, 0]
  m := ![3, 7]

theorem smallOddFamily_satisfies_hypotheses :
    smallOddFamily.ModuliGtOne ∧ smallOddFamily.DistinctModuli ∧ smallOddFamily.OddModuli ∧
    smallOddFamily.NoModulusDivisibleBy 9 ∧ smallOddFamily.NoModulusDivisibleBy 5 ∧
    smallOddFamily.NoModulusDivisibleBy15Or27 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · show Function.Injective (![3, 7] : Fin 2 → ℕ); decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

/-! ## 2. M2: conditional-cap comparison on a finite product space

Coordinates `i : Fin n` (in the application: primes in increasing order; coordinate `p` is the
residue modulo `p^{e_p}` in the CRT decomposition of a finite stage). Coordinate `i` takes values
in a finite type `X i`. The ORIGINAL law is an arbitrary probability mass function `μ` on
`∀ i, X i` — coordinates may be dependent. -/

section M2

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {L : Type*} [Fintype L]

/-- `μ` is a probability mass function on the finite product. -/
def IsPMF (μ : (∀ i, X i) → ℝ) : Prop := (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

/-- `ω` agrees with `y` on every coordinate `j < i` (the complete preceding prefix). -/
def AgreeBefore (i : Fin n) (y ω : ∀ j, X j) : Prop := ∀ j, j < i → ω j = y j

open Classical in
/-- `μ(ω_{<i} = y_{<i})`: mass of the atom of the complete preceding-coordinate σ-field
containing `y`. -/
noncomputable def prefixMass (μ : (∀ i, X i) → ℝ) (i : Fin n) (y : ∀ j, X j) : ℝ :=
  ∑ ω, if AgreeBefore i y ω then μ ω else 0

open Classical in
/-- `μ(ω_{<i} = y_{<i} ∧ ω_i ∈ B)`. -/
noncomputable def prefixEventMass (μ : (∀ i, X i) → ℝ) (i : Fin n) (y : ∀ j, X j)
    (B : Finset (X i)) : ℝ :=
  ∑ ω, if AgreeBefore i y ω ∧ ω i ∈ B then μ ω else 0

/-- **Conditional prefix caps.** For every label `c`, coordinate `i` and every prefix value
`y_{<i}`: `μ(ω_i ∈ A c i ∧ ω_{<i} = y_{<i}) ≤ r c i · μ(ω_{<i} = y_{<i})`.
On a finite space this is exactly
`P(ω_i ∈ A c i | σ(ω_0,…,ω_{i-1})) ≤ r c i` almost surely (zero-mass prefixes impose nothing). -/
def ConditionalPrefixCaps (μ : (∀ i, X i) → ℝ) (A : L → ∀ i, Finset (X i))
    (r : L → Fin n → ℝ) : Prop :=
  ∀ c i y, prefixEventMass μ i y (A c i) ≤ r c i * prefixMass μ i y

open Classical in
/-- Original load `S(ω) = ∑_c w c · 1[∀ i, ω_i ∈ A c i]` (label event = intersection over
coordinates of fixed coordinate events). -/
noncomputable def originalLoad (w : L → ℝ) (A : L → ∀ i, Finset (X i)) (ω : ∀ i, X i) : ℝ :=
  ∑ c, w c * if ∀ i, ω i ∈ A c i then 1 else 0

/-- `E_μ[h(S)]`. -/
noncomputable def originalExpectation (μ : (∀ i, X i) → ℝ) (h : ℝ → ℝ) (w : L → ℝ)
    (A : L → ∀ i, Finset (X i)) : ℝ :=
  ∑ ω, μ ω * h (originalLoad w A ω)

open Classical in
/-- Aligned load `T(u) = ∑_c w c · 1[∀ i, u_i ≤ r c i]`: one auxiliary uniform `u_i` per
coordinate, SHARED by all labels at that coordinate. -/
noncomputable def alignedLoad (w : L → ℝ) (r : L → Fin n → ℝ) (u : Fin n → unitInterval) : ℝ :=
  ∑ c, w c * if ∀ i, (u i : ℝ) ≤ r c i then 1 else 0

/-- `E[h(T)]` where `u` has the product of Lebesgue measures on `[0,1]^n`
(independent uniforms across coordinates). -/
noncomputable def alignedExpectation (h : ℝ → ℝ) (w : L → ℝ) (r : L → Fin n → ℝ) : ℝ :=
  ∫ u : Fin n → unitInterval, h (alignedLoad w r u)

end M2

/-- **M2 (proposed, unproved): conditional-cap aligned comparison.**

For every finite number `n` of coordinates, finite coordinate spaces `X i`, finite label type
`L`, original PMF `μ` (arbitrary dependence), fixed coordinate events `A c i`, deterministic caps
`r c i ∈ [0,1]` bounding the conditional probability of `A c i` given the complete preceding
prefix (a.s.), nonnegative weights `w`, and `h` nonnegative, monotone and convex on the load
range `[0, ∑ w]`:
`E_μ[h(∑_c w c 1[∩_i {ω_i ∈ A c i}])] ≤ E_U[h(∑_c w c 1[∩_i {U_i ≤ r c i}])]`. -/
def M2Statement : Prop :=
  ∀ (n : ℕ) (X : Fin n → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (L : Type) [Fintype L]
    (μ : (∀ i, X i) → ℝ) (A : L → ∀ i, Finset (X i)) (r : L → Fin n → ℝ) (w : L → ℝ)
    (h : ℝ → ℝ),
    IsPMF μ →
    (∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) →
    ConditionalPrefixCaps μ A r →
    (∀ c, 0 ≤ w c) →
    (∀ s ∈ Set.Icc (0 : ℝ) (∑ c, w c), 0 ≤ h s) →
    MonotoneOn h (Set.Icc (0 : ℝ) (∑ c, w c)) →
    ConvexOn ℝ (Set.Icc (0 : ℝ) (∑ c, w c)) h →
    originalExpectation μ h w A ≤ alignedExpectation h w r

/-! ### Finite-level (discrete) form of the aligned side

With caps in `[0,1]`, the event `{U_i ≤ r c i}` depends on `U_i` only through its *level*
`min {t ∈ T_i : U_i ≤ t}`, where `T_i = {1} ∪ {r c i : c}`. The level `s` has probability
`s - max ({0} ∪ {t ∈ T_i : t < s})`. -/

section M2Finite

variable {n : ℕ} {L : Type*} [Fintype L]

open Classical in
/-- Threshold set `T_i = {1} ∪ {r c i | c}`. -/
noncomputable def levelSet (r : L → Fin n → ℝ) (i : Fin n) : Finset ℝ :=
  insert 1 (Finset.univ.image fun c => r c i)

open Classical in
/-- Probability that a uniform `U` has level `s` in threshold set `T`. -/
noncomputable def levelMass (T : Finset ℝ) (s : ℝ) : ℝ :=
  s - (insert 0 (T.filter (· < s))).max' (Finset.insert_nonempty _ _)

open Classical in
/-- Aligned expectation computed as a finite sum over level vectors. -/
noncomputable def alignedExpectationFinite (h : ℝ → ℝ) (w : L → ℝ) (r : L → Fin n → ℝ) : ℝ :=
  ∑ v : (∀ i, (levelSet r i : Set ℝ)), (∏ i, levelMass (levelSet r i) (v i)) *
    h (∑ c, w c * if ∀ i, ((v i : ℝ)) ≤ r c i then 1 else 0)

end M2Finite

/-- **Proposed bridge (unproved):** for caps in `[0,1]` the finite-level formula equals the
uniform integral. -/
def AlignedFiniteEqUniform : Prop :=
  ∀ (n : ℕ) (L : Type) [Fintype L] (h : ℝ → ℝ) (w : L → ℝ) (r : L → Fin n → ℝ),
    (∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) →
    alignedExpectationFinite h w r = alignedExpectation h w r

/-- **M2, finite-level form (proposed, unproved).** Same hypotheses as `M2Statement`; the
aligned side is the finite sum. Equivalent to `M2Statement` given `AlignedFiniteEqUniform`. -/
def M2FiniteStatement : Prop :=
  ∀ (n : ℕ) (X : Fin n → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (L : Type) [Fintype L]
    (μ : (∀ i, X i) → ℝ) (A : L → ∀ i, Finset (X i)) (r : L → Fin n → ℝ) (w : L → ℝ)
    (h : ℝ → ℝ),
    IsPMF μ →
    (∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) →
    ConditionalPrefixCaps μ A r →
    (∀ c, 0 ≤ w c) →
    (∀ s ∈ Set.Icc (0 : ℝ) (∑ c, w c), 0 ≤ h s) →
    MonotoneOn h (Set.Icc (0 : ℝ) (∑ c, w c)) →
    ConvexOn ℝ (Set.Icc (0 : ℝ) (∑ c, w c)) h →
    originalExpectation μ h w A ≤ alignedExpectationFinite h w r

/-- **Tempting but FALSE weakening** (recorded for the audit, not asserted): caps that bound
only the *unconditional marginals* `μ(ω_i ∈ A c i) ≤ r c i`. See `STATEMENT_REVIEW.md` §4 for a
two-coordinate counterexample (`ω_0 = ω_1` a fair bit, one label `{ω_0 = 1, ω_1 = 1}`,
caps `1/2`, `h = id`: LHS `1/2`, RHS `1/4`). -/
def M2MarginalCapVariant : Prop :=
  ∀ (n : ℕ) (X : Fin n → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (L : Type) [Fintype L]
    (μ : (∀ i, X i) → ℝ) (A : L → ∀ i, Finset (X i)) (r : L → Fin n → ℝ) (w : L → ℝ)
    (h : ℝ → ℝ),
    IsPMF μ →
    (∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) →
    (∀ c i, (∑ ω, if ω i ∈ A c i then μ ω else 0) ≤ r c i) →
    (∀ c, 0 ≤ w c) →
    (∀ s ∈ Set.Icc (0 : ℝ) (∑ c, w c), 0 ≤ h s) →
    MonotoneOn h (Set.Icc (0 : ℝ) (∑ c, w c)) →
    ConvexOn ℝ (Set.Icc (0 : ℝ) (∑ c, w c)) h →
    originalExpectation μ h w A ≤ alignedExpectation h w r

/-! ## 3. Height laws used by M3/M4 (definitions only)

In the application the cap of a depth-`a` event at prime `p` is `min(1, C_p p^{-a})`
(depth `0` = whole coordinate, cap `1`). Since these caps decrease in `a`, the aligned events
`{U_p ≤ min(1, C_p p^{-a})}` are nested and equal `{K_p ≥ a}` for the height
`K_p` with `P(K_p ≥ a) = min(1, C_p p^{-a})`. -/

/-- Survival function `P(K ≥ a) = min(1, C / p^a)`. -/
noncomputable def heightSurvival (C : ℝ) (p a : ℕ) : ℝ := min 1 (C / (p : ℝ) ^ a)

/-- Point masses of the height truncated at `H`: `P(K = a) = S(a) - S(a+1)` for `a < H`,
and the top atom `P(K = H) = S(H)` retains the entire survival probability. -/
noncomputable def truncHeightMass (C : ℝ) (p H a : ℕ) : ℝ :=
  if a < H then heightSurvival C p a - heightSurvival C p (a + 1)
  else if a = H then heightSurvival C p H else 0

/-- The three restricted families. -/
inductive Family
  | T1
  | T2
  | T3
  deriving DecidableEq

/-- The corresponding target statement. -/
def Family.target : Family → Prop
  | .T1 => T1Statement
  | .T2 => T2Statement
  | .T3 => T3Statement

/-- `c_p` from M1 (before renormalisation): `3/2` at `p = 3` for T1 (`v_3 ≤ 1`), `9/5` at
`p = 3` for T3 (`v_3 ≤ 2`), otherwise the free odd-prime value `(p-1)/(p-2)`
(in particular `c_3 = 2` for T2, where `v_3` is unrestricted). -/
noncomputable def baseCap : Family → ℕ → ℝ
  | .T1, 3 => 3 / 2
  | .T3, 3 => 9 / 5
  | _, p => ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- `C_p = c_p / (1 - δ_p)`. -/
noncomputable def capConst (F : Family) (δ : ℕ → ℝ) (p : ℕ) : ℝ := baseCap F p / (1 - δ p)

/-- Primes `p < q` whose height coordinates have been processed before stage `q`
(odd primes; `5` never occurs in T2). -/
def processedPrimes (F : Family) (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun p => p.Prime ∧ 3 ≤ p ∧ (F = .T2 → p ≠ 5)

/-- `N_q` = 1 (empty cofactor / forced dummy) + number of nonempty eligible cofactors with
exponents `≤ K`, using only processed primes `p < q`.
* T1: `N_3 = 1`; for `q ≥ 5`, `(1 + min(K_3,1)) · ∏_{5 ≤ p < q} (1 + K_p)`.
* T2: `N_3 = 1`; for `q ≥ 7`, `(1 + K_3) · ∏_{7 ≤ p < q} (1 + K_p)` (prime 5 absent).
* T3: `N_3 = N_5 = 1` (no 15 ⇒ no mixed class at stage 5); for `q ≥ 7`,
  `(1 + min(K_3,2) + K_5) · ∏_{7 ≤ p < q} (1 + K_p)`. -/
def cofactorCount (F : Family) (q : ℕ) (K : ℕ → ℕ) : ℕ :=
  match F with
  | .T1 => if q ≤ 3 then 1 else
      (1 + min (K 3) 1) * ∏ p ∈ (Finset.range q).filter (fun p => p.Prime ∧ 5 ≤ p), (1 + K p)
  | .T2 => if q ≤ 3 then 1 else
      (1 + K 3) * ∏ p ∈ (Finset.range q).filter (fun p => p.Prime ∧ 7 ≤ p), (1 + K p)
  | .T3 => if q ≤ 5 then 1 else
      (1 + min (K 3) 2 + K 5) *
        ∏ p ∈ (Finset.range q).filter (fun p => p.Prime ∧ 7 ≤ p), (1 + K p)

/-- Expectation of `f(K)` under independent heights `K_p`, `p ∈ processedPrimes F q`,
each truncated at `H`, with `P(K_p ≥ a) = min(1, C_p p^{-a})` for `a ≤ H`.
Unprocessed coordinates are set to `0` and never read by `cofactorCount`. -/
noncomputable def heightExpect (F : Family) (δ : ℕ → ℝ) (H q : ℕ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ K : (processedPrimes F q) → Fin (H + 1),
    (∏ p : processedPrimes F q, truncHeightMass (capConst F δ p.1) p.1 H (K p)) *
      f (fun p => if hp : p ∈ processedPrimes F q then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0)

/-- `b_q = E(N_q - 1 - δ_q d_q)_+ / (d_q (1 - δ_q))`, `d_q = q - 2`, heights truncated at `H`. -/
noncomputable def stageBound (F : Family) (δ : ℕ → ℝ) (H q : ℕ) : ℝ :=
  heightExpect F δ H q (fun K => max 0 ((cofactorCount F q K : ℝ) - 1 - δ q * ((q : ℝ) - 2))) /
    (((q : ℝ) - 2) * (1 - δ q))

/-- Stage primes `3 ≤ q ≤ Q` of the family (`q = 5` omitted for T2). -/
def stagePrimes (F : Family) (Q : ℕ) : Finset ℕ :=
  (Finset.range (Q + 1)).filter fun q => q.Prime ∧ 3 ≤ q ∧ (F = .T2 → q ≠ 5)

/-- **M3 criterion (proposed, unproved).** For any threshold schedule `δ_p ∈ [0,1)`, if all
truncated partial sums of `b_q` are bounded by a constant `s < 1`, the family's target holds.
(Equivalent to `∑_q b_q < 1` for the untruncated heights; see review §3.) -/
def M3Criterion (F : Family) : Prop :=
  ∀ δ : ℕ → ℝ, (∀ p, 0 ≤ δ p ∧ δ p < 1) →
    (∃ s < 1, ∀ Q H : ℕ, ∑ q ∈ stagePrimes F Q, stageBound F δ H q ≤ s) →
    F.target

/-! ## 4. M4 analytic inputs as explicit hypotheses (definitions only) -/

/-- Rosser–Schoenfeld (1962), Thm 1, as stated in the brief:
`π(x) < (x / log x)(1 + 3/(2 log x))` for `x > 1`. A hypothesis, not proved here. -/
def RosserSchoenfeldThm1 : Prop :=
  ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) < x / Real.log x * (1 + 3 / (2 * Real.log x))

/-- Generic shape for the Rosser–Schoenfeld Thm 8 input: `∏_{p ≤ x} p/(p-1) ≤ U x` for
`x ≥ x₀`. The brief does NOT give the exact bound `U` or range `x₀`; they must be supplied
by the owner (see review §5). -/
def MertensProductUpper (U : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x →
    ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ≤ U x

/-- Per-prime cubic moment bound claimed in M4, for a given cap constant `C`, truncation `H`:
`E(1+K_p)^3 ≤ (p/(p-1))^14`. To be proved only in its valid range (not an analytic input). -/
def CubicMomentBound (C : ℝ) (p H : ℕ) : Prop :=
  ∑ a ∈ Finset.range (H + 1), truncHeightMass C p H a * (1 + (a : ℝ)) ^ 3 ≤
    ((p : ℝ) / ((p : ℝ) - 1)) ^ 14

/-- Stage bound comparison claimed in M4 at `δ_q = 1/2`:
`b_q ≤ (32/27) E N_q^3 / (q-2)^3`. -/
def TailStageBound (F : Family) (δ : ℕ → ℝ) (H q : ℕ) : Prop :=
  δ q = 1 / 2 →
    stageBound F δ H q ≤
      32 / 27 * heightExpect F δ H q (fun K => (cofactorCount F q K : ℝ) ^ 3) / ((q : ℝ) - 2) ^ 3

end SchroederCovering


/-! Independent of candidate proofs: exact reviewed target definitions above, exact reviewed
Theorem 8 predicates below, and the three final conditional target stubs. Not a proof. -/
namespace SchroederCovering
open Finset

noncomputable def mertensProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))

/-- **External input (3.28):** `e^γ log x (1 - 1/(2 log² x)) < ∏_{p≤x} p/(p-1)` for `1 < x`. -/
def RosserSchoenfeldThm8Lower : Prop :=
  ∀ x : ℝ, 1 < x →
    Real.exp Real.eulerMascheroniConstant * Real.log x * (1 - 1 / (2 * Real.log x ^ 2)) <
      mertensProduct x

/-- **External input (3.29):** `∏_{p≤x} p/(p-1) < e^γ log x (1 + 1/(2 log² x))` for `286 ≤ x`. -/
def RosserSchoenfeldThm8Upper : Prop :=
  ∀ x : ℝ, 286 ≤ x →
    mertensProduct x <
      Real.exp Real.eulerMascheroniConstant * Real.log x * (1 + 1 / (2 * Real.log x ^ 2))


/-- **LCM-X** (coordinator challenge, 2026-10-25): every finite covering of `ℤ` by congruence classes with pairwise
distinct odd moduli `> 1` has the least common multiple of its moduli at least
`168131152814625 = 3^4·5^3·7^2·11^2·13·17·19·23·29`. No analytic hypothesis. -/
def oddCoverLcmStatement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.DistinctModuli → F.OddModuli → F.Covers →
    168131152814625 ≤ (Finset.univ : Finset (Fin F.size)).lcm F.m

theorem oddCoverLcm_holds : oddCoverLcmStatement := by sorry

end SchroederCovering
