import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq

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

/-- Division-free conditional cap hypothesis for an `n`-coordinate joint distribution `P`:
    for every coordinate `i`, index `c`, and earlier prefix `x_pre`, the joint mass of
    matching `x_pre` and `A i c (x i)` is at most `r i c` times the marginal mass of `x_pre`
    (identical verbatim to `F20261205T2Convex.Target.CondCapHyp`). -/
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

/-- A congruence class `(residue, modulus)` on `ℤ`. -/
abbrev Row := ℤ × ℕ

/-- Membership of `x : ℤ` in congruence class `(a, d)` (`d ∣ x - a`). -/
def InClass (c : Row) (x : ℤ) : Prop := (c.2 : ℤ) ∣ (x - c.1)

instance instDecidableInClass (c : Row) (x : ℤ) : Decidable (InClass c x) :=
  inferInstanceAs (Decidable ((c.2 : ℤ) ∣ (x - c.1)))

/-- A finite list of congruence classes covers every integer. -/
def CoversAllInt (S : List Row) : Prop :=
  ∀ x : ℤ, ∃ c ∈ S, InClass c x

/-- Every row has modulus strictly greater than `1`, and all moduli are pairwise distinct. -/
def DistinctModuliGtOne (S : List Row) : Prop :=
  (∀ c ∈ S, 1 < c.2) ∧ S.Pairwise (fun a b => a.2 ≠ b.2)

/-- Every row has odd modulus strictly greater than `1`, and all moduli are pairwise distinct. -/
def DistinctOddModuliGtOne (S : List Row) : Prop :=
  (∀ c ∈ S, 1 < c.2 ∧ Odd c.2) ∧ S.Pairwise (fun a b => a.2 ≠ b.2)

/-- A valid finite head-prime tuple: `n` pairwise distinct odd primes `p ≥ 3`. -/
def ValidHeadPrimes {n : ℕ} (P : Fin n → ℕ) : Prop :=
  (∀ i : Fin n, (P i).Prime ∧ 3 ≤ P i) ∧ Function.Injective P

/-- Concrete head prime tuple `H = {3, 5}`. -/
def headPrimes35 : Fin 2 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 5

/-- Concrete head prime tuple `H = {3, 5, 7}`. -/
def headPrimes357 : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 7

/-- Computable `p`-adic exponent of `d` capped at `h`: largest `e ≤ h` with `p ^ e ∣ d`. -/
def cappedVal (p h d : ℕ) : ℕ :=
  ((Finset.range (h + 1)).filter (fun e => p ^ e ∣ d)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ h), by simp⟩⟩

/-- Head-prime power part of `d` relative to `(P, H)`. -/
def headPart {n : ℕ} (P H : Fin n → ℕ) (d : ℕ) : ℕ :=
  ∏ i : Fin n, (P i) ^ (cappedVal (P i) (H i) d)

/-- Exterior cofactor of `d` after dividing out `headPart P H d`. -/
def extPart {n : ℕ} (P H : Fin n → ℕ) (d : ℕ) : ℕ :=
  d / headPart P H d

/-- A row `c` is a pure `p`-power row `p ^ e` with `1 ≤ e ≤ h`. -/
def isPurePowRow (p h : ℕ) (c : Row) : Prop :=
  ∃ e ∈ Finset.Icc 1 h, c.2 = p ^ e

instance instDecidableIsPurePowRow (p h : ℕ) (c : Row) : Decidable (isPurePowRow p h c) := by
  unfold isPurePowRow
  infer_instance

/-- Pure `p`-power surviving residues in `Fin (p ^ h)`: residues avoiding every row `c ∈ S`
    whose modulus is a pure power `p ^ e` with `1 ≤ e ≤ h`. -/
def primeSurvivors (p h : ℕ) (S : List Row) : Finset (Fin (p ^ h)) :=
  Finset.univ.filter (fun t =>
    ∀ c ∈ S, ¬ (isPurePowRow p h c ∧ InClass c (t.val : ℤ)))

/-- Finite subtype of pure `p`-power surviving residues `B_p ⊆ Fin (p ^ h)`. -/
abbrev PrimeSurv (p h : ℕ) (S : List Row) :=
  {t : Fin (p ^ h) // t ∈ primeSurvivors p h S}

/-- Uniform probability distribution over any nonempty finite type `α`. -/
def uniformFinProb {α : Type*} [Fintype α] (hne : 0 < Fintype.card α) : FinProb α where
  pmf _ := 1 / (Fintype.card α : ℚ)
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr hne
    field_simp [ne_of_gt hpos]

/-- Independent product probability distribution on a finite dependent product `∀ i : Fin n, α i`. -/
def finProbPi {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)]
    (μ : ∀ i : Fin n, FinProb (α i)) : FinProb (∀ i : Fin n, α i) where
  pmf x := ∏ i : Fin n, (μ i).pmf (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (μ i).nonneg (x i))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i y => (μ i).pmf y)]
    exact Finset.prod_eq_one (fun i _ => (μ i).sum_eq_one)

/-- Uniform probability measure `ν_p` on the pure `p`-power survivor space `PrimeSurv p h S`. -/
def primeSurvProb {p h : ℕ} {S : List Row}
    (hne : 0 < (primeSurvivors p h S).card) : FinProb (PrimeSurv p h S) :=
  uniformFinProb (by simpa [Fintype.card_coe] using hne)

/-- Uniform CRT product probability measure `ν_H = ⨂_{i} ν_{P i}` on `B_H = ∏_{i} B_{P i}`. -/
def crtFibreMeasure {n : ℕ} {P H : Fin n → ℕ} {S : List Row}
    (hne : ∀ i : Fin n, 0 < (primeSurvivors (P i) (H i) S).card) :
    FinProb (∀ i : Fin n, PrimeSurv (P i) (H i) S) :=
  finProbPi (fun i => primeSurvProb (hne i))

/-- A row `c` is a pure head-prime power row `(P i) ^ e` (`1 ≤ e ≤ H i`). -/
def isPureHeadRow {n : ℕ} (P H : Fin n → ℕ) (c : Row) : Prop :=
  ∃ i : Fin n, ∃ e ∈ Finset.Icc 1 (H i), c.2 = (P i) ^ e

instance instDecidableIsPureHeadRow {n : ℕ} (P H : Fin n → ℕ) (c : Row) :
    Decidable (isPureHeadRow P H c) := by
  unfold isPureHeadRow
  infer_instance

/-- A row `c` is fully supported on the head primes up to heights `H`. -/
def isHeadSupported {n : ℕ} (P H : Fin n → ℕ) (c : Row) : Prop :=
  c.2 ∣ ∏ i : Fin n, (P i) ^ (H i)

instance instDecidableIsHeadSupported {n : ℕ} (P H : Fin n → ℕ) (c : Row) :
    Decidable (isHeadSupported P H c) := by
  unfold isHeadSupported
  infer_instance

/-- A row `c` is `H`-mixed: supported on `H` and not a pure single-prime power in `H`. -/
def isHeadMixedRow {n : ℕ} (P H : Fin n → ℕ) (c : Row) : Prop :=
  isHeadSupported P H c ∧ ¬ isPureHeadRow P H c

instance instDecidableIsHeadMixedRow {n : ℕ} (P H : Fin n → ℕ) (c : Row) :
    Decidable (isHeadMixedRow P H c) := by
  unfold isHeadMixedRow
  infer_instance

/-- Row `c` is active on head CRT fibre `x ∈ B_H` if every head prime-power projection matches. -/
def rowActiveOnFibre {n : ℕ} (P H : Fin n → ℕ) (S : List Row) (c : Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : Prop :=
  ∀ i : Fin n, InClass (c.1, (P i) ^ (cappedVal (P i) (H i) c.2)) ((x i).val.val : ℤ)

instance instDecidableRowActiveOnFibre {n : ℕ} (P H : Fin n → ℕ) (S : List Row) (c : Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : Decidable (rowActiveOnFibre P H S c x) := by
  unfold rowActiveOnFibre
  infer_instance

/-- Head-mixed hit event `M_H ⊆ B_H`: fibre `x` is hit by at least one `H`-mixed row of `S`. -/
def hitHeadMixed {n : ℕ} (P H : Fin n → ℕ) (S : List Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : Prop :=
  ∃ c ∈ S, isHeadMixedRow P H c ∧ rowActiveOnFibre P H S c x

instance instDecidableHitHeadMixed {n : ℕ} (P H : Fin n → ℕ) (S : List Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : Decidable (hitHeadMixed P H S x) := by
  unfold hitHeadMixed
  infer_instance

/-- Live head survivor fibre `G_H = B_H \ M_H`. -/
def liveHeadFibre {n : ℕ} (P H : Fin n → ℕ) (S : List Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : Prop :=
  ¬ hitHeadMixed P H S x

instance instDecidableLiveHeadFibre {n : ℕ} (P H : Fin n → ℕ) (S : List Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : Decidable (liveHeadFibre P H S x) := by
  unfold liveHeadFibre
  infer_instance

/-- Exterior-bearing rows of `S` that are active on head CRT fibre `x`. -/
def activeExtRows {n : ℕ} (P H : Fin n → ℕ) (S : List Row)
    (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S) : List Row :=
  S.filter (fun c => decide (¬ isHeadSupported P H c ∧ rowActiveOnFibre P H S c x))

/-! ## The Five Bridge Propositions -/

/-- Property 1: Exact CRT period factorization of any finite odd distinct family `S`
    against any finite head prime tuple `P`: constructs heights `H` and coprime exterior period `L`. -/
def CRTPeriodFactorizationProp : Prop :=
  ∀ {n : ℕ} (P : Fin n → ℕ) (S : List Row),
    ValidHeadPrimes P →
    DistinctOddModuliGtOne S →
    ∃ (H : Fin n → ℕ) (L : ℕ),
      0 < L
      ∧ (∀ i : Fin n, Nat.Coprime (P i) L)
      ∧ (∀ c ∈ S, c.2 ∣ (∏ i : Fin n, (P i) ^ (H i)) * L)
      ∧ (∀ c ∈ S,
          c.2 = headPart P H c.2 * extPart P H c.2
          ∧ extPart P H c.2 ∣ L
          ∧ (∀ i : Fin n, Nat.Coprime (P i) (extPart P H c.2))
          ∧ (isHeadSupported P H c ↔ extPart P H c.2 = 1))

/-- Property 2: Per-prime pure-power survivor lower bounds and cylinder mass caps under `ν_p`,
    including the sharp `3 ∉ S` bound `∑_{e=1}^h ν_3(3^e-cyl) ≤ 3/5`. -/
def PrimeSurvivorCapProp : Prop :=
  ∀ (S : List Row), DistinctOddModuliGtOne S →
    (∀ (p h : ℕ), p.Prime → 3 ≤ p →
      (p - 2) * p ^ h + 1 ≤ (p - 1) * (primeSurvivors p h S).card
      ∧ (∀ (hne : 0 < (primeSurvivors p h S).card) (e : ℕ) (_he : e ≤ h) (a : ℤ),
          (primeSurvProb hne).prob (fun t => InClass (a, p ^ e) (t.val.val : ℤ))
            ≤ if e = 0 then 1 else (((p : ℚ) - 1) / ((p : ℚ) - 2)) / (p : ℚ) ^ e)
      ∧ (∀ (hne : 0 < (primeSurvivors p h S).card) (a : ℕ → ℤ),
          ∑ e ∈ Finset.Icc 1 h,
            (primeSurvProb hne).prob (fun t => InClass (a e, p ^ e) (t.val.val : ℤ))
            ≤ 1 / ((p : ℚ) - 2)))
    ∧ ((∀ c ∈ S, c.2 ≠ 3) →
        ∀ (h : ℕ),
          (1 ≤ h → 5 * 3 ^ (h - 1) + 1 ≤ 2 * (primeSurvivors 3 h S).card)
          ∧ (∀ (hne : 0 < (primeSurvivors 3 h S).card) (a : ℕ → ℤ),
              ∑ e ∈ Finset.Icc 1 h,
                (primeSurvProb hne).prob (fun t => InClass (a e, 3 ^ e) (t.val.val : ℤ))
                ≤ 3 / 5))

/-- Property 3: Product measures satisfy `CondCapHyp` (exact type from `F20261205T2Convex.Target`),
    and specifically the uniform CRT fibre measure `crtFibreMeasure` on `B_H` satisfies
    `CondCapHyp` for the active-row coordinate events of any odd distinct family `S`. -/
def CRTProductCondCapProp : Prop :=
  (∀ (n : ℕ) (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (ι : Type) (μ : ∀ i : Fin n, FinProb (α i))
      (A : ∀ i : Fin n, ι → α i → Prop) [∀ i c, DecidablePred (A i c)]
      (r : Fin n → ι → ℚ),
      (∀ i c, (μ i).prob (A i c) ≤ r i c) →
      CondCapHyp (finProbPi μ) A r)
  ∧ (∀ (n : ℕ) (P H : Fin n → ℕ) (S : List Row),
      ValidHeadPrimes P →
      DistinctOddModuliGtOne S →
      ∀ (hne : ∀ i : Fin n, 0 < (primeSurvivors (P i) (H i) S).card),
        let A : ∀ i : Fin n, Fin S.length → PrimeSurv (P i) (H i) S → Prop :=
          fun i idx t => InClass ((S.get idx).1, (P i) ^ (cappedVal (P i) (H i) (S.get idx).2))
            (t.val.val : ℤ)
        let r : Fin n → Fin S.length → ℚ :=
          fun i idx =>
            if cappedVal (P i) (H i) (S.get idx).2 = 0 then 1
            else (((P i : ℚ) - 1) / ((P i : ℚ) - 2)) /
              ((P i : ℚ) ^ (cappedVal (P i) (H i) (S.get idx).2))
        (∀ i idx, 0 ≤ r i idx ∧ r i idx ≤ 1)
        ∧ CondCapHyp (crtFibreMeasure hne) A r)

/-- Property 4: Live-fibre CRT covering & uncovered probability decomposition.
    On every live fibre `x ∈ G_H` of any distinct-moduli covering `S` of `ℤ` (including any
    odd distinct covering, since `DistinctOddModuliGtOne S → DistinctModuliGtOne S`), the active
    exterior rows cover all of `ℤ`, leave zero uncovered probability under every `FinProb (Fin L)`,
    obey the 3-way exterior covering decomposition `1 ≤ P(E_1) + P(E_2) + P(E_3)`, and have
    exterior reciprocal sum `≥ 1`. -/
def LiveFibreExteriorDecompProp : Prop :=
  ∀ {n : ℕ} (P H : Fin n → ℕ) (L : ℕ) (S : List Row),
    ValidHeadPrimes P →
    0 < L →
    (∀ i : Fin n, Nat.Coprime (P i) L) →
    CoversAllInt S →
    DistinctModuliGtOne S →
    (∀ c ∈ S, c.2 ∣ (∏ i : Fin n, (P i) ^ (H i)) * L) →
    ∀ (x : ∀ i : Fin n, PrimeSurv (P i) (H i) S),
      liveHeadFibre P H S x →
      (∀ y : ℤ, ∃ c ∈ activeExtRows P H S x,
        1 < extPart P H c.2 ∧ extPart P H c.2 ∣ L ∧ InClass (c.1, extPart P H c.2) y)
      ∧ (∀ (μ_ext : FinProb (Fin L)),
          μ_ext.prob (fun y =>
            ∀ c ∈ activeExtRows P H S x, ¬ InClass (c.1, extPart P H c.2) (y.val : ℤ)) = 0
          ∧ (∀ (Q1 Q2 Q3 : Row → Prop) [DecidablePred Q1] [DecidablePred Q2] [DecidablePred Q3],
              (∀ c ∈ activeExtRows P H S x, Q1 c ∨ Q2 c ∨ Q3 c) →
              1 ≤ μ_ext.prob (fun y =>
                    ∃ c ∈ activeExtRows P H S x, Q1 c ∧ InClass (c.1, extPart P H c.2) (y.val : ℤ))
                + μ_ext.prob (fun y =>
                    ∃ c ∈ activeExtRows P H S x, Q2 c ∧ InClass (c.1, extPart P H c.2) (y.val : ℤ))
                + μ_ext.prob (fun y =>
                    ∃ c ∈ activeExtRows P H S x, Q3 c ∧ InClass (c.1, extPart P H c.2) (y.val : ℤ))))
      ∧ (1 ≤ ∑ idx : Fin (activeExtRows P H S x).length,
            (1 : ℚ) / (extPart P H ((activeExtRows P H S x).get idx).2 : ℚ))

/-- Property 5: Concrete covering-system head-mixed measure bounds:
    - General `n`-prime head-mixed union bound `ν_H(M_H) ≤ ∏ (1 + 1/(p-2)) - 1 - ∑ 1/(p-2)`,
    - Concrete `H = {3, 5}` bound `ν_{3,5}(M_{3,5}) ≤ 1/3` (`ν_{3,5}(G_{3,5}) ≥ 2/3`),
    - Concrete `H = {3, 5, 7}` sharp bilinear bound `ν_{3,5,7}(M_{3,5,7}) ≤ 28/45`
      (`ν_{3,5,7}(G_{3,5,7}) ≥ 17/45`) covering all `H : Fin 3 → ℕ` and both `3 ∈ S` and `3 ∉ S`. -/
def HeadMixedBoundsProp : Prop :=
  ∀ (S : List Row), DistinctOddModuliGtOne S →
    (∀ {n : ℕ} (P H : Fin n → ℕ),
      ValidHeadPrimes P →
      ∀ (hne : ∀ i : Fin n, 0 < (primeSurvivors (P i) (H i) S).card),
        (crtFibreMeasure hne).prob (hitHeadMixed P H S)
          ≤ (∏ i : Fin n, (1 + 1 / ((P i : ℚ) - 2))) - 1
            - ∑ i : Fin n, 1 / ((P i : ℚ) - 2))
    ∧ (∀ (H : Fin 2 → ℕ)
        (hne : ∀ i : Fin 2, 0 < (primeSurvivors (headPrimes35 i) (H i) S).card),
        (crtFibreMeasure hne).prob (hitHeadMixed headPrimes35 H S) ≤ 1 / 3
        ∧ 2 / 3 ≤ (crtFibreMeasure hne).prob (liveHeadFibre headPrimes35 H S))
    ∧ (∀ (H : Fin 3 → ℕ)
        (hne : ∀ i : Fin 3, 0 < (primeSurvivors (headPrimes357 i) (H i) S).card),
        (crtFibreMeasure hne).prob (hitHeadMixed headPrimes357 H S) ≤ 28 / 45
        ∧ 17 / 45 ≤ (crtFibreMeasure hne).prob (liveHeadFibre headPrimes357 H S))

/-! ## Compiled Local Non-Vacuity & Sanity Fixtures -/

def fixtureSampleOddRows : List Row :=
  [(0, 3), (1, 9), (2, 5), (3, 15), (4, 7), (5, 35)]

theorem fixture_valid_head_primes_35 : ValidHeadPrimes headPrimes35 := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨by norm_num [headPrimes35], by decide⟩
    · exact ⟨by norm_num [headPrimes35], by decide⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [headPrimes35] at h ⊢

theorem fixture_valid_head_primes_357 : ValidHeadPrimes headPrimes357 := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨by norm_num [headPrimes357], by decide⟩
    · exact ⟨by norm_num [headPrimes357], by decide⟩
    · exact ⟨by norm_num [headPrimes357], by decide⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [headPrimes357] at h ⊢

theorem fixture_sample_odd_rows_valid : DistinctOddModuliGtOne fixtureSampleOddRows := by
  refine ⟨?_, by decide⟩
  intro c hc
  simp only [fixtureSampleOddRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, ⟨1, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨4, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨2, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨7, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨3, by norm_num⟩⟩
  · exact ⟨by norm_num, ⟨17, by norm_num⟩⟩

theorem fixture_cappedVal_and_survivors :
    cappedVal 3 2 45 = 2
    ∧ cappedVal 5 2 45 = 1
    ∧ cappedVal 7 2 45 = 0
    ∧ (primeSurvivors 3 2 fixtureSampleOddRows).card = 5
    ∧ (primeSurvivors 5 1 fixtureSampleOddRows).card = 4 := by
  decide

theorem fixture_covers_all_int_nonvacuous :
    CoversAllInt [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)] := by
  intro x
  have hmod : (x % 12 = 0 ∨ x % 12 = 1 ∨ x % 12 = 2 ∨ x % 12 = 3 ∨
      x % 12 = 4 ∨ x % 12 = 5 ∨ x % 12 = 6 ∨ x % 12 = 7 ∨
      x % 12 = 8 ∨ x % 12 = 9 ∨ x % 12 = 10 ∨ x % 12 = 11) := by omega
  rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(0, 2), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(1, 4), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 3), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(5, 6), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(7, 12), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 3), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(0, 2), by simp, by simp only [InClass]; omega⟩
  · exact ⟨(5, 6), by simp, by simp only [InClass]; omega⟩

/-- Concrete witness proving every premise of `LiveFibreExteriorDecompProp` is jointly satisfiable
    using Erdős's classic distinct-moduli cover `[(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]`
    with head prime `H = {3}` (`P = ![3]`, `H = ![1]`, `L = 4`) and live fibre `x = 1 (mod 3)`. -/
theorem fixture_erdos_cover_live_fibre_nonvacuous :
    let S : List Row := [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)]
    let P : Fin 1 → ℕ := fun _ => 3
    let H : Fin 1 → ℕ := fun _ => 1
    ValidHeadPrimes P
    ∧ 0 < 4
    ∧ (∀ i : Fin 1, Nat.Coprime (P i) 4)
    ∧ CoversAllInt S
    ∧ DistinctModuliGtOne S
    ∧ (∀ c ∈ S, c.2 ∣ (∏ i : Fin 1, (P i) ^ (H i)) * 4)
    ∧ (∃ x : (∀ i : Fin 1, PrimeSurv (P i) (H i) S), liveHeadFibre P H S x) := by
  refine ⟨?_, by decide, ?_, fixture_covers_all_int_nonvacuous, ?_, ?_, ?_⟩
  · refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun i j _ => Subsingleton.elim i j⟩
  · intro _; dsimp only; decide
  · refine ⟨by decide, by decide⟩
  · decide
  · have hx1 : (⟨1, by decide⟩ : Fin (3 ^ 1)) ∈
        primeSurvivors 3 1 [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)] := by decide
    have hnomix : ∀ c ∈ [(0, 2), (0, 3), (1, 4), (5, 6), (7, 12)],
        ¬ isHeadMixedRow (fun _ : Fin 1 => 3) (fun _ : Fin 1 => 1) c := by decide
    refine ⟨fun _ => ⟨⟨1, by norm_num⟩, hx1⟩, ?_⟩
    rintro ⟨c, hc, hmix, _⟩
    exact hnomix c hc hmix

end E7
