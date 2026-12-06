import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Modified Stage-7 Missing-7 Finite-Fibre Mass Lemma

Independent cross-family Lean 4.34.0 formalization of the finite-fibre capped
subprobability mass lemma at Stage 7 (prime `p = 7`, density cap `C7 = 3 / 2`)
when exact modulus `7` is absent (`7 ∉ M`).

Scope note:
This file proves the finite-fibre mass, loss, phase-transition, and comonotone
zero-weight domination lemmas on `Fin N`, `Fin 7` (depth 1, mod 7), and
`Fin 49` (depth 2, mod 49). It does NOT formalize the end-to-end 9-prime
Claim C cascade (`q3 ∉ M → ω(Q) ≥ 10`).
-/

namespace MissingSevenFibre

open scoped BigOperators

/-- Stage-7 kernel density cap `C_7 = (7 - 1) / (7 - 1 - 2) = 6 / 4 = 3 / 2`. -/
def C7 : ℚ := 3 / 2

/-- Depth-1 level cap `C_7 / 7 = 3 / 14`. -/
def level1Cap : ℚ := 3 / 14

/-- Shell-1 weight `C_7 * 6 / 49 = 9 / 49`. -/
def shell1Weight : ℚ := 9 / 49

/-- Depth-2 tail weight `C_7 / 49 = 3 / 98`. -/
def depth2TailWeight : ℚ := 3 / 98

/-- Zero-atom weight `w_0(M) = M - 3 / 14` in the Stage-7 subprobability run. -/
def zeroWeight (M : ℚ) : ℚ := M - level1Cap

/-- Normalized Haar mass of a density `k` on `Fin N`. -/
def fibreMass (N : ℕ) (k : Fin N → ℚ) : ℚ :=
  (∑ x : Fin N, k x) / (N : ℚ)

/-- Stage-7 loss `1 - fibreMass N k`. -/
def stageLoss (N : ℕ) (k : Fin N → ℚ) : ℚ :=
  1 - fibreMass N k

/-- An admissible subprobability density on `Fin N` with cap `C`, supported on `S`. -/
structure AdmissibleDensity (N : ℕ) (C : ℚ) (S : Finset (Fin N)) (k : Fin N → ℚ) : Prop where
  nonneg : ∀ x : Fin N, 0 ≤ k x
  le_cap : ∀ x : Fin N, k x ≤ C
  support : ∀ x : Fin N, x ∉ S → k x = 0
  mass_le_one : fibreMass N k ≤ 1

/-- The optimal uniform capped density supported on `S ⊆ Fin N`. -/
noncomputable def optDensity (N : ℕ) (C : ℚ) (S : Finset (Fin N)) (x : Fin N) : ℚ :=
  if x ∈ S then min C ((N : ℚ) / (S.card : ℚ)) else 0

/-! ### Part 1: General Finite-Fibre Capped Subprobability Mass Lemma (`Fin N`) -/

lemma sum_eq_sum_support {N : ℕ} {C : ℚ} {S : Finset (Fin N)} {k : Fin N → ℚ}
    (hk : AdmissibleDensity N C S k) :
    (∑ x : Fin N, k x) = ∑ x ∈ S, k x := by
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro x _ hx
  exact hk.support x hx

/-- Upper bound: no admissible density supported on `S` exceeds `min 1 (C * |S| / N)`. -/
theorem fibreMass_le_opt {N : ℕ} (hN : 0 < N) {C : ℚ} {S : Finset (Fin N)} {k : Fin N → ℚ}
    (hk : AdmissibleDensity N C S k) :
    fibreMass N k ≤ min 1 (C * (S.card : ℚ) / (N : ℚ)) := by
  apply le_min hk.mass_le_one
  unfold fibreMass
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  rw [sum_eq_sum_support hk]
  have hsum : (∑ x ∈ S, k x) ≤ C * (S.card : ℚ) := by
    calc
      (∑ x ∈ S, k x) ≤ ∑ _x ∈ S, C := Finset.sum_le_sum (fun x _ => hk.le_cap x)
      _ = (S.card : ℚ) * C := by simp
      _ = C * (S.card : ℚ) := by ring
  exact div_le_div_of_nonneg_right hsum hNpos.le

/-- Exact surviving mass of `optDensity`. -/
theorem fibreMass_optDensity {N : ℕ} (hN : 0 < N) (C : ℚ) (S : Finset (Fin N)) :
    fibreMass N (optDensity N C S) = min 1 (C * (S.card : ℚ) / (N : ℚ)) := by
  unfold fibreMass optDensity
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℚ) ≠ 0 := hNpos.ne'
  by_cases hS : S.card = 0
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSempty
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero, zero_div,
      Finset.card_empty, Nat.cast_zero, mul_zero]
    symm
    exact min_eq_right (by norm_num)
  · have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    have hSne : (S.card : ℚ) ≠ 0 := hSpos.ne'
    have hsum : (∑ x : Fin N, if x ∈ S then min C ((N : ℚ) / (S.card : ℚ)) else 0) =
        (S.card : ℚ) * min C ((N : ℚ) / (S.card : ℚ)) := by
      rw [← Finset.sum_filter]
      simp
    rw [hsum]
    by_cases hle : C ≤ (N : ℚ) / (S.card : ℚ)
    · rw [min_eq_left hle]
      have h1 : C * (S.card : ℚ) / (N : ℚ) ≤ 1 := by
        rw [div_le_one hNpos]
        have := (le_div_iff₀ hSpos).mp hle
        linarith
      rw [min_eq_right h1]
      ring
    · push Not at hle
      rw [min_eq_right hle.le]
      have h1 : 1 ≤ C * (S.card : ℚ) / (N : ℚ) := by
        rw [one_le_div hNpos]
        have := (div_lt_iff₀ hSpos).mp hle
        linarith
      rw [min_eq_left h1]
      field_simp [hNne, hSne]

/-- `optDensity` is an admissible subprobability density. -/
theorem optDensity_admissible {N : ℕ} (hN : 0 < N) {C : ℚ} (hC : 0 ≤ C) (S : Finset (Fin N)) :
    AdmissibleDensity N C S (optDensity N C S) where
  nonneg x := by
    unfold optDensity
    split_ifs
    · apply le_min hC
      exact div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg S.card)
    · exact le_refl 0
  le_cap x := by
    unfold optDensity
    split_ifs
    · exact min_le_left _ _
    · exact hC
  support x hx := by
    unfold optDensity
    simp [hx]
  mass_le_one := by
    rw [fibreMass_optDensity hN C S]
    exact min_le_left _ _

/-- Exact minimum stage loss in terms of the covered set `E = Sᶜ`. -/
theorem stageLoss_optDensity {N : ℕ} (hN : 0 < N) (C : ℚ) (E : Finset (Fin N)) :
    stageLoss N (optDensity N C Eᶜ) = max 0 (C * (E.card : ℚ) / (N : ℚ) - (C - 1)) := by
  unfold stageLoss
  rw [fibreMass_optDensity hN C Eᶜ]
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℚ) ≠ 0 := hNpos.ne'
  have hcard : (Eᶜ.card : ℚ) = (N : ℚ) - (E.card : ℚ) := by
    have h1 : Eᶜ.card + E.card = N := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    have h2 : (Eᶜ.card : ℚ) + (E.card : ℚ) = (N : ℚ) := by exact_mod_cast h1
    linarith
  rw [hcard]
  have hident : 1 - C * ((N : ℚ) - (E.card : ℚ)) / (N : ℚ) =
      C * (E.card : ℚ) / (N : ℚ) - (C - 1) := by
    field_simp [hNne]
    ring
  by_cases h : (1 : ℚ) ≤ C * ((N : ℚ) - (E.card : ℚ)) / (N : ℚ)
  · rw [min_eq_left h, sub_self]
    symm
    apply max_eq_left
    linarith
  · push Not at h
    rw [min_eq_right h.le, hident]
    symm
    apply max_eq_right
    linarith

/-- Lower bound: every admissible density avoiding `E` incurs at least the optimal stage loss. -/
theorem stageLoss_ge_opt {N : ℕ} (hN : 0 < N) (C : ℚ)
    {E : Finset (Fin N)} {k : Fin N → ℚ} (hk : AdmissibleDensity N C Eᶜ k) :
    max 0 (C * (E.card : ℚ) / (N : ℚ) - (C - 1)) ≤ stageLoss N k := by
  rw [← stageLoss_optDensity hN C E]
  unfold stageLoss
  have hle := fibreMass_le_opt hN hk
  rw [← fibreMass_optDensity hN C Eᶜ] at hle
  linarith

/-! ### Part 2: Depth-1 Missing-7 Stage-7 Table and Comonotone Domination (`Fin 7`) -/

lemma C7_nonneg : (0 : ℚ) ≤ C7 := by unfold C7; norm_num

/-- Depth-1 optimal surviving mass formula for `E ⊆ Fin 7`. -/
theorem depth1_optMass_eq (E : Finset (Fin 7)) :
    fibreMass 7 (optDensity 7 C7 Eᶜ) = min 1 (3 * (7 - (E.card : ℚ)) / 14) := by
  rw [fibreMass_optDensity (by decide) C7 Eᶜ]
  have hcard : (Eᶜ.card : ℚ) = 7 - (E.card : ℚ) := by
    have h1 : Eᶜ.card + E.card = 7 := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    have h2 : (Eᶜ.card : ℚ) + (E.card : ℚ) = 7 := by exact_mod_cast h1
    linarith
  rw [hcard]
  unfold C7
  congr 1
  ring

/-- Exact missing-7 Depth-1 zero-weight table for `m = |E| ∈ {0, 1, 2, 3, 4}`. -/
theorem depth1_zeroWeight_m0 (E : Finset (Fin 7)) (hE : E.card = 0) :
    fibreMass 7 (optDensity 7 C7 Eᶜ) = 1 ∧
    stageLoss 7 (optDensity 7 C7 Eᶜ) = 0 ∧
    zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 11 / 14 := by
  rw [depth1_optMass_eq, hE]
  unfold stageLoss zeroWeight level1Cap
  rw [depth1_optMass_eq, hE]
  norm_num

theorem depth1_zeroWeight_m1 (E : Finset (Fin 7)) (hE : E.card = 1) :
    fibreMass 7 (optDensity 7 C7 Eᶜ) = 1 ∧
    stageLoss 7 (optDensity 7 C7 Eᶜ) = 0 ∧
    zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 11 / 14 := by
  rw [depth1_optMass_eq, hE]
  unfold stageLoss zeroWeight level1Cap
  rw [depth1_optMass_eq, hE]
  norm_num

theorem depth1_zeroWeight_m2 (E : Finset (Fin 7)) (hE : E.card = 2) :
    fibreMass 7 (optDensity 7 C7 Eᶜ) = 1 ∧
    stageLoss 7 (optDensity 7 C7 Eᶜ) = 0 ∧
    zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 11 / 14 := by
  rw [depth1_optMass_eq, hE]
  unfold stageLoss zeroWeight level1Cap
  rw [depth1_optMass_eq, hE]
  norm_num

theorem depth1_zeroWeight_m3 (E : Finset (Fin 7)) (hE : E.card = 3) :
    fibreMass 7 (optDensity 7 C7 Eᶜ) = 6 / 7 ∧
    stageLoss 7 (optDensity 7 C7 Eᶜ) = 1 / 7 ∧
    zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 9 / 14 := by
  rw [depth1_optMass_eq, hE]
  unfold stageLoss zeroWeight level1Cap
  rw [depth1_optMass_eq, hE]
  norm_num

theorem depth1_zeroWeight_m4 (E : Finset (Fin 7)) (hE : E.card = 4) :
    fibreMass 7 (optDensity 7 C7 Eᶜ) = 9 / 14 ∧
    stageLoss 7 (optDensity 7 C7 Eᶜ) = 5 / 14 ∧
    zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 3 / 7 := by
  rw [depth1_optMass_eq, hE]
  unfold stageLoss zeroWeight level1Cap
  rw [depth1_optMass_eq, hE]
  norm_num

/-- Edge cases `m = 5, 6, 7` on `Fin 7`. -/
theorem depth1_zeroWeight_edge_cases (E : Finset (Fin 7)) :
    (E.card = 5 → fibreMass 7 (optDensity 7 C7 Eᶜ) = 3 / 7 ∧
      zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 3 / 14) ∧
    (E.card = 6 → fibreMass 7 (optDensity 7 C7 Eᶜ) = 3 / 14 ∧
      zeroWeight (fibreMass 7 (optDensity 7 C7 Eᶜ)) = 0) ∧
    (E.card = 7 → fibreMass 7 (optDensity 7 C7 Eᶜ) = 0 ∧
      stageLoss 7 (optDensity 7 C7 Eᶜ) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hE; unfold zeroWeight level1Cap; rw [depth1_optMass_eq, hE]; norm_num
  · intro hE; unfold zeroWeight level1Cap; rw [depth1_optMass_eq, hE]; norm_num
  · intro hE; unfold stageLoss; rw [depth1_optMass_eq, hE]; norm_num

/-- Depth-1 comonotone domination on `Fin 7` for any admissible density and any target `y0`. -/
theorem depth1_comonotone_domination {S : Finset (Fin 7)} {k : Fin 7 → ℚ}
    (hk : AdmissibleDensity 7 C7 S k) (y0 : Fin 7) {f0 f1 : ℚ} (hf : f0 ≤ f1) :
    (∑ x : Fin 7, k x * (if x = y0 then f1 else f0)) / 7 ≤
      zeroWeight (fibreMass 7 k) * f0 + level1Cap * f1 := by
  have hsplit : (∑ x : Fin 7, k x * (if x = y0 then f1 else f0)) =
      (∑ x : Fin 7, k x) * f0 + k y0 * (f1 - f0) := by
    have hpt : ∀ x : Fin 7, k x * (if x = y0 then f1 else f0) =
        k x * f0 + (if x = y0 then k x * (f1 - f0) else 0) := by
      intro x; split_ifs <;> ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  rw [hsplit]
  have hy : k y0 ≤ 3 / 2 := hk.le_cap y0
  unfold zeroWeight fibreMass level1Cap
  nlinarith

/-! ### Part 3: Depth-2 Missing-7 Finite-Fibre Mass & Comonotone Domination (`Fin 49`) -/

/-- Canonical reduction `ℤ/49ℤ → ℤ/7ℤ`. -/
def proj7 (x : Fin 49) : Fin 7 :=
  ⟨x.val % 7, Nat.mod_lt x.val (by decide)⟩

/-- Each mod-7 fibre in `Fin 49` has cardinality exactly 7. -/
lemma card_fibre_proj7 (i : Fin 7) :
    (Finset.univ.filter (fun x : Fin 49 => proj7 x = i)).card = 7 := by
  fin_cases i <;> decide

/-- Depth-2 fibre mass bound: any mod-7 fibre carries mass at most `3 / 14`. -/
theorem depth2_fibre_mass_le {S : Finset (Fin 49)} {k : Fin 49 → ℚ}
    (hk : AdmissibleDensity 49 C7 S k) (i : Fin 7) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = i), k x) / 49 ≤ level1Cap := by
  have hsum : (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = i), k x) ≤ 7 * C7 := by
    calc
      (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = i), k x)
          ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = i), C7 :=
        Finset.sum_le_sum (fun x _ => hk.le_cap x)
      _ = ((Finset.univ.filter (fun x : Fin 49 => proj7 x = i)).card : ℚ) * C7 := by simp
      _ = 7 * C7 := by rw [card_fibre_proj7]; norm_num
  unfold C7 level1Cap at *
  linarith

/-- Depth-2 point mass bound: any single mod-49 class carries mass at most `3 / 98`. -/
theorem depth2_point_mass_le {S : Finset (Fin 49)} {k : Fin 49 → ℚ}
    (hk : AdmissibleDensity 49 C7 S k) (y0 : Fin 49) :
    k y0 / 49 ≤ depth2TailWeight := by
  have hy : k y0 ≤ C7 := hk.le_cap y0
  unfold C7 depth2TailWeight at *
  linarith

/-- Depth-2 truncated run payoff at target `y0 : Fin 49`. -/
def run2Payoff (f0 f1 f2 : ℚ) (y0 x : Fin 49) : ℚ :=
  if x = y0 then f2 else if proj7 x = proj7 y0 then f1 else f0

/-- Exact weight partition identity `w_0(M) + 9/49 + 3/98 = M`. -/
lemma depth2_weights_sum (M : ℚ) :
    zeroWeight M + shell1Weight + depth2TailWeight = M := by
  unfold zeroWeight level1Cap shell1Weight depth2TailWeight
  ring

/-- Depth-2 comonotone domination on `Fin 49`:
for ANY admissible density `k`, ANY target `y0 : Fin 49`, and ANY non-decreasing
payoff `f0 ≤ f1 ≤ f2`, the expectation is bounded by the extremal subprobability
with weights `(zeroWeight M, 9/49, 3/98)`. -/
theorem depth2_comonotone_domination {S : Finset (Fin 49)} {k : Fin 49 → ℚ}
    (hk : AdmissibleDensity 49 C7 S k) (y0 : Fin 49) {f0 f1 f2 : ℚ}
    (hf01 : f0 ≤ f1) (hf12 : f1 ≤ f2) :
    (∑ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x) / 49 ≤
      zeroWeight (fibreMass 49 k) * f0 + shell1Weight * f1 + depth2TailWeight * f2 := by
  have hpt : ∀ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x =
      k x * f0 +
      (if proj7 x = proj7 y0 then k x * (f1 - f0) else 0) +
      (if x = y0 then k x * (f2 - f1) else 0) := by
    intro x
    unfold run2Payoff
    by_cases hxy : x = y0
    · subst hxy
      simp only [↓reduceIte]
      ring
    · by_cases hp : proj7 x = proj7 y0
      · simp only [hxy, hp, ↓reduceIte]
        ring
      · simp only [hxy, hp, ↓reduceIte]
        ring
  have hsum : (∑ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x) =
      (∑ x : Fin 49, k x) * f0 +
      (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = proj7 y0), k x) * (f1 - f0) +
      k y0 * (f2 - f1) := by
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_filter]
  rw [hsum]
  have hfib := depth2_fibre_mass_le hk (proj7 y0)
  have hptm := depth2_point_mass_le hk y0
  unfold zeroWeight fibreMass level1Cap shell1Weight depth2TailWeight at *
  nlinarith

/-- Exact Depth-2 phase transition at `|S| = 33` (`|E| = 16`). -/
theorem depth2_phase_transition (S : Finset (Fin 49)) :
    (33 ≤ S.card → fibreMass 49 (optDensity 49 C7 S) = 1) ∧
    (S.card ≤ 32 → fibreMass 49 (optDensity 49 C7 S) = 3 * (S.card : ℚ) / 98) := by
  rw [fibreMass_optDensity (by decide) C7 S]
  unfold C7
  norm_num only
  constructor
  · intro h
    have hq : (33 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
    apply min_eq_left
    linarith
  · intro h
    have hq : (S.card : ℚ) ≤ (32 : ℚ) := by exact_mod_cast h
    have hle : 3 / 2 * (S.card : ℚ) / 49 ≤ 1 := by linarith
    rw [min_eq_right hle]
    ring

/-- Zero weight is nonnegative on `Fin 49` iff at least 7 mod-49 classes survive. -/
theorem depth2_zeroWeight_nonneg_iff (S : Finset (Fin 49)) :
    0 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S)) ↔ 7 ≤ S.card := by
  unfold zeroWeight level1Cap
  rw [fibreMass_optDensity (by decide) C7 S]
  unfold C7
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hq : (S.card : ℚ) ≤ 6 := by
      have : S.card ≤ 6 := Nat.le_of_lt_succ hlt
      exact_mod_cast this
    have hmin : min (1 : ℚ) (3 / 2 * (S.card : ℚ) / 49) ≤ 3 / 2 * (S.card : ℚ) / 49 :=
      min_le_right _ _
    linarith
  · intro h
    have hq : (7 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
    have h1 : (3 : ℚ) / 14 ≤ 1 := by norm_num
    have h2 : (3 : ℚ) / 14 ≤ 3 / 2 * (S.card : ℚ) / 49 := by linarith
    have hmin := le_min h1 h2
    linarith

/-! ### Part 4: Missing-7 + Pure-49 Depth-2 Worst-Case Bounds -/

/-- Cardinality of the preimage of `A1 : Finset (Fin 7)` under `proj7` is `7 * |A1|`. -/
lemma card_preimage_proj7 (A1 : Finset (Fin 7)) :
    (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)).card = 7 * A1.card := by
  have hbi : Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1) =
      A1.biUnion (fun i => Finset.univ.filter (fun x : Fin 49 => proj7 x = i)) := by
    ext x
    simp
  rw [hbi, Finset.card_biUnion]
  · simp [card_fibre_proj7, mul_comm]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact hij (hxi.symm.trans hxj)

/-- Surviving mod-49 count when `A1 ⊆ Fin 7` (depth 1) and one mod-49 class `z` are covered. -/
lemma card_surviving_depth1_plus_one (A1 : Finset (Fin 7)) (z : Fin 49) :
    49 - (7 * A1.card + 1) ≤
      (((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ {z})ᶜ : Finset (Fin 49)).card := by
  set E : Finset (Fin 49) := (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ {z}
  have hEcard : E.card ≤ 7 * A1.card + 1 := by
    calc
      E.card ≤ (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)).card + ({z} : Finset (Fin 49)).card :=
        Finset.card_union_le _ _
      _ = 7 * A1.card + 1 := by rw [card_preimage_proj7]; simp
  have hcompl : Eᶜ.card + E.card = 49 := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  omega

/-- Missing-7 + pure-49 worst-case bounds for `m = |A1| ∈ {0, 1, 2, 3, 4}`:
- For `m ≤ 2`, even with an extra mod-49 class removed, `M* = 1`, `L* = 0`, `w_0 = 11/14`.
- For `m = 3`, `M* ≥ 81/98`, `w_0 ≥ 30/49`.
- For `m = 4`, `M* ≥ 30/49`, `w_0 ≥ 39/98`. -/
theorem depth2_missing7_plus_49_bounds (A1 : Finset (Fin 7)) (z : Fin 49) :
    let S : Finset (Fin 49) := ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ {z})ᶜ
    (A1.card ≤ 2 → fibreMass 49 (optDensity 49 C7 S) = 1 ∧
      zeroWeight (fibreMass 49 (optDensity 49 C7 S)) = 11 / 14) ∧
    (A1.card = 3 → 81 / 98 ≤ fibreMass 49 (optDensity 49 C7 S) ∧
      30 / 49 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S))) ∧
    (A1.card = 4 → 30 / 49 ≤ fibreMass 49 (optDensity 49 C7 S) ∧
      39 / 98 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S))) := by
  intro S
  have hS : 49 - (7 * A1.card + 1) ≤ S.card := card_surviving_depth1_plus_one A1 z
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have h33 : 33 ≤ S.card := by omega
    have hM := (depth2_phase_transition S).1 h33
    refine ⟨hM, ?_⟩
    unfold zeroWeight level1Cap
    rw [hM]
    norm_num
  · intro hm
    have h27 : 27 ≤ S.card := by omega
    have h27q : (27 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h27
    rw [fibreMass_optDensity (by decide) C7 S]
    unfold zeroWeight level1Cap C7
    have h1 : (81 : ℚ) / 98 ≤ min 1 (3 / 2 * (S.card : ℚ) / 49) := by
      apply le_min <;> linarith
    exact ⟨h1, by linarith⟩
  · intro hm
    have h20 : 20 ≤ S.card := by omega
    have h20q : (20 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h20
    rw [fibreMass_optDensity (by decide) C7 S]
    unfold zeroWeight level1Cap C7
    have h1 : (30 : ℚ) / 49 ≤ min 1 (3 / 2 * (S.card : ℚ) / 49) := by
      apply le_min <;> linarith
    exact ⟨h1, by linarith⟩

#print axioms fibreMass_le_opt
#print axioms fibreMass_optDensity
#print axioms optDensity_admissible
#print axioms stageLoss_optDensity
#print axioms stageLoss_ge_opt
#print axioms depth1_optMass_eq
#print axioms depth1_zeroWeight_m0
#print axioms depth1_zeroWeight_m1
#print axioms depth1_zeroWeight_m2
#print axioms depth1_zeroWeight_m3
#print axioms depth1_zeroWeight_m4
#print axioms depth1_zeroWeight_edge_cases
#print axioms depth1_comonotone_domination
#print axioms depth2_fibre_mass_le
#print axioms depth2_point_mass_le
#print axioms depth2_comonotone_domination
#print axioms depth2_phase_transition
#print axioms depth2_zeroWeight_nonneg_iff
#print axioms depth2_missing7_plus_49_bounds

end MissingSevenFibre
