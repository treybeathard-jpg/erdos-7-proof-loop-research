import MissingSevenFibre
import Mathlib.Data.Int.ModEq

/-!
# Missing-7 Stage-7 Multi-Class Depth-2 & Physical CRT Bridge (Milestone 2)

Companion module to `MissingSevenFibre` (which remains unmodified).
Addresses all three downstream-bridge caveats from adversarial critique `#65`:
1. **Clamped nonnegative comonotone domination** on `Fin 49` valid for ALL `M ∈ [0, 1]`
   (eliminating the signed-weight regime when `|S| ≤ 6`), coinciding identically with
   `(zeroWeight M, 9/49, 3/98)` whenever `3/14 ≤ M`.
2. **Multi-class depth-2 generalization** for arbitrary `A1 : Finset (Fin 7)` and
   `A2 : Finset (Fin 49)` (`coveredSet A1 A2 = proj7⁻¹(A1) ∪ A2`), including exact
   zero-loss (`7|A1| + |A2| ≤ 16`) and nonnegativity (`7|A1| + |A2| ≤ 42`) thresholds
   plus an explicit sharpness witness at `(|A1|, |A2|) = (6, 1)`.
3. **Two-sided `M*` and `zeroWeight` envelopes** (both lower bound for loss/reserve
   and upper bound for comonotone domination when `0 ≤ f0`).
4. **Physical distinct-moduli CRT bridge under `7 ∉ M`**: projects any finite family
   of distinct-moduli congruences omitting modulus `7` onto `Fin 49` over a fixed
   `(3,5)`-fibre `x : ℤ`, proves exact multiplicity caps `|A1| ≤ |T.erase 1|` and
   `|A2| ≤ |T|`, proves CRT avoidance on `survivingSet`, and instantiates the
   strictly positive `w0` floors for `T_schroeder = {1,3,5,9,15}` (`|S| ≥ 16`,
   `w0 ≥ 27/98`) and `T_21 = {1,3,5,9,15,45}` (`|S| ≥ 8`, `w0 ≥ 3/98`).

Scope note:
This module still does NOT formalize the end-to-end 9-prime Claim C cascade
(`q3 ∉ M → ω(Q) ≥ 10`), the 6,120-row ledger certificate, or higher-prime stages.
-/

namespace MissingSevenBridge

open scoped BigOperators
open MissingSevenFibre

/-! ### Part 1: Clamped Nonnegative Comonotone Domination (`Fin 49`) -/

/-- Clamped nonnegative zero-atom weight `M - min M (3/14) = max 0 (M - 3/14)`. -/
def clampedW0 (M : ℚ) : ℚ := M - min M level1Cap

/-- Clamped nonnegative shell-1 weight `min M (3/14) - min M (3/98)`. -/
def clampedW1 (M : ℚ) : ℚ := min M level1Cap - min M depth2TailWeight

/-- Clamped nonnegative depth-2 tail weight `min M (3/98)`. -/
def clampedW2 (M : ℚ) : ℚ := min M depth2TailWeight

lemma depth2TailWeight_le_level1Cap : depth2TailWeight ≤ level1Cap := by
  unfold depth2TailWeight level1Cap; norm_num

lemma clampedWeights_nonneg {M : ℚ} (hM : 0 ≤ M) :
    0 ≤ clampedW0 M ∧ 0 ≤ clampedW1 M ∧ 0 ≤ clampedW2 M := by
  unfold clampedW0 clampedW1 clampedW2
  refine ⟨?_, ?_, ?_⟩
  · have := min_le_left M level1Cap; linarith
  · have h := min_le_min_left M depth2TailWeight_le_level1Cap; linarith
  · exact le_min hM (by unfold depth2TailWeight; norm_num)

lemma clampedWeights_sum (M : ℚ) :
    clampedW0 M + clampedW1 M + clampedW2 M = M := by
  unfold clampedW0 clampedW1 clampedW2; ring

lemma clampedWeights_eq_stage7 {M : ℚ} (hM : level1Cap ≤ M) :
    clampedW0 M = zeroWeight M ∧ clampedW1 M = shell1Weight ∧ clampedW2 M = depth2TailWeight := by
  have hM2 : depth2TailWeight ≤ M := le_trans depth2TailWeight_le_level1Cap hM
  unfold clampedW0 clampedW1 clampedW2 zeroWeight
  rw [min_eq_right hM, min_eq_right hM2]
  refine ⟨rfl, ?_, rfl⟩
  unfold level1Cap depth2TailWeight shell1Weight
  norm_num

lemma fibreMass_nonneg {N : ℕ} {C : ℚ} {S : Finset (Fin N)} {k : Fin N → ℚ}
    (hk : AdmissibleDensity N C S k) : 0 ≤ fibreMass N k := by
  unfold fibreMass
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hk.nonneg x)) (Nat.cast_nonneg N)

lemma depth2_fibre_mass_le_total {S : Finset (Fin 49)} {k : Fin 49 → ℚ}
    (hk : AdmissibleDensity 49 C7 S k) (i : Fin 7) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = i), k x) / 49 ≤ fibreMass 49 k := by
  unfold fibreMass
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_univ_sum_of_nonneg hk.nonneg

lemma depth2_point_mass_le_total {S : Finset (Fin 49)} {k : Fin 49 → ℚ}
    (hk : AdmissibleDensity 49 C7 S k) (y0 : Fin 49) :
    k y0 / 49 ≤ fibreMass 49 k := by
  unfold fibreMass
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.single_le_sum (fun x _ => hk.nonneg x) (Finset.mem_univ y0)

/-- Universal clamped nonnegative comonotone domination on `Fin 49` (no signed-weight regime). -/
theorem depth2_clamped_comonotone_domination {S : Finset (Fin 49)} {k : Fin 49 → ℚ}
    (hk : AdmissibleDensity 49 C7 S k) (y0 : Fin 49) {f0 f1 f2 : ℚ}
    (hf01 : f0 ≤ f1) (hf12 : f1 ≤ f2) :
    (∑ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x) / 49 ≤
      clampedW0 (fibreMass 49 k) * f0 +
      clampedW1 (fibreMass 49 k) * f1 +
      clampedW2 (fibreMass 49 k) * f2 := by
  have hpt : ∀ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x =
      k x * f0 +
      (if proj7 x = proj7 y0 then k x * (f1 - f0) else 0) +
      (if x = y0 then k x * (f2 - f1) else 0) := by
    intro x
    unfold run2Payoff
    by_cases hxy : x = y0
    · subst hxy; simp only [↓reduceIte]; ring
    · by_cases hp : proj7 x = proj7 y0
      · simp only [hxy, hp, ↓reduceIte]; ring
      · simp only [hxy, hp, ↓reduceIte]; ring
  have hsum : (∑ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x) =
      (∑ x : Fin 49, k x) * f0 +
      (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = proj7 y0), k x) * (f1 - f0) +
      k y0 * (f2 - f1) := by
    simp only [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_filter]
  rw [hsum]
  have hm1 : (∑ x ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = proj7 y0), k x) / 49 ≤
      min (fibreMass 49 k) level1Cap :=
    le_min (depth2_fibre_mass_le_total hk (proj7 y0)) (depth2_fibre_mass_le hk (proj7 y0))
  have hm2 : k y0 / 49 ≤ min (fibreMass 49 k) depth2TailWeight :=
    le_min (depth2_point_mass_le_total hk y0) (depth2_point_mass_le hk y0)
  unfold clampedW0 clampedW1 clampedW2 fibreMass at *
  nlinarith

/-! ### Part 2: Multi-Class Depth-2 Generalization & Two-Sided Envelopes -/

/-- Covered mod-49 classes induced by depth-1 set `A1 ⊆ Fin 7` and depth-2 set `A2 ⊆ Fin 49`. -/
def coveredSet (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)) : Finset (Fin 49) :=
  (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2

/-- Surviving mod-49 classes avoiding both `A1` (mod 7) and `A2` (mod 49). -/
def survivingSet (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)) : Finset (Fin 49) :=
  (coveredSet A1 A2)ᶜ

lemma card_survivingSet_lower (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)) :
    49 - (7 * A1.card + A2.card) ≤ (survivingSet A1 A2).card := by
  unfold survivingSet coveredSet
  have hE : ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card ≤
      7 * A1.card + A2.card := by
    calc
      ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card
          ≤ (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)).card + A2.card :=
        Finset.card_union_le _ _
      _ = 7 * A1.card + A2.card := by rw [card_preimage_proj7]
  have hcompl : ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2)ᶜ.card +
      ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card = 49 := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  omega

lemma card_survivingSet_upper_depth1 (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)) :
    (survivingSet A1 A2).card ≤ 49 - 7 * A1.card := by
  unfold survivingSet coveredSet
  have hsub : Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1) ⊆
      (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2 :=
    Finset.subset_union_left
  have hE : 7 * A1.card ≤ ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card := by
    rw [← card_preimage_proj7 A1]
    exact Finset.card_le_card hsub
  have hcompl : ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2)ᶜ.card +
      ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card = 49 := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  omega

lemma card_survivingSet_upper_depth2 (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)) :
    (survivingSet A1 A2).card ≤ 49 - A2.card := by
  unfold survivingSet coveredSet
  have hsub : A2 ⊆ (Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2 :=
    Finset.subset_union_right
  have hE : A2.card ≤ ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card :=
    Finset.card_le_card hsub
  have hcompl : ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2)ᶜ.card +
      ((Finset.univ.filter (fun x : Fin 49 => proj7 x ∈ A1)) ∪ A2).card = 49 := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  omega

/-- Exact multi-class zero-loss regime: `7 * |A1| + |A2| ≤ 16` implies `M* = 1`, `L* = 0`, `w0 = 11/14`. -/
theorem depth2_multiclass_zero_loss (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49))
    (h : 7 * A1.card + A2.card ≤ 16) :
    fibreMass 49 (optDensity 49 C7 (survivingSet A1 A2)) = 1 ∧
    stageLoss 49 (optDensity 49 C7 (survivingSet A1 A2)) = 0 ∧
    zeroWeight (fibreMass 49 (optDensity 49 C7 (survivingSet A1 A2))) = 11 / 14 := by
  have hS := card_survivingSet_lower A1 A2
  have h33 : 33 ≤ (survivingSet A1 A2).card := by omega
  have hM := (depth2_phase_transition (survivingSet A1 A2)).1 h33
  refine ⟨hM, ?_, ?_⟩
  · unfold stageLoss; rw [hM]; norm_num
  · unfold zeroWeight level1Cap; rw [hM]; norm_num

/-- Exact multi-class nonnegativity threshold: `7 * |A1| + |A2| ≤ 42` guarantees `0 ≤ w0`. -/
theorem depth2_multiclass_zeroWeight_nonneg (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49))
    (h : 7 * A1.card + A2.card ≤ 42) :
    0 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 (survivingSet A1 A2))) := by
  rw [depth2_zeroWeight_nonneg_iff]
  have hS := card_survivingSet_lower A1 A2
  omega

/-- Sharpness witness: `7 * |A1| + |A2| = 43` (`|A1| = 6, |A2| = 1`) enters the signed-weight
regime with `|S| = 6` and `zeroWeight = -3 / 98 < 0`. -/
theorem depth2_multiclass_signed_witness :
    ∃ (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)),
      A1.card = 6 ∧ A2.card = 1 ∧ (survivingSet A1 A2).card = 6 ∧
      zeroWeight (fibreMass 49 (optDensity 49 C7 (survivingSet A1 A2))) = -3 / 98 := by
  let A1 : Finset (Fin 7) := ({(0 : Fin 7)}ᶜ : Finset (Fin 7))
  let A2 : Finset (Fin 49) := {(0 : Fin 49)}
  have hA1 : A1.card = 6 := by
    have h1 : A1.card + ({(0 : Fin 7)} : Finset (Fin 7)).card = 7 := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    simp at h1
    omega
  have hA2 : A2.card = 1 := Finset.card_singleton (0 : Fin 49)
  have hSeq : survivingSet A1 A2 =
      (Finset.univ.filter (fun x : Fin 49 => proj7 x = 0)).erase 0 := by
    ext x
    unfold survivingSet coveredSet A1 A2
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_erase, not_or, not_not]
    tauto
  have h0mem : (0 : Fin 49) ∈ Finset.univ.filter (fun x : Fin 49 => proj7 x = 0) := by
    simp [proj7]
  have hScard : (survivingSet A1 A2).card = 6 := by
    rw [hSeq, Finset.card_erase_of_mem h0mem, card_fibre_proj7 0]
  refine ⟨A1, A2, hA1, hA2, hScard, ?_⟩
  have hM := (depth2_phase_transition (survivingSet A1 A2)).2 (by omega)
  unfold zeroWeight level1Cap
  rw [hM, hScard]
  norm_num

/-- Two-sided exact envelope on `M* = fibreMass 49 (optDensity 49 C7 (survivingSet A1 A2))`
and `zeroWeight M*`. -/
theorem depth2_multiclass_mass_envelope (A1 : Finset (Fin 7)) (A2 : Finset (Fin 49)) :
    let S := survivingSet A1 A2
    let M := fibreMass 49 (optDensity 49 C7 S)
    min (1 : ℚ) (3 * ((49 - (7 * A1.card + A2.card) : ℕ) : ℚ) / 98) ≤ M ∧
    M ≤ min (1 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14) ∧
    M ≤ min (1 : ℚ) (3 * ((49 - A2.card : ℕ) : ℚ) / 98) ∧
    zeroWeight M ≤ min (11 / 14 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14 - 3 / 14) := by
  intro S M
  have hlo : 49 - (7 * A1.card + A2.card) ≤ S.card := card_survivingSet_lower A1 A2
  have hhi1 : S.card ≤ 49 - 7 * A1.card := card_survivingSet_upper_depth1 A1 A2
  have hhi2 : S.card ≤ 49 - A2.card := card_survivingSet_upper_depth2 A1 A2
  have hM : M = min (1 : ℚ) (3 * (S.card : ℚ) / 98) := by
    change fibreMass 49 (optDensity 49 C7 S) = _
    rw [fibreMass_optDensity (by decide) C7 S]
    unfold C7
    congr 1
    ring
  have hA1 : A1.card ≤ 7 := by
    have := Finset.card_le_univ A1
    simpa [Fintype.card_fin] using this
  have hhi1' : (S.card : ℚ) ≤ 7 * ((7 - A1.card : ℕ) : ℚ) := by
    have hnat : S.card ≤ 7 * (7 - A1.card) := by omega
    exact_mod_cast hnat
  have hloq : ((49 - (7 * A1.card + A2.card) : ℕ) : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hlo
  have hhi2q : (S.card : ℚ) ≤ ((49 - A2.card : ℕ) : ℚ) := by exact_mod_cast hhi2
  have h1 : min (1 : ℚ) (3 * ((49 - (7 * A1.card + A2.card) : ℕ) : ℚ) / 98) ≤ M := by
    rw [hM]
    apply min_le_min_left
    linarith
  have h2 : M ≤ min (1 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14) := by
    rw [hM]
    apply min_le_min_left
    linarith
  have h3 : M ≤ min (1 : ℚ) (3 * ((49 - A2.card : ℕ) : ℚ) / 98) := by
    rw [hM]
    apply min_le_min_left
    linarith
  have h4 : zeroWeight M ≤ min (11 / 14 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14 - 3 / 14) := by
    unfold zeroWeight level1Cap
    apply le_min
    · have := le_trans h2 (min_le_left _ _); linarith
    · have := le_trans h2 (min_le_right _ _); linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Caveat #3 corollary: for any `0 ≤ f0 ≤ f1 ≤ f2` and any admissible density `k` supported
on `survivingSet A1 A2`, the comonotone domination RHS is upper-bounded using the depth-1
upper envelope on `zeroWeight`. -/
theorem depth2_comonotone_upper_envelope {A1 : Finset (Fin 7)} {A2 : Finset (Fin 49)}
    {k : Fin 49 → ℚ} (hk : AdmissibleDensity 49 C7 (survivingSet A1 A2) k)
    (y0 : Fin 49) {f0 f1 f2 : ℚ} (hf0 : 0 ≤ f0) (hf01 : f0 ≤ f1) (hf12 : f1 ≤ f2) :
    (∑ x : Fin 49, k x * run2Payoff f0 f1 f2 y0 x) / 49 ≤
      zeroWeight (min (1 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14)) * f0 +
      shell1Weight * f1 + depth2TailWeight * f2 := by
  have hdom := depth2_comonotone_domination hk y0 hf01 hf12
  have hopt : fibreMass 49 k ≤ fibreMass 49 (optDensity 49 C7 (survivingSet A1 A2)) := by
    rw [fibreMass_optDensity (by decide) C7 (survivingSet A1 A2)]
    exact fibreMass_le_opt (by decide) hk
  have hup := (depth2_multiclass_mass_envelope A1 A2).2.1
  have hw : zeroWeight (fibreMass 49 k) ≤
      zeroWeight (min (1 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14)) := by
    unfold zeroWeight
    linarith
  have hmul : zeroWeight (fibreMass 49 k) * f0 ≤
      zeroWeight (min (1 : ℚ) (3 * ((7 - A1.card : ℕ) : ℚ) / 14)) * f0 :=
    mul_le_mul_of_nonneg_right hw hf0
  linarith

/-! ### Part 3: Physical Distinct-Moduli CRT Bridge under `7 ∉ M` -/

/-- A congruence class `y ≡ residue [ZMOD modulus]` with positive modulus. -/
structure CongruenceRow where
  modulus : ℕ
  residue : ℤ
  pos : 0 < modulus

/-- Membership of `y : ℤ` in a congruence class. -/
def CongruenceRow.hits (r : CongruenceRow) (y : ℤ) : Prop :=
  y ≡ r.residue [ZMOD (r.modulus : ℤ)]

/-- Canonical reduction `ℤ → Fin 7` via `Int.emod`. -/
def intMod7 (a : ℤ) : Fin 7 :=
  ⟨(a % 7).toNat, by
    have h1 : 0 ≤ a % 7 := Int.emod_nonneg a (by decide)
    have h2 : a % 7 < 7 := Int.emod_lt_of_pos a (by decide)
    omega⟩

/-- Canonical reduction `ℤ → Fin 49` via `Int.emod`. -/
def intMod49 (a : ℤ) : Fin 49 :=
  ⟨(a % 49).toNat, by
    have h1 : 0 ≤ a % 49 := Int.emod_nonneg a (by decide)
    have h2 : a % 49 < 49 := Int.emod_lt_of_pos a (by decide)
    omega⟩

lemma proj7_intMod49 (a : ℤ) : proj7 (intMod49 a) = intMod7 a := by
  apply Fin.ext
  unfold proj7 intMod49 intMod7
  dsimp only
  have h1 : 0 ≤ a % 49 := Int.emod_nonneg a (by decide)
  have h2 : 0 ≤ a % 7 := Int.emod_nonneg a (by decide)
  have hmod : (a % 49) % 7 = a % 7 := by
    have hdiv : (7 : ℤ) ∣ 49 := by decide
    exact Int.emod_emod_of_dvd a hdiv
  omega

lemma intMod7_eq_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD (7 : ℤ)]) :
    intMod7 a = intMod7 b := by
  apply Fin.ext
  unfold intMod7
  dsimp only
  rw [show a % 7 = b % 7 from h]

lemma intMod49_eq_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD (49 : ℤ)]) :
    intMod49 a = intMod49 b := by
  apply Fin.ext
  unfold intMod49
  dsimp only
  rw [show a % 49 = b % 49 from h]

/-- Active depth-1 (`7 * d`) mod-7 residue classes on fibre `x : ℤ` for cofactor set `T`. -/
def activeDepth1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (T : Finset ℕ) (x : ℤ) : Finset (Fin 7) :=
  (Finset.univ.filter (fun j : ι =>
    ∃ d ∈ T, (rows j).modulus = 7 * d ∧ x ≡ (rows j).residue [ZMOD (d : ℤ)])).image
    (fun j => intMod7 (rows j).residue)

/-- Active depth-2 (`49 * d`) mod-49 residue classes on fibre `x : ℤ` for cofactor set `T`. -/
def activeDepth2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (T : Finset ℕ) (x : ℤ) : Finset (Fin 49) :=
  (Finset.univ.filter (fun j : ι =>
    ∃ d ∈ T, (rows j).modulus = 49 * d ∧ x ≡ (rows j).residue [ZMOD (d : ℤ)])).image
    (fun j => intMod49 (rows j).residue)

/-- Distinct-moduli depth-1 multiplicity cap under `7 ∉ M`: at most `|T.erase 1|` classes mod 7. -/
theorem activeDepth1_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (hno7 : ∀ j : ι, (rows j).modulus ≠ 7) (T : Finset ℕ) (x : ℤ) :
    (activeDepth1 rows T x).card ≤ (T.erase 1).card := by
  unfold activeDepth1
  set F : Finset ι := Finset.univ.filter (fun j : ι =>
    ∃ d ∈ T, (rows j).modulus = 7 * d ∧ x ≡ (rows j).residue [ZMOD (d : ℤ)])
  calc
    (F.image (fun j => intMod7 (rows j).residue)).card ≤ F.card := Finset.card_image_le
    _ = (F.image (fun j => (rows j).modulus / 7)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro j1 hj1 j2 hj2 heq
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with ⟨d1, _, hm1, _⟩
      rcases hj2 with ⟨d2, _, hm2, _⟩
      have hd1 : (rows j1).modulus / 7 = d1 := by omega
      have hd2 : (rows j2).modulus / 7 = d2 := by omega
      dsimp only at heq
      have hmod : (rows j1).modulus = (rows j2).modulus := by omega
      exact hinj hmod
    _ ≤ (T.erase 1).card := by
      apply Finset.card_le_card
      intro d hd
      simp only [Finset.mem_image, F, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases hd with ⟨j, ⟨d0, hd0T, hm, _⟩, rfl⟩
      have hdiv : (rows j).modulus / 7 = d0 := by omega
      rw [hdiv]
      refine Finset.mem_erase.mpr ⟨?_, hd0T⟩
      intro h1
      subst h1
      exact hno7 j (by omega)

/-- Distinct-moduli depth-2 multiplicity cap: at most `|T|` classes mod 49. -/
theorem activeDepth2_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (T : Finset ℕ) (x : ℤ) :
    (activeDepth2 rows T x).card ≤ T.card := by
  unfold activeDepth2
  set F : Finset ι := Finset.univ.filter (fun j : ι =>
    ∃ d ∈ T, (rows j).modulus = 49 * d ∧ x ≡ (rows j).residue [ZMOD (d : ℤ)])
  calc
    (F.image (fun j => intMod49 (rows j).residue)).card ≤ F.card := Finset.card_image_le
    _ = (F.image (fun j => (rows j).modulus / 49)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro j1 hj1 j2 hj2 heq
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with ⟨d1, _, hm1, _⟩
      rcases hj2 with ⟨d2, _, hm2, _⟩
      have hd1 : (rows j1).modulus / 49 = d1 := by omega
      have hd2 : (rows j2).modulus / 49 = d2 := by omega
      dsimp only at heq
      have hmod : (rows j1).modulus = (rows j2).modulus := by omega
      exact hinj hmod
    _ ≤ T.card := by
      apply Finset.card_le_card
      intro d hd
      simp only [Finset.mem_image, F, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases hd with ⟨j, ⟨d0, hd0T, hm, _⟩, rfl⟩
      have hdiv : (rows j).modulus / 49 = d0 := by omega
      rw [hdiv]
      exact hd0T

/-- Physical CRT fibre-avoidance bridge: any `y : ℤ` matching fibre `x` on every `d ∈ T`
and whose mod-49 residue lies in `survivingSet (activeDepth1 rows T x) (activeDepth2 rows T x)`
avoids EVERY congruence in `rows` with modulus `7 * d` or `49 * d` (`d ∈ T`). -/
theorem crt_fibre_avoidance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (T : Finset ℕ) (x y : ℤ)
    (hfibre : ∀ d ∈ T, y ≡ x [ZMOD (d : ℤ)])
    (hsurv : intMod49 y ∈ survivingSet (activeDepth1 rows T x) (activeDepth2 rows T x)) :
    ∀ j : ι, ∀ d ∈ T,
      ((rows j).modulus = 7 * d → ¬ (rows j).hits y) ∧
      ((rows j).modulus = 49 * d → ¬ (rows j).hits y) := by
  intro j d hdT
  unfold survivingSet coveredSet at hsurv
  rw [Finset.mem_compl, Finset.mem_union] at hsurv
  push Not at hsurv
  rcases hsurv with ⟨hnot1, hnot2⟩
  constructor
  · intro hmod hhit
    unfold CongruenceRow.hits at hhit
    rw [hmod] at hhit
    have h7 : y ≡ (rows j).residue [ZMOD (7 : ℤ)] :=
      hhit.of_dvd (by exact_mod_cast (dvd_mul_right 7 d))
    have hd : y ≡ (rows j).residue [ZMOD (d : ℤ)] :=
      hhit.of_dvd (by exact_mod_cast (dvd_mul_left d 7))
    have hxd : x ≡ (rows j).residue [ZMOD (d : ℤ)] := (hfibre d hdT).symm.trans hd
    have hmem : intMod7 (rows j).residue ∈ activeDepth1 rows T x := by
      unfold activeDepth1
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨d, hdT, hmod, hxd⟩⟩, rfl⟩
    have heq : proj7 (intMod49 y) = intMod7 (rows j).residue := by
      rw [proj7_intMod49]
      exact intMod7_eq_of_modEq h7
    apply hnot1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hmem⟩
  · intro hmod hhit
    unfold CongruenceRow.hits at hhit
    rw [hmod] at hhit
    have h49 : y ≡ (rows j).residue [ZMOD (49 : ℤ)] :=
      hhit.of_dvd (by exact_mod_cast (dvd_mul_right 49 d))
    have hd : y ≡ (rows j).residue [ZMOD (d : ℤ)] :=
      hhit.of_dvd (by exact_mod_cast (dvd_mul_left d 49))
    have hxd : x ≡ (rows j).residue [ZMOD (d : ℤ)] := (hfibre d hdT).symm.trans hd
    have hmem : intMod49 (rows j).residue ∈ activeDepth2 rows T x := by
      unfold activeDepth2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨d, hdT, hmod, hxd⟩⟩, rfl⟩
    have heq : intMod49 y = intMod49 (rows j).residue := intMod49_eq_of_modEq h49
    exact hnot2 (heq ▸ hmem)

/-- Schroeder's tracked `{3,5}`-cofactor set `T = {1, 3, 5, 9, 15}`. -/
def T_schroeder : Finset ℕ := {1, 3, 5, 9, 15}

/-- Extended `(2, 1)` `{3,5}`-cofactor box `T = {1, 3, 5, 9, 15, 45}`. -/
def T_box21 : Finset ℕ := {1, 3, 5, 9, 15, 45}

/-- Physical bridge instantiation for `T_schroeder = {1, 3, 5, 9, 15}` under `7 ∉ M`:
on EVERY `(3,5)`-fibre `x : ℤ`, `|A1| ≤ 4`, `|A2| ≤ 5`, `|S| ≥ 16`, `M* ≥ 24/49`,
and `zeroWeight M* ≥ 27/98 > 0` (strictly nonnegative, never signed). -/
theorem schroeder_T_missing7_fibre_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (hno7 : ∀ j : ι, (rows j).modulus ≠ 7) (x : ℤ) :
    let A1 := activeDepth1 rows T_schroeder x
    let A2 := activeDepth2 rows T_schroeder x
    let S := survivingSet A1 A2
    A1.card ≤ 4 ∧ A2.card ≤ 5 ∧ 16 ≤ S.card ∧
    24 / 49 ≤ fibreMass 49 (optDensity 49 C7 S) ∧
    27 / 98 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S)) := by
  intro A1 A2 S
  have h1 : A1.card ≤ 4 := by
    have hle : A1.card ≤ (T_schroeder.erase 1).card := activeDepth1_card_le rows hinj hno7 T_schroeder x
    have hcard : (T_schroeder.erase 1).card = 4 := by decide
    omega
  have h2 : A2.card ≤ 5 := by
    have hle : A2.card ≤ T_schroeder.card := activeDepth2_card_le rows hinj T_schroeder x
    have hcard : T_schroeder.card = 5 := by decide
    omega
  have hS : 16 ≤ S.card := by
    have hlo : 49 - (7 * A1.card + A2.card) ≤ S.card := card_survivingSet_lower A1 A2
    omega
  have hSq : (16 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS
  have hM : 24 / 49 ≤ fibreMass 49 (optDensity 49 C7 S) := by
    rw [fibreMass_optDensity (by decide) C7 S]
    unfold C7
    apply le_min <;> linarith
  have hw : 27 / 98 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S)) := by
    unfold zeroWeight level1Cap
    linarith
  exact ⟨h1, h2, hS, hM, hw⟩

/-- Physical bridge instantiation for `T_box21 = {1, 3, 5, 9, 15, 45}` under `7 ∉ M`:
on EVERY `(3,5)`-fibre `x : ℤ`, `|A1| ≤ 5`, `|A2| ≤ 6`, `|S| ≥ 8`, `M* ≥ 12/49`,
and `zeroWeight M* ≥ 3/98 > 0` (still strictly nonnegative). -/
theorem box21_T_missing7_fibre_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (hno7 : ∀ j : ι, (rows j).modulus ≠ 7) (x : ℤ) :
    let A1 := activeDepth1 rows T_box21 x
    let A2 := activeDepth2 rows T_box21 x
    let S := survivingSet A1 A2
    A1.card ≤ 5 ∧ A2.card ≤ 6 ∧ 8 ≤ S.card ∧
    12 / 49 ≤ fibreMass 49 (optDensity 49 C7 S) ∧
    3 / 98 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S)) := by
  intro A1 A2 S
  have h1 : A1.card ≤ 5 := by
    have hle : A1.card ≤ (T_box21.erase 1).card := activeDepth1_card_le rows hinj hno7 T_box21 x
    have hcard : (T_box21.erase 1).card = 5 := by decide
    omega
  have h2 : A2.card ≤ 6 := by
    have hle : A2.card ≤ T_box21.card := activeDepth2_card_le rows hinj T_box21 x
    have hcard : T_box21.card = 6 := by decide
    omega
  have hS : 8 ≤ S.card := by
    have hlo : 49 - (7 * A1.card + A2.card) ≤ S.card := card_survivingSet_lower A1 A2
    omega
  have hSq : (8 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS
  have hM : 12 / 49 ≤ fibreMass 49 (optDensity 49 C7 S) := by
    rw [fibreMass_optDensity (by decide) C7 S]
    unfold C7
    apply le_min <;> linarith
  have hw : 3 / 98 ≤ zeroWeight (fibreMass 49 (optDensity 49 C7 S)) := by
    unfold zeroWeight level1Cap
    linarith
  exact ⟨h1, h2, hS, hM, hw⟩

#print axioms clampedWeights_nonneg
#print axioms clampedWeights_sum
#print axioms clampedWeights_eq_stage7
#print axioms depth2_clamped_comonotone_domination
#print axioms depth2_multiclass_zero_loss
#print axioms depth2_multiclass_zeroWeight_nonneg
#print axioms depth2_multiclass_signed_witness
#print axioms depth2_multiclass_mass_envelope
#print axioms depth2_comonotone_upper_envelope
#print axioms activeDepth1_card_le
#print axioms activeDepth2_card_le
#print axioms crt_fibre_avoidance
#print axioms schroeder_T_missing7_fibre_bounds
#print axioms box21_T_missing7_fibre_bounds

end MissingSevenBridge
