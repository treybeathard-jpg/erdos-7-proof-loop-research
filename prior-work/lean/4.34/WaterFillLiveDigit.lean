import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace WaterFillLiveDigit

/-! ## Section 1: Digits, fibres, and congruence counting on `Fin (p ^ e)` -/

/-- Definitionally identical to `CoverCRTProjection.Phase`. -/
abbrev Phase := ℕ × ℤ

/-- Definitionally identical to `CoverCRTProjection.Phase.hits`. -/
def phaseHits (phase : Phase) (x : ℕ) : Prop :=
  (x : ℤ) ≡ phase.2 [ZMOD (phase.1 : ℤ)]

instance instDecidablePhaseHits (phase : Phase) (x : ℕ) : Decidable (phaseHits phase x) :=
  inferInstanceAs (Decidable ((x : ℤ) ≡ phase.2 [ZMOD (phase.1 : ℤ)]))

/-- Definitionally identical to `PhysicalDistortion.mass`. -/
def mass {ι : Type*} [Fintype ι] (w : ι → ℚ) (a : ι → Bool) : ℚ :=
  ∑ i, if a i then w i else 0

/-- First base-`p` digit `x mod p` of `x : Fin (p ^ e)`. -/
def firstDigit (p e : ℕ) (hp : 0 < p) (x : Fin (p ^ e)) : Fin p :=
  ⟨x.val % p, Nat.mod_lt x.val hp⟩

/-- The fibre of residues in `Fin (p ^ e)` having first digit `r : Fin p`. -/
def digitFibre (p e : ℕ) (hp : 0 < p) (r : Fin p) : Finset (Fin (p ^ e)) :=
  Finset.univ.filter (fun x => firstDigit p e hp x = r)

/-- The set of points in `Fin (p ^ e)` satisfying `(x : ℤ) ≡ a [ZMOD p^k]`. -/
def powerClass (p e k : ℕ) (a : ℤ) : Finset (Fin (p ^ e)) :=
  Finset.univ.filter (fun x => (x.val : ℤ) ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)])

/-- Exact count of a congruence class mod `p^k` (`k ≤ e`) on `Fin (p ^ e)`. -/
theorem powerClass_card {p : ℕ} (hp : 0 < p) {e k : ℕ} (hk : k ≤ e) (a : ℤ) :
    (powerClass p e k a).card = p ^ (e - k) := by
  let d : ℕ := p ^ k
  have hdp : 0 < d := pow_pos hp k
  have hdi : (0 : ℤ) < d := by exact_mod_cast hdp
  let r : ℕ := (a % (d : ℤ)).toNat
  have hr : (r : ℤ) = a % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdi.ne')
  have heq (x : ℕ) : ((x : ℤ) ≡ a [ZMOD (d : ℤ)]) ↔ x ≡ r [MOD d] := by
    have hmod : (r : ℤ) ≡ a [ZMOD (d : ℤ)] := by
      rw [hr]
      exact Int.mod_modEq _ _
    exact ⟨fun hx => Int.natCast_modEq_iff.mp (hx.trans hmod.symm),
      fun hx => (Int.natCast_modEq_iff.mpr hx).trans hmod⟩
  have hprod : p ^ e = p ^ (e - k) * d := by
    dsimp [d]
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hcard : (powerClass p e k a).card = (p ^ e).count (fun x => x ≡ r [MOD d]) := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (powerClass p e k a).map Fin.valEmbedding =
        (Finset.range (p ^ e)).filter (fun x => x ≡ r [MOD d]) := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map]
      congr 1
      ext x
      simpa [powerClass, Function.comp_def, d] using heq x.val
    rw [← hset, Finset.card_map]
  rw [hcard, Nat.count_modEq_card _ hdp, hprod]
  simp [hdp]

/-- A mod-`p` congruence class coincides with a single `digitFibre`. -/
theorem powerClass_one_eq_digitFibre {p e : ℕ} (hp : 0 < p) (a : ℤ) :
    powerClass p e 1 a =
      digitFibre p e hp ⟨(a % (p : ℤ)).toNat, by
        have hpi : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
        have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a hpi
        have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a hpi.ne'
        omega⟩ := by
  have hpi : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a hpi.ne'
  ext x
  simp only [powerClass, digitFibre, firstDigit, Finset.mem_filter, Finset.mem_univ, true_and,
    pow_one, Fin.mk.injEq]
  constructor
  · intro hx
    have hm : (x.val : ℤ) % (p : ℤ) = a % (p : ℤ) := hx
    have h1 : ((x.val % p : ℕ) : ℤ) = a % (p : ℤ) := by
      rw [Int.natCast_emod]
      exact hm
    omega
  · intro hx
    change (x.val : ℤ) % (p : ℤ) = a % (p : ℤ)
    rw [← Int.natCast_emod]
    have hto : ((a % (p : ℤ)).toNat : ℤ) = a % (p : ℤ) := Int.toNat_of_nonneg hnn
    rw [hx, hto]

theorem digitFibre_card {p e : ℕ} (hp : 0 < p) (he : 1 ≤ e) (r : Fin p) :
    (digitFibre p e hp r).card = p ^ (e - 1) := by
  have hEq : digitFibre p e hp r = powerClass p e 1 (r.val : ℤ) := by
    rw [powerClass_one_eq_digitFibre hp (r.val : ℤ)]
    congr 1
    ext
    have hlt : r.val < p := r.isLt
    have hmod : (r.val : ℤ) % (p : ℤ) = (r.val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    simp [hmod]
  rw [hEq]
  exact powerClass_card hp he (r.val : ℤ)

/-! ## Section 2: General Non-Uniform Live-Digit Water-Filling Measure -/

/-- Surviving (pure-avoiding) residues inside digit fibre `r : Fin p`. -/
def survFibre (p e : ℕ) (hp : 0 < p) (pure : Fin (p ^ e) → Bool) (r : Fin p) :
    Finset (Fin (p ^ e)) :=
  (digitFibre p e hp r).filter (fun x => !(pure x))

/-- Relative surviving Haar mass inside digit fibre `r : Fin p`. -/
def relSurvival (p e : ℕ) (hp : 0 < p) (pure : Fin (p ^ e) → Bool) (r : Fin p) : ℚ :=
  ((survFibre p e hp pure r).card : ℚ) / ((p ^ (e - 1) : ℕ) : ℚ)

/-- Non-uniform live-digit water-filling probability measure on `Fin (p ^ e)`:
assigns total weight `w r` uniformly across all surviving residues inside each
digit fibre `r`, and `0` on every retained pure-power residue. -/
def waterFillMeasure (p e : ℕ) (hp : 0 < p) (pure : Fin (p ^ e) → Bool)
    (w : Fin p → ℚ) (x : Fin (p ^ e)) : ℚ :=
  if pure x then 0
  else w (firstDigit p e hp x) / ((survFibre p e hp pure (firstDigit p e hp x)).card : ℚ)

theorem waterFillMeasure_nonneg {p e : ℕ} (hp : 0 < p) (pure : Fin (p ^ e) → Bool)
    (w : Fin p → ℚ) (hw : ∀ r, 0 ≤ w r) (x : Fin (p ^ e)) :
    0 ≤ waterFillMeasure p e hp pure w x := by
  unfold waterFillMeasure
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hw _) (Nat.cast_nonneg _)

theorem waterFillMeasure_pure_zero {p e : ℕ} (hp : 0 < p) (pure : Fin (p ^ e) → Bool)
    (w : Fin p → ℚ) (x : Fin (p ^ e)) (hx : pure x = true) :
    waterFillMeasure p e hp pure w x = 0 := by
  simp [waterFillMeasure, hx]

/-- Total weight assigned by `waterFillMeasure` to digit fibre `r` equals `w r`. -/
theorem waterFillMeasure_digitFibre_sum {p e : ℕ} (hp : 0 < p) (pure : Fin (p ^ e) → Bool)
    (Live : Finset (Fin p)) (w s_min : Fin p → ℚ)
    (hw_out : ∀ r, r ∉ Live → w r = 0)
    (hs_pos : ∀ r ∈ Live, 0 < s_min r)
    (hs_le : ∀ r ∈ Live, s_min r ≤ relSurvival p e hp pure r) (r : Fin p) :
    ∑ x ∈ digitFibre p e hp r, waterFillMeasure p e hp pure w x = w r := by
  have hsum :
      ∑ x ∈ digitFibre p e hp r, waterFillMeasure p e hp pure w x =
        ∑ _x ∈ survFibre p e hp pure r, w r / ((survFibre p e hp pure r).card : ℚ) := by
    rw [survFibre, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have hfd : firstDigit p e hp x = r := (Finset.mem_filter.mp hx).2
    unfold waterFillMeasure
    rw [hfd]
    cases hpx : pure x <;> simp [survFibre]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  by_cases hr : r ∈ Live
  · have hrel_pos : 0 < relSurvival p e hp pure r := (hs_pos r hr).trans_le (hs_le r hr)
    have hcard_ne : ((survFibre p e hp pure r).card : ℚ) ≠ 0 := by
      intro h0
      unfold relSurvival at hrel_pos
      rw [h0, zero_div] at hrel_pos
      exact lt_irrefl 0 hrel_pos
    field_simp [hcard_ne]
  · rw [hw_out r hr, zero_div, mul_zero]

/-- `waterFillMeasure` is a normalized probability measure on `Fin (p ^ e)`. -/
theorem waterFillMeasure_sum_one {p e : ℕ} (hp : 0 < p) (pure : Fin (p ^ e) → Bool)
    (Live : Finset (Fin p)) (w s_min : Fin p → ℚ)
    (hw_sum : ∑ r ∈ Live, w r = 1)
    (hw_out : ∀ r, r ∉ Live → w r = 0)
    (hs_pos : ∀ r ∈ Live, 0 < s_min r)
    (hs_le : ∀ r ∈ Live, s_min r ≤ relSurvival p e hp pure r) :
    ∑ x : Fin (p ^ e), waterFillMeasure p e hp pure w x = 1 := by
  have hpart :
      ∑ x : Fin (p ^ e), waterFillMeasure p e hp pure w x =
        ∑ r : Fin p, ∑ x ∈ digitFibre p e hp r, waterFillMeasure p e hp pure w x := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (firstDigit p e hp x)) _
  rw [hpart]
  have h1 :
      ∑ r : Fin p, ∑ x ∈ digitFibre p e hp r, waterFillMeasure p e hp pure w x =
        ∑ r : Fin p, w r := by
    apply Finset.sum_congr rfl
    intro r _
    exact waterFillMeasure_digitFibre_sum hp pure Live w s_min hw_out hs_pos hs_le r
  rw [h1]
  have h2 : ∑ r : Fin p, w r = ∑ r ∈ Live, w r := by
    symm
    apply Finset.sum_subset (Finset.subset_univ Live)
    intro r _ hr
    exact hw_out r hr
  rw [h2, hw_sum]

/-- Depth-1 cylinder cap: every residue class mod `p` has mass `≤ u1` whenever
`w r ≤ u1` on all live digits. -/
theorem waterFillMeasure_depth1_cap {p e : ℕ} (hp : 0 < p) (pure : Fin (p ^ e) → Bool)
    (Live : Finset (Fin p)) (w s_min : Fin p → ℚ) (u1 : ℚ)
    (hu1 : 0 ≤ u1)
    (hw_cap : ∀ r ∈ Live, w r ≤ u1)
    (hw_out : ∀ r, r ∉ Live → w r = 0)
    (hs_pos : ∀ r ∈ Live, 0 < s_min r)
    (hs_le : ∀ r ∈ Live, s_min r ≤ relSurvival p e hp pure r) (a : ℤ) :
    mass (waterFillMeasure p e hp pure w)
        (fun x => decide ((x.val : ℤ) ≡ a [ZMOD (p : ℤ)])) ≤ u1 := by
  have hmass :
      mass (waterFillMeasure p e hp pure w)
          (fun x => decide ((x.val : ℤ) ≡ a [ZMOD (p : ℤ)])) =
        ∑ x ∈ powerClass p e 1 a, waterFillMeasure p e hp pure w x := by
    unfold mass powerClass
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [hmass, powerClass_one_eq_digitFibre hp a,
    waterFillMeasure_digitFibre_sum hp pure Live w s_min hw_out hs_pos hs_le]
  generalize_proofs hlt
  by_cases hr : (⟨(a % (p : ℤ)).toNat, hlt⟩ : Fin p) ∈ Live
  · exact hw_cap _ hr
  · rw [hw_out _ hr]
    exact hu1

/-- Pointwise density bound inside every live digit:
`waterFillMeasure x ≤ (p * w r / s_min r) / p^e`. -/
theorem waterFillMeasure_pointwise_le {p e : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (pure : Fin (p ^ e) → Bool) (Live : Finset (Fin p)) (w s_min : Fin p → ℚ) (γ : ℚ)
    (hγ : 0 ≤ γ)
    (hw_nonneg : ∀ r, 0 ≤ w r)
    (hw_out : ∀ r, r ∉ Live → w r = 0)
    (hs_pos : ∀ r ∈ Live, 0 < s_min r)
    (hs_le : ∀ r ∈ Live, s_min r ≤ relSurvival p e hp pure r)
    (hγ_cap : ∀ r ∈ Live, (p : ℚ) * w r / s_min r ≤ γ) (x : Fin (p ^ e)) :
    waterFillMeasure p e hp pure w x ≤ γ / (p : ℚ) ^ e := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := pow_pos hpq e
  have hpe1_pos : (0 : ℚ) < (p : ℚ) ^ (e - 1) := pow_pos hpq (e - 1)
  have hpow : (p : ℚ) ^ e = (p : ℚ) * (p : ℚ) ^ (e - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel he]
  unfold waterFillMeasure
  split_ifs
  · exact div_nonneg hγ hpe_pos.le
  · set r := firstDigit p e hp x
    by_cases hr : r ∈ Live
    · have hs := hs_pos r hr
      have hrel := hs_le r hr
      unfold relSurvival at hrel
      rw [Nat.cast_pow] at hrel
      have hcard_ge : s_min r * (p : ℚ) ^ (e - 1) ≤ ((survFibre p e hp pure r).card : ℚ) :=
        (le_div_iff₀ hpe1_pos).mp hrel
      have hden_pos : 0 < s_min r * (p : ℚ) ^ (e - 1) := mul_pos hs hpe1_pos
      have h1 : w r / ((survFibre p e hp pure r).card : ℚ) ≤
          w r / (s_min r * (p : ℚ) ^ (e - 1)) :=
        div_le_div_of_nonneg_left (hw_nonneg r) hden_pos hcard_ge
      have h2 : w r / (s_min r * (p : ℚ) ^ (e - 1)) =
          ((p : ℚ) * w r / s_min r) / (p : ℚ) ^ e := by
        rw [hpow]
        field_simp [hpq.ne', hs.ne', hpe1_pos.ne']
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (hγ_cap r hr) hpe_pos.le)
    · rw [hw_out r hr, zero_div]
      exact div_nonneg hγ hpe_pos.le

/-- Depth-`k` (`2 ≤ k ≤ e`) cylinder cap: every residue class mod `p^k` has mass
`≤ γ / p^k` whenever `p * w r / s_min r ≤ γ` on all live digits. -/
theorem waterFillMeasure_depthk_cap {p e k : ℕ} (hp : 0 < p) (he : 1 ≤ e)
    (hk : k ≤ e) (pure : Fin (p ^ e) → Bool)
    (Live : Finset (Fin p)) (w s_min : Fin p → ℚ) (γ : ℚ)
    (hγ : 0 ≤ γ)
    (hw_nonneg : ∀ r, 0 ≤ w r)
    (hw_out : ∀ r, r ∉ Live → w r = 0)
    (hs_pos : ∀ r ∈ Live, 0 < s_min r)
    (hs_le : ∀ r ∈ Live, s_min r ≤ relSurvival p e hp pure r)
    (hγ_cap : ∀ r ∈ Live, (p : ℚ) * w r / s_min r ≤ γ) (a : ℤ) :
    mass (waterFillMeasure p e hp pure w)
        (fun x => decide ((x.val : ℤ) ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)])) ≤
      γ / (p : ℚ) ^ k := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hmass :
      mass (waterFillMeasure p e hp pure w)
          (fun x => decide ((x.val : ℤ) ≡ a [ZMOD ((p ^ k : ℕ) : ℤ)])) =
        ∑ x ∈ powerClass p e k a, waterFillMeasure p e hp pure w x := by
    unfold mass powerClass
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [hmass]
  calc
    ∑ x ∈ powerClass p e k a, waterFillMeasure p e hp pure w x
        ≤ ∑ _x ∈ powerClass p e k a, γ / (p : ℚ) ^ e := by
          apply Finset.sum_le_sum
          intro x _
          exact waterFillMeasure_pointwise_le hp he pure Live w s_min γ hγ hw_nonneg hw_out
            hs_pos hs_le hγ_cap x
    _ = ((powerClass p e k a).card : ℚ) * (γ / (p : ℚ) ^ e) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (p : ℚ) ^ (e - k) * (γ / (p : ℚ) ^ e) := by
          rw [powerClass_card hp hk a, Nat.cast_pow]
    _ = γ / (p : ℚ) ^ k := by
          have hpow : (p : ℚ) ^ e = (p : ℚ) ^ (e - k) * (p : ℚ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk]
          rw [hpow]
          field_simp [pow_ne_zero (e - k) hpq.ne', pow_ne_zero k hpq.ne']

/-! ## Section 3: Per-digit relative survival lower bound -/

/-- Exact telescoping identity for `∑_{k=2}^m 1 / p^k` (`1 ≤ m`). -/
private theorem inv_pow_sum_Icc_two_eq {p : ℕ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) :
    ((p : ℚ) - 1) * (∑ k ∈ Finset.Icc 2 m, (1 : ℚ) / (p : ℚ) ^ k) =
      1 / (p : ℚ) - 1 / (p : ℚ) ^ m := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 2 n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hpn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero n hpq
    rw [pow_succ]
    field_simp [hpq, hpn]
    ring

private theorem inv_pow_sum_Icc_two_le {p : ℕ} (hp : 1 < p) (m : ℕ) :
    ∑ k ∈ Finset.Icc 2 m, (1 : ℚ) / (p : ℚ) ^ k ≤
      1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [show Finset.Icc 2 0 = ∅ by decide, Finset.sum_empty]
    positivity
  · have hEq := inv_pow_sum_Icc_two_eq hp hm
    have hterm_nonneg : (0 : ℚ) ≤ 1 / (p : ℚ) ^ m := by positivity
    have hle : ((p : ℚ) - 1) * (∑ k ∈ Finset.Icc 2 m, (1 : ℚ) / (p : ℚ) ^ k) ≤ 1 / (p : ℚ) := by
      linarith
    have hdiv := (le_div_iff₀' hpm1).mpr hle
    have hrhs : (1 / (p : ℚ)) / ((p : ℚ) - 1) = 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
      field_simp [hp0.ne', hpm1.ne']
    rwa [hrhs] at hdiv

/-- Boolean pure-hit indicator for a finite phase set `Q` on `Fin (p ^ e)`. -/
def pureHit (Q : Finset Phase) (p e : ℕ) (x : Fin (p ^ e)) : Bool :=
  decide (∃ q ∈ Q, phaseHits q x.val)

/-- Per-digit relative survival lower bound:
if `Q` is supported on `{p^k : 2 ≤ k ≤ e}` (no depth-1 phase hits live digit `r`),
at most `c_r` phases at depth `2` hit digit `r`, and at most `b_hi` phases occur at
each depth `3 ≤ k ≤ e`, then `1 - c_r / p - b_hi / (p * (p - 1)) ≤ relSurvival r`. -/
theorem relSurvival_lower_bound {p e : ℕ} (hp : 1 < p) (he : 1 ≤ e)
    (Q : Finset Phase) (r : Fin p) (c_r b_hi : ℕ)
    (hQ : ∀ q ∈ Q, ∃ k ∈ Finset.Icc 2 e, q.1 = p ^ k)
    (h2 : (Q.filter (fun q => q.1 = p ^ 2 ∧ (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)])).card ≤ c_r)
    (h3 : ∀ k, 3 ≤ k → k ≤ e → (Q.filter (fun q => q.1 = p ^ k)).card ≤ b_hi) :
    1 - (c_r : ℚ) / (p : ℚ) - (b_hi : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) ≤
      relSurvival p e (by omega) (pureHit Q p e) r := by
  have hp0 : 0 < p := by omega
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpe1_pos : (0 : ℚ) < (p : ℚ) ^ (e - 1) := pow_pos hpq (e - 1)
  let hitInFibre := (digitFibre p e hp0 r).filter (fun x => pureHit Q p e x = true)
  have hpart : (survFibre p e hp0 (pureHit Q p e) r).card + hitInFibre.card = p ^ (e - 1) := by
    have hsum : (survFibre p e hp0 (pureHit Q p e) r).card + hitInFibre.card =
        (digitFibre p e hp0 r).card := by
      have hEq : survFibre p e hp0 (pureHit Q p e) r =
          (digitFibre p e hp0 r).filter (fun x => ¬ (pureHit Q p e x = true)) := by
        ext x
        simp [survFibre]
      rw [hEq, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    rw [hsum, digitFibre_card hp0 he r]
  let Qhit := Q.filter (fun q => (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)])
  have hUnion : hitInFibre ⊆ Qhit.biUnion (fun q =>
      Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxDig, hxHit⟩
    have hxMod : x.val % p = r.val := by
      have hfd := (Finset.mem_filter.mp hxDig).2
      exact congrArg Fin.val hfd
    rcases (decide_eq_true_eq.mp hxHit) with ⟨q, hqQ, hqx⟩
    rcases hQ q hqQ with ⟨k, hkIcc, hqk⟩
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hkIcc).1
    have hpDvd : ((p : ℕ) : ℤ) ∣ (q.1 : ℤ) := by
      rw [hqk]
      exact_mod_cast dvd_pow_self p (by omega : k ≠ 0)
    have hxr : (r.val : ℤ) ≡ (x.val : ℤ) [ZMOD (p : ℤ)] := by
      change (r.val : ℤ) % (p : ℤ) = (x.val : ℤ) % (p : ℤ)
      rw [← Int.natCast_emod, ← Int.natCast_emod, hxMod, Nat.mod_eq_of_lt r.isLt]
    have hrq : (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)] := hxr.trans (hqx.of_dvd hpDvd)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hrq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hqx⟩⟩
  have hQhitDecomp : Qhit = (Finset.Icc 2 e).biUnion (fun k => Qhit.filter fun q => q.1 = p ^ k) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hq
      rcases hQ q (Finset.mem_filter.mp hq).1 with ⟨k, hk, hqk⟩
      exact ⟨k, hk, hq, hqk⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hDisj : Set.PairwiseDisjoint (Finset.Icc 2 e : Set ℕ)
      (fun k => Qhit.filter fun q => q.1 = p ^ k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq1 : q.1 = p ^ k₁ := (Finset.mem_filter.mp h1).2
    have hq2 : q.1 = p ^ k₂ := (Finset.mem_filter.mp h2).2
    exact hne (Nat.pow_right_injective hp (hq1.symm.trans hq2))
  have hHitCard : hitInFibre.card ≤
      ∑ k ∈ Finset.Icc 2 e, (Qhit.filter fun q => q.1 = p ^ k).card * p ^ (e - k) := by
    calc
      hitInFibre.card
          ≤ (Qhit.biUnion (fun q =>
              Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val))).card :=
            Finset.card_le_card hUnion
      _ ≤ ∑ q ∈ Qhit, (Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)).card :=
            Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.Icc 2 e,
            ∑ q ∈ Qhit.filter (fun q => q.1 = p ^ k),
              (Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)).card := by
            conv_lhs => rw [hQhitDecomp]
            rw [Finset.sum_biUnion hDisj]
      _ = ∑ k ∈ Finset.Icc 2 e, (Qhit.filter fun q => q.1 = p ^ k).card * p ^ (e - k) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
            have hconst :
                ∑ q ∈ Qhit.filter (fun q => q.1 = p ^ k),
                  (Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val)).card =
                ∑ _q ∈ Qhit.filter (fun q => q.1 = p ^ k), p ^ (e - k) := by
              apply Finset.sum_congr rfl
              intro q hq
              have hqk : q.1 = p ^ k := (Finset.mem_filter.mp hq).2
              have hEq : Finset.univ.filter (fun x : Fin (p ^ e) => phaseHits q x.val) =
                  powerClass p e k q.2 := by
                ext x
                simp [phaseHits, powerClass, hqk]
              rw [hEq]
              exact powerClass_card hp0 hke q.2
            rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hHitRatio : (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1) ≤
      (c_r : ℚ) / (p : ℚ) + (b_hi : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
    have hHitQ : (hitInFibre.card : ℚ) ≤
        ∑ k ∈ Finset.Icc 2 e,
          ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) * (p : ℚ) ^ (e - k) := by
      exact_mod_cast hHitCard
    have hstep1 : (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1) ≤
        ∑ k ∈ Finset.Icc 2 e,
          ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) / (p : ℚ) ^ (k - 1) := by
      calc
        (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1)
            ≤ (∑ k ∈ Finset.Icc 2 e,
                ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) * (p : ℚ) ^ (e - k)) /
                (p : ℚ) ^ (e - 1) :=
              div_le_div_of_nonneg_right hHitQ hpe1_pos.le
        _ = ∑ k ∈ Finset.Icc 2 e,
              (((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) * (p : ℚ) ^ (e - k)) /
                (p : ℚ) ^ (e - 1) := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              simp only [← div_eq_mul_inv]
        _ = ∑ k ∈ Finset.Icc 2 e,
              ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) / (p : ℚ) ^ (k - 1) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hk2 := (Finset.mem_Icc.mp hk).1
              have hke := (Finset.mem_Icc.mp hk).2
              have hpow : (p : ℚ) ^ (e - 1) = (p : ℚ) ^ (e - k) * (p : ℚ) ^ (k - 1) := by
                rw [← pow_add]
                congr 1
                omega
              rw [hpow]
              field_simp [pow_ne_zero (e - k) hpq.ne', pow_ne_zero (k - 1) hpq.ne']
    apply hstep1.trans
    by_cases he2 : e < 2
    · have hEmpty : Finset.Icc 2 e = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hEmpty, Finset.sum_empty]
      positivity
    · have he2' : 2 ≤ e := by omega
      have hIcc : Finset.Icc 2 e = insert 2 (Finset.Icc 3 e) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : 2 ∉ Finset.Icc 3 e := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot2]
      have h2card : (Qhit.filter fun q => q.1 = p ^ 2).card ≤ c_r := by
        have hEq : Qhit.filter (fun q => q.1 = p ^ 2) =
            Q.filter (fun q => q.1 = p ^ 2 ∧ (r.val : ℤ) ≡ q.2 [ZMOD (p : ℤ)]) := by
          ext q; simp only [Qhit, Finset.mem_filter]; tauto
        rw [hEq]
        exact h2
      have hterm2 : ((Qhit.filter fun q => q.1 = p ^ 2).card : ℚ) / (p : ℚ) ^ (2 - 1) ≤
          (c_r : ℚ) / (p : ℚ) := by
        simp only [show 2 - 1 = 1 by decide, pow_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h2card) hpq.le
      have htail :
          ∑ k ∈ Finset.Icc 3 e,
            ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) / (p : ℚ) ^ (k - 1) ≤
            (b_hi : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
        have h1 :
            ∑ k ∈ Finset.Icc 3 e,
              ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) / (p : ℚ) ^ (k - 1) ≤
            ∑ k ∈ Finset.Icc 3 e, (b_hi : ℚ) * ((1 : ℚ) / (p : ℚ) ^ (k - 1)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk3 := (Finset.mem_Icc.mp hk).1
          have hke := (Finset.mem_Icc.mp hk).2
          have hsub : Qhit.filter (fun q => q.1 = p ^ k) ⊆ Q.filter (fun q => q.1 = p ^ k) := by
            intro q hq
            simp only [Qhit, Finset.mem_filter] at hq ⊢
            exact ⟨hq.1.1, hq.2⟩
          have hbk : ((Qhit.filter fun q => q.1 = p ^ k).card : ℚ) ≤ (b_hi : ℚ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (h3 k hk3 hke)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hbk (by positivity)
        have hshift :
            ∑ k ∈ Finset.Icc 3 e, (1 : ℚ) / (p : ℚ) ^ (k - 1) =
              ∑ j ∈ Finset.Icc 2 (e - 1), (1 : ℚ) / (p : ℚ) ^ j := by
          apply Finset.sum_nbij (fun k => k - 1)
          · intro k hk
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · intro k₁ hk₁ k₂ hk₂ heq
            dsimp only at heq
            simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
            omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            refine ⟨j + 1, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Icc]
            omega
          · intro k _
            rfl
        calc
          _ ≤ ∑ k ∈ Finset.Icc 3 e, (b_hi : ℚ) * ((1 : ℚ) / (p : ℚ) ^ (k - 1)) := h1
          _ = (b_hi : ℚ) * (∑ k ∈ Finset.Icc 3 e, (1 : ℚ) / (p : ℚ) ^ (k - 1)) := by
                rw [← Finset.mul_sum]
          _ = (b_hi : ℚ) * (∑ j ∈ Finset.Icc 2 (e - 1), (1 : ℚ) / (p : ℚ) ^ j) := by
                rw [hshift]
          _ ≤ (b_hi : ℚ) * (1 / ((p : ℚ) * ((p : ℚ) - 1))) :=
                mul_le_mul_of_nonneg_left (inv_pow_sum_Icc_two_le hp (e - 1)) (Nat.cast_nonneg _)
          _ = (b_hi : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by ring
      linarith
  have hRelEq : relSurvival p e hp0 (pureHit Q p e) r =
      1 - (hitInFibre.card : ℚ) / (p : ℚ) ^ (e - 1) := by
    unfold relSurvival
    rw [Nat.cast_pow]
    have hpartQ : ((survFibre p e hp0 (pureHit Q p e) r).card : ℚ) + (hitInFibre.card : ℚ) =
        (p : ℚ) ^ (e - 1) := by exact_mod_cast hpart
    have hsub : ((survFibre p e hp0 (pureHit Q p e) r).card : ℚ) =
        (p : ℚ) ^ (e - 1) - (hitInFibre.card : ℚ) := by linarith
    rw [hsub]
    field_simp [hpe1_pos.ne']
  rw [hRelEq]
  linarith

/-! ## Section 4: Concrete Verified Instantiations -/

/-! ### 4A. Uniform `(1, 1, 1, 1)` root-balance constants at `p = 11, 13, 17, 19` -/

/-- Uniform root-balance survival, `u_1`, and `γ = p * u_1 / s_min` constants
at `p = 11, 13, 17, 19` (`c_r = 1`, `b_hi = 4`, `L = p - 4` live digits). -/
theorem uniform_root_balance_constants :
    -- p = 11: L = 7, s_min = 48/55, u_1 = 1/7, γ = 605/336
    (1 - (1 : ℚ) / 11 - 4 / (11 * (11 - 1)) = 48 / 55 ∧
     (11 : ℚ) * (1 / 7) / (48 / 55) = 605 / 336) ∧
    -- p = 13: L = 9, s_min = 35/39, u_1 = 1/9, γ = 169/105
    (1 - (1 : ℚ) / 13 - 4 / (13 * (13 - 1)) = 35 / 39 ∧
     (13 : ℚ) * (1 / 9) / (35 / 39) = 169 / 105) ∧
    -- p = 17: L = 13, s_min = 63/68, u_1 = 1/13, γ = 1156/819
    (1 - (1 : ℚ) / 17 - 4 / (17 * (17 - 1)) = 63 / 68 ∧
     (17 : ℚ) * (1 / 13) / (63 / 68) = 1156 / 819) ∧
    -- p = 19: L = 15, s_min = 160/171, u_1 = 1/15, γ = 1083/800
    (1 - (1 : ℚ) / 19 - 4 / (19 * (19 - 1)) = 160 / 171 ∧
     (19 : ℚ) * (1 / 15) / (160 / 171) = 1083 / 800) := by
  norm_num

/-! ### 4B. AGY's Water-Filling `(2, 1, 1)` Exact Weights & Caps at `p = 11` -/

/-- Exact water-filling weights on the 7 live digits `{0, 1, 2, 3, 4, 5, 6} ⊆ Fin 11`
for partition `(2, 1, 1)` (digit `0` has `c_0 = 2`, digits `1, 2` have `c = 1`,
digits `3, 4, 5, 6` have `c = 0`, digits `7..10` are dead). -/
def wf11_211_weight (r : Fin 11) : ℚ :=
  if r.val = 0 then 2107 / 16263
  else if r.val ≤ 2 then 784 / 5421
  else if r.val ≤ 6 then 17 / 117
  else 0

/-- Per-digit relative survival lower bounds `s_min r = 1 - c_r/11 - 4/110` for
partition `(2, 1, 1)` at `p = 11`. -/
def wf11_211_smin (r : Fin 11) : ℚ :=
  if r.val = 0 then 43 / 55
  else if r.val ≤ 2 then 48 / 55
  else if r.val ≤ 6 then 53 / 55
  else 0

/-- The 7 live digits `{0, 1, 2, 3, 4, 5, 6} ⊆ Fin 11`. -/
def wf11_live : Finset (Fin 11) :=
  Finset.univ.filter (fun r : Fin 11 => r.val ≤ 6)

theorem wf11_211_smin_eq_formula :
    (1 - (2 : ℚ) / 11 - 4 / (11 * (11 - 1)) = 43 / 55) ∧
    (1 - (1 : ℚ) / 11 - 4 / (11 * (11 - 1)) = 48 / 55) ∧
    (1 - (0 : ℚ) / 11 - 4 / (11 * (11 - 1)) = 53 / 55) := by
  norm_num

theorem wf11_211_weight_nonneg (r : Fin 11) : 0 ≤ wf11_211_weight r := by
  unfold wf11_211_weight
  split_ifs <;> norm_num

theorem wf11_211_weight_out (r : Fin 11) (hr : r ∉ wf11_live) :
    wf11_211_weight r = 0 := by
  have hgt : ¬ r.val ≤ 6 := by
    intro hle
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hle⟩)
  unfold wf11_211_weight
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hgt]

theorem wf11_211_smin_pos (r : Fin 11) (hr : r ∈ wf11_live) :
    0 < wf11_211_smin r := by
  have hle : r.val ≤ 6 := (Finset.mem_filter.mp hr).2
  unfold wf11_211_smin
  split_ifs <;> first | omega | norm_num

theorem wf11_211_weight_le_u1 (r : Fin 11) (hr : r ∈ wf11_live) :
    wf11_211_weight r ≤ 17 / 117 := by
  have hle : r.val ≤ 6 := (Finset.mem_filter.mp hr).2
  unfold wf11_211_weight
  split_ifs <;> first | omega | norm_num

theorem wf11_211_gamma_cap (r : Fin 11) (hr : r ∈ wf11_live) :
    (11 : ℚ) * wf11_211_weight r / wf11_211_smin r ≤ 29645 / 16263 := by
  have hle : r.val ≤ 6 := (Finset.mem_filter.mp hr).2
  unfold wf11_211_weight wf11_211_smin
  split_ifs <;> first | omega | norm_num

theorem wf11_211_weight_sum : ∑ r ∈ wf11_live, wf11_211_weight r = 1 := by
  have hsum : ∑ r ∈ wf11_live, wf11_211_weight r = ∑ r : Fin 11, wf11_211_weight r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    exact wf11_211_weight_out r hr
  rw [hsum]
  have hfin : (Finset.univ : Finset (Fin 11)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
       ⟨10, by decide⟩} := by decide
  rw [hfin]
  norm_num [wf11_211_weight]

/-- Complete packaged instantiation of AGY's `(2, 1, 1)` water-filling measure on `Fin (11 ^ e)`:
normalized, pure-avoiding, depth-1 cap `17 / 117`, and depth-`k` (`k ≤ e`) cap `(29645 / 16263) / 11^k`. -/
theorem wf11_211_measure_spec {e : ℕ} (he : 1 ≤ e) (pure : Fin (11 ^ e) → Bool)
    (hs_le : ∀ r ∈ wf11_live, wf11_211_smin r ≤ relSurvival 11 e (by decide) pure r) :
    let μ := waterFillMeasure 11 e (by decide) pure wf11_211_weight
    (∀ x, 0 ≤ μ x) ∧
    (∑ x, μ x = 1) ∧
    (∀ x, pure x = true → μ x = 0) ∧
    (∀ a : ℤ, mass μ (fun x => decide ((x.val : ℤ) ≡ a [ZMOD (11 : ℤ)])) ≤ 17 / 117) ∧
    (∀ k, k ≤ e → ∀ a : ℤ,
      mass μ (fun x => decide ((x.val : ℤ) ≡ a [ZMOD ((11 ^ k : ℕ) : ℤ)])) ≤
        (29645 / 16263 : ℚ) / (11 : ℚ) ^ k) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact waterFillMeasure_nonneg (by decide) pure wf11_211_weight wf11_211_weight_nonneg
  · exact waterFillMeasure_sum_one (by decide) pure wf11_live wf11_211_weight wf11_211_smin
      wf11_211_weight_sum wf11_211_weight_out wf11_211_smin_pos hs_le
  · exact waterFillMeasure_pure_zero (by decide) pure wf11_211_weight
  · intro a
    exact waterFillMeasure_depth1_cap (by decide) pure wf11_live wf11_211_weight wf11_211_smin
      (17 / 117) (by norm_num) wf11_211_weight_le_u1 wf11_211_weight_out wf11_211_smin_pos hs_le a
  · intro k hk a
    exact waterFillMeasure_depthk_cap (by decide) he hk pure wf11_live wf11_211_weight
      wf11_211_smin (29645 / 16263) (by norm_num) wf11_211_weight_nonneg wf11_211_weight_out
      wf11_211_smin_pos hs_le wf11_211_gamma_cap a

#print axioms powerClass_card
#print axioms digitFibre_card
#print axioms waterFillMeasure_nonneg
#print axioms waterFillMeasure_pure_zero
#print axioms waterFillMeasure_digitFibre_sum
#print axioms waterFillMeasure_sum_one
#print axioms waterFillMeasure_depth1_cap
#print axioms waterFillMeasure_pointwise_le
#print axioms waterFillMeasure_depthk_cap
#print axioms relSurvival_lower_bound
#print axioms uniform_root_balance_constants
#print axioms wf11_211_weight_sum
#print axioms wf11_211_measure_spec

end WaterFillLiveDigit
