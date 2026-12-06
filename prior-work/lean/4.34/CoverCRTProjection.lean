import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace CoverCRTProjection

structure Row where
  level : ℕ
  cofactor : ℕ
  residue : ℤ

def Row.hits (r : Row) (z : ℤ) : Prop :=
  z ≡ r.residue [ZMOD ((3 ^ r.level * r.cofactor : ℕ) : ℤ)]

def Row.active (r : Row) (t : ℕ) : Prop :=
  (t : ℤ) ≡ r.residue [ZMOD ((3 ^ r.level : ℕ) : ℤ)]

def Row.exteriorHit (r : Row) (x : ℕ) : Prop :=
  (x : ℤ) ≡ r.residue [ZMOD (r.cofactor : ℤ)]

def Live {ι : Type*} (rows : ι → Row) (t : ℕ) : Prop :=
  ∀ j, (rows j).cofactor = 1 → ¬ (rows j).active t

/-- The two projected congruences identify the same original row, including
for negative integer representatives. -/
theorem row_hits_iff {r : Row} {h M t x : ℕ} {z : ℤ}
    (hc : (3 ^ h : ℕ).Coprime M)
    (hi : r.level ≤ h) (hd : r.cofactor ∣ M)
    (ht : z ≡ (t : ℤ) [ZMOD ((3 ^ h : ℕ) : ℤ)])
    (hx : z ≡ (x : ℤ) [ZMOD (M : ℤ)]) :
    r.hits z ↔ r.active t ∧ r.exteriorHit x := by
  have hiDvd : (3 ^ r.level : ℕ) ∣ 3 ^ h := pow_dvd_pow 3 hi
  have htc := ht.of_dvd (Int.natCast_dvd_natCast.mpr hiDvd)
  have hxc := hx.of_dvd (Int.natCast_dvd_natCast.mpr hd)
  have hcop := hc.coprime_dvd_left hiDvd |>.coprime_dvd_right hd
  have hcopInt : (((3 ^ r.level : ℕ) : ℤ).natAbs).Coprime
      ((r.cofactor : ℤ).natAbs) := by simpa using hcop
  unfold Row.hits Row.active Row.exteriorHit
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul hcopInt]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨htc.symm.trans h₁, hxc.symm.trans h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨htc.trans h₁, hxc.trans h₂⟩

/-- A covering of the integers supplies an original eligible row for every
exterior residue on each live ternary fibre. -/
theorem projected_cover {ι : Type*} (rows : ι → Row) {h M : ℕ}
    (hc : (3 ^ h : ℕ).Coprime M)
    (hi : ∀ j, (rows j).level ≤ h) (hd : ∀ j, (rows j).cofactor ∣ M)
    (covers : ∀ z : ℤ, ∃ j, (rows j).hits z)
    (t : Fin (3 ^ h)) (ht : Live rows t.val) (x : Fin M) :
    ∃ j, (rows j).cofactor ≠ 1 ∧ (rows j).active t.val ∧
      (rows j).exteriorHit x.val := by
  let z := Nat.chineseRemainder hc t.val x.val
  obtain ⟨j, hj⟩ := covers (z.val : ℤ)
  have hphase := (row_hits_iff hc (hi j) (hd j)
    (Int.natCast_modEq_iff.mpr z.property.1)
    (Int.natCast_modEq_iff.mpr z.property.2)).mp hj
  exact ⟨j, fun h₁ => ht j h₁ hphase.1, hphase⟩

/-- Put a numerical modulus and integer residue into the ternary row model
using Mathlib's prime factorization and complementary divisor. -/
def Row.ofCongruence (m : ℕ) (a : ℤ) : Row :=
  ⟨m.factorization 3, ordCompl[3] m, a⟩

theorem Row.ofCongruence_hits_iff (m : ℕ) (a z : ℤ) :
    (Row.ofCongruence m a).hits z ↔ z ≡ a [ZMOD (m : ℤ)] := by
  unfold Row.hits Row.ofCongruence
  rw [Nat.ordProj_mul_ordCompl_eq_self m 3]

theorem Row.ofCongruence_cofactor_eq_one_iff (m : ℕ) (a : ℤ) :
    (Row.ofCongruence m a).cofactor = 1 ↔ ∃ i : ℕ, m = 3 ^ i := by
  constructor
  · intro h
    refine ⟨m.factorization 3, ?_⟩
    have hs := Nat.ordProj_mul_ordCompl_eq_self m 3
    change ordCompl[3] m = 1 at h
    rw [h, mul_one] at hs
    exact hs.symm
  · rintro ⟨i, rfl⟩
    exact Nat.ordCompl_self_pow Nat.prime_three

theorem lcm_split_data {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, m j ≠ 0) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    (3 ^ h : ℕ).Coprime M ∧ (∀ j, (rows j).level ≤ h) ∧
      (∀ j, (rows j).cofactor ∣ M) := by
  classical
  dsimp only
  let Q := Finset.univ.lcm m
  have hQ : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j _ => hm j
  have hdiv (j : ι) : m j ∣ Q := Finset.dvd_lcm (Finset.mem_univ j)
  refine ⟨(Nat.coprime_ordCompl Nat.prime_three hQ).pow_left _, ?_, ?_⟩
  · intro j
    exact (Nat.factorization_le_iff_dvd (hm j) hQ).mpr (hdiv j) 3
  · intro j
    exact Nat.dvd_ordCompl_of_dvd_not_dvd ((Nat.ordCompl_dvd (m j) 3).trans (hdiv j))
      (Nat.not_dvd_ordCompl Nat.prime_three (hm j))

theorem covers_ofCongruences {ι : Type*} (m : ι → ℕ) (a : ι → ℤ)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    ∀ z : ℤ, ∃ j, (Row.ofCongruence (m j) (a j)).hits z := by
  intro z
  obtain ⟨j, hj⟩ := covers z
  exact ⟨j, (Row.ofCongruence_hits_iff _ _ _).mpr hj⟩

/-- The period and row metadata can be obtained from the numerical moduli
themselves, with no additional split hypotheses on the integer cover. -/
theorem lcm_cover_projection {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, m j ≠ 0)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (t : Fin (3 ^ h)), Live rows t.val → ∀ (x : Fin M),
      ∃ j, ordCompl[3] (m j) ≠ 1 ∧
        ((t.val : ℤ) ≡ a j [ZMOD ((3 ^ (m j).factorization 3 : ℕ) : ℤ)]) ∧
        ((x.val : ℤ) ≡ a j [ZMOD (ordCompl[3] (m j) : ℤ)]) := by
  classical
  dsimp only
  intro t ht x
  obtain ⟨hc, hi, hd⟩ := lcm_split_data m a hm
  exact projected_cover (fun j => Row.ofCongruence (m j) (a j)) hc hi hd
    (covers_ofCongruences m a covers) t ht x

abbrev Phase := ℕ × ℤ

def Row.phase (r : Row) : Phase :=
  (r.cofactor, r.residue % (r.cofactor : ℤ))

def Phase.hits (phase : Phase) (x : ℕ) : Prop :=
  (x : ℤ) ≡ phase.2 [ZMOD (phase.1 : ℤ)]

theorem Row.phase_hits_iff (r : Row) (x : ℕ) :
    r.phase.hits x ↔ r.exteriorHit x := by
  change ((x : ℤ) ≡ r.residue % (r.cofactor : ℤ) [ZMOD (r.cofactor : ℤ)]) ↔ _
  exact ⟨fun hx => hx.trans (Int.mod_modEq _ _),
    fun hx => hx.trans (Int.mod_modEq _ _).symm⟩

noncomputable def phasesAt {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) :
    Finset Phase := by
  classical
  exact (Finset.univ.filter fun j => (rows j).cofactor ≠ 1 ∧ (rows j).active t).image
    (fun j => (rows j).phase)

theorem mem_phasesAt {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) (p : Phase) :
    p ∈ phasesAt rows t ↔
      ∃ j, (rows j).cofactor ≠ 1 ∧ (rows j).active t ∧ (rows j).phase = p := by
  classical
  simp only [phasesAt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, he⟩ => ⟨j, hj.1, hj.2, he⟩,
    fun ⟨j, h₁, h₂, he⟩ => ⟨j, ⟨h₁, h₂⟩, he⟩⟩

theorem projected_phase_cover {ι : Type*} [Fintype ι] (rows : ι → Row) {h M : ℕ}
    (hc : (3 ^ h : ℕ).Coprime M)
    (hi : ∀ j, (rows j).level ≤ h) (hd : ∀ j, (rows j).cofactor ∣ M)
    (covers : ∀ z : ℤ, ∃ j, (rows j).hits z)
    (t : Fin (3 ^ h)) (ht : Live rows t.val) (x : Fin M) :
    ∃ p ∈ phasesAt rows t.val, p.hits x.val := by
  obtain ⟨j, hj, ha, hx⟩ := projected_cover rows hc hi hd covers t ht x
  exact ⟨(rows j).phase, (mem_phasesAt rows t.val _).mpr ⟨j, hj, ha, rfl⟩,
    ((rows j).phase_hits_iff x.val).mpr hx⟩

/-- A covered point lies in the union of the retained mixed and discarded
phases whenever it avoids the retained pure phases. -/
def UnionHit {M : ℕ} (P : Finset Phase) (x : Fin M) : Prop :=
  ∃ p ∈ P, p.hits x.val

noncomputable def retainedPure (keep : Finset Phase) : Finset Phase := by
  classical
  exact keep.filter fun p => IsPrimePow p.1

noncomputable def retainedMixed (keep : Finset Phase) : Finset Phase := by
  classical
  exact keep.filter fun p => ¬ IsPrimePow p.1

noncomputable def eventMass {M : ℕ} (w : Fin M → ℚ) (E : Fin M → Prop) : ℚ := by
  classical
  exact ∑ x, if E x then w x else 0

theorem phase_partition {M : ℕ} (all keep : Finset Phase) (hkeep : keep ⊆ all)
    (x : Fin M) : UnionHit all x ↔
      UnionHit (retainedPure keep) x ∨ UnionHit (retainedMixed keep) x ∨
        UnionHit (all \ keep) x := by
  classical
  constructor
  · rintro ⟨p, hp, hpx⟩
    by_cases hpk : p ∈ keep
    · by_cases hprime : IsPrimePow p.1
      · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hpk, hprime⟩, hpx⟩
      · exact Or.inr (Or.inl ⟨p, Finset.mem_filter.mpr ⟨hpk, hprime⟩, hpx⟩)
    · exact Or.inr (Or.inr ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpk⟩, hpx⟩)
  · rintro (⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩)
    · exact ⟨p, hkeep (Finset.mem_filter.mp hp).1, hpx⟩
    · exact ⟨p, hkeep (Finset.mem_filter.mp hp).1, hpx⟩
    · exact ⟨p, (Finset.mem_sdiff.mp hp).1, hpx⟩

/-- Exact same-law subtraction. The discarded union pays for precisely the
complement of the retained mixed union once their overlap is subtracted. -/
theorem discarded_minus_overlap {ι : Type*} [Fintype ι] (rows : ι → Row)
    {h M : ℕ} (hc : (3 ^ h : ℕ).Coprime M)
    (hi : ∀ j, (rows j).level ≤ h) (hd : ∀ j, (rows j).cofactor ∣ M)
    (covers : ∀ z : ℤ, ∃ j, (rows j).hits z)
    (t : Fin (3 ^ h)) (ht : Live rows t.val)
    (keep : Finset Phase) (hkeep : keep ⊆ phasesAt rows t.val)
    (w : Fin M → ℚ) (hnorm : ∑ x, w x = 1)
    (hzero : ∀ x, UnionHit (retainedPure keep) x → w x = 0) :
    eventMass w (UnionHit (phasesAt rows t.val \ keep)) -
      eventMass w (fun x => UnionHit (phasesAt rows t.val \ keep) x ∧
        UnionHit (retainedMixed keep) x) =
      1 - eventMass w (UnionHit (retainedMixed keep)) := by
  classical
  rw [← hnorm]
  unfold eventMass
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hcases := (phase_partition _ _ hkeep x).mp
    (projected_phase_cover rows hc hi hd covers t ht x)
  by_cases hm : UnionHit (retainedMixed keep) x <;>
    by_cases hd' : UnionHit (phasesAt rows t.val \ keep) x <;> simp [hm, hd']
  exact (hzero x (hcases.resolve_right (not_or.mpr ⟨hm, hd'⟩))).symm

theorem eventMass_nonneg {M : ℕ} (w : Fin M → ℚ) (hw : ∀ x, 0 ≤ w x)
    (E : Fin M → Prop) : 0 ≤ eventMass w E := by
  classical
  unfold eventMass
  exact Finset.sum_nonneg fun x _ => by split_ifs; exacts [hw x, le_rfl]

/-- Average the covering inequality on any nonempty finite collection of live
fibres. Within a fibre both loads use that fibre's single law. -/
theorem averaged_cover_load {ι : Type*} [Fintype ι] (rows : ι → Row)
    {h M : ℕ} (hc : (3 ^ h : ℕ).Coprime M)
    (hi : ∀ j, (rows j).level ≤ h) (hd : ∀ j, (rows j).cofactor ∣ M)
    (covers : ∀ z : ℤ, ∃ j, (rows j).hits z)
    (T : Finset (Fin (3 ^ h))) (hne : T.Nonempty)
    (hlive : ∀ t ∈ T, Live rows t.val)
    (keep : Fin (3 ^ h) → Finset Phase)
    (hkeep : ∀ t ∈ T, keep t ⊆ phasesAt rows t.val)
    (w : Fin (3 ^ h) → Fin M → ℚ)
    (hw : ∀ t ∈ T, ∀ x, 0 ≤ w t x) (hnorm : ∀ t ∈ T, ∑ x, w t x = 1)
    (hzero : ∀ t ∈ T, ∀ x, UnionHit (retainedPure (keep t)) x → w t x = 0) :
    1 ≤ ((∑ t ∈ T, eventMass (w t) (UnionHit (retainedMixed (keep t)))) +
      (∑ t ∈ T, eventMass (w t) (UnionHit (phasesAt rows t.val \ keep t)))) /
        (T.card : ℚ) := by
  classical
  have hcpos : 0 < (T.card : ℚ) := by exact_mod_cast hne.card_pos
  apply (le_div_iff₀ hcpos).mpr
  rw [one_mul, ← Finset.sum_add_distrib]
  calc
    (T.card : ℚ) = ∑ _t ∈ T, (1 : ℚ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      have hs := discarded_minus_overlap rows hc hi hd covers t (hlive t ht) (keep t)
        (hkeep t ht) (w t) (hnorm t ht) (hzero t ht)
      have hov := eventMass_nonneg (w t) (hw t ht)
        (fun x => UnionHit (phasesAt rows t.val \ keep t) x ∧
          UnionHit (retainedMixed (keep t)) x)
      linarith

/-- The covering-load lower bound directly on numerical moduli and signed
residues, with the exterior period and original row splits fixed by their LCM. -/
theorem lcm_averaged_cover_load {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, m j ≠ 0)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (T : Finset (Fin (3 ^ h))), T.Nonempty →
    (∀ t ∈ T, Live rows t.val) →
    ∀ (keep : Fin (3 ^ h) → Finset Phase), (∀ t ∈ T, keep t ⊆ phasesAt rows t.val) →
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ),
    (∀ t ∈ T, ∀ x, 0 ≤ w t x) →
    (∀ t ∈ T, ∑ x, w t x = 1) →
    (∀ t ∈ T, ∀ x, UnionHit (retainedPure (keep t)) x → w t x = 0) →
    1 ≤ ((∑ t ∈ T, eventMass (w t) (UnionHit (retainedMixed (keep t)))) +
      (∑ t ∈ T, eventMass (w t) (UnionHit (phasesAt rows t.val \ keep t)))) /
        (T.card : ℚ) := by
  dsimp only
  intro T hne hlive keep hkeep w hw hnorm hzero
  obtain ⟨hc, hi, hd⟩ := lcm_split_data m a hm
  exact averaged_cover_load (fun j => Row.ofCongruence (m j) (a j)) hc hi hd
    (covers_ofCongruences m a covers) T hne hlive keep hkeep w hw hnorm hzero

#print axioms row_hits_iff
#print axioms projected_cover
#print axioms Row.ofCongruence_hits_iff
#print axioms Row.ofCongruence_cofactor_eq_one_iff
#print axioms lcm_cover_projection
#print axioms Row.phase_hits_iff
#print axioms mem_phasesAt
#print axioms projected_phase_cover
#print axioms phase_partition
#print axioms discarded_minus_overlap
#print axioms averaged_cover_load
#print axioms lcm_averaged_cover_load

end CoverCRTProjection

