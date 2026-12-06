import CoverCRTProjection
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Fintype.Fin

open scoped BigOperators

namespace CoverCRTProjection

noncomputable def liveFibres {ι : Type*} (rows : ι → Row) (h : ℕ) :
    Finset (Fin (3 ^ h)) := by
  classical
  exact Finset.univ.filter fun t => Live rows t.val

theorem mem_liveFibres {ι : Type*} (rows : ι → Row) (h : ℕ) (t : Fin (3 ^ h)) :
    t ∈ liveFibres rows h ↔ Live rows t.val := by
  classical
  simp [liveFibres]

noncomputable def activeFibres (r : Row) (h : ℕ) : Finset (Fin (3 ^ h)) := by
  classical
  exact Finset.univ.filter fun t => r.active t.val

/-- A signed congruence at depth i occupies exactly 3^(h-i) ternary residues
in the ambient period, even at depth zero. -/
theorem activeFibres_card (r : Row) (h : ℕ) (hi : r.level ≤ h) :
    (activeFibres r h).card = 3 ^ (h - r.level) := by
  classical
  let d : ℕ := 3 ^ r.level
  have hdp : 0 < d := pow_pos (by decide) _
  have hdi : (0 : ℤ) < d := by exact_mod_cast hdp
  let a : ℕ := (r.residue % (d : ℤ)).toNat
  have ha : (a : ℤ) = r.residue % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdi.ne')
  have heq (t : ℕ) : r.active t ↔ t ≡ a [MOD d] := by
    have hmod : (a : ℤ) ≡ r.residue [ZMOD (d : ℤ)] := by
      rw [ha]
      exact Int.mod_modEq _ _
    exact ⟨fun ht => Int.natCast_modEq_iff.mp (ht.trans hmod.symm),
      fun ht => (Int.natCast_modEq_iff.mpr ht).trans hmod⟩
  have hprod : (3 ^ h : ℕ) = 3 ^ (h - r.level) * d := by
    dsimp [d]
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hcard : (activeFibres r h).card = (3 ^ h).count (fun t => t ≡ a [MOD d]) := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (activeFibres r h).map Fin.valEmbedding =
        (Finset.range (3 ^ h)).filter (fun t => t ≡ a [MOD d]) := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map]
      congr 1
      ext t
      simpa [activeFibres, Function.comp_def] using heq t.val
    rw [← hset, Finset.card_map]
  rw [hcard, Nat.count_modEq_card _ hdp, hprod]
  simp [hdp]

private theorem ternary_geometric_sum (h : ℕ) :
    2 * (∑ k ∈ Finset.range h, (3 : ℕ) ^ k) + 1 = 3 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- At most one excluded row occurs at each positive depth. The finite sum
of their class sizes leaves at least (3^h+1)/2 live residues. -/
theorem liveFibres_card_lower {ι : Type*} [Fintype ι] (rows : ι → Row) (h : ℕ)
    (hdepth : ∀ j, (rows j).level ≤ h)
    (hpositive : ∀ j, (rows j).cofactor = 1 → 0 < (rows j).level)
    (hunique : ∀ j k, (rows j).cofactor = 1 → (rows k).cofactor = 1 →
      (rows j).level = (rows k).level → j = k) :
    (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card := by
  classical
  let pure : Finset ι := Finset.univ.filter fun j => (rows j).cofactor = 1
  let dead := pure.biUnion fun j => activeFibres (rows j) h
  have hpure (j : ι) : j ∈ pure ↔ (rows j).cofactor = 1 := by simp [pure]
  have hdead (t : Fin (3 ^ h)) : t ∈ dead ↔ ¬ Live rows t.val := by
    simp [dead, activeFibres, hpure, Live]
  have hcounts : (liveFibres rows h).card + dead.card = 3 ^ h := by
    have hset : dead = Finset.univ.filter (fun t => ¬Live rows (t : Fin (3 ^ h)).val) := by
      ext t
      simp [hdead]
    rw [hset, liveFibres, Finset.card_filter_add_card_filter_not]
    simp
  let exponent := fun j => h - (rows j).level
  have hmap : (pure.image exponent) ⊆ Finset.range h := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_range.mpr (by
      dsimp [exponent]
      have := hpositive j ((hpure j).mp hj)
      have := hdepth j
      omega)
  have hinj : ∀ j ∈ pure, ∀ k ∈ pure, exponent j = exponent k → j = k := by
    intro j hj k hk he
    apply hunique j k ((hpure j).mp hj) ((hpure k).mp hk)
    dsimp [exponent] at he
    have := hdepth j
    have := hdepth k
    omega
  have hdBound : dead.card ≤ ∑ i ∈ Finset.range h, (3 : ℕ) ^ i := by
    calc
      dead.card ≤ ∑ j ∈ pure, (activeFibres (rows j) h).card :=
        Finset.card_biUnion_le
      _ = ∑ j ∈ pure, (3 : ℕ) ^ exponent j := by
        exact Finset.sum_congr rfl (fun j _ => activeFibres_card _ _ (hdepth j))
      _ = ∑ i ∈ pure.image exponent, (3 : ℕ) ^ i := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.zero_le _)
  have hg := ternary_geometric_sum h
  omega

/-- Specialization to the same numerical moduli and LCM as the physical
covering theorem. No coverage assumption is needed for the live count. -/
theorem lcm_liveFibres_card_lower {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, 1 < m j) (hinj : Function.Injective m) :
    let h := (Finset.univ.lcm m).factorization 3
    let rows := fun j => Row.ofCongruence (m j) (a j)
    (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card := by
  dsimp only
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  obtain ⟨_, hi, _⟩ := lcm_split_data m a hm0
  apply liveFibres_card_lower _ _ hi
  · intro j hp
    have hmj := Nat.ordProj_mul_ordCompl_eq_self (m j) 3
    change ordCompl[3] (m j) = 1 at hp
    rw [hp, mul_one] at hmj
    by_contra hzero
    have hz : (m j).factorization 3 = 0 := by
      change ¬ 0 < (m j).factorization 3 at hzero
      omega
    rw [hz, pow_zero] at hmj
    exact (Nat.ne_of_gt (hm j)) hmj.symm
  · intro j k hpj hpk he
    have hj := Nat.ordProj_mul_ordCompl_eq_self (m j) 3
    have hk := Nat.ordProj_mul_ordCompl_eq_self (m k) 3
    change ordCompl[3] (m j) = 1 at hpj
    change ordCompl[3] (m k) = 1 at hpk
    change (m j).factorization 3 = (m k).factorization 3 at he
    rw [hpj, mul_one, he] at hj
    rw [hpk, mul_one] at hk
    exact hinj (hj.symm.trans hk)

theorem lcm_liveFibres_nonempty {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, 1 < m j) (hinj : Function.Injective m) :
    let h := (Finset.univ.lcm m).factorization 3
    (liveFibres (fun j => Row.ofCongruence (m j) (a j)) h).Nonempty := by
  dsimp only
  have hb := lcm_liveFibres_card_lower m a hm hinj
  dsimp only at hb
  have hp : 0 < (3 : ℕ) ^ (Finset.univ.lcm m).factorization 3 := pow_pos (by decide) _
  exact Finset.card_pos.mp (by omega)

/-- The actual conditional mass of one depth-i cylinder on the live set
is bounded by twice its unconditional ternary Haar mass. -/
theorem conditional_active_mass_le {ι : Type*} (rows : ι → Row) (h : ℕ) (r : Row)
    (hi : r.level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card) :
    (((liveFibres rows h ∩ activeFibres r h).card : ℚ) /
      ((liveFibres rows h).card : ℚ)) ≤ 2 / (3 : ℚ) ^ r.level := by
  classical
  have hp : 0 < (3 : ℕ) ^ h := pow_pos (by decide) _
  have hc : 0 < (liveFibres rows h).card := by omega
  have hdouble : 3 ^ h ≤ 2 * (liveFibres rows h).card := by omega
  have hdoubleQ : (3 : ℚ) ^ h ≤ 2 * ((liveFibres rows h).card : ℚ) := by
    exact_mod_cast hdouble
  have hiQ : 0 < (3 : ℚ) ^ r.level := pow_pos (by decide) _
  have hcQ : 0 < ((liveFibres rows h).card : ℚ) := by exact_mod_cast hc
  have hsub : (liveFibres rows h ∩ activeFibres r h).card ≤ (activeFibres r h).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [activeFibres_card _ _ hi] at hsub
  have hsubQ : ((liveFibres rows h ∩ activeFibres r h).card : ℚ) ≤
      (3 : ℚ) ^ (h - r.level) := by exact_mod_cast hsub
  apply (div_le_div_iff₀ hcQ hiQ).mpr
  calc
    _ ≤ (3 : ℚ) ^ (h - r.level) * (3 : ℚ) ^ r.level :=
      mul_le_mul_of_nonneg_right hsubQ hiQ.le
    _ = (3 : ℚ) ^ h := by rw [← pow_add, Nat.sub_add_cancel hi]
    _ ≤ _ := hdoubleQ

/-- Feed the full, now provably nonempty, set of live ternary residues into
the LCM-based lower bound on same-law covering load. -/
theorem lcm_full_live_averaged_cover_load {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, 1 < m j) (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (keep : Fin (3 ^ h) → Finset Phase), (∀ t ∈ T, keep t ⊆ phasesAt rows t.val) →
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ),
    (∀ t ∈ T, ∀ x, 0 ≤ w t x) →
    (∀ t ∈ T, ∑ x, w t x = 1) →
    (∀ t ∈ T, ∀ x, UnionHit (retainedPure (keep t)) x → w t x = 0) →
    1 ≤ ((∑ t ∈ T, eventMass (w t) (UnionHit (retainedMixed (keep t)))) +
      (∑ t ∈ T, eventMass (w t) (UnionHit (phasesAt rows t.val \ keep t)))) /
        (T.card : ℚ) := by
  dsimp only
  intro keep hkeep w hw hnorm hzero
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  exact lcm_averaged_cover_load m a hm0 covers _
    (lcm_liveFibres_nonempty m a hm hinj) (fun t ht => (mem_liveFibres _ _ t).mp ht)
    keep hkeep w hw hnorm hzero

#print axioms activeFibres_card
#print axioms liveFibres_card_lower
#print axioms lcm_liveFibres_card_lower
#print axioms lcm_liveFibres_nonempty
#print axioms conditional_active_mass_le
#print axioms lcm_full_live_averaged_cover_load

end CoverCRTProjection

