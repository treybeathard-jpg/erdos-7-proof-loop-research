import CRTScheduledLaw
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Fintype.Fin

namespace PhysicalCRT

open PhysicalDistortion

noncomputable def signedPowerClass (p h e : ℕ) (a : ℤ) : Finset (Fin (p^h)) := by
  classical
  exact Finset.univ.filter (fun x => (x.val : ℤ) ≡ a [ZMOD ((p^e : ℕ) : ℤ)])

theorem signedPowerClass_card (p h e : ℕ) (hp : 0 < p) (he : e ≤ h) (a : ℤ) :
    (signedPowerClass p h e a).card = p ^ (h-e) := by
  classical
  let d : ℕ := p ^ e
  have hdp : 0 < d := pow_pos hp _
  have hdi : (0 : ℤ) < d := by exact_mod_cast hdp
  let r : ℕ := (a % (d : ℤ)).toNat
  have hr : (r : ℤ) = a % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdi.ne')
  have hmod : (r : ℤ) ≡ a [ZMOD (d : ℤ)] := by
    rw [hr]
    exact Int.mod_modEq _ _
  have heq (x : ℕ) : ((x : ℤ) ≡ a [ZMOD (d : ℤ)]) ↔ x ≡ r [MOD d] :=
    ⟨fun hx => Int.natCast_modEq_iff.mp (hx.trans hmod.symm),
      fun hx => (Int.natCast_modEq_iff.mpr hx).trans hmod⟩
  have hprod : p ^ h = p ^ (h-e) * d := by
    dsimp [d]
    rw [← pow_add, Nat.sub_add_cancel he]
  have hmap : (signedPowerClass p h e a).map Fin.valEmbedding =
      (Finset.range (p ^ h)).filter (fun x => x ≡ r [MOD d]) := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map]
    congr 1
    ext t
    simp only [signedPowerClass, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_def]
    exact heq t.val
  have hcard : (signedPowerClass p h e a).card =
      (p^h).count (fun x => x ≡ r [MOD d]) := by
    rw [Nat.count_eq_card_filter_range, ← hmap, Finset.card_map]
  rw [hcard, Nat.count_modEq_card _ hdp, hprod]
  simp [hdp]

noncomputable def uniformAxisHaar {M : ℕ} (q : M.primeFactors) : Axis q → ℚ :=
  fun _ => 1 / (q.val : ℚ)^M.factorization q.val

private theorem zmodFinEquiv_cast (D : ℕ) [NeZero D] (x : Fin D) :
    ZMod.finEquiv D x = (x.val : ZMod D) := by
  cases D with
  | zero => exact Fin.elim0 x
  | succ n => exact (ZMod.natCast_zmod_val (n := n+1) x).symm

/-- The exact reference mass of every physical depth cylinder. This includes
the full depth and depth zero, with arbitrary signed residue. -/
theorem uniformAxisHaar_depth {M : ℕ} (q : M.primeFactors)
    (e : ℕ) (he : e ≤ M.factorization q.val) (a : ℤ) :
    mass (uniformAxisHaar q) (depthEvent q e he a) = 1 / (q.val : ℚ)^e := by
  classical
  let h := M.factorization q.val
  let D := q.val ^ h
  have hp : 0 < q.val := (Nat.prime_of_mem_primeFactors q.property).pos
  have hD : 0 < D := pow_pos hp _
  let : NeZero D := ⟨hD.ne'⟩
  let E : Fin D ≃ Axis q := (ZMod.finEquiv D).toEquiv
  have hx (x : Fin D) : E x = (x.val : Axis q) := by
    change ZMod.finEquiv D x = (x.val : ZMod D)
    exact zmodFinEquiv_cast D x
  have htest (x : Fin D) : depthEvent q e he a (E x) = true ↔
      (x.val : ℤ) ≡ a [ZMOD ((q.val ^ e : ℕ) : ℤ)] := by
    unfold depthEvent
    rw [decide_eq_true_eq, hx x, map_natCast, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
  rw [← mass_comap_equiv E (uniformAxisHaar q) (depthEvent q e he a)]
  unfold mass
  rw [← Finset.sum_filter]
  have hs : (Finset.univ.filter (fun x : Fin D => depthEvent q e he a (E x) = true)) =
      signedPowerClass q.val h e a := by
    ext x
    simp [signedPowerClass, htest]
  rw [hs]
  simp only [uniformAxisHaar, Finset.sum_const, nsmul_eq_mul]
  rw [signedPowerClass_card q.val h e hp he a, Nat.cast_pow]
  have hpow : (q.val : ℚ)^h = (q.val : ℚ)^(h-e) * (q.val : ℚ)^e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  rw [show M.factorization q.val = h from rfl, hpow]
  have hq : (q.val : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [pow_ne_zero _ hq]

/-- Uniform Haar supplies the depth input automatically. Only the survival
of the chosen pure forbidden set remains to be verified at that axis. -/
noncomputable def ScheduledStageData.ofUniform {M : ℕ} (q : M.primeFactors)
    (pure : Axis q → Bool) (bad : EarlierAxes M q.val → Axis q → Bool)
    (survive : MixedCapSchedule.survivor q.val ≤ mass (uniformAxisHaar q) (fun x => !(pure x))) :
    ScheduledStageData q where
  reference := uniformAxisHaar q
  pure := pure
  bad := bad
  reference_nonneg := fun _ => by unfold uniformAxisHaar; positivity
  pure_survival := survive
  reference_depth := fun e he a _ => (uniformAxisHaar_depth q e he a).le

#print axioms signedPowerClass_card
#print axioms uniformAxisHaar_depth
#print axioms ScheduledStageData.ofUniform

end PhysicalCRT

