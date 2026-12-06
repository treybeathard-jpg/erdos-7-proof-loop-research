import CoverCRTProjection
import Mathlib.Data.ZMod.QuotientRing

namespace PhysicalCRT

variable {M d : ℕ}

abbrev Axes (M : ℕ) := (p : M.primeFactors) → ZMod (p.val ^ M.factorization p.val)

instance coordinate_neZero (p : M.primeFactors) : NeZero (p.val ^ M.factorization p.val) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩

noncomputable def coords (hM : M ≠ 0) : Fin M ≃ Axes M := by
  letI : NeZero M := ⟨hM⟩
  exact (ZMod.finEquiv M).toEquiv.trans (ZMod.equivPi M hM).toEquiv

theorem coords_apply (hM : M ≠ 0) (x : Fin M) (p : M.primeFactors) :
    coords hM x p = (x.val : ZMod (p.val ^ M.factorization p.val)) := by
  let _ : NeZero M := ⟨hM⟩
  have hx : ZMod.finEquiv M x = (x.val : ZMod M) := by
    cases M with
    | zero => contradiction
    | succ n =>
      exact (ZMod.natCast_zmod_val (n := n+1) x).symm
  change ZMod.equivPi M hM (ZMod.finEquiv M x) p = _
  rw [hx, map_natCast]
  rfl

def liftPrime (hM : M ≠ 0) (hdM : d ∣ M) (q : d.primeFactors) : M.primeFactors :=
  ⟨q.val, Nat.primeFactors_mono hdM hM q.property⟩

theorem axis_dvd (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M) (q : d.primeFactors) :
    q.val ^ d.factorization q.val ∣ q.val ^ M.factorization q.val :=
  pow_dvd_pow _ ((Nat.factorization_le_iff_dvd hd hM).mpr hdM q.val)

noncomputable def cylinder (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M)
    (a : ℤ) (z : Axes M) : Prop :=
  ∀ q : d.primeFactors,
    ZMod.castHom (axis_dvd hd hM hdM q) (ZMod (q.val ^ d.factorization q.val))
      (z (liftPrime hM hdM q)) = (a : ZMod (q.val ^ d.factorization q.val))

/-- Signed modular hits agree exactly with the cylinders on the actual exterior coordinates. -/
theorem hits_iff (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M) (a : ℤ) (x : Fin M) :
    CoverCRTProjection.Phase.hits (d,a) x.val ↔ cylinder hd hM hdM a (coords hM x) := by
  change (x.val : ℤ) ≡ a [ZMOD (d : ℤ)] ↔ _
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,← (ZMod.equivPi d hd).injective.eq_iff]
  simp only [map_natCast,map_intCast]
  constructor
  · intro he q
    simpa [coords_apply,liftPrime] using congrFun he q
  · intro he
    funext q
    simpa [coords_apply,liftPrime] using he q

noncomputable def pull (hM : M ≠ 0) (w : Axes M → ℚ) (x : Fin M) : ℚ := w (coords hM x)

theorem pull_normalized (hM : M ≠ 0) (w : Axes M → ℚ) (hw : (∑ z, w z) = 1) :
    (∑ x, pull hM w x) = 1 := ((coords hM).sum_comp w).trans hw

theorem pull_mass (hM : M ≠ 0) (w : Axes M → ℚ) (A : Axes M → Prop) [DecidablePred A] :
    CoverCRTProjection.eventMass (pull hM w) (fun x => A (coords hM x)) =
      ∑ z, if A z then w z else 0 := by
  classical
  calc
    _ = ∑ x : Fin M, if A (coords hM x) then w (coords hM x) else 0 := by
      unfold CoverCRTProjection.eventMass pull
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : A (coords hM x) <;> simp [hx]
    _ = _ := (coords hM).sum_comp (fun z => if A z then w z else 0)

end PhysicalCRT

#print axioms PhysicalCRT.hits_iff
#print axioms PhysicalCRT.pull_normalized
#print axioms PhysicalCRT.pull_mass
