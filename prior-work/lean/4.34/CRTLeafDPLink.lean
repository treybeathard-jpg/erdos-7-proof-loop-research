import CRTLeafCountLaw
import CRTFiniteProductDP
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace CRTLeafDPLink

open CoverCRTProjection CRTReverseInduction CRTLeafScalarScore CRTLeafRational
open CRTFiniteProductDP PhysicalCRT PhysicalConvex CRTStageScoreBridge CRTLeafCountLaw CRTLeafOccupancy

noncomputable def axisFactor (P : Finset Phase) {M : ℕ}
    (i : ℕ) (y : AuxAxis M (leafDenom P) i) : ℕ :=
  if h : i ∈ M.primeFactors then
    let r : M.primeFactors := ⟨i, h⟩
    let z := auxAxisEquivPos h y
    (insert 0 ((Finset.Icc 1 (M.factorization i)).filter (fun e => z.val < leafDepthLimit P r e))).card
  else 1

noncomputable def prefixFactor (P : Finset Phase) {M : ℕ} :
    (i : ℕ) → AuxPrefix M (leafDenom P) i → ℕ
  | 0, _ => 1
  | i+1, y => prefixFactor P i y.1 * axisFactor P i y.2

private theorem prefixFactor_eq_prod_fin (P : Finset Phase) {M : ℕ} :
    ∀ (i : ℕ) (y : AuxPrefix M (leafDenom P) i),
      prefixFactor P i y = ∏ j : Fin i, axisFactor P j.val (auxCoordinate i y j.val j.isLt)
  | 0, _ => by simp [prefixFactor]
  | i+1, y => by
    rw [Fin.prod_univ_castSucc]
    rw [prefixFactor, prefixFactor_eq_prod_fin P i y.1]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      have h : j.val ≠ i := Nat.ne_of_lt j.isLt
      simp only [Fin.val_castSucc, auxCoordinate, dite_eq_right h]
    · simp only [Fin.val_last, auxCoordinate, dite_true]

private def earlierPrimeEquivFin (M i : ℕ) :
    EarlierPrime M i ≃ {j : Fin i // j.val ∈ M.primeFactors} where
  toFun r := ⟨⟨r.val.val, r.property⟩, r.val.property⟩
  invFun j := ⟨⟨j.val.val, j.property⟩, j.val.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefixFactor_eq_product (P : Finset Phase) {M : ℕ}
    (i : ℕ) (y : AuxPrefix M (leafDenom P) i) :
    prefixFactor P i y = ∏ r : EarlierPrime M i, (choices P y r).card := by
  classical
  rw [prefixFactor_eq_prod_fin]
  let f (j : Fin i) := axisFactor P j.val (auxCoordinate i y j.val j.isLt)
  have hf : (∏ j : {j : Fin i // ¬j.val ∈ M.primeFactors}, f j.val) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    exact dite_eq_right j.property
  have hs := Fintype.prod_subtype_mul_prod_subtype (fun j : Fin i => j.val ∈ M.primeFactors) f
  rw [hf, mul_one] at hs
  refine hs.symm.trans ?_
  symm
  apply Fintype.prod_equiv (earlierPrimeEquivFin M i)
  intro r
  change (choices P y r).card = axisFactor P r.val.val (auxCoordinate i y r.val.val r.property)
  simp only [axisFactor, dite_eq_left r.val.property, choices]

theorem prefixFactor_mass_step (P : Finset Phase) {M : ℕ}
    (i : ℕ) (states : Finset ℕ) (hstates : ∀ y, prefixFactor (M := M) P i y ∈ states)
    (n : ℕ) :
    (∑ y, if prefixFactor P (i+1) y = n then auxWeight M (leafDenom P) (i+1) y else 0) =
    ∑ s ∈ states,
      (∑ y, if prefixFactor P i y = s then auxWeight M (leafDenom P) i y else 0) *
        ∑ z, if s * axisFactor P i z = n then auxAxisWeight M (leafDenom P) i z else 0 :=
  product_mass_step (auxWeight M (leafDenom P) i) (auxAxisWeight M (leafDenom P) i)
    (prefixFactor P i) (axisFactor P i) states hstates n

theorem axisFactor_pos (P : Finset Phase) {M : ℕ} (i : ℕ)
    (y : AuxAxis M (leafDenom P) i) : 0 < axisFactor P i y := by
  unfold axisFactor
  split
  · exact Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  · exact Nat.one_pos

theorem prefixFactor_pos (P : Finset Phase) {M : ℕ} :
    ∀ (i : ℕ) (y : AuxPrefix M (leafDenom P) i), 0 < prefixFactor P i y
  | 0, _ => Nat.one_pos
  | i+1, y => Nat.mul_pos (prefixFactor_pos P i y.1) (axisFactor_pos P i y.2)

theorem axisFactor_prime_tail (P : Finset Phase) {M : ℕ}
    (r : M.primeFactors) (hfive : 5 ≤ r.val) {e : ℕ} (he : 0 < e) :
    prob (auxAxisWeight M (leafDenom P) r.val) (fun z => decide (e + 1 ≤ axisFactor P r.val z)) =
      if e ≤ M.factorization r.val then depthCapAt r.val (retainedBare P r.val) e else 0 := by
  have h := leaf_choice_count_tail_probability P r hfive he
  unfold prob at h ⊢
  simp only [auxAxisWeight, axisFactor, dite_eq_left r.property]
  refine ((auxAxisEquivPos r.property).sum_comp (fun z : Fin (leafDenom P r) =>
    if decide (e + 1 ≤ (insert 0 ((Finset.Icc 1 (M.factorization r.val)).filter
      (fun d => z.val < leafDepthLimit P r d))).card) = true
    then uniformD (leafDenom P r) z else 0)).trans h

#print axioms prefixFactor_eq_product
#print axioms prefixFactor_mass_step
#print axioms axisFactor_prime_tail

end CRTLeafDPLink
