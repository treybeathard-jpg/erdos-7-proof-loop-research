import CRTExponentInventory

open scoped BigOperators

namespace CRTLeafScalarScore

open CoverCRTProjection CRTReverseInduction CRTLeafRational CRTLeafScore
open CRTStageScoreBridge CRTExponentInventory PhysicalConvex PhysicalCRT

def auxCoordinate {M : ℕ} {D : M.primeFactors → ℕ} :
    (i : ℕ) → AuxPrefix M D i → (r : ℕ) → r < i → AuxAxis M D r
  | 0, _, _, hr => False.elim (Nat.not_lt_zero _ hr)
  | i+1, y, r, hr =>
      if he : r = i then he.symm ▸ y.2 else auxCoordinate i y.1 r (by omega)

theorem auxEvent_true_at {τ : Type*} {M : ℕ} {D : M.primeFactors → ℕ}
    (num : M.primeFactors → τ → ℕ) (p : τ) :
    ∀ (i : ℕ) (y : AuxPrefix M D i) (r : ℕ) (hr : r < i),
      auxEvent M D num i p y = true →
      auxAxisEvent M D num r p (auxCoordinate i y r hr) = true
  | 0, _, _, hr, _ => False.elim (Nat.not_lt_zero _ hr)
  | i+1, y, r, hr, hy => by
    have hb := Bool.and_eq_true_iff.mp hy
    by_cases he : r = i
    · subst r
      simpa only [auxCoordinate, dite_true] using hb.2
    · simp only [auxCoordinate, dite_eq_right he]
      exact auxEvent_true_at num p i y.1 r (by omega) hb.1

noncomputable def leafDepthLimit (P : Finset Phase) {M : ℕ} (r : M.primeFactors)
    (e : ℕ) : ℕ :=
  (firstAt P r.val).num.toNat * r.val ^ (M.factorization r.val - e)

noncomputable def choices (P : Finset Phase) {M q : ℕ}
    (y : AuxPrefix M (leafDenom P) q) (r : EarlierPrime M q) : Finset ℕ :=
  let z := auxAxisEquivPos r.val.property (auxCoordinate q y r.val.val r.property)
  insert 0 ((Finset.Icc 1 (M.factorization r.val.val)).filter (fun e => z.val < leafDepthLimit P r.val e))

private theorem score_eq_list_sum {τ X : Type*} (w : τ → ℚ) (f : τ → X → Bool)
    (l : List τ) (y : X) : score w f l y = (l.map (fun p => if f p y then w p else 0)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [score, ih]

private theorem score_toList {τ X : Type*} (w : τ → ℚ) (f : τ → X → Bool)
    (s : Finset τ) (y : X) : score w f s.toList y = ∑ p ∈ s, if f p y then w p else 0 := by
  rw [score_eq_list_sum, Finset.sum_eq_multiset_sum]
  exact congrArg (fun m : Multiset τ => (m.map (fun p => if f p y then w p else 0)).sum)
    (Multiset.coe_toList s.val)

/-- Each earlier axis independently supplies its admissible depths. The
mixed score at a fixed prefix needs only the product of those alphabet sizes. -/
theorem leaf_score_le_product {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ)
    {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors) (bare : ℕ)
    (hS : 0 < CRTLeafOccupancy.survivorAt q.val bare)
    (hcofactor : ∀ p ∈ mixedKeep rows t, p.1 ≠ 0 ∧ p.1 ∣ M)
    (P : Finset Phase) (y : AuxPrefix M (leafDenom P) q.val) :
    score (stagePhaseWeightAt q bare) (auxEvent M (leafDenom P) (leafNum P) q.val)
      (stagePhaseList q (mixedKeep rows t)) y ≤
      (((∏ r : EarlierPrime M q.val, (choices P y r).card) - 1 : ℕ) : ℚ) /
        (CRTLeafOccupancy.survivorAt q.val bare * ((q.val : ℚ) - 1)) := by
  classical
  let active := ((mixedKeep rows t).filter (fun p => CRTMixedStageBridge.hasMaxPrime q p.1)).filter
    (fun p => auxEvent M (leafDenom P) (leafNum P) q.val p y = true)
  unfold stagePhaseList
  rw [score_toList, ← Finset.sum_filter]
  change (∑ p ∈ active, _) ≤ _
  refine mixed_prefix_slot_budget rows t hM q _ hS active (choices P y) (by simp [choices]) ?_
  intro p hp
  obtain ⟨hpbase, hevent⟩ := Finset.mem_filter.mp hp
  obtain ⟨hk, hmax⟩ := Finset.mem_filter.mp hpbase
  obtain ⟨hp0, hpM⟩ := hcofactor p hk
  refine ⟨hk, hp0, hpM, hmax, ?_⟩
  intro r
  by_cases he : p.1.factorization r.val.val = 0
  · simp [he, choices]
  · have haxis := auxEvent_true_at (leafNum P) p q.val y r.val.val r.property hevent
    simp only [auxAxisEvent, dite_eq_left r.val.property, prefixEvent, decide_eq_true_eq,
      leafNum, ite_eq_right he] at haxis
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero he, ?_⟩, haxis⟩
    exact (Nat.factorization_le_iff_dvd hp0 hM).mpr hpM r.val.val

#print axioms leaf_score_le_product

end CRTLeafScalarScore
