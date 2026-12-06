import CRTLeafScalarScore

open scoped BigOperators

namespace CRTLeafCountLaw

open CoverCRTProjection CRTLeafRational CRTLeafScalarScore
open CRTStageScoreBridge PhysicalConvex CRTLeafOccupancy

theorem leafDepthLimit_antitone (P : Finset Phase) {M : ℕ} (r : M.primeFactors) :
    Antitone (leafDepthLimit P r) := by
  intro a b hab
  unfold leafDepthLimit
  have hprime := Nat.prime_of_mem_primeFactors r.property
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right hprime.pos (by omega)

/-- The positive choices are an initial interval, so their count reaches
`e` exactly when depth `e` itself is present. Depth zero is handled separately. -/
theorem positive_depth_count_ge_iff {N e z : ℕ} {cap : ℕ → ℕ}
    (hcap : Antitone cap) (he : 0 < e) :
    e ≤ ((Finset.Icc 1 N).filter (fun d => z < cap d)).card ↔
      e ≤ N ∧ z < cap e := by
  constructor
  · intro hc
    by_contra! hfail
    have hsub : (Finset.Icc 1 N).filter (fun d => z < cap d) ⊆ Finset.Icc 1 (e-1) := by
      intro d hd
      obtain ⟨hd', hz⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd'
      refine Finset.mem_Icc.mpr ⟨hd1, ?_⟩
      by_contra! hdge
      have hed : e ≤ d := by omega
      exact (not_lt_of_ge (hfail (hed.trans hdN))) (hz.trans_le (hcap hed))
    have hlt := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hlt
    omega
  · rintro ⟨heN, hz⟩
    have hsub : Finset.Icc 1 e ⊆ (Finset.Icc 1 N).filter (fun d => z < cap d) := by
      intro d hd
      obtain ⟨hd1, hde⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hde.trans heN⟩, hz.trans_le (hcap hde)⟩
    have h := Finset.card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h

theorem leaf_choice_count_tail {M : ℕ} (P : Finset Phase) (r : M.primeFactors)
    (z : Fin (leafDenom P r)) {e : ℕ} (he : 0 < e) :
    e + 1 ≤ (insert 0 ((Finset.Icc 1 (M.factorization r.val)).filter
      (fun d => z.val < leafDepthLimit P r d))).card ↔
      e ≤ M.factorization r.val ∧ z.val < leafDepthLimit P r e := by
  rw [Finset.card_insert_of_notMem]
  · exact Nat.add_le_add_iff_right.trans
      (positive_depth_count_ge_iff (leafDepthLimit_antitone P r) he)
  · simp

theorem leaf_choice_count_tail_probability {M : ℕ} (P : Finset Phase)
    (r : M.primeFactors) (hfive : 5 ≤ r.val) {e : ℕ} (he : 0 < e) :
    prob (uniformD (leafDenom P r)) (fun z =>
        decide (e + 1 ≤ (insert 0 ((Finset.Icc 1 (M.factorization r.val)).filter
          (fun d => z.val < leafDepthLimit P r d))).card)) =
      if e ≤ M.factorization r.val then depthCapAt r.val (retainedBare P r.val) e else 0 := by
  classical
  by_cases heM : e ≤ M.factorization r.val
  · rw [ite_eq_left heM]
    have hpr : r.val.Prime := Nat.prime_of_mem_primeFactors r.property
    let p : Phase := (r.val ^ e, 0)
    have hp : p.1.factorization r.val = e := Nat.factorization_pow_self hpr
    have hnum : leafNum P r p = leafDepthLimit P r e := by
      simp only [leafNum, hp, ite_eq_right he.ne', leafDepthLimit]
    have hcap : leafDepthLimit P r e ≤ leafDenom P r := by
      rw [← hnum]
      exact leafNum_le_leafDenom P r hfive p
    have hev : (fun z : Fin (leafDenom P r) =>
        decide (e + 1 ≤ (insert 0 ((Finset.Icc 1 (M.factorization r.val)).filter
          (fun d => z.val < leafDepthLimit P r d))).card)) =
        prefixEvent (leafDenom P r) (leafDepthLimit P r) e := by
      funext z
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, prefixEvent, leaf_choice_count_tail P r z he, heM, true_and]
    rw [hev, prob_prefixEvent_eq _ _ hcap, ← hnum]
    simpa only [hp] using leafNum_ratio P r hfive p
      (by simpa only [hp] using he) (by simpa only [hp] using heM)
  · rw [ite_eq_right heM]
    unfold prob
    apply Finset.sum_eq_zero
    intro z _
    have hnot : ¬ e + 1 ≤ (insert 0 ((Finset.Icc 1 (M.factorization r.val)).filter
        (fun d => z.val < leafDepthLimit P r d))).card := by
      rw [leaf_choice_count_tail P r z he]
      exact fun h => heM h.1
    dsimp only
    simp only [decide_eq_false hnot, Bool.false_eq_true, ite_false]

#print axioms leaf_choice_count_tail
#print axioms leaf_choice_count_tail_probability

end CRTLeafCountLaw
