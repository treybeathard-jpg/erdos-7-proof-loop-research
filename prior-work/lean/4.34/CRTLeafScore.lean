import CRTStageScoreBridge
import CRTLeafOccupancy

open CoverCRTProjection PhysicalDistortion PhysicalCRT PhysicalConvex
open CRTStageScoreBridge CRTMixedStageBridge CRTLeafOccupancy

namespace CRTLeafScore

noncomputable def stagePhaseWeightAt {M : ℕ}
    (q : M.primeFactors) (bare : ℕ) (p : Phase) : ℚ :=
  1 / (survivorAt q.val bare * (q.val : ℚ) ^ p.1.factorization q.val)

/-- In the current-axis union bound, use the improved survival constant
while conditioning on exactly the original retained pure set. -/
theorem mass_mixedBad_le_score_at {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.1 ∣ M)
    (q : M.primeFactors) (pure : Axis q → Bool) (bare : ℕ)
    (hpos : 0 < survivorAt q.val bare)
    (hbound : survivorAt q.val bare ≤ mass (uniformAxisHaar q) (fun z => !(pure z)))
    (v : EarlierAxes M q.val) :
    let H := uniformAxisHaar q
    let ν := conditionAway H pure (mass H (fun z => !(pure z)))
    mass ν (mixedBad hM S q v) ≤
      score (stagePhaseWeightAt q bare) (earlyEvent hM q) (stagePhaseList q S) v := by
  classical
  dsimp only
  have hHnn : ∀ x, 0 ≤ uniformAxisHaar q x := by
    intro x
    unfold uniformAxisHaar
    positivity
  obtain ⟨hνnn, _, _, hdom⟩ := condition_spec (uniformAxisHaar q) pure _ hHnn hpos hbound
  rw [mixedBad_eq_stage_bad]
  apply PhysicalStageUnion.mass_bad_le_score _ _ _ _ _ hνnn
  intro p hp
  have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
  obtain ⟨hp0, hdM⟩ := hS p hpS
  have hcap := mass_of_domination (uniformAxisHaar q) _ _ hdom (axisEvent hM q p)
  rw [uniformAxisHaar_axisEvent hM q p hp0 hdM] at hcap
  refine hcap.trans_eq ?_
  unfold stagePhaseWeightAt
  ring

#print axioms mass_mixedBad_le_score_at

end CRTLeafScore
