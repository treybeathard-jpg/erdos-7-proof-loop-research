import CRTFinalReduction
import CRTWeightedCoverLoad
import CRTLeafRational

open scoped BigOperators

namespace CRTLeafWeightedReduction

open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge CRTMixedStageBridge
open CRTStageScoreBridge CRTReverseInduction PhysicalConvex CRTFinalReduction CRTWeightedCoverLoad
open CRTLeafOccupancy CRTLeafScore CRTLeafRational

/-- The nested-product covering reduction with per-fibre pure survival and
a weighted charge for arbitrary repeated mixed cofactors. -/
theorem lcm_leaf_nested_product_bound_with_weighted_repeats {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (R : Finset ℕ) (r : ℕ → ℕ),
    (∀ d, RepeatsMixed rows h d → d ∈ R) →
    (∀ d ∈ R, ∀ j, (rows j).cofactor = d → r d ≤ (rows j).level) →
    1 ≤ meanOn T (fun t =>
          ∑ q : M.primeFactors,
            expect (auxWeight M (leafDenom (phasesAt rows t.val)) q.val) (fun y =>
              hinge (MixedCapSchedule.threshold q.val)
                (score (stagePhaseWeightAt q (retainedBare (phasesAt rows t.val) q.val)) (auxEvent M (leafDenom (phasesAt rows t.val)) (leafNum (phasesAt rows t.val)) q.val)
                  (stagePhaseList q (mixedKeep rows t.val)) y)) /
            (1 - MixedCapSchedule.threshold q.val)) +
        meanOn T (fun t =>
          ∑ p ∈ pureDiscarded rows t.val (scheduledPure rows t.val),
            MixedCapSchedule.cofactorCap p.1) +
        (∑ d ∈ R, max (MixedCapSchedule.cofactorCap d) 0 / (3 : ℚ) ^ r d) := by
  classical
  dsimp only
  intro R r hR hstart
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : ordCompl[3] (Finset.univ.lcm m) ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  obtain ⟨_, _, hdM⟩ := lcm_split_data m a hm0
  let M := ordCompl[3] (Finset.univ.lcm m)
  let h := (Finset.univ.lcm m).factorization 3
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let T := liveFibres rows h
  have hfive : ∀ q : M.primeFactors, 5 ≤ q.val := exterior_primes_ge_five_of_odd m hm0 hodd
  let bad := fun t (q : M.primeFactors) => mixedBad hM (mixedKeep rows t) q
  obtain ⟨K, hload⟩ :=
    lcm_actual_weighted_load_of_pureCap m a hm hodd hinj covers bad R r hR hstart
  have hmix_bound :
      meanOn T (fun t =>
        eventMass (pull hM (adaptiveLaw (K t).weight)) (UnionHit (mixedKeep rows t.val))) ≤
      meanOn T (fun t =>
        ∑ q : M.primeFactors,
          expect (auxWeight M (leafDenom (phasesAt rows t.val)) q.val) (fun y =>
            hinge (MixedCapSchedule.threshold q.val)
              (score (stagePhaseWeightAt q (retainedBare (phasesAt rows t.val) q.val)) (auxEvent M (leafDenom (phasesAt rows t.val)) (leafNum (phasesAt rows t.val)) q.val)
                (stagePhaseList q (mixedKeep rows t.val)) y)) /
          (1 - MixedCapSchedule.threshold q.val)) := by
    unfold meanOn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro t _
    have hS : ∀ p ∈ mixedKeep rows t.val, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ∣ M := by
      intro p hp
      have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_filter.mp hp).1
      obtain ⟨j, hj1, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
      rw [← he]
      exact ⟨(Nat.ordCompl_pos 3 (hm0 j)).ne', hj1, hdM j⟩
    have hS2 : ∀ p ∈ mixedKeep rows t.val, p.1 ≠ 0 ∧ p.1 ∣ M :=
      fun p hp => ⟨(hS p hp).1, (hS p hp).2.2⟩
    have hst := eventMass_unionHit_le_sum_stages hM (mixedKeep rows t.val) hS
      (K t).weight (K t).nonneg (K t).normalized
    refine hst.trans (Finset.sum_le_sum fun q _ => ?_)
    have hprime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
    have hbounds := MixedCapSchedule.scheduled_prime_bounds q.val (hfive q) hprime
    have hδpos : 0 < 1 - MixedCapSchedule.threshold q.val := sub_pos.mpr hbounds.2.2.1
    have hbare : retainedBare (phasesAt rows t.val) q.val ≤ MixedCapSchedule.bareCap q.val := by
      rw [retainedBare_eq_min _ hprime]
      exact min_le_right _ _
    have hSp := survivorAt_pos hprime (hfive q) hbare
    have hterm_le :
        ∑ v : EarlierAxes M q.val,
          stageWeight (K t).weight q.val v *
            mass ((K t).weight q v) (mixedBad hM (mixedKeep rows t.val) q v) ≤
        expect (stageWeight (K t).weight q.val) (fun v =>
          hinge (MixedCapSchedule.threshold q.val)
            (score (stagePhaseWeightAt q (retainedBare (phasesAt rows t.val) q.val)) (earlyEvent hM q)
              (stagePhaseList q (mixedKeep rows t.val)) v)) /
        (1 - MixedCapSchedule.threshold q.val) := by
      have hdiv_eq :
          expect (stageWeight (K t).weight q.val) (fun v =>
            hinge (MixedCapSchedule.threshold q.val)
              (score (stagePhaseWeightAt q (retainedBare (phasesAt rows t.val) q.val)) (earlyEvent hM q)
                (stagePhaseList q (mixedKeep rows t.val)) v)) /
          (1 - MixedCapSchedule.threshold q.val) =
          ∑ v : EarlierAxes M q.val,
            stageWeight (K t).weight q.val v *
              (hinge (MixedCapSchedule.threshold q.val)
                (score (stagePhaseWeightAt q (retainedBare (phasesAt rows t.val) q.val)) (earlyEvent hM q)
                  (stagePhaseList q (mixedKeep rows t.val)) v) /
              (1 - MixedCapSchedule.threshold q.val)) := by
        unfold expect
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [hdiv_eq]
      apply Finset.sum_le_sum
      intro v _
      have hhg := (K t).hinge q v
      dsimp only [actualSurvival, scheduledUniformStage, ScheduledStageData.ofUniform, bad] at hhg
      rw [hhg]
      apply mul_le_mul_of_nonneg_left _ (stageWeight_nonneg (K t).weight (K t).nonneg q.val v)
      apply div_le_div_of_nonneg_right _ hδpos.le
      have hmb := mass_mixedBad_le_score_at hM (mixedKeep rows t.val) hS2 q
        (scheduledAxisPure (phasesAt rows t.val) q) _ hSp
        (scheduledAxisPure_survival_at (phasesAt rows t.val) q _ le_rfl) v
      exact max_le_max_left 0 (sub_le_sub_right hmb _)
    refine hterm_le.trans ?_
    apply div_le_div_of_nonneg_right _ hδpos.le
    apply stage_score_hinge_le_nested_product hM (mixedKeep rows t.val) hS2 q
      (K t).weight (K t).nonneg (K t).normalized
      (leafDenom (phasesAt rows t.val)) (leafDenom_pos (phasesAt rows t.val)) (leafNum (phasesAt rows t.val))
      (MixedCapSchedule.threshold q.val) (stagePhaseWeightAt q (retainedBare (phasesAt rows t.val) q.val))
    · intro p
      unfold stagePhaseWeightAt
      have hqp : (0 : ℚ) < (q.val : ℚ) := by exact_mod_cast hprime.pos
      positivity
    · intro r p _
      exact leafNum_le_leafDenom (phasesAt rows t.val) r (hfive r) p
    · intro r u p hp
      have hpS : p ∈ mixedKeep rows t.val := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
      exact actualKernel_axisEvent_cap_leaf rows hM bad t.val (K t) r (hfive r) u p
        (hS2 p hpS).1 (hS2 p hpS).2
  have hpure_bound :
      meanOn T (fun t =>
        eventMass (pull hM (adaptiveLaw (K t).weight))
          (UnionHit (pureDiscarded rows t.val (scheduledPure rows t.val)))) ≤
      meanOn T (fun t =>
        ∑ p ∈ pureDiscarded rows t.val (scheduledPure rows t.val),
          MixedCapSchedule.cofactorCap p.1) := by
    unfold meanOn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro t _
    apply actualKernel_pureUnion_le_sum hM hfive (K t)
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_sdiff.mp hmem.1).1
    obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
    exact ⟨hmem.2, he ▸ hdM j⟩
  linarith

#print axioms lcm_leaf_nested_product_bound_with_weighted_repeats

end CRTLeafWeightedReduction
