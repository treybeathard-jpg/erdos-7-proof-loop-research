import CRTActualSurvival
import MixedWeightedException

open scoped BigOperators
open CoverCRTProjection

namespace PhysicalCRT

/-- The same actual adaptive law bounds every exterior congruence by the
product of its scheduled coordinate caps. -/
theorem actualKernel_hit_le_cofactorCap {M : ℕ} (hM : M ≠ 0)
    (hfive : ∀ q : M.primeFactors, 5 ≤ q.val)
    {P : (q : M.primeFactors) → ScheduledStageData q}
    (K : ActualScheduledKernels P) (p : Phase) (hd : p.1 ≠ 0) (hdM : p.1 ∣ M) :
    eventMass (pull hM (adaptiveLaw K.weight)) (fun x => p.hits x.val) ≤
      MixedCapSchedule.cofactorCap p.1 := by
  classical
  let E (q : ℕ) (x : Fin M) :=
    (x.val : ℤ) ≡ p.2 [ZMOD ((q ^ p.1.factorization q : ℕ) : ℤ)]
  let c (q : ℕ) := MixedCapSchedule.depthCap q (p.1.factorization q)
  have hphysical : (fun x : Fin M => p.hits x.val) =
      (fun x => ∀ q ∈ p.1.primeFactors, E q x) := by
    funext x
    exact propext (intModEq_iff_prime_power_components hd _ _)
  rw [hphysical]
  apply eventMass_intersection_le_product (pull hM (adaptiveLaw K.weight))
    (pull_normalized hM _ (adaptiveLaw_normalized _ K.normalized))
    (primePrefixHistory M) E c
  · intro i q hqi x z heq
    exact earlier_power_event_stable hM hd hdM hqi p.2 x z heq
  · intro q hq
    exact (MixedCapSchedule.depthCap_le_firstCap q _ (hfive (liftPrime hM hdM ⟨q, hq⟩))
      (Nat.prime_of_mem_primeFactors hq)).1
  · intro q hq y
    let Q : p.1.primeFactors := ⟨q, hq⟩
    apply pull_history_component_cap hd hM hdM p.2 Q (adaptiveLaw K.weight) (c q) _ y
    intro v
    apply adaptiveLaw_component_cell_cap _ K.normalized K.nonneg hd hM hdM p.2 Q v
    exact K.saturated_depth_cap (liftPrime hM hdM Q) (hfive _) v _ _ p.2
      ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hd
        (Nat.dvd_of_mem_primeFactors hq))

theorem lcm_weighted_exceptional_of_actual_survival_kernels {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (hM : M ≠ 0) (P : Fin (3 ^ h) → (q : M.primeFactors) → ScheduledStageData q),
    (∀ q : M.primeFactors, 5 ≤ q.val) →
    ∀ (K : (t : Fin (3 ^ h)) → ActualScheduledKernels (P t)) (R : Finset ℕ) (r : ℕ → ℕ),
    (∀ d, RepeatsMixed rows h d → d ∈ R) →
    (∀ d ∈ R, ∀ j, (rows j).cofactor = d → r d ≤ (rows j).level) →
    meanOn (liveFibres rows h) (fun t =>
      eventMass (pull hM (adaptiveLaw (K t).weight)) (UnionHit (mixedDiscarded rows t.val))) ≤
      ∑ d ∈ R, max (MixedCapSchedule.cofactorCap d) 0 / (3 : ℚ) ^ r d := by
  classical
  dsimp only
  intro hM P hfive K R r hR hstart
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  obtain ⟨_, hdepth, hdiv⟩ := lcm_split_data m a hm0
  have hmod : Function.Injective fun j => 3 ^ (m j).factorization 3 * ordCompl[3] (m j) := by
    intro j l hjl
    change 3 ^ (m j).factorization 3 * ordCompl[3] (m j) =
      3 ^ (m l).factorization 3 * ordCompl[3] (m l) at hjl
    rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self] at hjl
    exact hinj hjl
  apply mixedDiscarded_mean_weighted_charge_le (fun j => Row.ofCongruence (m j) (a j))
    hmod _ hdepth (lcm_liveFibres_card_lower m a hm hinj)
    (fun t => pull hM (adaptiveLaw (K t).weight))
    (fun t x => adaptiveLaw_nonneg _ (K t).nonneg (coords hM x))
    R r (fun d => max (MixedCapSchedule.cofactorCap d) 0) (fun _ => le_max_right _ _) hR hstart
  intro t _ p hp
  obtain ⟨hphase, _, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨j, _, _, he⟩ := (mem_phasesAt _ _ p).mp hphase
  have hp1 : p.1 = ordCompl[3] (m j) := (congrArg Prod.fst he).symm
  have hd : p.1 ≠ 0 := hp1 ▸ (Nat.ordCompl_pos 3 (hm0 j)).ne'
  have hdM : p.1 ∣ ordCompl[3] (Finset.univ.lcm m) := by
    rw [hp1]
    exact hdiv j
  exact (actualKernel_hit_le_cofactorCap hM hfive (K t) p hd hdM).trans (le_max_left _ _)

#print axioms actualKernel_hit_le_cofactorCap
#print axioms lcm_weighted_exceptional_of_actual_survival_kernels

end PhysicalCRT
