import CRTPureCapBridge

open scoped BigOperators
open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge

namespace CRTLeafOccupancy

noncomputable def retainedBare (P : Finset Phase) (p : ℕ) : ℕ :=
  ((PureCapSelector.capSelect schedCap P).filter (fun row => row.1 = p)).card

def survivorAt (p bare : ℕ) : ℚ :=
  1 - (bare : ℚ) / (p : ℚ) - (MixedCapSchedule.higherCap p : ℚ) / ((p : ℚ)*((p : ℚ)-1))

def depthCapAt (p bare e : ℕ) : ℚ :=
  (1 / (p : ℚ)^e) / (survivorAt p bare * (1-MixedCapSchedule.threshold p))

theorem retainedBare_eq_min (P : Finset Phase) {p : ℕ} (hp : p.Prime) :
    retainedBare P p = min (P.filter (fun row => row.1 = p)).card (MixedCapSchedule.bareCap p) := by
  classical
  unfold retainedBare
  rw [PureCapSelector.capSelect_cofactor_card]
  simpa only [pow_one] using congrArg (min (P.filter (fun row => row.1 = p)).card)
    (schedCap_prime_pow_one hp)

theorem survivorAt_pos {p bare : ℕ} (hp : p.Prime) (hfive : 5 ≤ p)
    (hbare : bare ≤ MixedCapSchedule.bareCap p) : 0 < survivorAt p bare := by
  have positive := (MixedCapSchedule.scheduled_prime_bounds p hfive hp).1
  refine positive.trans_le ?_
  unfold survivorAt MixedCapSchedule.survivor
  have hdiv : (bare : ℚ)/(p : ℚ) ≤ (MixedCapSchedule.bareCap p : ℚ)/(p : ℚ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hbare) (by positivity)
  linarith

/-- Lower the survival denominator using the retained bare count without
changing any selected pure phase or the resulting adaptive law. -/
theorem scheduledAxisPure_survival_at {M : ℕ} (P : Finset Phase) (q : M.primeFactors)
    (bare : ℕ) (hbare : retainedBare P q.val ≤ bare) :
    survivorAt q.val bare ≤ mass (uniformAxisHaar q) (fun z => !(scheduledAxisPure P q z)) := by
  classical
  let e := M.factorization q.val
  let E : Fin (q.val ^ e) ≃ Axis q := (ZMod.finEquiv (q.val ^ e)).toEquiv
  let retained := PureCapSelector.capSelect schedCap P
  let cap := fun d => (retained.filter (fun row => row.1 = d)).card
  have Pprime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
  have hunchanged : PureCapSelector.capSelect cap retained = retained :=
    PureCapSelector.capSelect_eq_self_of_le cap retained (fun d => le_rfl)
  have hlow : cap (q.val ^ 1) ≤ bare := by simpa [cap, retained, retainedBare] using hbare
  have hhigh (k : ℕ) (hk : 2 ≤ k) : cap (q.val ^ k) ≤ MixedCapSchedule.higherCap q.val := by
    unfold cap retained
    rw [← schedCap_prime_pow_ge_two Pprime hk]
    exact PureCapSelector.capSelect_cofactor_card_le _ _ _
  have hmass :
      mass (uniformAxisHaar q) (fun z => !(scheduledAxisPure P q z)) =
        PureCapSelector.mass (PureCapSelector.haarWeight q.val e)
          (fun x => !(PureCapSelector.pureHit (PureCapSelector.pureAxis retained q.val e) q.val e x)) := by
    rw [← mass_comap_equiv E (uniformAxisHaar q) (fun z => !(scheduledAxisPure P q z))]
    unfold mass PureCapSelector.mass
    apply Finset.sum_congr rfl
    intro x _
    have hE : scheduledAxisPure P q (E x) =
        PureCapSelector.pureHit (PureCapSelector.pureAxis retained q.val e) q.val e x := by
      simp [scheduledAxisPure, retained, e, E]
    have hw : uniformAxisHaar q (E x) = PureCapSelector.haarWeight q.val e x := by
      unfold uniformAxisHaar PureCapSelector.haarWeight
      rw [Nat.cast_pow]
    dsimp only
    simp only [hE, hw]
  rw [hmass]
  have hbound := PureCapSelector.capSelect_haar_surviving_all_depth Pprime.one_lt e
    bare (MixedCapSchedule.higherCap q.val) cap retained hlow (fun k hk _ => hhigh k hk)
  rw [hunchanged] at hbound
  exact hbound

theorem actualKernel_depth_cap_at_observed_bare {ι : Type*} [Fintype ι]
    (rows : ι → Row) {M : ℕ}
    (bad : ℕ → (q : M.primeFactors) → EarlierAxes M q.val → Axis q → Bool)
    (t : ℕ) (K : ActualScheduledKernels (scheduledUniformStage rows bad t))
    (q : M.primeFactors) (hfive : 5 ≤ q.val) (v : EarlierAxes M q.val)
    (e : ℕ) (he : e ≤ M.factorization q.val) (a : ℤ) (hepos : 0 < e) :
    mass (K.weight q v) (depthEvent q e he a) ≤
      depthCapAt q.val (retainedBare (phasesAt rows t) q.val) e := by
  let P := scheduledUniformStage rows bad t
  let b := retainedBare (phasesAt rows t) q.val
  have hpr : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
  have hδ := (MixedCapSchedule.scheduled_prime_bounds q.val hfive hpr).2.2.1
  have hbounded : b ≤ MixedCapSchedule.bareCap q.val := by
    dsimp only [b]
    rw [retainedBare_eq_min _ hpr]
    exact min_le_right _ _
  have hpos := survivorAt_pos hpr hfive hbounded
  have hlower : survivorAt q.val b ≤ actualSurvival (P q) :=
    scheduledAxisPure_survival_at (phasesAt rows t) q b le_rfl
  have hcap := K.mass_le_of_survival_lower q v (depthEvent q e he a)
    (survivorAt q.val b) hpos hlower hδ
  exact hcap.trans (div_le_div_of_nonneg_right ((P q).reference_depth e he a hepos)
    (mul_pos hpos (sub_pos.mpr hδ)).le)

#print axioms retainedBare_eq_min
#print axioms survivorAt_pos
#print axioms scheduledAxisPure_survival_at
#print axioms actualKernel_depth_cap_at_observed_bare

end CRTLeafOccupancy
