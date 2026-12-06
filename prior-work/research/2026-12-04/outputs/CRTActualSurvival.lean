import CRTScheduledSameLawLoad

namespace PhysicalCRT

open CoverCRTProjection PhysicalDistortion
open scoped BigOperators

variable {M : ℕ}

def actualSurvival {q : M.primeFactors} (P : ScheduledStageData q) : ℚ :=
  mass P.reference (fun x => !(P.pure x))

/-- A single selected adaptive kernel has the exact hinge and event domination
with its actual reference survival mass. Saturation can then be applied
by weakening the denominator for this same kernel. -/
structure ActualScheduledKernels (P : (q : M.primeFactors) → ScheduledStageData q) where
  weight : AxisKernels M
  nonneg : KernelsNonnegative weight
  normalized : KernelsNormalized weight
  pure_zero : ∀ q v x, (P q).pure x = true → weight q v x = 0
  hinge : ∀ q v,
    let ν := conditionAway (P q).reference (P q).pure (actualSurvival (P q))
    let δ := MixedCapSchedule.threshold q.val
    mass (weight q v) ((P q).bad v) =
      max 0 (mass ν ((P q).bad v) - δ) / (1 - δ)
  actual_domination : ∀ q v (B : Axis q → Bool), mass (weight q v) B ≤
    mass (P q).reference B / (actualSurvival (P q) * (1 - MixedCapSchedule.threshold q.val))

theorem existsActualScheduledKernels (hfive : ∀ q : M.primeFactors, 5 ≤ q.val)
    (P : (q : M.primeFactors) → ScheduledStageData q) :
    Nonempty (ActualScheduledKernels P) := by
  classical
  have each (q : M.primeFactors) (v : EarlierAxes M q.val) :=
    let h := MixedCapSchedule.scheduled_prime_bounds q.val (hfive q)
      (Nat.prime_of_mem_primeFactors q.property)
    stage (P q).reference (P q).pure ((P q).bad v) (actualSurvival (P q))
      (MixedCapSchedule.threshold q.val) (P q).reference_nonneg
      (h.1.trans_le (P q).pure_survival) le_rfl h.2.1 h.2.2.1
  choose K hk hn hpure hbad hcap using each
  exact ⟨⟨K, hk, hn, hpure, hbad, hcap⟩⟩

theorem ActualScheduledKernels.mass_le_of_survival_lower
    {P : (q : M.primeFactors) → ScheduledStageData q} (K : ActualScheduledKernels P)
    (q : M.primeFactors) (v : EarlierAxes M q.val) (B : Axis q → Bool)
    (S : ℚ) (hS : 0 < S) (hlower : S ≤ actualSurvival (P q))
    (hδ : MixedCapSchedule.threshold q.val < 1) :
    mass (K.weight q v) B ≤ mass (P q).reference B / (S * (1 - MixedCapSchedule.threshold q.val)) :=
  (K.actual_domination q v B).trans
    (div_le_div_of_nonneg_left (mass_nonneg _ (P q).reference_nonneg _)
      (mul_pos hS (sub_pos.mpr hδ))
      (mul_le_mul_of_nonneg_right hlower (sub_pos.mpr hδ).le))

theorem ActualScheduledKernels.saturated_depth_cap
    {P : (q : M.primeFactors) → ScheduledStageData q} (K : ActualScheduledKernels P)
    (q : M.primeFactors) (hfive : 5 ≤ q.val) (v : EarlierAxes M q.val)
    (e : ℕ) (he : e ≤ M.factorization q.val) (a : ℤ) (hepos : 0 < e) :
    mass (K.weight q v) (depthEvent q e he a) ≤ MixedCapSchedule.depthCap q.val e := by
  have h := MixedCapSchedule.scheduled_prime_bounds q.val hfive
    (Nat.prime_of_mem_primeFactors q.property)
  have hl := K.mass_le_of_survival_lower q v (depthEvent q e he a) _
    h.1 (P q).pure_survival h.2.2.1
  have hd : 0 < MixedCapSchedule.survivor q.val * (1 - MixedCapSchedule.threshold q.val) :=
    mul_pos h.1 (sub_pos.mpr h.2.2.1)
  exact hl.trans ((div_le_div_of_nonneg_right ((P q).reference_depth e he a hepos) hd.le).trans_eq
    (scheduled_depth_cap_eq q.val e hepos))

/-- The exceptional bound can be applied to any supplied family of kernels
which also exposes actual-survival domination for the retained-stage side. -/
theorem lcm_exceptional_of_actual_survival_kernels {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (hM : M ≠ 0) (P : Fin (3 ^ h) → (q : M.primeFactors) → ScheduledStageData q),
    (∀ q : M.primeFactors, 5 ≤ q.val) →
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    ∀ (K : (t : Fin (3 ^ h)) → ActualScheduledKernels (P t)),
    meanOn (liveFibres rows h) (fun t =>
      eventMass (pull hM (adaptiveLaw (K t).weight)) (UnionHit (mixedDiscarded rows t.val))) ≤
      2 / 35 := by
  dsimp only
  intro hM P hfive hex K
  apply lcm_exceptional_charge_of_axes_history_caps m a hm hodd hinj hM
    (fun t => adaptiveLaw (K t).weight) (fun t => adaptiveLaw_nonneg _ (K t).nonneg)
    (fun t _ => adaptiveLaw_normalized _ (K t).normalized) hex
  intro t _ p _ hd hdM q v
  apply adaptiveLaw_component_cell_cap _ (K t).normalized (K t).nonneg hd hM hdM p.2 q v
  exact (K t).saturated_depth_cap (liftPrime hM hdM q) (hfive _) v _ _ p.2
    ((Nat.prime_of_mem_primeFactors q.property).factorization_pos_of_dvd hd
      (Nat.dvd_of_mem_primeFactors q.property))

/-- Both the covering lower bound and the exceptional charge use the
terminal law of the very same kernels that give actual-survival domination. -/
theorem lcm_same_law_load_of_actual_survival_kernels {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m) (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (hM : M ≠ 0) (P : Fin (3 ^ h) → (q : M.primeFactors) → ScheduledStageData q)
      (K : (t : Fin (3 ^ h)) → ActualScheduledKernels (P t))
      (pure : Fin (3 ^ h) → Finset Phase),
    (∀ q : M.primeFactors, 5 ≤ q.val) →
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    (∀ t ∈ T, pure t ⊆ phasesAt rows t.val) →
    (∀ t ∈ T, ∀ p ∈ pure t, IsPrimePow p.1) →
    (∀ t ∈ T, ∀ x : Fin M, UnionHit (pure t) x →
      ∃ q, (P t q).pure (coords hM x q) = true) →
    let w := fun t => pull hM (adaptiveLaw (K t).weight)
    1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
      meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) +
      (2 / 35 : ℚ) := by
  dsimp only
  intro hM P K pure hfive hex hsubset hpure hgeometry
  have hdisc := lcm_exceptional_of_actual_survival_kernels m a hm hodd hinj hM P hfive hex K
  apply lcm_cover_load_of_same_law_exceptional m a hm hinj covers
    (fun t => pull hM (adaptiveLaw (K t).weight)) pure
    (fun t _ x => adaptiveLaw_nonneg _ (K t).nonneg (coords hM x))
    (fun t _ => pull_normalized hM _ (adaptiveLaw_normalized _ (K t).normalized))
    hsubset hpure _ hdisc
  intro t ht x hx
  obtain ⟨q, hq⟩ := hgeometry t ht x hx
  exact adaptiveLaw_pure_zero (K t).weight q _ ((K t).pure_zero q) (coords hM x) hq

#print axioms existsActualScheduledKernels
#print axioms ActualScheduledKernels.mass_le_of_survival_lower
#print axioms ActualScheduledKernels.saturated_depth_cap
#print axioms lcm_exceptional_of_actual_survival_kernels
#print axioms lcm_same_law_load_of_actual_survival_kernels

end PhysicalCRT

