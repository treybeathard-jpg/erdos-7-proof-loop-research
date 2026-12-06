import CRTMixedStageBridge
import PhysicalStageUnion
import PhysicalReverse

open scoped BigOperators

namespace CRTStageScoreBridge

open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge CRTMixedStageBridge
open PhysicalConvex PhysicalStageUnion

/-! ## Section 1: Score domination of `mixedBad` on each prime stage `q` -/

/-- The list of phases in `S` whose largest prime factor is `q : M.primeFactors`. -/
noncomputable def stagePhaseList {M : ℕ} (q : M.primeFactors) (S : Finset Phase) : List Phase := by
  classical
  exact (S.filter (fun p => hasMaxPrime q p.1)).toList

/-- Earlier-axis Boolean indicator for phase `p` at stage `q`. -/
noncomputable def earlyEvent {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (v : EarlierAxes M q.val) : Bool := by
  classical
  exact decide (∃ (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M),
    hasMaxPrime q p.1 ∧ earlierHit hM q p hp0 hdM v)

/-- Current-axis Boolean indicator for phase `p` at stage `q`. -/
noncomputable def axisEvent {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (y : Axis q) : Bool := by
  classical
  exact decide (∃ (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M), qCoordHit hM q p hp0 hdM y)

/-- Per-phase conditioned-Haar weight cap `1 / (survivor q * q^(v_q(d)))` at stage `q`. -/
noncomputable def stagePhaseWeight {M : ℕ} (q : M.primeFactors) (p : Phase) : ℚ :=
  1 / (MixedCapSchedule.survivor q.val * (q.val : ℚ) ^ (p.1.factorization q.val))

theorem mixedBad_eq_stage_bad {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (q : M.primeFactors) (v : EarlierAxes M q.val) :
    mixedBad hM S q v =
      PhysicalStageUnion.bad (stagePhaseList q S) (earlyEvent hM q) (axisEvent hM q) v := by
  classical
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [mixedBad, PhysicalStageUnion.bad, stagePhaseList, earlyEvent, axisEvent,
    List.any_eq_true, Finset.mem_toList, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hpS, hp0, hdM, hmax, hearly, hqhit⟩
    exact ⟨p, ⟨hpS, hmax⟩, ⟨hp0, hdM, hmax, hearly⟩, ⟨hp0, hdM, hqhit⟩⟩
  · rintro ⟨p, ⟨hpS, hmax⟩, ⟨hp0, hdM, _, hearly⟩, ⟨_, _, hqhit⟩⟩
    exact ⟨p, hpS, hp0, hdM, hmax, hearly, hqhit⟩

theorem uniformAxisHaar_axisEvent {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M) :
    mass (uniformAxisHaar q) (axisEvent hM q p) =
      1 / (q.val : ℚ) ^ (p.1.factorization q.val) := by
  classical
  have hle : p.1.factorization q.val ≤ M.factorization q.val :=
    (Nat.factorization_le_iff_dvd hp0 hM).mpr hdM q.val
  have heq : axisEvent hM q p = depthEvent q (p.1.factorization q.val) hle p.2 := by
    funext y
    apply Bool.eq_iff_iff.mpr
    unfold axisEvent depthEvent
    rw [decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hq⟩; exact hq
    · intro hq; exact ⟨hp0, hdM, hq⟩
  rw [heq]
  exact uniformAxisHaar_depth q (p.1.factorization q.val) hle p.2

/-- **Score domination of `mixedBad` under conditioned uniform Haar**:
for every prime `q ≥ 5`, every pure-avoiding event with survival `≥ survivor q`,
and every earlier prefix `v`, `mass ν (mixedBad hM S q v)` is bounded by
`PhysicalConvex.score (stagePhaseWeight q) (earlyEvent hM q) (stagePhaseList q S) v`. -/
theorem mass_mixedBad_le_score {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.1 ∣ M)
    (q : M.primeFactors) (hfive : 5 ≤ q.val)
    (pure : Axis q → Bool)
    (hsurv : MixedCapSchedule.survivor q.val ≤ mass (uniformAxisHaar q) (fun x => !(pure x)))
    (v : EarlierAxes M q.val) :
    let H := uniformAxisHaar q
    let ν := conditionAway H pure (mass H (fun x => !(pure x)))
    mass ν (mixedBad hM S q v) ≤
      score (stagePhaseWeight q) (earlyEvent hM q) (stagePhaseList q S) v := by
  classical
  dsimp only
  have hprime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
  have hSpos : 0 < MixedCapSchedule.survivor q.val :=
    (MixedCapSchedule.scheduled_prime_bounds q.val hfive hprime).1
  have hHnn : ∀ x, 0 ≤ uniformAxisHaar q x := fun _ => by unfold uniformAxisHaar; positivity
  obtain ⟨hνnn, _, _, hdom⟩ :=
    condition_spec (uniformAxisHaar q) pure (MixedCapSchedule.survivor q.val) hHnn hSpos hsurv
  rw [mixedBad_eq_stage_bad]
  apply mass_bad_le_score _ _ _ _ _ hνnn
  intro p hp
  have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
  obtain ⟨hp0, hdM⟩ := hS p hpS
  have h1 := mass_of_domination (uniformAxisHaar q) _ _ hdom (axisEvent hM q p)
  rw [uniformAxisHaar_axisEvent hM q p hp0 hdM] at h1
  refine h1.trans_eq ?_
  unfold stagePhaseWeight
  ring

/-- **Full End-to-End Score-Hinge Covering-Load Theorem for General Odd Coverings**:
substitutes `mass_mixedBad_le_score` into `lcm_scheduled_mixed_hinge_load`, bounding the
`mixedKeep` covering load directly by the `PhysicalConvex.expect` / `hinge` / `score` sum! -/
theorem lcm_scheduled_mixed_score_hinge_load {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    let hM : M ≠ 0 :=
      (Nat.ordCompl_pos 3 (Finset.lcm_ne_zero_iff.mpr fun j _ => (Nat.zero_lt_of_lt (hm j)).ne')).ne'
    ∃ (K : Fin (3 ^ h) → AxisKernels M),
      (∀ t, KernelsNonnegative (K t)) ∧ (∀ t, KernelsNormalized (K t)) ∧
      (∀ t q z, scheduledAxisPure (phasesAt rows t.val) q (z q) = true →
        adaptiveLaw (K t) z = 0) ∧
      (let w := fun t => pull hM (adaptiveLaw (K t))
       1 ≤ meanOn T (fun t =>
             ∑ q : M.primeFactors,
               expect (stageWeight (K t) q.val) (fun v =>
                 hinge (MixedCapSchedule.threshold q.val)
                   (score (stagePhaseWeight q) (earlyEvent hM q)
                     (stagePhaseList q (mixedKeep rows t.val)) v) /
                 (1 - MixedCapSchedule.threshold q.val))) +
           meanOn T (fun t => eventMass (w t)
             (UnionHit (pureDiscarded rows t.val (scheduledPure rows t.val)))) +
           (2 / 35 : ℚ)) := by
  classical
  dsimp only
  intro hex
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : ordCompl[3] (Finset.univ.lcm m) ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  obtain ⟨_, _, hdM⟩ := lcm_split_data m a hm0
  let rows := fun j => Row.ofCongruence (m j) (a j)
  have hfive : ∀ q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors, 5 ≤ q.val := by
    have hProd (S : Finset ι) : Odd (∏ j ∈ S, m j) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.prod_insert hj] using (hodd j).mul ih
    have hQodd : Odd (Finset.univ.lcm m) := (hProd Finset.univ).of_dvd_nat (Finset.lcm_dvd_prod _ _)
    have hC := odd_ternary_cofactor_coprime_six (Finset.univ.lcm m) hQ hQodd
    intro q
    have hprime := Nat.prime_of_mem_primeFactors q.property
    have hcop := hC.coprime_dvd_left (Nat.dvd_of_mem_primeFactors q.property)
    by_contra hn
    have hlo := hprime.two_le
    let p := q.val
    change ¬ 5 ≤ p at hn
    change 2 ≤ p at hlo
    change p.Prime at hprime
    change p.Coprime 6 at hcop
    interval_cases p
    · exact (by decide : ¬ Nat.Coprime 2 6) hcop
    · exact (by decide : ¬ Nat.Coprime 3 6) hcop
    · exact (by decide : ¬ Nat.Prime 4) hprime
  obtain ⟨K, hk, hn, hpureZero, hload⟩ :=
    lcm_scheduled_mixed_hinge_load m a hm hodd hinj covers hex
  refine ⟨K, hk, hn, hpureZero, ?_⟩
  have hscore_le :
      meanOn (liveFibres rows ((Finset.univ.lcm m).factorization 3)) (fun t =>
        ∑ q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors,
          ∑ v : EarlierAxes (ordCompl[3] (Finset.univ.lcm m)) q.val,
            stageWeight (K t) q.val v *
              (let H := uniformAxisHaar q
               let pure' := scheduledAxisPure (phasesAt rows t.val) q
               let ν := conditionAway H pure' (mass H (fun x => !(pure' x)))
               let δ := MixedCapSchedule.threshold q.val
               max 0 (mass ν (mixedBad hM (mixedKeep rows t.val) q v) - δ) / (1 - δ))) ≤
      meanOn (liveFibres rows ((Finset.univ.lcm m).factorization 3)) (fun t =>
        ∑ q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors,
          expect (stageWeight (K t) q.val) (fun v =>
            hinge (MixedCapSchedule.threshold q.val)
              (score (stagePhaseWeight q) (earlyEvent hM q)
                (stagePhaseList q (mixedKeep rows t.val)) v) /
            (1 - MixedCapSchedule.threshold q.val))) := by
    unfold meanOn expect hinge
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro q _
    apply Finset.sum_le_sum
    intro v _
    have hprime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
    have hδlt : MixedCapSchedule.threshold q.val < 1 :=
      (MixedCapSchedule.scheduled_prime_bounds q.val (hfive q) hprime).2.2.1
    have hS : ∀ p ∈ mixedKeep rows t.val,
        p.1 ≠ 0 ∧ p.1 ∣ ordCompl[3] (Finset.univ.lcm m) := by
      intro p hp
      have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_filter.mp hp).1
      obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
      rw [← he]
      exact ⟨(Nat.ordCompl_pos 3 (hm0 j)).ne', hdM j⟩
    have hmb := mass_mixedBad_le_score hM (mixedKeep rows t.val) hS q (hfive q)
      (scheduledAxisPure (phasesAt rows t.val) q)
      (scheduledAxisPure_survival (phasesAt rows t.val) q) v
    apply mul_le_mul_of_nonneg_left _ (stageWeight_nonneg (K t) (hk t) q.val v)
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hδlt).le
    exact max_le_max_left 0 (sub_le_sub_right hmb _)
  linarith

/-! ## Section 2: Concrete Nested Rational Auxiliary Space for `PhysicalReverse.replace_prefix` -/

/-- Uniform rational probability measure on `Fin D`. -/
def uniformD (D : ℕ) : Fin D → ℚ :=
  fun _ => 1 / (D : ℚ)

/-- Prefix indicator event `y.val < num i` on `Fin D`. -/
def prefixEvent {τ : Type*} (D : ℕ) (num : τ → ℕ) (i : τ) (y : Fin D) : Bool :=
  decide (y.val < num i)

theorem uniformD_nonneg (D : ℕ) (y : Fin D) : 0 ≤ uniformD D y := by
  unfold uniformD
  positivity

theorem uniformD_sum_one {D : ℕ} (hD : 0 < D) :
    ∑ y : Fin D, uniformD D y = 1 := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  simp [uniformD, hDq]

theorem mass_prefixEvent_eq {τ : Type*} {D : ℕ} (num : τ → ℕ) (i : τ)
    (hle : num i ≤ D) :
    mass (uniformD D) (prefixEvent D num i) = (num i : ℚ) / (D : ℚ) := by
  unfold mass uniformD prefixEvent
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun y : Fin D => decide (y.val < num i) = true)).card =
      num i := by
    have hbij : (Finset.univ.filter (fun y : Fin D => decide (y.val < num i) = true)).card =
        (Finset.range (num i)).card := by
      apply Finset.card_bij (fun (y : Fin D) _ => y.val)
      · intro y hy
        exact Finset.mem_range.mpr (decide_eq_true_eq.mp (Finset.mem_filter.mp hy).2)
      · intro y₁ _ y₂ _ heq
        exact Fin.ext heq
      · intro k hk
        have hklt : k < num i := Finset.mem_range.mp hk
        exact ⟨⟨k, lt_of_lt_of_le hklt hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hklt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]
  ring

/-- `PhysicalConvex.prob` version of `mass_prefixEvent_eq`, directly matching
`PhysicalConvex.replace_axis` and `PhysicalReverse.replace_prefix`. -/
theorem prob_prefixEvent_eq {τ : Type*} {D : ℕ} (num : τ → ℕ) (i : τ)
    (hle : num i ≤ D) :
    prob (uniformD D) (prefixEvent D num i) = (num i : ℚ) / (D : ℚ) :=
  mass_prefixEvent_eq num i hle

/-- Nestedness of `prefixEvent`: whenever `sorted` is ordered nonincreasing by `num`
(`num j ≤ num i` for `i` preceding `j`), the prefix events are nested in the exact
direction required by `PhysicalConvex.replace_axis` and `PhysicalReverse.replace_prefix`
(`g j y = true → g i y = true`). -/
theorem prefixEvent_nested {τ : Type*} (D : ℕ) (num : τ → ℕ) (sorted : List τ)
    (hsort : sorted.Pairwise (fun i j => num j ≤ num i)) :
    sorted.Pairwise (fun i j => ∀ y : Fin D, prefixEvent D num j y = true →
      prefixEvent D num i y = true) := by
  refine hsort.imp ?_
  intro i j hij y hy
  have hlt : y.val < num j := decide_eq_true_eq.mp hy
  exact decide_eq_true (lt_of_lt_of_le hlt hij)

/-- Direct instantiation of `PhysicalConvex.replace_axis` using the concrete nested
rational auxiliary space `(Fin D, uniformD D, prefixEvent D num)`. -/
theorem replace_axis_with_nestedRational {τ ι : Type*} [Fintype ι]
    (μ : ι → ℚ) (hμ : ∀ x, 0 ≤ μ x) (normμ : (∑ x, μ x) = 1)
    (d s : ℚ) (w : τ → ℚ) (hw : ∀ i, 0 ≤ w i)
    (f : τ → ι → Bool) (D : ℕ) (hD : 0 < D) (num : τ → ℕ)
    (sorted : List τ)
    (hnum_le : ∀ i ∈ sorted, num i ≤ D)
    (hmarg : ∀ i ∈ sorted, prob μ (f i) ≤ (num i : ℚ) / (D : ℚ))
    (hsort : sorted.Pairwise (fun i j => num j ≤ num i)) :
    expect μ (fun x => hinge d (s + score w f sorted x)) ≤
      expect (uniformD D) (fun y => hinge d (s + score w (prefixEvent D num) sorted y)) := by
  apply replace_axis μ (uniformD D) hμ normμ (uniformD_sum_one hD) d s w hw f
    (prefixEvent D num) sorted _ (prefixEvent_nested D num sorted hsort)
  intro i hi
  rw [prob_prefixEvent_eq num i (hnum_le i hi)]
  exact hmarg i hi

#print axioms mixedBad_eq_stage_bad
#print axioms uniformAxisHaar_axisEvent
#print axioms mass_mixedBad_le_score
#print axioms lcm_scheduled_mixed_score_hinge_load
#print axioms uniformD_sum_one
#print axioms mass_prefixEvent_eq
#print axioms prob_prefixEvent_eq
#print axioms prefixEvent_nested
#print axioms replace_axis_with_nestedRational

end CRTStageScoreBridge
