import CRTLeafScalarScore

open scoped BigOperators

namespace CRTScalarWeightedReduction

open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge
open CRTReverseInduction PhysicalConvex CRTFinalReduction
open CRTLeafOccupancy CRTLeafScore CRTLeafRational
open CRTLeafWeightedReduction CRTLeafScalarScore CRTWeightedCoverLoad

/-- Necessary covering inequality whose mixed term depends only on the
number of admissible exponent choices at each earlier prime. -/
theorem lcm_leaf_scalar_bound_with_weighted_repeats {ι : Type*} [Fintype ι]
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
          let P := phasesAt rows t.val
          ∑ q : M.primeFactors,
            expect (auxWeight M (leafDenom P) q.val) (fun y =>
              hinge (MixedCapSchedule.threshold q.val)
                ((((∏ r : EarlierPrime M q.val, (choices P y r).card) - 1 : ℕ) : ℚ) /
                  (survivorAt q.val (retainedBare P q.val) * ((q.val : ℚ) - 1)))) /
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
  refine (lcm_leaf_nested_product_bound_with_weighted_repeats m a hm hodd hinj covers R r hR hstart).trans ?_
  apply add_le_add_left
  apply add_le_add_left
  unfold meanOn
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro t _
  let P := phasesAt rows t.val
  have hcofactor : ∀ p ∈ mixedKeep rows t.val, p.1 ≠ 0 ∧ p.1 ∣ M := by
    intro p hp
    have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_filter.mp hp).1
    obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
    rw [← he]
    exact ⟨(Nat.ordCompl_pos 3 (hm0 j)).ne', hdM j⟩
  apply Finset.sum_le_sum
  intro q _
  have hpr := Nat.prime_of_mem_primeFactors q.property
  have hδ := (MixedCapSchedule.scheduled_prime_bounds q.val (hfive q) hpr).2.2.1
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hδ.le)
  unfold expect
  apply Finset.sum_le_sum
  intro y _
  have hbare : retainedBare P q.val ≤ MixedCapSchedule.bareCap q.val := by
    rw [retainedBare_eq_min P hpr]
    exact min_le_right _ _
  have hS := survivorAt_pos hpr (hfive q) hbare
  apply mul_le_mul_of_nonneg_left _ (auxWeight_nonneg M (leafDenom P) q.val y)
  exact max_le_max_left 0 (sub_le_sub_right
    (leaf_score_le_product rows t.val hM q _ hS hcofactor P y) _)

#print axioms lcm_leaf_scalar_bound_with_weighted_repeats

end CRTScalarWeightedReduction
