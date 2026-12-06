import CRTWeightedException
import CRTPureCapBridge

open scoped BigOperators
open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge

namespace CRTWeightedCoverLoad

theorem exterior_primes_ge_five_of_odd {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ j, m j ≠ 0) (hodd : ∀ j, Odd (m j)) :
    ∀ q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors, 5 ≤ q.val := by
  intro q
  let Q := Finset.univ.lcm m
  have hQ : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm j)
  have hProd (S : Finset ι) : Odd (∏ j ∈ S, m j) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simpa [Finset.prod_insert hj] using (hodd j).mul ih
  have hQodd : Odd Q := (hProd Finset.univ).of_dvd_nat (Finset.lcm_dvd_prod _ _)
  have hC := odd_ternary_cofactor_coprime_six Q hQ hQodd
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

theorem lcm_cover_load_with_charge {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ) (pure : Fin (3 ^ h) → Finset Phase) (charge : ℚ),
    (∀ t ∈ T, ∀ x, 0 ≤ w t x) →
    (∀ t ∈ T, ∑ x, w t x = 1) →
    (∀ t ∈ T, pure t ⊆ phasesAt rows t.val) →
    (∀ t ∈ T, ∀ p ∈ pure t, IsPrimePow p.1) →
    (∀ t ∈ T, ∀ x, UnionHit (pure t) x → w t x = 0) →
    meanOn T (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤ charge →
    1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
      meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) + charge := by
  classical
  dsimp only
  intro w pure charge hw hnorm hsubset hpure hpureZero hdisc
  let h := (Finset.univ.lcm m).factorization 3
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let T := liveFibres rows h
  let keep := fun t : Fin (3 ^ h) => mixedKeep rows t.val ∪ pure t
  have hpos (j : ι) : 0 < (rows j).cofactor :=
    Nat.ordCompl_pos 3 (Nat.zero_lt_of_lt (hm j)).ne'
  have hkeep (t) (ht : t ∈ T) : keep t ⊆ phasesAt rows t.val := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_filter.mp hp).1
    · exact hsubset t ht hp
  have hkill (t) (ht : t ∈ T) (x) (hx : UnionHit (retainedPure (keep t)) x) : w t x = 0 := by
    change UnionHit (retainedPure (mixedKeep rows t.val ∪ pure t)) x at hx
    rw [(kept_pure_mixed_eq rows hpos t.val (pure t) (hpure t ht)).1] at hx
    exact hpureZero t ht x hx
  have hlo := lcm_full_live_averaged_cover_load m a hm hinj covers keep hkeep w hw hnorm hkill
  have hretain : meanOn T (fun t => eventMass (w t) (UnionHit (retainedMixed (keep t)))) =
      meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) := by
    unfold meanOn
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    change eventMass (w t) (UnionHit (retainedMixed (mixedKeep rows t.val ∪ pure t))) = _
    rw [(kept_pure_mixed_eq rows hpos t.val (pure t) (hpure t ht)).2]
  have hlo' : 1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
      meanOn T (fun t => eventMass (w t) (UnionHit (phasesAt rows t.val \ keep t))) := by
    rw [← hretain]
    unfold meanOn
    rw [← add_div]
    exact hlo
  have hdist :
      meanOn T (fun t => eventMass (w t) (UnionHit (phasesAt rows t.val \ keep t))) ≤
        meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) +
        meanOn T (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) := by
    unfold meanOn
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro t ht
    exact discarded_mass_le_pure_plus_mixed rows hpos t.val (pure t) (hpure t ht) (w t) (hw t ht)
  change meanOn T (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤ _ at hdisc
  change 1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
    meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) + charge
  linarith

/-- The scheduled adaptive kernels exist independently of the number of
repeating mixed cofactors. Their terminal law uses the weighted charge. -/
theorem lcm_actual_weighted_load_of_pureCap {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (bad : ℕ → (q : M.primeFactors) → EarlierAxes M q.val → Axis q → Bool)
      (R : Finset ℕ) (r : ℕ → ℕ),
    (∀ d, RepeatsMixed rows h d → d ∈ R) →
    (∀ d ∈ R, ∀ j, (rows j).cofactor = d → r d ≤ (rows j).level) →
    let hM : M ≠ 0 :=
      (Nat.ordCompl_pos 3 (Finset.lcm_ne_zero_iff.mpr fun j _ => (Nat.zero_lt_of_lt (hm j)).ne')).ne'
    let P := fun (t : Fin (3 ^ h)) (q : M.primeFactors) => scheduledUniformStage rows bad t.val q
    ∃ (K : (t : Fin (3 ^ h)) → ActualScheduledKernels (P t)),
      let w := fun t => pull hM (adaptiveLaw (K t).weight)
      1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
        meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (scheduledPure rows t.val)))) +
        (∑ d ∈ R, max (MixedCapSchedule.cofactorCap d) 0 / (3 : ℚ) ^ r d) := by
  classical
  dsimp only
  intro bad R r hR hstart
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : ordCompl[3] (Finset.univ.lcm m) ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  have hfive := exterior_primes_ge_five_of_odd m hm0 hodd
  obtain ⟨_, _, hdM⟩ := lcm_split_data m a hm0
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let P := fun (t : Fin (3 ^ (Finset.univ.lcm m).factorization 3))
      (q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors) => scheduledUniformStage rows bad t.val q
  let K := fun t => Classical.choice (existsActualScheduledKernels hfive (P t))
  refine ⟨K, ?_⟩
  have hdisc := lcm_weighted_exceptional_of_actual_survival_kernels m a hm hinj hM P hfive K R r hR hstart
  apply lcm_cover_load_with_charge m a hm hinj covers
    (fun t => pull hM (adaptiveLaw (K t).weight)) (fun t => scheduledPure rows t.val) _
    (fun t _ x => adaptiveLaw_nonneg _ (K t).nonneg (coords hM x))
    (fun t _ => pull_normalized hM _ (adaptiveLaw_normalized _ (K t).normalized))
    (fun t _ => scheduledPure_subset rows t.val)
    (fun t _ p hp => scheduledPure_isPrimePow rows t.val hp) _ hdisc
  intro t _ x hx
  obtain ⟨q, hq⟩ := scheduledPure_geometry hM (phasesAt rows t.val) (by
    intro p hp
    obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hp
    rw [← he]
    exact hdM j) x hx
  exact adaptiveLaw_pure_zero (K t).weight q _ ((K t).pure_zero q) (coords hM x) hq

#print axioms lcm_cover_load_with_charge
#print axioms lcm_actual_weighted_load_of_pureCap

end CRTWeightedCoverLoad
