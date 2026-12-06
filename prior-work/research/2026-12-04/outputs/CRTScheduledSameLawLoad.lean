import CRTScheduledLaw

namespace PhysicalCRT

open CoverCRTProjection
open scoped BigOperators

theorem kept_pure_mixed_eq {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hpos : ∀ j, 0 < (rows j).cofactor) (t : ℕ) (pure : Finset Phase)
    (hpure : ∀ p ∈ pure, IsPrimePow p.1) :
    retainedPure (mixedKeep rows t ∪ pure) = pure ∧
      retainedMixed (mixedKeep rows t ∪ pure) = mixedKeep rows t := by
  classical
  have hmix (p : Phase) (hp : p ∈ mixedKeep rows t) : ¬ IsPrimePow p.1 := by
    obtain ⟨ha, hm, _⟩ := Finset.mem_filter.mp hp
    exact (mixedCofactor_of_phase_iff rows hpos t p ha).mp hm
  constructor
  · ext p
    simp only [retainedPure, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hprime⟩
      · exact (hmix p hp hprime).elim
      · exact hp
    · intro hp
      exact ⟨Or.inr hp, hpure p hp⟩
  · ext p
    simp only [retainedMixed, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hprime⟩
      · exact hp
      · exact (hprime (hpure p hp)).elim
    · intro hp
      exact ⟨Or.inl hp, hmix p hp⟩

noncomputable def pureDiscarded {ι : Type*} [Fintype ι] (rows : ι → Row)
    (t : ℕ) (pure : Finset Phase) : Finset Phase := by
  classical
  exact (phasesAt rows t \ (mixedKeep rows t ∪ pure)).filter (fun p => IsPrimePow p.1)

theorem eventMass_union_le_add {M : ℕ} (w : Fin M → ℚ) (hw : ∀ x, 0 ≤ w x)
    (E G : Fin M → Prop) :
    eventMass w (fun x => E x ∨ G x) ≤ eventMass w E + eventMass w G := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases he : E x <;> by_cases hg : G x <;> simp [he, hg, hw x]

theorem discarded_mass_le_pure_plus_mixed {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hpos : ∀ j, 0 < (rows j).cofactor) (t : ℕ) (pure : Finset Phase)
    (hpure : ∀ p ∈ pure, IsPrimePow p.1)
    {M : ℕ} (w : Fin M → ℚ) (hw : ∀ x, 0 ≤ w x) :
    eventMass w (UnionHit (phasesAt rows t \ (mixedKeep rows t ∪ pure))) ≤
      eventMass w (UnionHit (pureDiscarded rows t pure)) +
      eventMass w (UnionHit (mixedDiscarded rows t)) := by
  classical
  have hpart : (fun x : Fin M => UnionHit (phasesAt rows t \ (mixedKeep rows t ∪ pure)) x) =
      (fun x => UnionHit (pureDiscarded rows t pure) x ∨ UnionHit (mixedDiscarded rows t) x) := by
    funext x
    apply propext
    rw [mixedDiscarded_eq_actual_filter rows hpos t pure hpure]
    constructor
    · rintro ⟨p, hp, hx⟩
      by_cases hprime : IsPrimePow p.1
      · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, hprime⟩, hx⟩
      · exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hp, hprime⟩, hx⟩
    · rintro (⟨p, hp, hx⟩ | ⟨p, hp, hx⟩)
      · exact ⟨p, (Finset.mem_filter.mp hp).1, hx⟩
      · exact ⟨p, (Finset.mem_filter.mp hp).1, hx⟩
  exact (congrArg (eventMass w) hpart).trans_le (eventMass_union_le_add w hw _ _)

/-- The covering lower bound for any single actual exterior law satisfying
the pure-support and exceptional-charge conditions. -/
theorem lcm_cover_load_of_same_law_exceptional {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ) (pure : Fin (3 ^ h) → Finset Phase),
    (∀ t ∈ T, ∀ x, 0 ≤ w t x) →
    (∀ t ∈ T, ∑ x, w t x = 1) →
    (∀ t ∈ T, pure t ⊆ phasesAt rows t.val) →
    (∀ t ∈ T, ∀ p ∈ pure t, IsPrimePow p.1) →
    (∀ t ∈ T, ∀ x, UnionHit (pure t) x → w t x = 0) →
    meanOn T (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤ 2 / 35 →
    1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
      meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) +
      (2 / 35 : ℚ) := by
  classical
  dsimp only
  intro w pure hw hnorm hsubset hpure hpureZero hdisc
  let h := (Finset.univ.lcm m).factorization 3
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let T := liveFibres rows h
  let keep := fun t : Fin (3 ^ h) => mixedKeep rows t.val ∪ pure t
  have hpos (j : ι) : 0 < (rows j).cofactor :=
    Nat.ordCompl_pos 3 (Nat.zero_lt_of_lt (hm j)).ne'
  have hkeep (t) (ht : t ∈ T) : keep t ⊆ phasesAt rows t.val := by
    intro p hp
    rcases Finset.mem_union.mp hp with hmp | hpp
    · exact (Finset.mem_filter.mp hmp).1
    · exact hsubset t ht hpp
  have hkill (t) (ht : t ∈ T) (x) (hx : UnionHit (retainedPure (keep t)) x) : w t x = 0 := by
    have he := (kept_pure_mixed_eq rows hpos t.val (pure t) (hpure t ht)).1
    change UnionHit (retainedPure (mixedKeep rows t.val ∪ pure t)) x at hx
    rw [he] at hx
    exact hpureZero t ht x hx
  have hlo := lcm_full_live_averaged_cover_load m a hm hinj covers keep hkeep w
    hw hnorm hkill
  have hretain (t) (ht : t ∈ T) : retainedMixed (keep t) = mixedKeep rows t.val :=
    (kept_pure_mixed_eq rows hpos t.val (pure t) (hpure t ht)).2
  have hlo' : 1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
      meanOn T (fun t => eventMass (w t) (UnionHit (phasesAt rows t.val \ keep t))) := by
    unfold meanOn
    rw [← add_div]
    have he :
        (∑ t ∈ T, eventMass (w t) (UnionHit (retainedMixed (keep t)))) =
          ∑ t ∈ T, eventMass (w t) (UnionHit (mixedKeep rows t.val)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hretain t ht]
    rw [← he]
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
    meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) +
      (2 / 35 : ℚ)
  linarith

/-- Combine the covering lower bound and the exceptional upper bound using
exactly the same family of adaptive exterior laws. The remaining charge
consists of the retained mixed union and the discarded pure union. -/
theorem lcm_scheduled_same_law_load {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (hM : M ≠ 0) (P : Fin (3 ^ h) → (q : M.primeFactors) → ScheduledStageData q)
      (pure : Fin (3 ^ h) → Finset Phase),
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    (∀ t ∈ T, pure t ⊆ phasesAt rows t.val) →
    (∀ t ∈ T, ∀ p ∈ pure t, IsPrimePow p.1) →
    (∀ t ∈ T, ∀ x : Fin M, UnionHit (pure t) x →
      ∃ q, (P t q).pure (coords hM x q) = true) →
    ∃ (K : Fin (3 ^ h) → AxisKernels M),
      (∀ t, KernelsNonnegative (K t)) ∧ (∀ t, KernelsNormalized (K t)) ∧
      (∀ t q z, (P t q).pure (z q) = true → adaptiveLaw (K t) z = 0) ∧
      (∀ t q v, let H := (P t q).reference
                let pure' := (P t q).pure
                let ν := PhysicalDistortion.conditionAway H pure'
                  (PhysicalDistortion.mass H (fun x => !(pure' x)))
                let δ := MixedCapSchedule.threshold q.val
                PhysicalDistortion.mass (K t q v) ((P t q).bad v) =
                  max 0 (PhysicalDistortion.mass ν ((P t q).bad v) - δ) / (1 - δ)) ∧
      (let w := fun t => pull hM (adaptiveLaw (K t))
       1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
         meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (pure t)))) +
         (2 / 35 : ℚ)) := by
  classical
  dsimp only
  intro hM P pure hex hsubset hpure hgeometry
  obtain ⟨K, hk, hn, hzero, hhinge, hdisc⟩ :=
    lcm_scheduled_adaptive_exceptional m a hm hodd hinj hM P hex
  refine ⟨K, hk, hn, hzero, hhinge, ?_⟩
  apply lcm_cover_load_of_same_law_exceptional m a hm hinj covers
    (fun t => pull hM (adaptiveLaw (K t))) pure
    (fun t _ x => adaptiveLaw_nonneg _ (hk t) (coords hM x))
    (fun t _ => pull_normalized hM _ (adaptiveLaw_normalized _ (hn t)))
    hsubset hpure _ hdisc
  intro t ht x hx
  obtain ⟨q, hq⟩ := hgeometry t ht x hx
  exact hzero t q (coords hM x) hq

#print axioms kept_pure_mixed_eq
#print axioms discarded_mass_le_pure_plus_mixed
#print axioms lcm_cover_load_of_same_law_exceptional
#print axioms lcm_scheduled_same_law_load

end PhysicalCRT

