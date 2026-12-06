import FiniteHistoryCaps
import PhysicalMixedCap

namespace CoverCRTProjection

/-- Encode the earlier history by the residues at the full powers of the
earlier prime coordinates. Indices with zero exponent contribute one
constant entry and therefore carry no extra information. -/
def primePrefixHistory (M i : ℕ) (x : Fin M) : Fin i → Fin M :=
  fun j => ⟨x.val % j.val ^ M.factorization j.val,
    (Nat.mod_le _ _).trans_lt x.isLt⟩

/-- A congruence at an earlier coordinate is determined by the full earlier
history, even when the cylinder constrains only a shorter prime-power prefix. -/
theorem earlier_power_event_stable {M d i j : ℕ} (hM : M ≠ 0) (hd : d ≠ 0) (hdiv : d ∣ M)
    (hji : j < i) (a : ℤ) (x z : Fin M)
    (hHist : primePrefixHistory M i x = primePrefixHistory M i z) :
    ((x.val : ℤ) ≡ a [ZMOD ((j ^ d.factorization j : ℕ) : ℤ)]) ↔
      ((z.val : ℤ) ≡ a [ZMOD ((j ^ d.factorization j : ℕ) : ℤ)]) := by
  have he := congrArg (fun f : Fin i → Fin M => (f ⟨j, hji⟩).val) hHist
  change x.val ≡ z.val [MOD j ^ M.factorization j] at he
  have hdvd : j ^ d.factorization j ∣ j ^ M.factorization j :=
    pow_dvd_pow j ((Nat.factorization_le_iff_dvd hd hM).mpr hdiv j)
  have hred : x.val ≡ z.val [MOD j ^ d.factorization j] := he.of_dvd hdvd
  have hint := Int.natCast_modEq_iff.mpr hred
  exact ⟨fun hx => hint.symm.trans hx, fun hz => hint.trans hz⟩

private theorem exterior_prime_factor (d : ℕ) (hc : d.Coprime 6) (q : ℕ)
    (hq : q ∈ d.primeFactors) : 5 ≤ q ∧ q.Prime := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hpc := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)
  refine ⟨?_, hprime⟩
  by_contra hn
  have h2 := hprime.two_le
  interval_cases q
  · exact (by decide : ¬ Nat.Coprime 2 6) hpc
  · exact (by decide : ¬ Nat.Coprime 3 6) hpc
  · exact (by decide : ¬ Nat.Prime 4) hprime

/-- Apply the exceptional charge theorem from bounds at each actual earlier
history, so the remaining law obligation is local to its ordered coordinate.
The supplied law is the same in the history premises and the conclusion. -/
theorem lcm_exceptional_charge_of_history_caps {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ), (∀ t x, 0 ≤ w t x) →
    (∀ t ∈ liveFibres rows h, ∑ x, w t x = 1) →
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    (∀ t ∈ liveFibres rows h, ∀ p ∈ mixedDiscarded rows t.val,
      ∀ q ∈ p.1.primeFactors, ∀ y : Fin q → Fin M,
      eventMass (w t) (fun x => primePrefixHistory M q x = y ∧
        (x.val : ℤ) ≡ p.2 [ZMOD ((q ^ p.1.factorization q : ℕ) : ℤ)]) ≤
        MixedCapSchedule.depthCap q (p.1.factorization q) *
          eventMass (w t) (fun x => primePrefixHistory M q x = y)) →
    meanOn (liveFibres rows h) (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤
      2 / 35 := by
  classical
  dsimp only
  intro w hw hnorm hex hcaps
  apply lcm_mixedDiscarded_charge_le_two_thirtyfifths m a hm hodd hinj w hw hex
  intro t ht p hp
  let Q := Finset.univ.lcm m
  let M := ordCompl[3] Q
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : M ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  obtain ⟨ha, _, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨j, _, _, he⟩ := (mem_phasesAt _ _ p).mp ha
  have hp1 : p.1 = ordCompl[3] (m j) := (congrArg Prod.fst he).symm
  have hpnz : p.1 ≠ 0 := by rw [hp1]; exact (Nat.ordCompl_pos 3 (hm0 j)).ne'
  have hpc : p.1.Coprime 6 := by rw [hp1]; exact odd_ternary_cofactor_coprime_six _ (hm0 j) (hodd j)
  obtain ⟨_, _, hdiv⟩ := lcm_split_data m a hm0
  have hpdvd : p.1 ∣ M := by rw [hp1]; exact hdiv j
  let E := fun q (x : Fin M) =>
    (x.val : ℤ) ≡ p.2 [ZMOD ((q ^ p.1.factorization q : ℕ) : ℤ)]
  let c := fun q => MixedCapSchedule.depthCap q (p.1.factorization q)
  have hmeas (i q) (hqi : q < i) (x z : Fin M)
      (heq : primePrefixHistory M i x = primePrefixHistory M i z) :
      E q x ↔ E q z :=
    earlier_power_event_stable hM hpnz hpdvd hqi p.2 x z heq
  have hnonneg (q : ℕ) (hq : q ∈ p.1.primeFactors) : 0 ≤ c q := by
    obtain ⟨h5, hprime⟩ := exterior_prime_factor p.1 hpc q hq
    exact (MixedCapSchedule.depthCap_le_firstCap q _ h5 hprime).1
  exact eventMass_intersection_le_product (w t) (hnorm t ht)
    (primePrefixHistory M) E c hmeas p.1.primeFactors hnonneg (hcaps t ht p hp)

#print axioms earlier_power_event_stable
#print axioms lcm_exceptional_charge_of_history_caps

end CoverCRTProjection

