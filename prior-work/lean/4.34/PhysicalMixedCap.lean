import MixedException
import MixedCapSchedule

namespace CoverCRTProjection

/-- An actual exterior congruence is the intersection of all its
prime-power congruences. The residues may be arbitrary integers. -/
theorem intModEq_iff_prime_power_components {d : ℕ} (hd : d ≠ 0) (z a : ℤ) :
    (z ≡ a [ZMOD (d : ℤ)]) ↔
      ∀ p ∈ d.primeFactors, z ≡ a [ZMOD ((p ^ d.factorization p : ℕ) : ℤ)] := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd]
  by_cases hzero : (a-z).natAbs = 0
  · simp [hzero]
  · rw [← Nat.factorization_le_iff_dvd hd hzero]
    constructor
    · intro h p hp
      exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hzero).mpr (h p)
    · intro h p
      by_cases hp : p ∈ d.primeFactors
      · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hzero).mp (h p hp)
      · have hz : d.factorization p = 0 := by
          simpa only [← Nat.support_factorization d, Finsupp.mem_support_iff, not_not] using hp
        rw [hz]
        exact Nat.zero_le _

theorem odd_ternary_cofactor_coprime_six (m : ℕ) (hm : m ≠ 0) (hodd : Odd m) :
    (ordCompl[3] m).Coprime 6 := by
  have h₂ : (ordCompl[3] m).Coprime 2 := Nat.coprime_two_right.mpr
    (hodd.of_dvd_nat (Nat.ordCompl_dvd m 3))
  have h₃ : (ordCompl[3] m).Coprime 3 := (Nat.coprime_ordCompl Nat.prime_three hm).symm
  exact Nat.Coprime.mul_right h₂ h₃

/-- A same-law bound for each actual mixed cylinder by the product of its
frozen scheduled coordinate caps supplies the numerical exceptional charge.
The product-cap premise ranges over the precise intersection event and
leaves the law's conditional-probability argument to the caller. -/
theorem lcm_mixedDiscarded_charge_le_two_thirtyfifths {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ), (∀ t x, 0 ≤ w t x) →
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    (∀ t ∈ liveFibres rows h, ∀ p ∈ mixedDiscarded rows t.val,
      eventMass (w t) (fun x => ∀ q ∈ p.1.primeFactors,
        (x.val : ℤ) ≡ p.2 [ZMOD ((q ^ p.1.factorization q : ℕ) : ℤ)]) ≤
        MixedCapSchedule.cofactorCap p.1) →
    meanOn (liveFibres rows h) (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤
      2 / 35 := by
  classical
  dsimp only
  intro w hw hex hprod
  apply lcm_mixedDiscarded_mean_charge_le m a hm hinj w hw _ (by norm_num) hex
  intro t ht p hp
  obtain ⟨hphase, hmix, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨j, _, _, he⟩ := (mem_phasesAt _ _ p).mp hphase
  have hm0 : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hp1 : p.1 = ordCompl[3] (m j) := (congrArg Prod.fst he).symm
  have hpnz : p.1 ≠ 0 := hp1 ▸ (Nat.ordCompl_pos 3 hm0).ne'
  have hpc : p.1.Coprime 6 := hp1 ▸ odd_ternary_cofactor_coprime_six _ hm0 (hodd j)
  have hphysical : (fun x : Fin (ordCompl[3] (Finset.univ.lcm m)) => p.hits x.val) =
      (fun x => ∀ q ∈ p.1.primeFactors,
        (x.val : ℤ) ≡ p.2 [ZMOD ((q ^ p.1.factorization q : ℕ) : ℤ)]) := by
    funext x
    exact propext (intModEq_iff_prime_power_components hpnz _ _)
  rw [hphysical]
  exact (hprod t ht p hp).trans (MixedCapSchedule.coprime_mixed_cofactor_cap_le _ hpc hmix)

#print axioms intModEq_iff_prime_power_components
#print axioms odd_ternary_cofactor_coprime_six
#print axioms lcm_mixedDiscarded_charge_le_two_thirtyfifths

end CoverCRTProjection

