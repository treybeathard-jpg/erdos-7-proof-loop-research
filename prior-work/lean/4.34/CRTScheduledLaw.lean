import CRTAdaptiveLaw
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

namespace PhysicalCRT

open CoverCRTProjection PhysicalDistortion
open scoped BigOperators

variable {M : ℕ}

noncomputable def depthEvent (q : M.primeFactors)
    (e : ℕ) (he : e ≤ M.factorization q.val) (a : ℤ) : Axis q → Bool := by
  classical
  exact fun x => decide
    (ZMod.castHom (pow_dvd_pow q.val he) (ZMod (q.val ^ e)) x = (a : ZMod (q.val ^ e)))

structure ScheduledStageData (q : M.primeFactors) where
  reference : Axis q → ℚ
  pure : Axis q → Bool
  bad : EarlierAxes M q.val → Axis q → Bool
  reference_nonneg : ∀ x, 0 ≤ reference x
  pure_survival :
    MixedCapSchedule.survivor q.val ≤ mass reference (fun x => !(pure x))
  reference_depth :
    ∀ e (he : e ≤ M.factorization q.val) a, 0 < e →
      mass reference (depthEvent q e he a) ≤ 1 / (q.val : ℚ)^e

theorem scheduled_depth_cap_eq (p e : ℕ) (he : 0 < e) :
    (1 / (p : ℚ)^e) /
      (MixedCapSchedule.survivor p * (1 - MixedCapSchedule.threshold p)) =
        MixedCapSchedule.depthCap p e := by
  have hp : (p : ℚ)^e = (p : ℚ)^(e-1) * (p : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt he)]
  rw [hp, MixedCapSchedule.depthCap, MixedCapSchedule.firstCap, div_div, div_div]
  congr 1
  ring

/-- Select all the actual scheduled kernels simultaneously. The same selected
laws carry pure avoidance, the exact bad-event hinge, and the cylinder caps. -/
theorem chooseScheduledKernels (hfive : ∀ q : M.primeFactors, 5 ≤ q.val)
    (P : (q : M.primeFactors) → ScheduledStageData q) :
    ∃ K : AxisKernels M, KernelsNonnegative K ∧ KernelsNormalized K ∧
      (∀ q v x, (P q).pure x = true → K q v x = 0) ∧
      (∀ q v, let H := (P q).reference
              let pure := (P q).pure
              let ν := conditionAway H pure (mass H (fun x => !(pure x)))
              let δ := MixedCapSchedule.threshold q.val
              mass (K q v) ((P q).bad v) =
                max 0 (mass ν ((P q).bad v) - δ) / (1 - δ)) ∧
      (∀ q v e (he : e ≤ M.factorization q.val) a, 0 < e →
        mass (K q v) (depthEvent q e he a) ≤ MixedCapSchedule.depthCap q.val e) := by
  classical
  have each (q : M.primeFactors) (v : EarlierAxes M q.val) :=
    let h := MixedCapSchedule.scheduled_prime_bounds q.val (hfive q)
      (Nat.prime_of_mem_primeFactors q.property)
    stage (P q).reference (P q).pure ((P q).bad v)
      (MixedCapSchedule.survivor q.val) (MixedCapSchedule.threshold q.val)
      (P q).reference_nonneg h.1 (P q).pure_survival h.2.1 h.2.2.1
  choose K hk hn hpure hbad hcap using each
  refine ⟨K, hk, hn, hpure, hbad, ?_⟩
  intro q v e he a hepos
  have h := MixedCapSchedule.scheduled_prime_bounds q.val (hfive q)
    (Nat.prime_of_mem_primeFactors q.property)
  have hden : 0 < MixedCapSchedule.survivor q.val *
      (1 - MixedCapSchedule.threshold q.val) :=
    mul_pos h.1 (sub_pos.mpr h.2.2.1)
  calc
    _ ≤ mass (P q).reference (depthEvent q e he a) /
      (MixedCapSchedule.survivor q.val * (1 - MixedCapSchedule.threshold q.val)) :=
      hcap q v _
    _ ≤ _ := div_le_div_of_nonneg_right ((P q).reference_depth e he a hepos) hden.le
    _ = _ := scheduled_depth_cap_eq q.val e hepos

theorem axisMass_eq_mass_decide (w : Axes M → ℚ) (A : Axes M → Prop)
    [DecidablePred A] :
    axisMass w A = mass w (fun z => decide (A z)) := by
  classical
  unfold axisMass mass
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : A z <;> simp [hz]

set_option maxHeartbeats 1200000 in
theorem adaptiveLaw_component_cell_cap (K : AxisKernels M) (hn : KernelsNormalized K)
    (hk : KernelsNonnegative K) {d : ℕ} (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M)
    (a : ℤ) (q : d.primeFactors) (v : EarlierAxes M q.val) (c : ℚ)
    (hc : mass (K (liftPrime hM hdM q) v)
      (depthEvent (liftPrime hM hdM q) (d.factorization q.val)
        ((Nat.factorization_le_iff_dvd hd hM).mpr hdM q.val) a) ≤ c) :
    axisMass (adaptiveLaw K) (fun z => prefixAxes q.val z = v ∧ component hd hM hdM a q z) ≤
      c * axisMass (adaptiveLaw K) (fun z => prefixAxes q.val z = v) := by
  classical
  have h := adaptiveLaw_history_cell_cap K hn hk (liftPrime hM hdM q) v _ c hc
  rw [axisMass_eq_mass_decide, axisMass_eq_mass_decide]
  convert h using 2
  · funext z
    rw [Bool.decide_and]
    have heq : decide (component hd hM hdM a q z) =
        depthEvent (liftPrime hM hdM q) (d.factorization q.val)
          ((Nat.factorization_le_iff_dvd hd hM).mpr hdM q.val) a
          (z (liftPrime hM hdM q)) := by
      apply Bool.eq_iff_iff.mpr
      unfold depthEvent
      simp only [decide_eq_true_eq]
      rfl
    rw [heq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rfl
  · rfl

private theorem physical_exterior_primes_ge_five {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (hm : ∀ j, m j ≠ 0) (hodd : ∀ j, Odd (m j)) :
    ∀ q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors, 5 ≤ q.val := by
  classical
  let Q := Finset.univ.lcm m
  have hQ : Q ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm j)
  have hProd (S : Finset ι) : Odd (∏ j ∈ S, m j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => simpa [Finset.prod_insert hj] using (hodd j).mul ih
  have hQodd : Odd Q := (hProd Finset.univ).of_dvd_nat (Finset.lcm_dvd_prod _ _)
  have hC := odd_ternary_cofactor_coprime_six Q hQ hQodd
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

/-- From the scheduled stage inputs on original-row exterior axes, produce
one family of actual normalized laws with pure avoidance, the exact local
hinges, and the exceptional discarded mixed charge bound. -/
theorem lcm_scheduled_adaptive_exceptional {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (hM : M ≠ 0) (P : Fin (3 ^ h) → (q : M.primeFactors) → ScheduledStageData q),
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    ∃ (K : Fin (3 ^ h) → AxisKernels M),
      (∀ t, KernelsNonnegative (K t)) ∧ (∀ t, KernelsNormalized (K t)) ∧
      (∀ t q z, (P t q).pure (z q) = true → adaptiveLaw (K t) z = 0) ∧
      (∀ t q v, let H := (P t q).reference
                let pure := (P t q).pure
                let ν := conditionAway H pure (mass H (fun x => !(pure x)))
                let δ := MixedCapSchedule.threshold q.val
                mass (K t q v) ((P t q).bad v) =
                  max 0 (mass ν ((P t q).bad v) - δ) / (1 - δ)) ∧
      meanOn (liveFibres rows h)
        (fun t => eventMass (pull hM (adaptiveLaw (K t))) (UnionHit (mixedDiscarded rows t.val))) ≤
          2 / 35 := by
  classical
  dsimp only
  intro hM P hex
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hfive := physical_exterior_primes_ge_five m hm0 hodd
  choose K hk hn hpure hbad hcap using fun t => chooseScheduledKernels hfive (P t)
  refine ⟨K, hk, hn, fun t q z hz => adaptiveLaw_pure_zero (K t) q _ (hpure t q) z hz, hbad, ?_⟩
  apply lcm_exceptional_charge_of_axes_history_caps m a hm hodd hinj hM
    (fun t => adaptiveLaw (K t)) (fun t => adaptiveLaw_nonneg _ (hk t))
    (fun t _ => adaptiveLaw_normalized _ (hn t)) hex
  intro t _ p _ hd hdM q v
  apply adaptiveLaw_component_cell_cap (K t) (hn t) (hk t) hd hM hdM p.2 q v
  exact hcap t (liftPrime hM hdM q) v _ _ p.2
    ((Nat.prime_of_mem_primeFactors q.property).factorization_pos_of_dvd hd
      (Nat.dvd_of_mem_primeFactors q.property))

#print axioms chooseScheduledKernels
#print axioms adaptiveLaw_component_cell_cap
#print axioms lcm_scheduled_adaptive_exceptional

end PhysicalCRT

