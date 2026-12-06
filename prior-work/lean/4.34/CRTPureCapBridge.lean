import CRTUniformHaar
import CRTActualSurvival
import PureCapSelector

open scoped BigOperators

namespace CRTPureCapBridge

open CoverCRTProjection PhysicalDistortion PhysicalCRT

/-! ## Section 1: Scheduled pure cofactor cap function matching `MixedCapSchedule` -/

/-- Concrete per-cofactor pure cap schedule matching `MixedCapSchedule.bareCap` at depth 1
(`d` prime) and `MixedCapSchedule.higherCap` at depths `k ≥ 2` (`d = p^k`, `k ≥ 2`). -/
noncomputable def schedCap (d : ℕ) : ℕ := by
  classical
  exact
    if d.Prime then MixedCapSchedule.bareCap d
    else if IsPrimePow d then MixedCapSchedule.higherCap d.minFac
    else 0

theorem schedCap_prime_pow_one {p : ℕ} (hp : p.Prime) :
    schedCap (p ^ 1) = MixedCapSchedule.bareCap p := by
  classical
  simp [schedCap, hp]

theorem schedCap_prime_pow_ge_two {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    schedCap (p ^ k) = MixedCapSchedule.higherCap p := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hpp : IsPrimePow (p ^ k) := hp.isPrimePow.pow hk0
  have hnot : ¬ (p ^ k).Prime := by
    intro hpr
    have heq : p = p ^ k := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (dvd_pow_self p hk0)
    have hlt : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at hlt
    omega
  have hmin : (p ^ k).minFac = p := by
    have hpm : (p ^ k).minFac.Prime := Nat.minFac_prime (one_lt_pow₀ hp.one_lt hk0).ne'
    have hdvd : (p ^ k).minFac ∣ p := hpm.dvd_of_dvd_pow (Nat.minFac_dvd _)
    exact (Nat.prime_dvd_prime_iff_eq hpm hp).mp hdvd
  simp [schedCap, hnot, hpp, hmin]

/-! ## Section 2: Concrete retained pure phase set via `PureCapSelector.capSelect` -/

/-- The retained pure prime-power phases at ternary fibre `t`, selected deterministically
by `PureCapSelector.capSelect schedCap`. -/
noncomputable def scheduledPure {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) :
    Finset Phase := by
  classical
  exact (PureCapSelector.capSelect schedCap (phasesAt rows t)).filter (fun p => IsPrimePow p.1)

theorem scheduledPure_subset {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) :
    scheduledPure rows t ⊆ phasesAt rows t := by
  classical
  exact (Finset.filter_subset _ _).trans (PureCapSelector.capSelect_subset schedCap _)

theorem scheduledPure_isPrimePow {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ)
    {p : Phase} (hp : p ∈ scheduledPure rows t) : IsPrimePow p.1 := by
  classical
  exact (Finset.mem_filter.mp hp).2

/-- Exact discarded pure-phase count at any prime-power cofactor `d`, matching
`TernaryRetention.lcm_cofactor_occupancy_region` in `ℕ` truncated subtraction. -/
theorem scheduledPure_discarded_card {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hpos : ∀ j, 0 < (rows j).cofactor) (t d : ℕ) (hd : IsPrimePow d) :
    ((pureDiscarded rows t (scheduledPure rows t)).filter (fun p => p.1 = d)).card =
      ((phasesAt rows t).filter (fun p => p.1 = d)).card - schedCap d := by
  classical
  have hset : (pureDiscarded rows t (scheduledPure rows t)).filter (fun p => p.1 = d) =
      (phasesAt rows t \ PureCapSelector.capSelect schedCap (phasesAt rows t)).filter
        (fun p => p.1 = d) := by
    ext p
    simp only [pureDiscarded, scheduledPure, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨⟨hpA, hnot⟩, _⟩, hpd⟩
      refine ⟨⟨hpA, ?_⟩, hpd⟩
      intro hpCap
      apply hnot
      right
      exact ⟨hpCap, hpd ▸ hd⟩
    · rintro ⟨⟨hpA, hnotCap⟩, hpd⟩
      have hpp : IsPrimePow p.1 := hpd ▸ hd
      refine ⟨⟨⟨hpA, ?_⟩, hpp⟩, hpd⟩
      rintro (hpMix | hpPure)
      · have hnotPP : ¬ IsPrimePow p.1 := by
          obtain ⟨ha, hm, _⟩ := Finset.mem_filter.mp hpMix
          exact (mixedCofactor_of_phase_iff rows hpos t p ha).mp hm
        exact hnotPP hpp
      · exact hnotCap hpPure.1
  rw [hset]
  exact PureCapSelector.capSelect_discarded_filter_cofactor schedCap (phasesAt rows t) d

/-! ## Section 3: Axis pure-hit indicator on `ZMod (q^e)` and survival bridge -/

private theorem zmodFinEquiv_val_cast (D : ℕ) [NeZero D] (x : Fin D) :
    ZMod.finEquiv D x = (x.val : ZMod D) := by
  cases D with
  | zero => exact Fin.elim0 x
  | succ n => exact (ZMod.natCast_zmod_val (n := n + 1) x).symm

/-- Axis-level pure forbidden indicator on `Axis q = ZMod (q.val ^ M.factorization q.val)`,
transporting `PureCapSelector.pureHit` along `ZMod.finEquiv`. -/
noncomputable def scheduledAxisPure {M : ℕ} (P : Finset Phase) (q : M.primeFactors) :
    Axis q → Bool :=
  let e := M.factorization q.val
  let E : Fin (q.val ^ e) ≃ Axis q := (ZMod.finEquiv (q.val ^ e)).toEquiv
  fun z =>
    PureCapSelector.pureHit
      (PureCapSelector.pureAxis (PureCapSelector.capSelect schedCap P) q.val e)
      q.val e (E.symm z)

/-- Direct proof of `ScheduledStageData.pure_survival` for `uniformAxisHaar q` from
`PureCapSelector.capSelect_haar_surviving_all_depth`. -/
theorem scheduledAxisPure_survival {M : ℕ} (P : Finset Phase) (q : M.primeFactors) :
    MixedCapSchedule.survivor q.val ≤
      mass (uniformAxisHaar q) (fun z => !(scheduledAxisPure P q z)) := by
  let e := M.factorization q.val
  let E : Fin (q.val ^ e) ≃ Axis q := (ZMod.finEquiv (q.val ^ e)).toEquiv
  have hprime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
  have hmass :
      mass (uniformAxisHaar q) (fun z => !(scheduledAxisPure P q z)) =
        PureCapSelector.mass (PureCapSelector.haarWeight q.val e)
          (fun x =>
            !(PureCapSelector.pureHit
              (PureCapSelector.pureAxis (PureCapSelector.capSelect schedCap P) q.val e)
              q.val e x)) := by
    rw [← mass_comap_equiv E (uniformAxisHaar q) (fun z => !(scheduledAxisPure P q z))]
    unfold mass PureCapSelector.mass
    apply Finset.sum_congr rfl
    intro x _
    have hE : scheduledAxisPure P q (E x) =
        PureCapSelector.pureHit
          (PureCapSelector.pureAxis (PureCapSelector.capSelect schedCap P) q.val e)
          q.val e x := by
      simp [scheduledAxisPure, e, E]
    have hw : uniformAxisHaar q (E x) = PureCapSelector.haarWeight q.val e x := by
      unfold uniformAxisHaar PureCapSelector.haarWeight
      rw [Nat.cast_pow]
    dsimp only
    simp only [hE, hw]
  rw [hmass]
  unfold MixedCapSchedule.survivor
  exact PureCapSelector.capSelect_haar_surviving_all_depth hprime.one_lt e
    (MixedCapSchedule.bareCap q.val) (MixedCapSchedule.higherCap q.val) schedCap P
    (schedCap_prime_pow_one hprime).le
    (fun k hk _ => (schedCap_prime_pow_ge_two hprime hk).le)

/-- Geometric covering-avoidance bridge: every point `x : Fin M` hit by a retained pure
phase in `capSelect schedCap P` (with cofactors dividing `M`) triggers `scheduledAxisPure`
on the corresponding prime-power CRT coordinate `coords hM x q`. -/
theorem scheduledPure_geometry {M : ℕ} (hM : M ≠ 0) (P : Finset Phase)
    (hdM : ∀ p ∈ P, p.1 ∣ M) (x : Fin M) :
    UnionHit ((PureCapSelector.capSelect schedCap P).filter (fun p => IsPrimePow p.1)) x →
      ∃ q : M.primeFactors, scheduledAxisPure P q (coords hM x q) = true := by
  classical
  rintro ⟨p, hpMem, hpHit⟩
  obtain ⟨hpCap, hpPP⟩ := Finset.mem_filter.mp hpMem
  have hpP : p ∈ P := PureCapSelector.capSelect_subset schedCap P hpCap
  have hpDvd : p.1 ∣ M := hdM p hpP
  rcases (isPrimePow_nat_iff p.1).mp hpPP with ⟨r, k, hrPrime, hkPos, hrk⟩
  have hrDvd : r ∣ M := (dvd_pow_self r (by omega : k ≠ 0)).trans (hrk ▸ hpDvd)
  have hrMem : r ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hrPrime, hrDvd, hM⟩
  let q : M.primeFactors := ⟨r, hrMem⟩
  let e := M.factorization q.val
  have hke : k ≤ e := (hrPrime.pow_dvd_iff_le_factorization hM).mp (hrk ▸ hpDvd)
  have hpAxis : p ∈ PureCapSelector.pureAxis (PureCapSelector.capSelect schedCap P) q.val e := by
    simp only [PureCapSelector.pureAxis, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    exact ⟨hpCap, k, ⟨hkPos, hke⟩, hrk⟩
  refine ⟨q, ?_⟩
  let : NeZero (q.val ^ e) := coordinate_neZero q
  let E : Fin (q.val ^ e) ≃ Axis q := (ZMod.finEquiv (q.val ^ e)).toEquiv
  let y : Fin (q.val ^ e) := E.symm (coords hM x q)
  have hyEq : (y.val : ZMod (q.val ^ e)) = (x.val : ZMod (q.val ^ e)) := by
    have h1 : E y = (y.val : Axis q) := zmodFinEquiv_val_cast (q.val ^ e) y
    have h2 : E y = coords hM x q := E.apply_symm_apply _
    have h3 : coords hM x q = (x.val : Axis q) := coords_apply hM x q
    exact h1.symm.trans (h2.trans h3)
  have hyMod : y.val ≡ x.val [MOD q.val ^ e] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hyEq
  have hyModInt : (y.val : ℤ) ≡ (x.val : ℤ) [ZMOD ((q.val ^ e : ℕ) : ℤ)] :=
    Int.natCast_modEq_iff.mpr hyMod
  have hpDvdQe : ((p.1 : ℕ) : ℤ) ∣ ((q.val ^ e : ℕ) : ℤ) := by
    exact_mod_cast (hrk ▸ pow_dvd_pow q.val hke)
  have hyHit : PureCapSelector.phaseHits p y.val :=
    (hyModInt.of_dvd hpDvdQe).trans hpHit
  unfold scheduledAxisPure
  exact decide_eq_true ⟨p, hpAxis, hyHit⟩

/-- Assemble `ScheduledStageData q` directly from uniform Haar + `PureCapSelector`,
discharging `reference`, `reference_nonneg`, `pure`, `pure_survival`, and `reference_depth`. -/
noncomputable def scheduledUniformStage {ι : Type*} [Fintype ι]
    (rows : ι → Row) {M : ℕ}
    (bad : ℕ → (q : M.primeFactors) → EarlierAxes M q.val → Axis q → Bool)
    (t : ℕ) (q : M.primeFactors) : ScheduledStageData q :=
  ScheduledStageData.ofUniform q
    (scheduledAxisPure (phasesAt rows t) q)
    (bad t q)
    (scheduledAxisPure_survival (phasesAt rows t) q)

/-! ## Section 4: End-to-end instantiations of Codex's CRT same-law theorems -/

private theorem exterior_primes_ge_five_of_odd {ι : Type*} [Fintype ι]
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

/-- End-to-end instantiation of `CRTScheduledSameLawLoad.lcm_scheduled_same_law_load`
using `PureCapSelector.capSelect` + `CRTUniformHaar.ScheduledStageData.ofUniform`.
Every pure-axis hypothesis (`pure`, `pure_survival`, `hgeometry`, `reference`,
`reference_depth`, `hsubset`, `hpure`) is discharged automatically. -/
theorem lcm_scheduled_same_law_load_of_pureCap {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (bad : ℕ → (q : M.primeFactors) → EarlierAxes M q.val → Axis q → Bool),
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    let hM : M ≠ 0 :=
      (Nat.ordCompl_pos 3 (Finset.lcm_ne_zero_iff.mpr fun j _ => (Nat.zero_lt_of_lt (hm j)).ne')).ne'
    let P := fun (t : Fin (3 ^ h)) (q : M.primeFactors) => scheduledUniformStage rows bad t.val q
    ∃ (K : Fin (3 ^ h) → AxisKernels M),
      (∀ t, KernelsNonnegative (K t)) ∧ (∀ t, KernelsNormalized (K t)) ∧
      (∀ t q z, (P t q).pure (z q) = true → adaptiveLaw (K t) z = 0) ∧
      (∀ t q v, let H := (P t q).reference
                let pure' := (P t q).pure
                let ν := conditionAway H pure' (mass H (fun x => !(pure' x)))
                let δ := MixedCapSchedule.threshold q.val
                mass (K t q v) ((P t q).bad v) =
                  max 0 (mass ν ((P t q).bad v) - δ) / (1 - δ)) ∧
      (let w := fun t => pull hM (adaptiveLaw (K t))
       1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
         meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (scheduledPure rows t.val)))) +
         (2 / 35 : ℚ)) := by
  dsimp only
  intro bad hex
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : ordCompl[3] (Finset.univ.lcm m) ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  obtain ⟨_, _, hdM⟩ := lcm_split_data m a hm0
  let rows := fun j => Row.ofCongruence (m j) (a j)
  apply lcm_scheduled_same_law_load m a hm hodd hinj covers hM
    (fun t q => scheduledUniformStage rows bad t.val q)
    (fun t => scheduledPure rows t.val)
    hex
  · intro t _
    exact scheduledPure_subset rows t.val
  · intro t _ p hp
    exact scheduledPure_isPrimePow rows t.val hp
  · intro t _ x hx
    apply scheduledPure_geometry hM (phasesAt rows t.val) _ x hx
    intro p hp
    obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hp
    rw [← he]
    exact hdM j

/-- End-to-end instantiation of `CRTActualSurvival.lcm_same_law_load_of_actual_survival_kernels`,
exposing `ActualScheduledKernels` (with actual-survival domination + hinge + pure avoidance +
same-law covering load) with all pure-axis hypotheses discharged by `PureCapSelector`. -/
theorem lcm_actual_survival_same_law_load_of_pureCap {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    ∀ (bad : ℕ → (q : M.primeFactors) → EarlierAxes M q.val → Axis q → Bool),
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    let hM : M ≠ 0 :=
      (Nat.ordCompl_pos 3 (Finset.lcm_ne_zero_iff.mpr fun j _ => (Nat.zero_lt_of_lt (hm j)).ne')).ne'
    let P := fun (t : Fin (3 ^ h)) (q : M.primeFactors) => scheduledUniformStage rows bad t.val q
    ∃ (K : (t : Fin (3 ^ h)) → ActualScheduledKernels (P t)),
      let w := fun t => pull hM (adaptiveLaw (K t).weight)
      1 ≤ meanOn T (fun t => eventMass (w t) (UnionHit (mixedKeep rows t.val))) +
        meanOn T (fun t => eventMass (w t) (UnionHit (pureDiscarded rows t.val (scheduledPure rows t.val)))) +
        (2 / 35 : ℚ) := by
  dsimp only
  intro bad hex
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : ordCompl[3] (Finset.univ.lcm m) ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  have hfive := exterior_primes_ge_five_of_odd m hm0 hodd
  obtain ⟨_, _, hdM⟩ := lcm_split_data m a hm0
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let P := fun (t : Fin (3 ^ (Finset.univ.lcm m).factorization 3))
      (q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors) =>
    scheduledUniformStage rows bad t.val q
  have hK : ∀ t, Nonempty (ActualScheduledKernels (P t)) :=
    fun t => existsActualScheduledKernels hfive (P t)
  refine ⟨fun t => Classical.choice (hK t), ?_⟩
  apply lcm_same_law_load_of_actual_survival_kernels m a hm hodd hinj covers hM P
    (fun t => Classical.choice (hK t))
    (fun t => scheduledPure rows t.val)
    hfive hex
  · intro t _
    exact scheduledPure_subset rows t.val
  · intro t _ p hp
    exact scheduledPure_isPrimePow rows t.val hp
  · intro t _ x hx
    apply scheduledPure_geometry hM (phasesAt rows t.val) _ x hx
    intro p hp
    obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hp
    rw [← he]
    exact hdM j

#print axioms schedCap_prime_pow_one
#print axioms schedCap_prime_pow_ge_two
#print axioms scheduledPure_subset
#print axioms scheduledPure_isPrimePow
#print axioms scheduledPure_discarded_card
#print axioms scheduledAxisPure_survival
#print axioms scheduledPure_geometry
#print axioms scheduledUniformStage
#print axioms lcm_scheduled_same_law_load_of_pureCap
#print axioms lcm_actual_survival_same_law_load_of_pureCap

end CRTPureCapBridge
