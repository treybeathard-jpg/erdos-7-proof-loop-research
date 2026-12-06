import CRTPureCapBridge

open scoped BigOperators

namespace CRTMixedStageBridge

open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge

/-! ## Section 1: Largest-prime-factor decomposition of mixed phases on `Axes M` -/

/-- `q : M.primeFactors` is the largest prime factor of `d`. -/
def hasMaxPrime {M : ℕ} (q : M.primeFactors) (d : ℕ) : Prop :=
  q.val ∈ d.primeFactors ∧ ∀ r ∈ d.primeFactors, r ≤ q.val

/-- Every cofactor `d ∣ M` with `d ≠ 0` and `d ≠ 1` has a largest prime factor in `M.primeFactors`. -/
theorem exists_hasMaxPrime {M d : ℕ} (hM : M ≠ 0) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdM : d ∣ M) :
    ∃ q : M.primeFactors, hasMaxPrime q d := by
  have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  let r := d.primeFactors.max' hne
  have hrMem : r ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
  have hrM : r ∈ M.primeFactors := Nat.primeFactors_mono hdM hM hrMem
  exact ⟨⟨r, hrM⟩, hrMem, fun s hs => Finset.le_max' d.primeFactors s hs⟩

/-- Earlier-prime prefix hit condition for phase `p` at stage `q : M.primeFactors`. -/
noncomputable def earlierHit {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M)
    (v : EarlierAxes M q.val) : Prop :=
  ∀ r : p.1.primeFactors, ∀ hlt : r.val < q.val,
    ZMod.castHom (axis_dvd hp0 hM hdM r) (ZMod (r.val ^ p.1.factorization r.val))
      (v ⟨liftPrime hM hdM r, hlt⟩) = (p.2 : ZMod (r.val ^ p.1.factorization r.val))

/-- Current-axis `q`-coordinate hit condition for phase `p` at stage `q : M.primeFactors`. -/
noncomputable def qCoordHit {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M)
    (y : Axis q) : Prop :=
  ZMod.castHom (pow_dvd_pow q.val ((Nat.factorization_le_iff_dvd hp0 hM).mpr hdM q.val))
    (ZMod (q.val ^ p.1.factorization q.val)) y =
    (p.2 : ZMod (q.val ^ p.1.factorization q.val))

/-- Exact CRT factorization of `cylinder` at the largest prime factor `q`:
a point `z : Axes M` lies in the cylinder of `p` iff its earlier prefix `prefixAxes q.val z`
satisfies `earlierHit` and its `q`-coordinate `z q` satisfies `qCoordHit`. -/
theorem cylinder_iff_earlier_and_q {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M)
    (hmax : hasMaxPrime q p.1) (z : Axes M) :
    cylinder hp0 hM hdM p.2 z ↔
      earlierHit hM q p hp0 hdM (prefixAxes q.val z) ∧ qCoordHit hM q p hp0 hdM (z q) := by
  constructor
  · intro hcyl
    refine ⟨?_, ?_⟩
    · intro r hlt
      exact hcyl r
    · have hqD : q.val ∈ p.1.primeFactors := hmax.1
      simpa [qCoordHit, liftPrime] using hcyl ⟨q.val, hqD⟩
  · rintro ⟨hearly, hqhit⟩ r
    have hle : r.val ≤ q.val := hmax.2 r.val r.property
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hearly r hlt
    · have hlift : liftPrime hM hdM r = q := Subtype.ext heq
      have hcast : ∀ (r' : p.1.primeFactors), r'.val = q.val →
          ZMod.castHom (axis_dvd hp0 hM hdM r') (ZMod (r'.val ^ p.1.factorization r'.val))
            (z (liftPrime hM hdM r')) = (p.2 : ZMod (r'.val ^ p.1.factorization r'.val)) := by
        intro r' hr'
        cases r' with
        | mk rv hrv =>
          dsimp only at hr'
          subst hr'
          simpa [qCoordHit, liftPrime] using hqhit
      exact hcast r heq

/-- Concrete `q`-stage mixed bad event on `Axis q` conditioned on earlier prefix `v`:
the union of all phases in `S` with largest prime factor `q` whose earlier coordinates
are hit by `v`. -/
noncomputable def mixedBad {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (q : M.primeFactors) (v : EarlierAxes M q.val) (y : Axis q) : Bool := by
  classical
  exact decide (∃ p ∈ S, ∃ (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M),
    hasMaxPrime q p.1 ∧ earlierHit hM q p hp0 hdM v ∧ qCoordHit hM q p hp0 hdM y)

/-- **Exact mixed-keep union decomposition on `Fin M`**:
every `x : Fin M` hit by a phase in `S` (with cofactors `≠ 0, ≠ 1` dividing `M`)
triggers `mixedBad hM S q` at the phase's largest prime factor `q : M.primeFactors`. -/
theorem unionHit_implies_exists_mixedBad {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ∣ M) (x : Fin M) :
    UnionHit S x →
      ∃ q : M.primeFactors,
        mixedBad hM S q (prefixAxes q.val (coords hM x)) (coords hM x q) = true := by
  classical
  rintro ⟨p, hpS, hpHit⟩
  obtain ⟨hp0, hp1, hdM⟩ := hS p hpS
  obtain ⟨q, hmax⟩ := exists_hasMaxPrime hM hp0 hp1 hdM
  have hcyl : cylinder hp0 hM hdM p.2 (coords hM x) :=
    (hits_iff hp0 hM hdM p.2 x).mp hpHit
  obtain ⟨hearly, hqhit⟩ := (cylinder_iff_earlier_and_q hM q p hp0 hdM hmax (coords hM x)).mp hcyl
  refine ⟨q, ?_⟩
  unfold mixedBad
  exact decide_eq_true ⟨p, hpS, hp0, hdM, hmax, hearly, hqhit⟩

/-! ## Section 2: Adaptive-law union bound over prime stages via `adaptiveLaw_rectangle` -/

/-- Exact expectation identity for a single `q`-stage event under `adaptiveLaw K`. -/
theorem adaptiveLaw_stage_event_mass {M : ℕ} (K : AxisKernels M) (hn : KernelsNormalized K)
    (q : M.primeFactors) (B : EarlierAxes M q.val → Axis q → Bool) :
    mass (adaptiveLaw K) (fun z => B (prefixAxes q.val z) (z q)) =
      ∑ v : EarlierAxes M q.val, stageWeight K q.val v * mass (K q v) (B v) := by
  have h := adaptiveLaw_rectangle K hn q (fun _ => true) B
  simpa using h

/-- **Stage-by-stage union bound for `UnionHit S` under `pull hM (adaptiveLaw K)`**:
bounds `eventMass (pull hM (adaptiveLaw K)) (UnionHit S)` by the sum over all prime
stages `q : M.primeFactors` of the expected conditional kernel mass of `mixedBad hM S q v`. -/
theorem eventMass_unionHit_le_sum_stages {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ∣ M)
    (K : AxisKernels M) (hk : KernelsNonnegative K) (hn : KernelsNormalized K) :
    eventMass (pull hM (adaptiveLaw K)) (UnionHit S) ≤
      ∑ q : M.primeFactors, ∑ v : EarlierAxes M q.val,
        stageWeight K q.val v * mass (K q v) (mixedBad hM S q v) := by
  classical
  have hmono : eventMass (pull hM (adaptiveLaw K)) (UnionHit S) ≤
      eventMass (pull hM (adaptiveLaw K))
        (fun x => ∃ q : M.primeFactors,
          mixedBad hM S q (prefixAxes q.val (coords hM x)) (coords hM x q) = true) := by
    unfold eventMass
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : UnionHit S x
    · have hex := unionHit_implies_exists_mixedBad hM S hS x hx
      simp [hx, hex]
    · by_cases hex : ∃ q : M.primeFactors,
          mixedBad hM S q (prefixAxes q.val (coords hM x)) (coords hM x q) = true
      · simp only [hx, ite_false, hex, ite_true]
        exact adaptiveLaw_nonneg K hk (coords hM x)
      · simp [hx, hex]
  have hpull := pull_mass hM (adaptiveLaw K)
    (fun z => ∃ q : M.primeFactors, mixedBad hM S q (prefixAxes q.val z) (z q) = true)
  have hunion :
      (∑ z : Axes M,
        if (∃ q : M.primeFactors, mixedBad hM S q (prefixAxes q.val z) (z q) = true)
        then adaptiveLaw K z else 0) ≤
      ∑ z : Axes M, ∑ q : M.primeFactors,
        if mixedBad hM S q (prefixAxes q.val z) (z q) = true then adaptiveLaw K z else 0 := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : ∃ q : M.primeFactors, mixedBad hM S q (prefixAxes q.val z) (z q) = true
    · rcases hz with ⟨q0, hq0⟩
      rw [ite_eq_left ⟨q0, hq0⟩]
      have hterm : adaptiveLaw K z =
          if mixedBad hM S q0 (prefixAxes q0.val z) (z q0) = true then adaptiveLaw K z else 0 := by
        simp [hq0]
      calc
        adaptiveLaw K z
            = if mixedBad hM S q0 (prefixAxes q0.val z) (z q0) = true
              then adaptiveLaw K z else 0 := hterm
        _ ≤ ∑ q : M.primeFactors,
              if mixedBad hM S q (prefixAxes q.val z) (z q) = true
              then adaptiveLaw K z else 0 :=
            Finset.single_le_sum
              (f := fun q : M.primeFactors =>
                if mixedBad hM S q (prefixAxes q.val z) (z q) = true then adaptiveLaw K z else 0)
              (fun q _ => by split_ifs; exacts [adaptiveLaw_nonneg K hk z, le_rfl])
              (Finset.mem_univ q0)
    · rw [ite_eq_right hz]
      exact Finset.sum_nonneg
        (fun q _ => by split_ifs; exacts [adaptiveLaw_nonneg K hk z, le_rfl])
  have hswap :
      (∑ z : Axes M, ∑ q : M.primeFactors,
        if mixedBad hM S q (prefixAxes q.val z) (z q) = true then adaptiveLaw K z else 0) =
      ∑ q : M.primeFactors,
        mass (adaptiveLaw K) (fun z => mixedBad hM S q (prefixAxes q.val z) (z q)) := by
    rw [Finset.sum_comm]
    rfl
  calc
    eventMass (pull hM (adaptiveLaw K)) (UnionHit S)
        ≤ _ := hmono
    _ = _ := hpull
    _ ≤ _ := hunion
    _ = _ := hswap
    _ = ∑ q : M.primeFactors, ∑ v : EarlierAxes M q.val,
          stageWeight K q.val v * mass (K q v) (mixedBad hM S q v) := by
          apply Finset.sum_congr rfl
          intro q _
          exact adaptiveLaw_stage_event_mass K hn q (mixedBad hM S q)

/-! ## Section 3: Full End-to-End General Erdős #7 Hinge-Load Theorem -/

/-- **Full End-to-End General Erdős #7 Hinge-Load Bridge**:
for any finite distinct odd covering system `(m, a, hm, hodd, hinj, covers)` with at most
one repeating mixed cofactor (`hex`), EVERY pure-axis AND mixed-stage parameter (`pure`,
`reference`, `pure_survival`, `reference_depth`, `hgeometry`, AND `bad`) is concretely
instantiated and discharged: there exists a single family of adaptive kernels `K` whose
terminal laws satisfy pure avoidance and the exact covering-load lower bound with the
`mixedKeep` term bounded by the explicit stage-by-stage `hinge` sum. -/
theorem lcm_scheduled_mixed_hinge_load {ι : Type*} [Fintype ι]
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
             ∑ q : M.primeFactors, ∑ v : EarlierAxes M q.val,
               stageWeight (K t) q.val v *
                 (let H := uniformAxisHaar q
                  let pure' := scheduledAxisPure (phasesAt rows t.val) q
                  let ν := conditionAway H pure' (mass H (fun x => !(pure' x)))
                  let δ := MixedCapSchedule.threshold q.val
                  max 0 (mass ν (mixedBad hM (mixedKeep rows t.val) q v) - δ) / (1 - δ))) +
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
  let bad := fun t (q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors) =>
    mixedBad hM (mixedKeep rows t) q
  obtain ⟨K, hk, hn, hpureZero, hhinge, hload⟩ :=
    lcm_scheduled_same_law_load_of_pureCap m a hm hodd hinj covers bad hex
  refine ⟨K, hk, hn, hpureZero, ?_⟩
  have hmix_le :
      meanOn (liveFibres rows ((Finset.univ.lcm m).factorization 3))
        (fun t => eventMass (pull hM (adaptiveLaw (K t))) (UnionHit (mixedKeep rows t.val))) ≤
      meanOn (liveFibres rows ((Finset.univ.lcm m).factorization 3))
        (fun t =>
          ∑ q : (ordCompl[3] (Finset.univ.lcm m)).primeFactors,
            ∑ v : EarlierAxes (ordCompl[3] (Finset.univ.lcm m)) q.val,
              stageWeight (K t) q.val v *
                (let H := uniformAxisHaar q
                 let pure' := scheduledAxisPure (phasesAt rows t.val) q
                 let ν := conditionAway H pure' (mass H (fun x => !(pure' x)))
                 let δ := MixedCapSchedule.threshold q.val
                 max 0 (mass ν (mixedBad hM (mixedKeep rows t.val) q v) - δ) / (1 - δ))) := by
    unfold meanOn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro t _
    have hS : ∀ p ∈ mixedKeep rows t.val,
        p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ∣ ordCompl[3] (Finset.univ.lcm m) := by
      intro p hp
      have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_filter.mp hp).1
      obtain ⟨j, hj1, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
      have hpos : 0 < (rows j).cofactor := Nat.ordCompl_pos 3 (hm0 j)
      rw [← he]
      exact ⟨hpos.ne', hj1, hdM j⟩
    have hst := eventMass_unionHit_le_sum_stages hM (mixedKeep rows t.val) hS (K t) (hk t) (hn t)
    refine hst.trans_eq ?_
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    exact hhinge t q v
  linarith

#print axioms exists_hasMaxPrime
#print axioms cylinder_iff_earlier_and_q
#print axioms unionHit_implies_exists_mixedBad
#print axioms adaptiveLaw_stage_event_mass
#print axioms eventMass_unionHit_le_sum_stages
#print axioms lcm_scheduled_mixed_hinge_load

end CRTMixedStageBridge
