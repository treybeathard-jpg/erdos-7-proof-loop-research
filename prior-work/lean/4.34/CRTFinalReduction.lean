import CRTReverseInduction

open scoped BigOperators

namespace CRTFinalReduction

open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge CRTMixedStageBridge
open CRTStageScoreBridge CRTReverseInduction PhysicalConvex

/-! ## Section 1: Concrete rational denominators & numerators for `MixedCapSchedule.depthCap` -/

/-- Common positive denominator at exterior prime `r : M.primeFactors` clearing
`MixedCapSchedule.depthCap r.val e` for every `1 ≤ e ≤ M.factorization r.val`. -/
def schedDenom (M : ℕ) (r : M.primeFactors) : ℕ :=
  (MixedCapSchedule.firstCap r.val).den * r.val ^ (M.factorization r.val - 1)

/-- Exact numerator for phase `p` at exterior prime `r : M.primeFactors`:
returns `schedDenom M r` when `r ∤ p.1` (ratio `1`), and
`(firstCap r).num.toNat * r^(v_r(M) - v_r(p.1))` when `r ∣ p.1` (ratio `depthCap r (v_r(p.1))`). -/
noncomputable def schedNum (M : ℕ) (r : M.primeFactors) (p : Phase) : ℕ :=
  if p.1.factorization r.val = 0 then
    schedDenom M r
  else
    (MixedCapSchedule.firstCap r.val).num.toNat *
      r.val ^ (M.factorization r.val - p.1.factorization r.val)

theorem schedDenom_pos (M : ℕ) (r : M.primeFactors) : 0 < schedDenom M r := by
  unfold schedDenom
  have hr : 0 < r.val := (Nat.prime_of_mem_primeFactors r.property).pos
  exact mul_pos (MixedCapSchedule.firstCap r.val).pos (pow_pos hr _)

private theorem firstCap_nonneg_le_one {p : ℕ} (hp5 : 5 ≤ p) (hprime : p.Prime) :
    0 ≤ MixedCapSchedule.firstCap p ∧ MixedCapSchedule.firstCap p ≤ 1 := by
  have h1 := (MixedCapSchedule.depthCap_le_firstCap p 1 hp5 hprime).1
  have h2 := (MixedCapSchedule.scheduled_prime_bounds p hp5 hprime).2.2.2.1
  have hd : MixedCapSchedule.depthCap p 1 = MixedCapSchedule.firstCap p := by
    simp [MixedCapSchedule.depthCap]
  rw [hd] at h1
  exact ⟨h1, h2.trans (by norm_num)⟩

private theorem rat_toNat_div_den {x : ℚ} (hx : 0 ≤ x) :
    (x.num.toNat : ℚ) / (x.den : ℚ) = x := by
  have hto : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  rw [← Int.cast_natCast, hto, Rat.num_div_den]

theorem schedNum_le_schedDenom {M : ℕ} (r : M.primeFactors) (hr5 : 5 ≤ r.val) (p : Phase) :
    schedNum M r p ≤ schedDenom M r := by
  unfold schedNum
  split_ifs with h0
  · exact le_rfl
  · unfold schedDenom
    have hprime : r.val.Prime := Nat.prime_of_mem_primeFactors r.property
    obtain ⟨hfc0, hfc1⟩ := firstCap_nonneg_le_one hr5 hprime
    have hnum_le_den : (MixedCapSchedule.firstCap r.val).num.toNat ≤
        (MixedCapSchedule.firstCap r.val).den := by
      have hden_pos : (0 : ℚ) < ((MixedCapSchedule.firstCap r.val).den : ℚ) := by
        exact_mod_cast (MixedCapSchedule.firstCap r.val).pos
      have hdiv := rat_toNat_div_den hfc0
      have hq : ((MixedCapSchedule.firstCap r.val).num.toNat : ℚ) ≤
          ((MixedCapSchedule.firstCap r.val).den : ℚ) :=
        (div_le_one hden_pos).mp (hdiv.trans_le hfc1)
      exact_mod_cast hq
    have hexp : M.factorization r.val - p.1.factorization r.val ≤ M.factorization r.val - 1 := by
      omega
    have hpow : r.val ^ (M.factorization r.val - p.1.factorization r.val) ≤
        r.val ^ (M.factorization r.val - 1) :=
      Nat.pow_le_pow_right hprime.pos hexp
    exact Nat.mul_le_mul hnum_le_den hpow

theorem schedNum_div_schedDenom_of_pos {M : ℕ} (r : M.primeFactors) (hr5 : 5 ≤ r.val)
    (p : Phase) (hpos : 0 < p.1.factorization r.val)
    (hle : p.1.factorization r.val ≤ M.factorization r.val) :
    (schedNum M r p : ℚ) / (schedDenom M r : ℚ) =
      MixedCapSchedule.depthCap r.val (p.1.factorization r.val) := by
  have hprime : r.val.Prime := Nat.prime_of_mem_primeFactors r.property
  have hfc0 : 0 ≤ MixedCapSchedule.firstCap r.val := (firstCap_nonneg_le_one hr5 hprime).1
  have hden_ne : ((MixedCapSchedule.firstCap r.val).den : ℚ) ≠ 0 := by
    exact_mod_cast (MixedCapSchedule.firstCap r.val).pos.ne'
  have hr_ne : (r.val : ℚ) ≠ 0 := by exact_mod_cast hprime.pos.ne'
  have hdiv := rat_toNat_div_den hfc0
  unfold schedNum schedDenom MixedCapSchedule.depthCap
  rw [ite_eq_right hpos.ne']
  push_cast
  have hpow : (r.val : ℚ) ^ (M.factorization r.val - 1) =
      (r.val : ℚ) ^ (M.factorization r.val - p.1.factorization r.val) *
        (r.val : ℚ) ^ (p.1.factorization r.val - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hp1 : (r.val : ℚ) ^ (M.factorization r.val - p.1.factorization r.val) ≠ 0 :=
    pow_ne_zero _ hr_ne
  have hp2 : (r.val : ℚ) ^ (p.1.factorization r.val - 1) ≠ 0 := pow_ne_zero _ hr_ne
  calc
    ((MixedCapSchedule.firstCap r.val).num.toNat : ℚ) *
        (r.val : ℚ) ^ (M.factorization r.val - p.1.factorization r.val) /
      (((MixedCapSchedule.firstCap r.val).den : ℚ) * (r.val : ℚ) ^ (M.factorization r.val - 1))
        = (((MixedCapSchedule.firstCap r.val).num.toNat : ℚ) /
            ((MixedCapSchedule.firstCap r.val).den : ℚ)) /
          (r.val : ℚ) ^ (p.1.factorization r.val - 1) := by
          rw [hpow]
          field_simp [hden_ne, hp1, hp2]
    _ = MixedCapSchedule.firstCap r.val / (r.val : ℚ) ^ (p.1.factorization r.val - 1) := by
          rw [hdiv]

/-! ## Section 2: Uniform conditional marginal caps & pure-discarded cap bound -/

/-- Every `ActualScheduledKernels` satisfies the uniform rational marginal cap
`prob (K.weight r u) (axisEvent hM r p) ≤ (schedNum M r p : ℚ) / (schedDenom M r : ℚ)`. -/
theorem actualKernel_axisEvent_cap {M : ℕ} (hM : M ≠ 0)
    {P : (q : M.primeFactors) → ScheduledStageData q}
    (K : ActualScheduledKernels P)
    (r : M.primeFactors) (hr5 : 5 ≤ r.val) (u : EarlierAxes M r.val)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M) :
    prob (K.weight r u) (axisEvent hM r p) ≤
      (schedNum M r p : ℚ) / (schedDenom M r : ℚ) := by
  classical
  have hle : p.1.factorization r.val ≤ M.factorization r.val :=
    (Nat.factorization_le_iff_dvd hp0 hM).mpr hdM r.val
  by_cases h0 : p.1.factorization r.val = 0
  · have hratio : (schedNum M r p : ℚ) / (schedDenom M r : ℚ) = 1 := by
      unfold schedNum
      rw [ite_eq_left h0]
      exact div_self (by exact_mod_cast (schedDenom_pos M r).ne')
    rw [hratio]
    unfold prob
    calc
      ∑ x : Axis r, (if axisEvent hM r p x = true then K.weight r u x else 0)
          ≤ ∑ x : Axis r, K.weight r u x := by
            apply Finset.sum_le_sum
            intro x _
            split_ifs
            · exact le_rfl
            · exact K.nonneg r u x
      _ = 1 := K.normalized r u
  · have hpos : 0 < p.1.factorization r.val := Nat.pos_of_ne_zero h0
    rw [schedNum_div_schedDenom_of_pos r hr5 p hpos hle]
    have heq : axisEvent hM r p = depthEvent r (p.1.factorization r.val) hle p.2 := by
      funext y
      apply Bool.eq_iff_iff.mpr
      unfold axisEvent depthEvent
      rw [decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hq⟩; exact hq
      · intro hq; exact ⟨hp0, hdM, hq⟩
    change mass (K.weight r u) (axisEvent hM r p) ≤ _
    rw [heq]
    exact K.saturated_depth_cap r hr5 u (p.1.factorization r.val) hle p.2 hpos

/-- Any single prime-power phase `p` (`p.1 ∣ M`) has hit mass at most
`MixedCapSchedule.cofactorCap p.1` under `pull hM (adaptiveLaw K.weight)`. -/
theorem actualKernel_primePow_hit_le {M : ℕ} (hM : M ≠ 0)
    (hfive : ∀ q : M.primeFactors, 5 ≤ q.val)
    {P : (q : M.primeFactors) → ScheduledStageData q}
    (K : ActualScheduledKernels P)
    (p : Phase) (hpp : IsPrimePow p.1) (hdM : p.1 ∣ M) :
    eventMass (pull hM (adaptiveLaw K.weight)) (fun x => p.hits x.val) ≤
      MixedCapSchedule.cofactorCap p.1 := by
  classical
  rcases (isPrimePow_nat_iff p.1).mp hpp with ⟨r, k, hrPrime, hkPos, hrk⟩
  have hp0 : p.1 ≠ 0 := by rw [← hrk]; exact pow_ne_zero k hrPrime.ne_zero
  have hrDvd : r ∣ M := (dvd_pow_self r (by omega : k ≠ 0)).trans (hrk ▸ hdM)
  have hrMem : r ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hrPrime, hrDvd, hM⟩
  let q : M.primeFactors := ⟨r, hrMem⟩
  let : NeZero (q.val ^ M.factorization q.val) := coordinate_neZero q
  have hfac : p.1.factorization r = k := by
    rw [← hrk, hrPrime.factorization_pow, Finsupp.single_eq_same]
  have hle : k ≤ M.factorization q.val :=
    hfac ▸ (Nat.factorization_le_iff_dvd hp0 hM).mpr hdM r
  have hpf : p.1.primeFactors = {r} := by
    rw [← hrk, Nat.primeFactors_pow r (by omega : k ≠ 0), hrPrime.primeFactors]
  have hcofCap : MixedCapSchedule.cofactorCap p.1 = MixedCapSchedule.depthCap q.val k := by
    unfold MixedCapSchedule.cofactorCap
    rw [hpf, Finset.prod_singleton, hfac]
  have hhit_eq : (fun x : Fin M => p.hits x.val) =
      (fun x : Fin M => depthEvent q k hle p.2 (coords hM x q) = true) := by
    funext x
    apply propext
    rw [hits_iff hp0 hM hdM p.2 x]
    unfold cylinder depthEvent
    rw [decide_eq_true_eq]
    constructor
    · intro hcyl
      have hmem : r ∈ p.1.primeFactors := hpf ▸ Finset.mem_singleton_self r
      have h1 := hcyl ⟨r, hmem⟩
      dsimp only [liftPrime] at h1
      have hcast : ∀ (k' : ℕ) (hk' : k' = k) (hdvd : r ^ k' ∣ r ^ M.factorization r),
          ZMod.castHom hdvd (ZMod (r ^ k')) (coords hM x q) = (p.2 : ZMod (r ^ k')) →
          ZMod.castHom (pow_dvd_pow r hle) (ZMod (r ^ k)) (coords hM x q) = (p.2 : ZMod (r ^ k)) := by
        intro k' hk' hdvd h
        subst hk'
        exact h
      exact hcast (p.1.factorization r) hfac _ h1
    · intro hq r'
      have hr' : r'.val = r := Finset.mem_singleton.mp (hpf ▸ r'.property)
      cases r' with
      | mk rv hrv =>
        dsimp only at hr'
        subst rv
        have hcast : ∀ (k' : ℕ) (hk' : k' = k) (hdvd : r ^ k' ∣ r ^ M.factorization r),
            ZMod.castHom (pow_dvd_pow r hle) (ZMod (r ^ k)) (coords hM x q) = (p.2 : ZMod (r ^ k)) →
            ZMod.castHom hdvd (ZMod (r ^ k')) (coords hM x q) = (p.2 : ZMod (r ^ k')) := by
          intro k' hk' hdvd h
          subst hk'
          exact h
        exact hcast (p.1.factorization r) hfac _ hq
  rw [hhit_eq, hcofCap, pull_mass hM (adaptiveLaw K.weight) (fun z => depthEvent q k hle p.2 (z q) = true)]
  have hrect := adaptiveLaw_stage_event_mass K.weight K.normalized q (fun _ y => depthEvent q k hle p.2 y)
  change mass (adaptiveLaw K.weight) (fun z => depthEvent q k hle p.2 (z q)) ≤ _
  rw [hrect]
  calc
    ∑ v : EarlierAxes M q.val,
        stageWeight K.weight q.val v * mass (K.weight q v) (depthEvent q k hle p.2)
        ≤ ∑ v : EarlierAxes M q.val,
            stageWeight K.weight q.val v * MixedCapSchedule.depthCap q.val k := by
          apply Finset.sum_le_sum
          intro v _
          exact mul_le_mul_of_nonneg_left
            (K.saturated_depth_cap q (hfive q) v k hle p.2 hkPos)
            (stageWeight_nonneg K.weight K.nonneg q.val v)
    _ = (∑ v : EarlierAxes M q.val, stageWeight K.weight q.val v) *
          MixedCapSchedule.depthCap q.val k := (Finset.sum_mul _ _ _).symm
    _ = MixedCapSchedule.depthCap q.val k := by
          rw [stageWeight_normalized K.weight K.normalized q.val, one_mul]

/-- Union bound for `UnionHit S` over any finite set of prime-power phases `S`. -/
theorem actualKernel_pureUnion_le_sum {M : ℕ} (hM : M ≠ 0)
    (hfive : ∀ q : M.primeFactors, 5 ≤ q.val)
    {P : (q : M.primeFactors) → ScheduledStageData q}
    (K : ActualScheduledKernels P)
    (S : Finset Phase) (hS : ∀ p ∈ S, IsPrimePow p.1 ∧ p.1 ∣ M) :
    eventMass (pull hM (adaptiveLaw K.weight)) (UnionHit S) ≤
      ∑ p ∈ S, MixedCapSchedule.cofactorCap p.1 := by
  classical
  have hw : ∀ x : Fin M, 0 ≤ pull hM (adaptiveLaw K.weight) x :=
    fun x => adaptiveLaw_nonneg K.weight K.nonneg (coords hM x)
  have hunion : eventMass (pull hM (adaptiveLaw K.weight)) (UnionHit S) ≤
      ∑ p ∈ S, eventMass (pull hM (adaptiveLaw K.weight)) (fun x => p.hits x.val) := by
    unfold eventMass UnionHit
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : ∃ p ∈ S, p.hits x.val
    · rcases hx with ⟨p0, hp0, hhit0⟩
      rw [ite_eq_left ⟨p0, hp0, hhit0⟩]
      have hterm : pull hM (adaptiveLaw K.weight) x =
          if p0.hits x.val then pull hM (adaptiveLaw K.weight) x else 0 := by
        simp [hhit0]
      calc
        pull hM (adaptiveLaw K.weight) x
            = if p0.hits x.val then pull hM (adaptiveLaw K.weight) x else 0 := hterm
        _ ≤ ∑ p ∈ S, if p.hits x.val then pull hM (adaptiveLaw K.weight) x else 0 :=
            Finset.single_le_sum
              (f := fun p => if p.hits x.val then pull hM (adaptiveLaw K.weight) x else 0)
              (fun p _ => by split_ifs; exacts [hw x, le_rfl]) hp0
    · rw [ite_eq_right hx]
      exact Finset.sum_nonneg (fun p _ => by split_ifs; exacts [hw x, le_rfl])
  refine hunion.trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨hpp, hdM⟩ := hS p hp
  exact actualKernel_primePow_hit_le hM hfive K p hpp hdM

/-! ## Section 3: Final Unifying General Erdős #7 Theorem (Zero Abstract Parameters!) -/

/-- **FINAL UNIFYING GENERAL ERDŐS #7 REDUCTION THEOREM**:
for ANY finite distinct odd covering system `(m, a, hm, hodd, hinj, covers)` with at most
one repeating mixed cofactor (`hex`), with **ZERO** abstract `K`, `pure`, `bad`, `D`, or
`num` parameters remaining:
`1` is bounded above by the live-fibre mean of:
1. the concrete independent nested rational product expectation of the stage-by-stage
   mixed-keep hinge scores (over `AuxPrefix M (schedDenom M) q.val`), PLUS
2. the concrete `MixedCapSchedule.cofactorCap` sum over `pureDiscarded`, PLUS
3. the exceptional discarded mixed charge `2 / 35`. -/
theorem lcm_mixed_separation_nested_product_bound {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m)
    (covers : ∀ z : ℤ, ∃ j, z ≡ a j [ZMOD (m j : ℤ)]) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    1 ≤ meanOn T (fun t =>
          ∑ q : M.primeFactors,
            expect (auxWeight M (schedDenom M) q.val) (fun y =>
              hinge (MixedCapSchedule.threshold q.val)
                (score (stagePhaseWeight q) (auxEvent M (schedDenom M) (schedNum M) q.val)
                  (stagePhaseList q (mixedKeep rows t.val)) y)) /
            (1 - MixedCapSchedule.threshold q.val)) +
        meanOn T (fun t =>
          ∑ p ∈ pureDiscarded rows t.val (scheduledPure rows t.val),
            MixedCapSchedule.cofactorCap p.1) +
        (2 / 35 : ℚ) := by
  classical
  dsimp only
  intro hex
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  have hQ : Finset.univ.lcm m ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun j _ => hm0 j)
  have hM : ordCompl[3] (Finset.univ.lcm m) ≠ 0 := (Nat.ordCompl_pos 3 hQ).ne'
  obtain ⟨_, _, hdM⟩ := lcm_split_data m a hm0
  let M := ordCompl[3] (Finset.univ.lcm m)
  let h := (Finset.univ.lcm m).factorization 3
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let T := liveFibres rows h
  have hfive : ∀ q : M.primeFactors, 5 ≤ q.val := by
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
  let bad := fun t (q : M.primeFactors) => mixedBad hM (mixedKeep rows t) q
  obtain ⟨K, hload⟩ :=
    lcm_actual_survival_same_law_load_of_pureCap m a hm hodd hinj covers bad hex
  have hmix_bound :
      meanOn T (fun t =>
        eventMass (pull hM (adaptiveLaw (K t).weight)) (UnionHit (mixedKeep rows t.val))) ≤
      meanOn T (fun t =>
        ∑ q : M.primeFactors,
          expect (auxWeight M (schedDenom M) q.val) (fun y =>
            hinge (MixedCapSchedule.threshold q.val)
              (score (stagePhaseWeight q) (auxEvent M (schedDenom M) (schedNum M) q.val)
                (stagePhaseList q (mixedKeep rows t.val)) y)) /
          (1 - MixedCapSchedule.threshold q.val)) := by
    unfold meanOn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro t _
    have hS : ∀ p ∈ mixedKeep rows t.val, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ∣ M := by
      intro p hp
      have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_filter.mp hp).1
      obtain ⟨j, hj1, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
      rw [← he]
      exact ⟨(Nat.ordCompl_pos 3 (hm0 j)).ne', hj1, hdM j⟩
    have hS2 : ∀ p ∈ mixedKeep rows t.val, p.1 ≠ 0 ∧ p.1 ∣ M :=
      fun p hp => ⟨(hS p hp).1, (hS p hp).2.2⟩
    have hst := eventMass_unionHit_le_sum_stages hM (mixedKeep rows t.val) hS
      (K t).weight (K t).nonneg (K t).normalized
    refine hst.trans (Finset.sum_le_sum fun q _ => ?_)
    have hprime : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
    have hbounds := MixedCapSchedule.scheduled_prime_bounds q.val (hfive q) hprime
    have hδpos : 0 < 1 - MixedCapSchedule.threshold q.val := sub_pos.mpr hbounds.2.2.1
    have hterm_le :
        ∑ v : EarlierAxes M q.val,
          stageWeight (K t).weight q.val v *
            mass ((K t).weight q v) (mixedBad hM (mixedKeep rows t.val) q v) ≤
        expect (stageWeight (K t).weight q.val) (fun v =>
          hinge (MixedCapSchedule.threshold q.val)
            (score (stagePhaseWeight q) (earlyEvent hM q)
              (stagePhaseList q (mixedKeep rows t.val)) v)) /
        (1 - MixedCapSchedule.threshold q.val) := by
      have hdiv_eq :
          expect (stageWeight (K t).weight q.val) (fun v =>
            hinge (MixedCapSchedule.threshold q.val)
              (score (stagePhaseWeight q) (earlyEvent hM q)
                (stagePhaseList q (mixedKeep rows t.val)) v)) /
          (1 - MixedCapSchedule.threshold q.val) =
          ∑ v : EarlierAxes M q.val,
            stageWeight (K t).weight q.val v *
              (hinge (MixedCapSchedule.threshold q.val)
                (score (stagePhaseWeight q) (earlyEvent hM q)
                  (stagePhaseList q (mixedKeep rows t.val)) v) /
              (1 - MixedCapSchedule.threshold q.val)) := by
        unfold expect
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [hdiv_eq]
      apply Finset.sum_le_sum
      intro v _
      have hhg := (K t).hinge q v
      dsimp only [actualSurvival, scheduledUniformStage, ScheduledStageData.ofUniform, bad] at hhg
      rw [hhg]
      apply mul_le_mul_of_nonneg_left _ (stageWeight_nonneg (K t).weight (K t).nonneg q.val v)
      apply div_le_div_of_nonneg_right _ hδpos.le
      have hmb := mass_mixedBad_le_score hM (mixedKeep rows t.val) hS2 q (hfive q)
        (scheduledAxisPure (phasesAt rows t.val) q)
        (scheduledAxisPure_survival (phasesAt rows t.val) q) v
      exact max_le_max_left 0 (sub_le_sub_right hmb _)
    refine hterm_le.trans ?_
    apply div_le_div_of_nonneg_right _ hδpos.le
    apply stage_score_hinge_le_nested_product hM (mixedKeep rows t.val) hS2 q
      (K t).weight (K t).nonneg (K t).normalized
      (schedDenom M) (schedDenom_pos M) (schedNum M)
      (MixedCapSchedule.threshold q.val) (stagePhaseWeight q)
    · intro p
      unfold stagePhaseWeight
      have hSp : 0 < MixedCapSchedule.survivor q.val := hbounds.1
      have hqp : (0 : ℚ) < (q.val : ℚ) := by exact_mod_cast hprime.pos
      positivity
    · intro r p _
      exact schedNum_le_schedDenom r (hfive r) p
    · intro r u p hp
      have hpS : p ∈ mixedKeep rows t.val := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
      exact actualKernel_axisEvent_cap hM (K t) r (hfive r) u p (hS2 p hpS).1 (hS2 p hpS).2
  have hpure_bound :
      meanOn T (fun t =>
        eventMass (pull hM (adaptiveLaw (K t).weight))
          (UnionHit (pureDiscarded rows t.val (scheduledPure rows t.val)))) ≤
      meanOn T (fun t =>
        ∑ p ∈ pureDiscarded rows t.val (scheduledPure rows t.val),
          MixedCapSchedule.cofactorCap p.1) := by
    unfold meanOn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro t _
    apply actualKernel_pureUnion_le_sum hM hfive (K t)
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hpAt : p ∈ phasesAt rows t.val := (Finset.mem_sdiff.mp hmem.1).1
    obtain ⟨j, _, _, he⟩ := (mem_phasesAt rows t.val p).mp hpAt
    exact ⟨hmem.2, he ▸ hdM j⟩
  linarith

#print axioms schedDenom_pos
#print axioms schedNum_le_schedDenom
#print axioms schedNum_div_schedDenom_of_pos
#print axioms actualKernel_axisEvent_cap
#print axioms actualKernel_primePow_hit_le
#print axioms actualKernel_pureUnion_le_sum
#print axioms lcm_mixed_separation_nested_product_bound

end CRTFinalReduction
