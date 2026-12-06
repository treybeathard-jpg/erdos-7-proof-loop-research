import TernaryRetention

open scoped BigOperators

namespace CoverCRTProjection

def MixedCofactor (d : ℕ) : Prop :=
  d.primeFactors.Nontrivial

def RepeatsAt {ι : Type*} (rows : ι → Row) (d t : ℕ) : Prop :=
  ∃ j l, (rows j).cofactor = d ∧ (rows l).cofactor = d ∧
    (rows j).level ≠ (rows l).level ∧ (rows j).active t ∧ (rows l).active t ∧
    ¬ ((rows j).residue ≡ (rows l).residue [ZMOD (d : ℤ)])

def RepeatsMixed {ι : Type*} (rows : ι → Row) (h d : ℕ) : Prop :=
  MixedCofactor d ∧ ∃ t ∈ liveFibres rows h, RepeatsAt rows d t.val

theorem mem_cofactorPhases {ι : Type*} [Fintype ι] (rows : ι → Row)
    (d t : ℕ) (p : Phase) :
    p ∈ cofactorPhases rows d t ↔ p ∈ phasesAt rows t ∧ p.1 = d := by
  classical
  simp [cofactorPhases]

theorem repeatsAt_iff_two_phases {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (d t : ℕ) (hd : d ≠ 1) :
    RepeatsAt rows d t ↔ 1 < (cofactorPhases rows d t).card := by
  classical
  constructor
  · rintro ⟨j, l, hj, hl, _, hja, hla, hres⟩
    have hmem (k : ι) (hk : (rows k).cofactor = d) (ha : (rows k).active t) :
        (rows k).phase ∈ cofactorPhases rows d t :=
      (mem_cofactorPhases _ _ _ _).mpr
        ⟨(mem_phasesAt _ _ _).mpr ⟨k, fun he => hd (hk.symm.trans he), ha, rfl⟩, hk⟩
    by_contra hn
    have hlcard : (cofactorPhases rows d t).card ≤ 1 := by omega
    have hphas := Finset.card_le_one_iff.mp hlcard (hmem j hj hja) (hmem l hl hla)
    apply hres
    have he := congrArg Prod.snd hphas
    change (rows j).residue % ((rows j).cofactor : ℤ) =
      (rows l).residue % ((rows l).cofactor : ℤ) at he
    simpa [Int.ModEq, hj, hl] using he
  · intro htwo
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card_iff_nontrivial.mp htwo
    obtain ⟨hpa, hpd⟩ := (mem_cofactorPhases rows d t p).mp hp
    obtain ⟨hqa, hqd⟩ := (mem_cofactorPhases rows d t q).mp hq
    obtain ⟨j, _, hja, hjp⟩ := (mem_phasesAt rows t p).mp hpa
    obtain ⟨l, _, hla, hlq⟩ := (mem_phasesAt rows t q).mp hqa
    subst p
    subst q
    have hj : (rows j).cofactor = d := hpd
    have hl : (rows l).cofactor = d := hqd
    refine ⟨j, l, hj, hl, ?_, hja, hla, ?_⟩
    · intro he
      have jeq := level_injective_on_cofactor rows hmod hj hl he
      subst l
      exact hne rfl
    · intro he
      apply hne
      apply Prod.ext
      · exact hj.trans hl.symm
      · change (rows j).residue % ((rows j).cofactor : ℤ) =
          (rows l).residue % ((rows l).cofactor : ℤ)
        rw [hj, hl]
        exact he

noncomputable def pickOne {α : Type*} (s : Finset α) : Finset α := by
  classical
  exact if hs : s.Nonempty then {Classical.choose hs} else ∅

theorem pickOne_subset {α : Type*} (s : Finset α) : pickOne s ⊆ s := by
  classical
  unfold pickOne
  split
  · rename_i hs
    simpa using Classical.choose_spec hs
  · exact Finset.empty_subset _

theorem pickOne_card {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (pickOne s).card = 1 := by
  classical
  simp [pickOne, hs]

theorem pickOne_erase_card {α : Type*} [DecidableEq α] (s : Finset α) :
    (s \ pickOne s).card = s.card - 1 := by
  by_cases hs : s.Nonempty
  · rw [Finset.card_sdiff_of_subset (pickOne_subset s), pickOne_card s hs]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

noncomputable def mixedKeep {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) :
    Finset Phase := by
  classical
  exact (phasesAt rows t).filter fun p =>
    MixedCofactor p.1 ∧ p ∈ pickOne (cofactorPhases rows p.1 t)

noncomputable def mixedDiscarded {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) :
    Finset Phase := by
  classical
  exact (phasesAt rows t).filter fun p =>
    MixedCofactor p.1 ∧ p ∉ pickOne (cofactorPhases rows p.1 t)

theorem mixedKeep_inter_cofactorPhases {ι : Type*} [Fintype ι] (rows : ι → Row)
    (d t : ℕ) (hd : MixedCofactor d) :
    mixedKeep rows t ∩ cofactorPhases rows d t = pickOne (cofactorPhases rows d t) := by
  classical
  ext p
  constructor
  · intro hp
    have hk := Finset.mem_inter.mp hp
    have he := ((mem_cofactorPhases _ _ _ _).mp hk.2).2
    have h : p ∈ pickOne (cofactorPhases rows p.1 t) :=
      (Finset.mem_filter.mp hk.1).2.2
    rwa [he] at h
  · intro hp
    have hc := pickOne_subset _ hp
    obtain ⟨ha, hpd⟩ := (mem_cofactorPhases _ _ _ _).mp hc
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ha, ?_⟩, hc⟩
    rw [hpd]
    exact ⟨hd, hp⟩

theorem mixedDiscarded_repeats {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    {h : ℕ} (t : Fin (3 ^ h)) (ht : t ∈ liveFibres rows h)
    (p : Phase) (hp : p ∈ mixedDiscarded rows t.val) :
    RepeatsMixed rows h p.1 := by
  classical
  obtain ⟨ha, hm, hn⟩ := Finset.mem_filter.mp hp
  have hs := (mem_cofactorPhases _ _ _ _).mpr ⟨ha, rfl⟩
  have hd : p.1 ≠ 1 := by
    intro hah
    simp [MixedCofactor, hah] at hm
  refine ⟨hm, t, ht, (repeatsAt_iff_two_phases rows hmod _ _ hd).mpr ?_⟩
  have hnot' : p ∈ cofactorPhases rows p.1 t.val \ pickOne (cofactorPhases rows p.1 t.val) :=
    Finset.mem_sdiff.mpr ⟨hs, hn⟩
  have hpos := Finset.card_pos.mpr ⟨p, hnot'⟩
  rw [pickOne_erase_card] at hpos
  omega

theorem mixedDiscarded_le_exception_count {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    {h : ℕ} (t : Fin (3 ^ h)) (ht : t ∈ liveFibres rows h) (exception : Option ℕ)
    (hex : ∀ d, RepeatsMixed rows h d → exception = some d) :
    (mixedDiscarded rows t.val).card ≤
      match exception with
      | none => 0
      | some d => (cofactorPhases rows d t.val).card - 1 := by
  classical
  cases exception with
  | none =>
    have heq : mixedDiscarded rows t.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have he := hex p.1 (mixedDiscarded_repeats rows hmod t ht p hp)
      cases he
    simp [heq]
  | some d =>
    have hsub : mixedDiscarded rows t.val ⊆
        cofactorPhases rows d t.val \ pickOne (cofactorPhases rows d t.val) := by
      intro p hp
      have heq := Option.some.inj (hex p.1 (mixedDiscarded_repeats rows hmod t ht p hp))
      obtain ⟨ha, _, hn⟩ := Finset.mem_filter.mp hp
      rw [heq]
      exact Finset.mem_sdiff.mpr ⟨(mem_cofactorPhases _ _ _ _).mpr ⟨ha, rfl⟩, hn⟩
    simpa only [pickOne_erase_card] using Finset.card_le_card hsub

theorem mixedDiscarded_mean_count_le_one {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card)
    (exception : Option ℕ) (hex : ∀ d, RepeatsMixed rows h d → exception = some d) :
    meanOn (liveFibres rows h) (fun t => ((mixedDiscarded rows t.val).card : ℚ)) ≤ 1 := by
  classical
  cases exception with
  | none =>
    unfold meanOn
    have hsum : (∑ t ∈ liveFibres rows h, ((mixedDiscarded rows t.val).card : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hn := mixedDiscarded_le_exception_count rows hmod t ht none hex
      exact_mod_cast (show (mixedDiscarded rows t.val).card = 0 by simpa using hn)
    rw [hsum, zero_div]
    exact zero_le_one
  | some d =>
    have hb := live_cofactor_excess_mean_le rows hmod h d 1 hdepth hlower
    have hm : meanOn (liveFibres rows h) (fun t => ((mixedDiscarded rows t.val).card : ℚ)) ≤
        meanOn (liveFibres rows h) (fun t => ((cofactorPhases rows d t.val).card - 1 : ℕ)) := by
      unfold meanOn
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum _) (by positivity)
      intro t ht
      exact_mod_cast mixedDiscarded_le_exception_count rows hmod t ht (some d) hex
    exact hm.trans (by norm_num at hb; exact hb)

theorem mixedCofactor_of_phase_iff {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hpos : ∀ j, 0 < (rows j).cofactor)
    (t : ℕ) (p : Phase) (hp : p ∈ phasesAt rows t) :
    MixedCofactor p.1 ↔ ¬ IsPrimePow p.1 := by
  obtain ⟨j, hj, _, he⟩ := (mem_phasesAt rows t p).mp hp
  subst p
  have h2 : 2 ≤ (rows j).cofactor := by have := hpos j; omega
  exact (Nat.not_isPrimePow_iff_nontrivial_of_two_le h2).symm

/-- With arbitrary retained pure phases, the mixed portion of the
discarded physical phases is exactly the complement of the chosen mixed phases. -/
theorem mixedDiscarded_eq_actual_filter {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hpos : ∀ j, 0 < (rows j).cofactor) (t : ℕ) (pure : Finset Phase)
    (hpure : ∀ p ∈ pure, IsPrimePow p.1) :
    mixedDiscarded rows t =
      (phasesAt rows t \ (mixedKeep rows t ∪ pure)).filter (fun p => ¬ IsPrimePow p.1) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨ha, hm, hn⟩ := Finset.mem_filter.mp hp
    have hm' := (mixedCofactor_of_phase_iff rows hpos t p ha).mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, ?_⟩, hm'⟩
    intro hb
    rcases Finset.mem_union.mp hb with hk | hp'
    · exact hn (Finset.mem_filter.mp hk).2.2
    · exact hm' (hpure _ hp')
  · intro hp
    obtain ⟨hd, hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hd
    have hm' := (mixedCofactor_of_phase_iff rows hpos t p ha).mpr hm
    refine Finset.mem_filter.mpr ⟨ha, hm', ?_⟩
    intro hk
    exact hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, hm', hk⟩)))

/-- For a nonnegative exterior law use the union of the physical phase
cylinders, so overlaps can only reduce this upper bound. -/
theorem eventMass_phase_union_le_sum {M : ℕ} (w : Fin M → ℚ) (hw : ∀ x, 0 ≤ w x)
    (phases : Finset Phase) :
    eventMass w (UnionHit phases) ≤ ∑ p ∈ phases, eventMass w (fun x => p.hits x.val) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hnonneg (p : Phase) : 0 ≤ (if p.hits x.val then w x else 0) := by
    by_cases hp : p.hits x.val <;> simp [hp, hw x]
  by_cases hx : UnionHit phases x
  · rw [ite_eq_left hx]
    obtain ⟨p, hp, hp'⟩ := hx
    have hbound : (if p.hits x.val then w x else 0) ≤
        ∑ q ∈ phases, if q.hits x.val then w x else 0 :=
      Finset.single_le_sum (fun q _ => hnonneg q) hp
    simpa only [ite_eq_left hp'] using hbound
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg fun q _ => hnonneg q

theorem exists_exception_of_atMostOne {ι : Type*} (rows : ι → Row) (h : ℕ)
    (hunique : ∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) :
    ∃ exception : Option ℕ, ∀ d, RepeatsMixed rows h d → exception = some d := by
  classical
  by_cases hex : ∃ d, RepeatsMixed rows h d
  · obtain ⟨d, hd⟩ := hex
    exact ⟨some d, fun e he => congrArg some (hunique d e hd he)⟩
  · exact ⟨none, fun d hd => (hex ⟨d, hd⟩).elim⟩

/-- A supplied common mass cap c for each discarded mixed phase gives the
same cap on the averaged mixed discarded union. -/
theorem mixedDiscarded_mean_charge_le {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card)
    {M : ℕ} (w : Fin (3 ^ h) → Fin M → ℚ) (hw : ∀ t x, 0 ≤ w t x)
    (c : ℚ) (hc : 0 ≤ c)
    (hex : ∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e)
    (hcap : ∀ t ∈ liveFibres rows h, ∀ p ∈ mixedDiscarded rows t.val,
      eventMass (w t) (fun x => p.hits x.val) ≤ c) :
    meanOn (liveFibres rows h) (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤ c := by
  classical
  obtain ⟨exception, he⟩ := exists_exception_of_atMostOne rows h hex
  have hmean := mixedDiscarded_mean_count_le_one rows hmod h hdepth hlower exception he
  have hpt (t) (ht : t ∈ liveFibres rows h) :
      eventMass (w t) (UnionHit (mixedDiscarded rows t.val)) ≤
        c * ((mixedDiscarded rows t.val).card : ℚ) := by
    calc
      _ ≤ ∑ p ∈ mixedDiscarded rows t.val, eventMass (w t) (fun x => p.hits x.val) :=
        eventMass_phase_union_le_sum _ (hw t) _
      _ ≤ ∑ _ ∈ mixedDiscarded rows t.val, c := Finset.sum_le_sum (hcap t ht)
      _ = _ := by simp [mul_comm]
  let T := liveFibres rows h
  calc
    _ ≤ meanOn T (fun t => c * ((mixedDiscarded rows t.val).card : ℚ)) := by
      unfold meanOn
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
    _ = c * meanOn T (fun t => ((mixedDiscarded rows t.val).card : ℚ)) := by
      unfold meanOn
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ c := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmean hc

/-- The same conditional charge bound directly on the original numerical moduli. -/
theorem lcm_mixedDiscarded_mean_charge_le {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, 1 < m j) (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (w : Fin (3 ^ h) → Fin M → ℚ), (∀ t x, 0 ≤ w t x) →
    ∀ (c : ℚ), 0 ≤ c →
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    (∀ t ∈ liveFibres rows h, ∀ p ∈ mixedDiscarded rows t.val,
      eventMass (w t) (fun x => p.hits x.val) ≤ c) →
    meanOn (liveFibres rows h) (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤ c := by
  dsimp only
  intro w hw c hc hex hcap
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  obtain ⟨_, hdepth, _⟩ := lcm_split_data m a hm0
  have hmod : Function.Injective fun j => 3 ^ (m j).factorization 3 * ordCompl[3] (m j) := by
    intro j l hjl
    change 3 ^ (m j).factorization 3 * ordCompl[3] (m j) =
      3 ^ (m l).factorization 3 * ordCompl[3] (m l) at hjl
    rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self] at hjl
    exact hinj hjl
  exact mixedDiscarded_mean_charge_le (fun j => Row.ofCongruence (m j) (a j))
    hmod _ hdepth (lcm_liveFibres_card_lower m a hm hinj) w hw c hc hex hcap

#print axioms repeatsAt_iff_two_phases
#print axioms mixedKeep_inter_cofactorPhases
#print axioms mixedDiscarded_repeats
#print axioms mixedDiscarded_mean_count_le_one
#print axioms mixedDiscarded_eq_actual_filter
#print axioms lcm_mixedDiscarded_mean_charge_le

end CoverCRTProjection

