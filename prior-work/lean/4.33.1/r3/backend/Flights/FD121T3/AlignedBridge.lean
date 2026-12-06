module

public import Flights.FD121T3.M2Proof

/-!
# The finite-level aligned expectation equals the uniform integral

Proves `AlignedFiniteEqUniform` (accepted Stage 1 statement, unchanged) and hence
`M2Statement` from `M2FiniteStatement`.
-/

public section

namespace SchroederCovering

open MeasureTheory Finset

/-- The cell of uniforms whose level in `T` is `s`. -/
def levelCell (T : Finset ℝ) (s : ℝ) : Set unitInterval :=
  {u | (u : ℝ) ≤ s ∧ ∀ t ∈ T, t < s → t < (u : ℝ)}

lemma levelCell_exists (T : Finset ℝ) (h1 : (1 : ℝ) ∈ T) (u : unitInterval) :
    ∃ s ∈ T, u ∈ levelCell T s := by
  classical
  have hne : (T.filter (fun t => (u : ℝ) ≤ t)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨h1, u.2.2⟩⟩
  set s := (T.filter (fun t => (u : ℝ) ≤ t)).min' hne
  have hs := Finset.min'_mem _ hne
  refine ⟨s, (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2, fun t ht hts => ?_⟩
  by_contra hcon
  have : s ≤ t := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, not_lt.1 hcon⟩)
  linarith

lemma levelCell_unique (T : Finset ℝ) {u : unitInterval} {s s' : ℝ} (hs : s ∈ T) (hs' : s' ∈ T)
    (hu : u ∈ levelCell T s) (hu' : u ∈ levelCell T s') : s = s' := by
  rcases lt_trichotomy s s' with h | h | h
  · have := hu'.2 s hs h; linarith [hu.1]
  · exact h
  · have := hu.2 s' hs' h; linarith [hu'.1]

lemma levelCell_le_iff (T : Finset ℝ) {u : unitInterval} {s t : ℝ}
    (hu : u ∈ levelCell T s) (ht : t ∈ T) : (u : ℝ) ≤ t ↔ s ≤ t := by
  constructor
  · intro hut
    by_contra hst
    have := hu.2 t ht (lt_of_not_ge hst)
    linarith
  · intro hst; exact hu.1.trans hst

lemma levelCell_measurable (T : Finset ℝ) (s : ℝ) : MeasurableSet (levelCell T s) := by
  have : levelCell T s = {u : unitInterval | (u : ℝ) ≤ s} ∩
      ⋂ t ∈ T, {u : unitInterval | t < s → t < (u : ℝ)} := by
    ext u; simp [levelCell]
  rw [this]
  refine (measurableSet_le measurable_subtype_coe measurable_const).inter ?_
  refine Finset.measurableSet_biInter _ (fun t _ => ?_)
  by_cases hts : t < s
  · simp only [hts, true_imp_iff]
    exact measurableSet_lt measurable_const measurable_subtype_coe
  · simp [hts]

lemma volume_le_real (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume {u : unitInterval | (u : ℝ) ≤ t} = ENNReal.ofReal t := by
  have : {u : unitInterval | (u : ℝ) ≤ t} = Set.Iic (⟨t, ht0, ht1⟩ : unitInterval) := by
    ext u; simp [Set.mem_Iic, ← Subtype.coe_le_coe]
  rw [this, unitInterval.volume_Iic]

lemma levelCell_volume (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1) (s : ℝ) (hs : s ∈ T) :
    volume.real (levelCell T s) = levelMass T s := by
  classical
  have hs01 := hT s hs
  by_cases hE : T.filter (· < s) = ∅
  · have hcell : levelCell T s = {u : unitInterval | (u : ℝ) ≤ s} := by
      ext u
      simp only [levelCell, Set.mem_setOf_eq, and_iff_left_iff_imp]
      intro _ t ht hts
      have : t ∈ T.filter (· < s) := Finset.mem_filter.2 ⟨ht, hts⟩
      simp [hE] at this
    rw [measureReal_def, hcell, volume_le_real s hs01.1 hs01.2, ENNReal.toReal_ofReal hs01.1]
    simp [levelMass, hE]
  · have hne : (T.filter (· < s)).Nonempty := Finset.nonempty_iff_ne_empty.2 hE
    set p := (T.filter (· < s)).max' hne with hp
    have hpmem : p ∈ T.filter (· < s) := Finset.max'_mem _ _
    have hpT : p ∈ T := (Finset.mem_filter.1 hpmem).1
    have hps : p < s := (Finset.mem_filter.1 hpmem).2
    have hp01 := hT p hpT
    have hcell : levelCell T s =
        {u : unitInterval | (u : ℝ) ≤ s} \ {u : unitInterval | (u : ℝ) ≤ p} := by
      ext u
      simp only [levelCell, Set.mem_setOf_eq, Set.mem_diff, not_le]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 p hpT hps⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun t ht hts => ?_⟩
        have : t ≤ p := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ht, hts⟩)
        linarith
    have hsub : {u : unitInterval | (u : ℝ) ≤ p} ⊆ {u : unitInterval | (u : ℝ) ≤ s} :=
      fun u hu => le_trans hu hps.le
    have hlm : levelMass T s = s - p := by
      unfold levelMass
      rw [Finset.max'_insert 0 _ hne, ← hp, max_eq_right hp01.1]
    rw [measureReal_def, hcell,
      measure_diff hsub (measurableSet_le measurable_subtype_coe measurable_const).nullMeasurableSet
        (by rw [volume_le_real p hp01.1 hp01.2]; exact ENNReal.ofReal_ne_top),
      volume_le_real s hs01.1 hs01.2, volume_le_real p hp01.1 hp01.2,
      ← ENNReal.ofReal_sub _ hp01.1, ENNReal.toReal_ofReal (by linarith), hlm]

/-- **Bridge: PROVED.** Exactly the accepted Stage 1 statement `AlignedFiniteEqUniform`:
for caps in `[0,1]`, the finite-level formula equals the integral against the product of
Lebesgue (uniform) measures on `[0,1]^n`. -/
theorem alignedFiniteEqUniform_holds : AlignedFiniteEqUniform := by
  intro n L _ h w r hr
  classical
  have hT : ∀ i, ∀ t ∈ levelSet r i, 0 ≤ t ∧ t ≤ 1 := fun i => levelSet_bounds r hr i
  have h1 : ∀ i, (1 : ℝ) ∈ levelSet r i := fun i => by
    unfold levelSet; exact Finset.mem_insert_self _ _
  let box : (∀ i, (levelSet r i : Set ℝ)) → Set (Fin n → unitInterval) :=
    fun v => Set.univ.pi (fun i => levelCell (levelSet r i) (v i))
  let G : (∀ i, (levelSet r i : Set ℝ)) → ℝ :=
    fun v => h (∑ c, w c * if ∀ i, ((v i : ℝ)) ≤ r c i then 1 else 0)
  have hbox_meas : ∀ v, MeasurableSet (box v) :=
    fun v => MeasurableSet.univ_pi (fun i => levelCell_measurable _ _)
  have hpt : ∀ u, h (alignedLoad w r u) = ∑ v, (box v).indicator (fun _ => G v) u := by
    intro u
    choose s hsT hsu using fun i => levelCell_exists (levelSet r i) (h1 i) (u i)
    let vstar : ∀ i, (levelSet r i : Set ℝ) := fun i => ⟨s i, hsT i⟩
    rw [Finset.sum_eq_single vstar]
    · rw [Set.indicator_of_mem (show u ∈ box vstar from fun i _ => hsu i)]
      simp only [G, alignedLoad]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => ?_)
      congr 1
      apply if_congr _ rfl rfl
      exact forall_congr' (fun i => levelCell_le_iff _ (hsu i) (cap_mem_levelSet r c i))
    · intro v _ hv
      rw [Set.indicator_of_notMem]
      intro hu
      apply hv
      funext i
      apply Subtype.ext
      exact levelCell_unique _ (v i).2 (hsT i) (hu i (Set.mem_univ _)) (hsu i)
    · intro hh; exact absurd (Finset.mem_univ _) hh
  symm
  unfold alignedExpectation alignedExpectationFinite
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun v _ => (integrable_const (G v)).indicator (hbox_meas v))]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [integral_indicator_const _ (hbox_meas v), smul_eq_mul, measureReal_def, volume_pi,
    Measure.pi_pi, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← measureReal_def, levelCell_volume _ (hT i) _ (v i).2]

/-- **M2 (uniform-integral form): PROVED**, by combining `m2FiniteStatement_holds` with the
bridge `alignedFiniteEqUniform_holds`. Exactly the accepted Stage 1 statement `M2Statement`. -/
theorem m2Statement_holds : M2Statement := by
  intro n X _ _ L _ μ A r w h hμ hr hcap hw hnn hmono hconv
  rw [← alignedFiniteEqUniform_holds n L h w r hr]
  exact m2FiniteStatement_holds n X L μ A r w h hμ hr hcap hw hnn hmono hconv

end SchroederCovering
