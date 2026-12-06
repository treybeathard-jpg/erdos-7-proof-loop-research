module

public import Flights.FD121T3.M3Count
public import Flights.FD121T3.AlignedBridge

/-!
# M3: auxiliary heights, the uniform-to-height formula, and marginalisation
-/

@[expose] public section

namespace SchroederCovering

namespace M3

open Finset MeasureTheory

/-! ## Survival and truncated masses (Stage 1 helper, for `C ≥ 1`) -/

lemma heightSurvival_zero {C : ℝ} (hC : 1 ≤ C) (p : ℕ) : heightSurvival C p 0 = 1 := by
  unfold heightSurvival; simp [hC]

lemma heightSurvival_nonneg {C : ℝ} (hC : 0 ≤ C) (p a : ℕ) : 0 ≤ heightSurvival C p a := by
  unfold heightSurvival; exact le_min zero_le_one (by positivity)

lemma heightSurvival_le_one (C : ℝ) (p a : ℕ) : heightSurvival C p a ≤ 1 := by
  unfold heightSurvival; exact min_le_left _ _

lemma heightSurvival_antitone {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hp : 1 ≤ p) {a b : ℕ}
    (hab : a ≤ b) : heightSurvival C p b ≤ heightSurvival C p a := by
  unfold heightSurvival
  apply min_le_min_left
  apply div_le_div_of_nonneg_left hC (by positivity)
  exact pow_le_pow_right₀ (by exact_mod_cast hp) hab

lemma truncHeightMass_nonneg {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hp : 1 ≤ p) (H a : ℕ) :
    0 ≤ truncHeightMass C p H a := by
  unfold truncHeightMass
  split_ifs
  · linarith [heightSurvival_antitone hC hp (Nat.le_succ a)]
  · exact heightSurvival_nonneg hC p H
  · exact le_rfl

lemma truncHeightMass_sum_range {C : ℝ} (hC : 1 ≤ C) (p H : ℕ) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a = 1 := by
  have key : ∀ m, m ≤ H → ∑ a ∈ range m, truncHeightMass C p H a =
      heightSurvival C p 0 - heightSurvival C p m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ, ih (by omega)]
      unfold truncHeightMass
      rw [if_pos (by omega)]
      ring
  rw [sum_range_succ, key H le_rfl, heightSurvival_zero hC]
  unfold truncHeightMass
  simp

lemma truncHeightMass_sum_fin {C : ℝ} (hC : 1 ≤ C) (p H : ℕ) :
    ∑ a : Fin (H + 1), truncHeightMass C p H a = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => truncHeightMass C p H a)]
  exact truncHeightMass_sum_range hC p H

/-! ## The height of a uniform -/

open Classical in
/-- `K(u) = max {a ≤ H : u ≤ min(1, C p^{-a})}`. -/
noncomputable def heightOf (C : ℝ) (p H : ℕ) (u : ℝ) : ℕ :=
  Nat.findGreatest (fun a => u ≤ heightSurvival C p a) H

lemma heightOf_le (C : ℝ) (p H : ℕ) (u : ℝ) : heightOf C p H u ≤ H := by
  classical
  unfold heightOf; exact Nat.findGreatest_le H

lemma le_heightOf_iff {C : ℝ} (hC : 1 ≤ C) {p : ℕ} (hp : 1 ≤ p) {H : ℕ} {u : ℝ} (hu : u ≤ 1)
    {v : ℕ} (hv : v ≤ H) : u ≤ heightSurvival C p v ↔ v ≤ heightOf C p H u := by
  classical
  unfold heightOf
  constructor
  · intro h; exact Nat.le_findGreatest hv h
  · intro h
    have h0 : u ≤ heightSurvival C p 0 := by rw [heightSurvival_zero hC]; exact hu
    have := Nat.findGreatest_spec (P := fun a => u ≤ heightSurvival C p a) (Nat.zero_le H) h0
    exact this.trans (heightSurvival_antitone (by linarith) hp h)

/-- The height as an element of `Fin (H+1)`. -/
noncomputable def heightFin (C : ℝ) (p H : ℕ) (u : unitInterval) : Fin (H + 1) :=
  ⟨heightOf C p H u, Nat.lt_succ_of_le (heightOf_le C p H u)⟩

lemma heightFin_preimage (C : ℝ) (hC : 1 ≤ C) (p : ℕ) (hp : 1 ≤ p) (H : ℕ) (a : Fin (H + 1)) :
    heightFin C p H ⁻¹' {a} =
      if (a : ℕ) < H then
        {u : unitInterval | (u : ℝ) ≤ heightSurvival C p a} \
          {u : unitInterval | (u : ℝ) ≤ heightSurvival C p (a + 1)}
      else {u : unitInterval | (u : ℝ) ≤ heightSurvival C p a} := by
  ext u
  have hu := u.2.2
  have ha := a.2
  simp only [Set.mem_preimage, Set.mem_singleton_iff, heightFin, Fin.ext_iff]
  split_ifs with h
  · simp only [Set.mem_diff, Set.mem_setOf_eq]
    rw [le_heightOf_iff hC hp (H := H) hu (v := (a : ℕ)) (by omega),
      le_heightOf_iff hC hp (H := H) hu (v := (a : ℕ) + 1) (by omega)]
    omega
  · simp only [Set.mem_setOf_eq]
    rw [le_heightOf_iff hC hp (H := H) hu (v := (a : ℕ)) (by omega)]
    have := heightOf_le C p H u
    omega

lemma heightFin_measurable (C : ℝ) (hC : 1 ≤ C) (p : ℕ) (hp : 1 ≤ p) (H : ℕ) (a : Fin (H + 1)) :
    MeasurableSet (heightFin C p H ⁻¹' {a}) := by
  rw [heightFin_preimage C hC p hp H a]
  split_ifs
  · exact (measurableSet_le measurable_subtype_coe measurable_const).diff
      (measurableSet_le measurable_subtype_coe measurable_const)
  · exact measurableSet_le measurable_subtype_coe measurable_const

lemma heightFin_volume (C : ℝ) (hC : 1 ≤ C) (p : ℕ) (hp : 1 ≤ p) (H : ℕ) (a : Fin (H + 1)) :
    volume.real (heightFin C p H ⁻¹' {a}) = truncHeightMass C p H a := by
  have hC0 : 0 ≤ C := by linarith
  rw [heightFin_preimage C hC p hp H a]
  have b0 := heightSurvival_nonneg hC0 p a
  have b1 := heightSurvival_le_one C p a
  unfold truncHeightMass
  split_ifs with h
  · have c0 := heightSurvival_nonneg hC0 p (a + 1)
    have c1 := heightSurvival_le_one C p (a + 1)
    have hmono := heightSurvival_antitone hC0 hp (Nat.le_succ a)
    have hsub : {u : unitInterval | (u : ℝ) ≤ heightSurvival C p (a + 1)} ⊆
        {u : unitInterval | (u : ℝ) ≤ heightSurvival C p a} := fun u hu => le_trans hu hmono
    rw [measureReal_def,
      measure_diff hsub (measurableSet_le measurable_subtype_coe measurable_const).nullMeasurableSet
        (by rw [volume_le_real _ c0 c1]; exact ENNReal.ofReal_ne_top),
      volume_le_real _ b0 b1, volume_le_real _ c0 c1,
      ← ENNReal.ofReal_sub _ c0, ENNReal.toReal_ofReal (by linarith)]
  · rw [measureReal_def, volume_le_real _ b0 b1, ENNReal.toReal_ofReal b0]
    rename_i h'
    rw [h']
  · exfalso; have := a.2; omega

/-! ## Integrating a function of discretised uniforms -/

/-- `∫ Φ(κ(u)) du = ∑_a (∏_k vol(κ_k = a_k)) Φ(a)` for independent uniforms. -/
theorem integral_discrete {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (κ : Fin n → unitInterval → V) (hκ : ∀ k v, MeasurableSet (κ k ⁻¹' {v}))
    (Φ : (Fin n → V) → ℝ) :
    ∫ u : Fin n → unitInterval, Φ (fun k => κ k (u k)) =
      ∑ a : Fin n → V, (∏ k, volume.real (κ k ⁻¹' {a k})) * Φ a := by
  classical
  let box : (Fin n → V) → Set (Fin n → unitInterval) :=
    fun a => Set.univ.pi (fun k => κ k ⁻¹' {a k})
  have hbox : ∀ a, MeasurableSet (box a) := fun a => MeasurableSet.univ_pi (fun k => hκ k (a k))
  have hpt : ∀ u, Φ (fun k => κ k (u k)) = ∑ a, (box a).indicator (fun _ => Φ a) u := by
    intro u
    rw [Finset.sum_eq_single (fun k => κ k (u k))]
    · rw [Set.indicator_of_mem (show u ∈ box _ from fun k _ => rfl)]
    · intro a _ ha
      rw [Set.indicator_of_notMem]
      intro hu
      apply ha
      funext k
      exact (hu k (Set.mem_univ k)).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun a _ => (integrable_const (Φ a)).indicator (hbox a))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_indicator_const _ (hbox a), smul_eq_mul, measureReal_def, volume_pi,
    Measure.pi_pi, ENNReal.toReal_prod]
  congr 1

/-! ## Marginalisation over coordinates not read by the test function -/

lemma fiber_sum {ι κ V : Type*} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq ι]
    [DecidableEq V] (e : κ → ι) (he : Function.Injective e) (m : ι → V → ℝ)
    (hm : ∀ i, ∑ v, m i v = 1) (b : κ → V) :
    ∑ K : ι → V, (if K ∘ e = b then ∏ i, m i (K i) else 0) = ∏ k, m (e k) (b k) := by
  classical
  let t : ∀ i : ι, Finset V := fun i =>
    if h : ∃ k, e k = i then {b h.choose} else univ
  have hmem : ∀ K : ι → V, K ∘ e = b ↔ K ∈ Fintype.piFinset t := by
    intro K
    rw [Fintype.mem_piFinset]
    constructor
    · intro hK i
      simp only [t]
      split_ifs with h
      · rw [mem_singleton]
        have h2 := congrFun hK h.choose
        simp only [Function.comp_apply] at h2
        rwa [h.choose_spec] at h2
      · exact mem_univ _
    · intro hK
      funext k
      have := hK (e k)
      simp only [t, dif_pos (⟨k, rfl⟩ : ∃ k', e k' = e k)] at this
      rw [mem_singleton] at this
      have hk : (⟨k, rfl⟩ : ∃ k', e k' = e k).choose = k :=
        he (Exists.choose_spec (⟨k, rfl⟩ : ∃ k', e k' = e k))
      simp only [Function.comp_apply, this, hk]
  simp_rw [hmem]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, univ_inter, ← Finset.prod_univ_sum]
  have hsum : ∀ i, ∑ v ∈ t i, m i v =
      if h : ∃ k, e k = i then m i (b h.choose) else 1 := by
    intro i
    simp only [t]
    split_ifs with h
    · rw [sum_singleton]
    · exact hm i
  simp_rw [hsum]
  rw [← Finset.prod_subset (subset_univ (univ.image e))]
  · rw [prod_image (fun x _ y _ h => he h)]
    refine prod_congr rfl (fun k _ => ?_)
    have hk : (⟨k, rfl⟩ : ∃ k', e k' = e k).choose = k :=
        he (Exists.choose_spec (⟨k, rfl⟩ : ∃ k', e k' = e k))
    rw [dif_pos ⟨k, rfl⟩, hk]
  · intro i _ hi
    rw [dif_neg]
    rintro ⟨k, rfl⟩
    exact hi (mem_image_of_mem e (mem_univ k))

/-- **Marginalisation.** Coordinates outside the image of `e` integrate out. -/
theorem sum_prod_marg {ι κ V : Type*} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq ι]
    [DecidableEq κ] [DecidableEq V] (e : κ → ι) (he : Function.Injective e) (m : ι → V → ℝ)
    (hm : ∀ i, ∑ v, m i v = 1) (g : (κ → V) → ℝ) :
    ∑ K : ι → V, (∏ i, m i (K i)) * g (K ∘ e) = ∑ b : κ → V, (∏ k, m (e k) (b k)) * g b := by
  classical
  have : ∀ K : ι → V, (∏ i, m i (K i)) * g (K ∘ e) =
      ∑ b : κ → V, (if K ∘ e = b then ∏ i, m i (K i) else 0) * g b := by
    intro K
    rw [Finset.sum_eq_single (K ∘ e)]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [this]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [← Finset.sum_mul, fiber_sum e he m hm b]

end M3

end SchroederCovering
