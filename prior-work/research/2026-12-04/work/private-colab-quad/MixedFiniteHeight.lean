import MixedWeightedException

open scoped BigOperators

namespace CoverCRTProjection

private theorem twice_geom_add_one (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (3 : ℕ)^i) + 1 = 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- The exact finite geometric tail, normalized by the minimum number of
live ternary fibres. The truncated natural exponent handles empty tails. -/
theorem live_cofactor_tail_mean_le_finite {ι : Type*} [Fintype ι]
    (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h d k : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card) :
    meanOn (liveFibres rows h) (fun t => ((cofactorActiveTail rows d k t.val).card : ℚ)) ≤
      ((3 : ℚ)^(h + 1 - k) - 1) / ((3 : ℚ)^h + 1) := by
  classical
  let T := liveFibres rows h
  let H := cofactorTailRows rows d k
  let exponent := fun j => h - (rows j).level
  let total := ∑ t ∈ T, (cofactorActiveTail rows d k t.val).card
  let geom := ∑ i ∈ Finset.range (h + 1 - k), (3 : ℕ)^i
  have hswap : total = ∑ j ∈ H, (T.filter fun t => (rows j).active t.val).card := by
    simp only [total, cofactorActiveTail, ← show H = cofactorTailRows rows d k from rfl,
      Finset.card_filter]
    rw [Finset.sum_comm]
  have hexponent : H.image exponent ⊆ Finset.range (h + 1 - k) := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hk := ((mem_cofactorTailRows rows d k j).mp hj).2
    have hjh := hdepth j
    exact Finset.mem_range.mpr (by dsimp [exponent]; omega)
  have hinjective : ∀ j ∈ H, ∀ l ∈ H, exponent j = exponent l → j = l := by
    intro j hj l hl he
    apply level_injective_on_cofactor rows hmod
      ((mem_cofactorTailRows rows d k j).mp hj).1
      ((mem_cofactorTailRows rows d k l).mp hl).1
    have hjh := hdepth j
    have hlh := hdepth l
    dsimp [exponent] at he
    omega
  have hcount : total ≤ geom := by
    calc
      _ = ∑ j ∈ H, (T.filter fun t => (rows j).active t.val).card := hswap
      _ ≤ ∑ j ∈ H, (3 : ℕ)^exponent j := by
        apply Finset.sum_le_sum
        intro j _
        rw [← activeFibres_card _ _ (hdepth j)]
        apply Finset.card_le_card
        intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      _ = ∑ e ∈ H.image exponent, (3 : ℕ)^e := (Finset.sum_image hinjective).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hexponent (fun _ _ _ => Nat.zero_le _)
  have hodd : Odd ((3 : ℕ)^h) := (by decide : Odd (3 : ℕ)).pow
  have hT : (3 : ℕ)^h + 1 ≤ 2 * T.card := by
    have ht : (3^h + 1) / 2 ≤ T.card := hlower
    obtain ⟨s, hs⟩ := hodd
    omega
  have hpos : 0 < T.card := by
    have h3 : 0 < (3 : ℕ)^h := pow_pos (by decide) _
    omega
  have hgeom : 2 * (geom : ℚ) + 1 = (3 : ℚ)^(h + 1 - k) := by
    exact_mod_cast twice_geom_add_one (h + 1 - k)
  have hTq : (3 : ℚ)^h + 1 ≤ 2 * (T.card : ℚ) := by exact_mod_cast hT
  have hposq : 0 < (T.card : ℚ) := by exact_mod_cast hpos
  have hcountq : (total : ℚ) ≤ geom := by exact_mod_cast hcount
  unfold meanOn
  have hcast : (∑ t ∈ T, ((cofactorActiveTail rows d k t.val).card : ℚ)) = (total : ℚ) := by
    simp [total]
  rw [show liveFibres rows h = T from rfl, hcast]
  calc
    (total : ℚ) / T.card ≤ (geom : ℚ) / T.card := div_le_div_of_nonneg_right hcountq hposq.le
    _ = (2 * (geom : ℚ)) / (2 * (T.card : ℚ)) := by ring
    _ ≤ (2 * (geom : ℚ)) / ((3 : ℚ)^h + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hTq
    _ = _ := by rw [← hgeom]; ring

theorem live_cofactor_shifted_excess_mean_le_finite {ι : Type*} [Fintype ι]
    (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h d r : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card)
    (hstart : ∀ j, (rows j).cofactor = d → r ≤ (rows j).level) :
    meanOn (liveFibres rows h) (fun t => ((cofactorPhases rows d t.val).card - 1 : ℕ)) ≤
      ((3 : ℚ)^(h - r) - 1) / ((3 : ℚ)^h + 1) := by
  have htail := live_cofactor_tail_mean_le_finite rows hmod h d (r + 1) hdepth hlower
  rw [show h + 1 - (r + 1) = h - r by omega] at htail
  refine le_trans ?_ htail
  unfold meanOn
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  exact_mod_cast cofactor_phase_excess_le_shifted_tail rows hmod d r t.val hstart

#print axioms live_cofactor_tail_mean_le_finite
#print axioms live_cofactor_shifted_excess_mean_le_finite

end CoverCRTProjection
