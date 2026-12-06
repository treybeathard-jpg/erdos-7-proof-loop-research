import MixedException

open scoped BigOperators

namespace CoverCRTProjection

theorem cofactor_phase_excess_le_shifted_tail {ι : Type*} [Fintype ι]
    (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (d r t : ℕ) (hstart : ∀ j, (rows j).cofactor = d → r ≤ (rows j).level) :
    (cofactorPhases rows d t).card - 1 ≤ (cofactorActiveTail rows d (r + 1) t).card := by
  classical
  let A := cofactorActiveTail rows d 0 t
  let L := A.filter (fun j => (rows j).level < r + 1)
  let H := cofactorActiveTail rows d (r + 1) t
  have hA (j : ι) : j ∈ A ↔ (rows j).cofactor = d ∧ (rows j).active t := by
    simp [A, cofactorActiveTail, mem_cofactorTailRows]
  have himage : cofactorPhases rows d t ⊆ A.image (fun j => (rows j).phase) := by
    intro p hp
    obtain ⟨hphase, hd⟩ := (mem_cofactorPhases rows d t p).mp hp
    obtain ⟨j, _, ha, he⟩ := (mem_phasesAt rows t p).mp hphase
    have hj : (rows j).cofactor = d := by
      change ((rows j).phase).1 = d
      rw [he, hd]
    exact Finset.mem_image.mpr ⟨j, (hA j).mpr ⟨hj, ha⟩, he⟩
  have hL : L.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj l hl
    obtain ⟨hja, hjlo⟩ := Finset.mem_filter.mp hj
    obtain ⟨hla, hllo⟩ := Finset.mem_filter.mp hl
    have hjd := ((hA j).mp hja).1
    have hld := ((hA l).mp hla).1
    have hjr := hstart j hjd
    have hlr := hstart l hld
    exact level_injective_on_cofactor rows hmod hjd hld (by omega)
  have hpart : (A.filter fun j => ¬ (rows j).level < r + 1) = H := by
    ext j
    simp only [A, H, cofactorActiveTail, Finset.mem_filter, mem_cofactorTailRows,
      Nat.zero_le, and_true, not_lt]
    tauto
  have hsplit : L.card + H.card = A.card := by
    rw [← hpart]
    exact Finset.card_filter_add_card_filter_not _
  have hcount := (Finset.card_le_card himage).trans Finset.card_image_le
  change (cofactorPhases rows d t).card - 1 ≤ H.card
  omega

theorem live_cofactor_shifted_excess_mean_le {ι : Type*} [Fintype ι]
    (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h d r : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card)
    (hstart : ∀ j, (rows j).cofactor = d → r ≤ (rows j).level) :
    meanOn (liveFibres rows h) (fun t => ((cofactorPhases rows d t.val).card - 1 : ℕ)) ≤
      1 / (3 : ℚ) ^ r := by
  have htail := live_cofactor_tail_mean_le rows hmod h d (r + 1) hdepth hlower
  rw [pow_succ, mul_comm ((3 : ℚ) ^ r) 3, div_mul_eq_div_div,
    div_self (show (3 : ℚ) ≠ 0 by norm_num)] at htail
  unfold meanOn
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)) htail
  intro t _
  exact_mod_cast cofactor_phase_excess_le_shifted_tail rows hmod d r t.val hstart

/-- The mixed exception cost adds over distinct numerical cofactors, with
each cofactor discounted by the first ternary level at which it can occur. -/
theorem mixedDiscarded_mean_weighted_charge_le {ι : Type*} [Fintype ι]
    (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card)
    {M : ℕ} (w : Fin (3 ^ h) → Fin M → ℚ) (hw : ∀ t x, 0 ≤ w t x)
    (R : Finset ℕ) (r : ℕ → ℕ) (C : ℕ → ℚ) (hC : ∀ d, 0 ≤ C d)
    (hR : ∀ d, RepeatsMixed rows h d → d ∈ R)
    (hstart : ∀ d ∈ R, ∀ j, (rows j).cofactor = d → r d ≤ (rows j).level)
    (hcap : ∀ t ∈ liveFibres rows h, ∀ p ∈ mixedDiscarded rows t.val,
      eventMass (w t) (fun x => p.hits x.val) ≤ C p.1) :
    meanOn (liveFibres rows h) (fun t => eventMass (w t) (UnionHit (mixedDiscarded rows t.val))) ≤
      ∑ d ∈ R, C d / (3 : ℚ) ^ r d := by
  classical
  let T := liveFibres rows h
  let excess := fun d (t : Fin (3 ^ h)) => ((cofactorPhases rows d t.val).card - 1 : ℕ)
  have hpoint (t : Fin (3 ^ h)) (ht : t ∈ T) :
      eventMass (w t) (UnionHit (mixedDiscarded rows t.val)) ≤
        ∑ d ∈ R, C d * (excess d t : ℚ) := by
    let S := mixedDiscarded rows t.val
    have hmaps : ∀ p ∈ S, p.1 ∈ R := fun p hp => hR p.1 (mixedDiscarded_repeats rows hmod t ht p hp)
    have hsubset (d : ℕ) : S.filter (fun p => p.1 = d) ⊆
        cofactorPhases rows d t.val \ pickOne (cofactorPhases rows d t.val) := by
      intro p hp
      obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, _, hn⟩ := Finset.mem_filter.mp hpS
      exact Finset.mem_sdiff.mpr ⟨(mem_cofactorPhases rows d t.val p).mpr ⟨ha, hpd⟩,
        hpd ▸ hn⟩
    have hcount (d : ℕ) : ((S.filter fun p => p.1 = d).card : ℚ) ≤ excess d t := by
      have h := Finset.card_le_card (hsubset d)
      rw [pickOne_erase_card] at h
      exact_mod_cast h
    calc
      _ ≤ ∑ p ∈ S, eventMass (w t) (fun x => p.hits x.val) :=
        eventMass_phase_union_le_sum _ (hw t) _
      _ ≤ ∑ p ∈ S, C p.1 := Finset.sum_le_sum (hcap t ht)
      _ = ∑ d ∈ R, ∑ p ∈ S.filter (fun p => p.1 = d), C p.1 :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro d _
        calc
          (∑ p ∈ S.filter (fun p => p.1 = d), C p.1) =
              ∑ _p ∈ S.filter (fun p => p.1 = d), C d := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [(Finset.mem_filter.mp hp).2]
          _ = C d * ((S.filter (fun p => p.1 = d)).card : ℚ) := by simp [mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (hcount d) (hC d)
  calc
    _ ≤ meanOn T (fun t => ∑ d ∈ R, C d * (excess d t : ℚ)) := by
      unfold meanOn
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) (by positivity)
    _ = ∑ d ∈ R, C d * meanOn T (fun t => (excess d t : ℚ)) := by
      unfold meanOn
      rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left
          (live_cofactor_shifted_excess_mean_le rows hmod h d (r d) hdepth hlower (hstart d hd)) (hC d)

#print axioms cofactor_phase_excess_le_shifted_tail
#print axioms live_cofactor_shifted_excess_mean_le
#print axioms mixedDiscarded_mean_weighted_charge_le

end CoverCRTProjection
