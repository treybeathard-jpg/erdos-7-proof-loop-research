import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

namespace CRTOnsetMultiplicity

/-- If the cylinders through each point are nested, their overlap everywhere
is bounded by their overlap on a witness set meeting each cylinder. Labels,
not distinct cylinder sets, are counted, so equal cylinders cause no exception. -/
theorem multiplicity_le_of_live_witness {α ι : Type*} [DecidableEq α]
    (labels : Finset ι) (C : ι → Finset α) (good : Set α) (k : ℕ)
    (witness : ∀ i ∈ labels, ∃ t ∈ good, t ∈ C i)
    (nested : ∀ i ∈ labels, ∀ j ∈ labels, ∀ t ∈ C i, t ∈ C j →
      C i ⊆ C j ∨ C j ⊆ C i)
    (bound : ∀ t ∈ good, (labels.filter (fun i => t ∈ C i)).card ≤ k)
    (t : α) : (labels.filter (fun i => t ∈ C i)).card ≤ k := by
  classical
  let here := labels.filter (fun i => t ∈ C i)
  change here.card ≤ k
  by_cases h : here.Nonempty
  · obtain ⟨i, hi, hmin⟩ := here.exists_min_image (fun j => (C j).card) h
    obtain ⟨hil, hti⟩ := Finset.mem_filter.mp hi
    obtain ⟨v, hvg, hvi⟩ := witness i hil
    apply le_trans _ (bound v hvg)
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjl, htj⟩ := Finset.mem_filter.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨hjl, ?_⟩
    rcases nested i hil j hjl t hti htj with hij | hji
    · exact hij hvi
    · have heq : C j = C i := Finset.eq_of_subset_of_card_le hji (hmin j hj)
      exact heq.symm ▸ hvi
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Turn the restricted physical covering inequality into a lower bound for
the frequency of fibres outside the good set. -/
theorem bad_density_lower (B T V x : ℚ) (hT : T < 1)
    (cover : x ≤ B + T * (x + V)) :
    (1 - B - T * (1 + V)) / (1 - T) ≤ 1 - x := by
  apply (div_le_iff₀ (sub_pos.mpr hT)).2
  linarith

#print axioms multiplicity_le_of_live_witness
#print axioms bad_density_lower

end CRTOnsetMultiplicity
