import CoverCRTProjection
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace CoverCRTProjection

/-- Split a weighted event into the disjoint values taken by a finite
history map. The weights are the same before and after this identity. -/
theorem eventMass_sum_history {M : ℕ} {H : Type*} [Fintype H]
    (w : Fin M → ℚ) (history : Fin M → H) (E : Fin M → Prop) :
    eventMass w E =
      ∑ y, eventMass w (fun x => E x ∧ history x = y) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx]

/-- Integrate a per-history cap over an event determined by the earlier
history. The mass inequality stays defined on histories of mass zero. -/
theorem eventMass_step_of_history_cap {M : ℕ} {H : Type*} [Fintype H]
    (w : Fin M → ℚ) (history : Fin M → H) (E B : Fin M → Prop) (c : ℚ)
    (hmeas : ∀ x z, history x = history z → (E x ↔ E z))
    (hcap : ∀ y, eventMass w (fun x => history x = y ∧ B x) ≤
      c * eventMass w (fun x => history x = y)) :
    eventMass w (fun x => E x ∧ B x) ≤ c * eventMass w E := by
  classical
  rw [eventMass_sum_history w history (fun x => E x ∧ B x),
    eventMass_sum_history w history E, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases h : ∃ x, history x = y ∧ E x
  · obtain ⟨x, hx, hEx⟩ := h
    have hE (z) (hz : history z = y) : E z := (hmeas x z (hx.trans hz.symm)).mp hEx
    have he : (fun z => E z ∧ history z = y) = (fun z => history z = y) := by
      funext z
      exact propext ⟨fun hz => hz.2, fun hz => ⟨hE z hz, hz⟩⟩
    have heb : (fun z => (E z ∧ B z) ∧ history z = y) =
        (fun z => history z = y ∧ B z) := by
      funext z
      exact propext ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨hE z hz.1, hz.2⟩, hz.1⟩⟩
    rw [he, heb]
    exact hcap y
  · have he (z) : ¬ (E z ∧ history z = y) :=
      fun hz => h ⟨z, hz.2, hz.1⟩
    have heb (z) : ¬ ((E z ∧ B z) ∧ history z = y) :=
      fun hz => he z ⟨hz.1.1, hz.2⟩
    unfold eventMass
    simp [he, heb]

/-- Iterated finite conditioning along any increasing subset of coordinate
indices. Earlier selected events can be recovered from each next history,
and no independence assumption is needed. -/
theorem eventMass_intersection_le_product {M : ℕ} {H : ℕ → Type*} [∀ i, Fintype (H i)]
    (w : Fin M → ℚ) (hw : ∑ x, w x = 1)
    (history : (i : ℕ) → Fin M → H i) (E : ℕ → Fin M → Prop) (c : ℕ → ℚ)
    (hmeas : ∀ i j, j < i → ∀ x z, history i x = history i z → (E j x ↔ E j z))
    (S : Finset ℕ) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hcap : ∀ i ∈ S, ∀ y, eventMass w (fun x => history i x = y ∧ E i x) ≤
      c i * eventMass w (fun x => history i x = y)) :
    eventMass w (fun x => ∀ i ∈ S, E i x) ≤ ∏ i ∈ S, c i := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp [eventMass, hw]
  | insert i S hlt ih =>
    have hi : i ∉ S := fun hm => (Nat.lt_irrefl i) (hlt i hm)
    have hiS := Finset.mem_insert_self i S
    have hsub (j) (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert_of_mem hj
    have hprev := ih (fun j hj => hc j (hsub j hj)) (fun j hj => hcap j (hsub j hj))
    let prior := fun x => ∀ j ∈ S, E j x
    have hprior (x z) (hz : history i x = history i z) : prior x ↔ prior z := by
      constructor
      · intro hx j hj
        exact (hmeas i j (hlt j hj) x z hz).mp (hx j hj)
      · intro hz' j hj
        exact (hmeas i j (hlt j hj) x z hz).mpr (hz' j hj)
    have heq : (fun x => ∀ j ∈ insert i S, E j x) =
        (fun x => prior x ∧ E i x) := by
      funext x
      apply propext
      simp [prior, and_comm]
    rw [heq, Finset.prod_insert hi]
    exact (eventMass_step_of_history_cap w (history i) prior (E i) (c i)
      hprior (hcap i hiS)).trans (mul_le_mul_of_nonneg_left hprev (hc i hiS))

#print axioms eventMass_sum_history
#print axioms eventMass_step_of_history_cap
#print axioms eventMass_intersection_le_product

end CoverCRTProjection

