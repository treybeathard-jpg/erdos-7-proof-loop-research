module

public import RequestProject.LcmCheckerRun
public import RequestProject.LcmConsecutive

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

theorem compatible_of_split (h : ℕ → ℕ) (δ : ℕ → ℝ) (H T : ℕ)
    (all : List ((ℕ × ℕ) × ℕ))
    (hord : all.Pairwise (fun a b => a.1.1 < b.1.1))
    (hsupp : IsSupport h (all.map (fun a => a.1.1)).toFinset)
    (hpar : ∀ row ∈ all, 3 ≤ row.1.1 ∧ 1 ≤ row.1.2 ∧ h row.1.1 = row.1.2 ∧
      row.2 * dDen row.1.1 row.1.2 < dNum row.1.1 row.1.2 ∧
      δ row.1.1 = (row.2 : ℝ) / capD h row.1.1 ∧ 1 + row.2 ≤ T ∧ row.1.2 ≤ H)
    (pre rest : List ((ℕ × ℕ) × ℕ)) (hsplit : pre ++ rest = all) :
    Compatible h δ H T (pre.reverse.map (fun a => a.1.1)) rest := by
  induction rest generalizing pre with
  | nil => trivial
  | cons row rest ih =>
    have hrow : row ∈ all := hsplit ▸ List.mem_append_right pre (by simp)
    obtain ⟨hp3, he, hpe, ht, hδp, hT, heH⟩ := hpar row hrow
    have horder : (pre ++ row :: rest).Pairwise (fun a b => a.1.1 < b.1.1) := hsplit ▸ hord
    have hcross := (List.pairwise_append.1 horder).2.2
    have hafter := (List.pairwise_cons.1 (List.pairwise_append.1 horder).2.1).1
    refine ⟨hp3, he, hpe, ht, hδp, hT, ?_, ?_, ?_⟩
    · ext q
      simp only [List.mem_toFinset, List.mem_map, List.mem_reverse,
        capProcessed, mem_filter, mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have haall : a ∈ all := hsplit ▸ List.mem_append_left _ ha
        have hasupp := (hsupp a.1.1).1 (List.mem_toFinset.2 (List.mem_map.2 ⟨a, haall, rfl⟩))
        exact ⟨hcross a ha row (by simp), hasupp⟩
      · rintro ⟨hqp, hq⟩
        have hqall := List.mem_toFinset.1 ((hsupp q).2 hq)
        obtain ⟨a, ha, hqa⟩ := List.mem_map.1 hqall
        change a.1.1 = q at hqa
        subst q
        rw [← hsplit] at ha
        rcases List.mem_append.1 ha with ha | ha
        · exact ⟨a, ha, rfl⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact False.elim (lt_irrefl _ hqp)
          · exact False.elim (lt_asymm hqp (hafter a ha))
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      have haall : a ∈ all := hsplit ▸ List.mem_append_left _ (List.mem_reverse.1 ha)
      have hh := hpar a haall
      omega
    · have hnext : (pre ++ [row]) ++ rest = all := by simpa using hsplit
      simpa using ih (pre ++ [row]) hnext

theorem compatible_of_ordered (h : ℕ → ℕ) (δ : ℕ → ℝ) (H T : ℕ)
    (xs : List ((ℕ × ℕ) × ℕ))
    (hord : xs.Pairwise (fun a b => a.1.1 < b.1.1))
    (hsupp : IsSupport h (xs.map (fun a => a.1.1)).toFinset)
    (hpar : ∀ row ∈ xs, 3 ≤ row.1.1 ∧ 1 ≤ row.1.2 ∧ h row.1.1 = row.1.2 ∧
      row.2 * dDen row.1.1 row.1.2 < dNum row.1.1 row.1.2 ∧
      δ row.1.1 = (row.2 : ℝ) / capD h row.1.1 ∧ 1 + row.2 ≤ T ∧ row.1.2 ≤ H) :
    Compatible h δ H T [] xs := by
  exact compatible_of_split h δ H T xs hord hsupp hpar [] xs rfl

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.compatible_of_split
#print axioms SchroederCovering.Capped.Lcm.Checker.compatible_of_ordered
