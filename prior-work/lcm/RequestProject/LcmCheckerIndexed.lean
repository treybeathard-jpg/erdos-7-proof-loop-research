module

public import RequestProject.LcmCheckerOrder

@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
open Finset

theorem indexed_certificate_sound {k : ℕ} (p : Fin k → ℕ) (hp : StrictMono p)
    (hprime : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i)
    (e t : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (ht : ∀ i, t i * dDen (p i) (e i) < dNum (p i) (e i))
    (H T : ℕ) (hH : ∀ i, e i ≤ H) (hT : ∀ i, 1 + t i ≤ T)
    (hden : 0 < (run T (List.ofFn (fun i => ((p i, e i), t i))) (initial T)).den)
    (hlt : (run T (List.ofFn (fun i => ((p i, e i), t i))) (initial T)).acc <
      (run T (List.ofFn (fun i => ((p i, e i), t i))) (initial T)).den) :
    ∃ d : Fin k → ℝ, (∀ i, 0 ≤ d i ∧ d i < 1) ∧
      (∑ i, capStageBound (indexed p e) (indexed p d) H (p i)) < 1 := by
  classical
  let h := indexed p e
  let d : Fin k → ℝ := fun i => (t i : ℝ) / capD h (p i)
  let δ := indexed p d
  have heq : ∀ i, h (p i) = e i := indexed_apply p hp.injective e
  have hdq : ∀ i, δ (p i) = (t i : ℝ) / capD h (p i) := indexed_apply p hp.injective d
  have hd : ∀ i, 0 ≤ d i ∧ d i < 1 := fun i =>
    threshold_valid h (hodd i) (he i) (heq i) (ht i)
  have hδ : ValidSchedule δ := indexed_valid p hp.injective d hd
  let xs := List.ofFn (fun i => ((p i, e i), t i))
  have hxs : (xs.map (fun a => a.1.1)).toFinset = univ.image p := by
    ext q
    simp [xs, List.mem_ofFn]
  have hord : xs.Pairwise (fun a b => a.1.1 < b.1.1) := by
    apply List.pairwise_ofFn.2
    exact hp
  have hsupp : IsSupport h (xs.map (fun a => a.1.1)).toFinset := by
    rw [hxs]
    exact indexed_support p hp.injective hprime hodd e he
  have hpar : ∀ row ∈ xs, 3 ≤ row.1.1 ∧ 1 ≤ row.1.2 ∧ h row.1.1 = row.1.2 ∧
      row.2 * dDen row.1.1 row.1.2 < dNum row.1.1 row.1.2 ∧
      δ row.1.1 = (row.2 : ℝ) / capD h row.1.1 ∧ 1 + row.2 ≤ T ∧ row.1.2 ≤ H := by
    intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hrow
    exact ⟨hodd i, he i, heq i, ht i, hdq i, hT i, hH i⟩
  have hc := compatible_of_ordered h δ H T xs hord hsupp hpar
  have htotal := initial_run_total_lt h δ hδ H T xs hc hden hlt
  refine ⟨d, hd, ?_⟩
  simpa [xs, List.map_ofFn, List.sum_ofFn, h, δ] using htotal

end SchroederCovering.Capped.Lcm.Checker

#print axioms SchroederCovering.Capped.Lcm.Checker.indexed_certificate_sound
