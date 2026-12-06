module
public import Flights.FD121T3.CappedM3Proof
public import Flights.FD121T3.CappedTailProof
@[expose] public section
namespace SchroederCovering.Capped
open Finset

theorem cappedTargetFromM4M5 (h : ℕ → ℕ) : CappedTargetFromM4M5 h := by
  intro hM4 hM5 hT1 hT8l hT8u
  obtain ⟨δ, B, πB, ℓ, M, head, hδv, hB, hδB, hℓ, hℓB, hπB, hhead, hmom, hlt⟩ := hM5
  refine cappedM3_criterion h δ hδv ⟨head + M * tailMultiplier B ℓ πB, hlt, fun Q H => ?_⟩
  rw [← sum_filter_add_sum_filter_not (capStagePrimes h Q) (fun q => q ≤ B)]
  have h1 := hhead Q H
  have h2 := hM4 hT1 hT8l hT8u δ B πB ℓ M hδv hB hδB hℓ hℓB hπB hmom Q H
  have e : (capStagePrimes h Q).filter (fun q => ¬ q ≤ B) =
      (capStagePrimes h Q).filter (fun q => B < q) := by
    ext q; simp only [mem_filter, not_le]
  rw [e]
  linarith

/-- FORK (tau_3). The square-free profile `p5Cap` gives the tau_3 statement. -/
theorem tau3_of_capTarget (h : capTarget p5Cap) : tau3Statement := by
  intro F hgt hodd hsq hdist hat
  apply h F ⟨hgt, ⟨hdist, hat⟩, hodd⟩
  intro i p _
  exact (Nat.squarefree_iff_factorization_le_one (by have := hgt i; omega)).1 (hsq i) p

end SchroederCovering.Capped
