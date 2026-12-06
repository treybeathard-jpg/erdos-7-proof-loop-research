module
public import RequestProject.CappedM3Proof
public import RequestProject.CappedTailProof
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

theorem q024_of_capTarget (h : capTarget q024Cap) : q024Statement := by
  intro F hgt hdist hodd h27 hsq
  apply h F ⟨hgt, hdist, hodd⟩
  intro i
  exact (q024Cap_restriction_iff (by have := hgt i; omega) (hodd i)).2
    ⟨h27 i, fun p hp h5 => hsq p hp h5 i⟩

end SchroederCovering.Capped
