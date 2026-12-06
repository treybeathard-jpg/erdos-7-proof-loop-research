module
public import Flights.FD121T3.CappedM5Loop
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5

lemma vector_atoms {prof : ℕ → ℕ} {δ : ℕ → ℝ} {H n T : ℕ}
    (d : PrimeData prof δ n T) (hH : 1 ≤ H) {g : ℕ → ℝ} (hg : AntiNN g) :
    S * ∑ a ∈ range (H + 1), truncHeightMass (capConstC prof δ n) n H a * g (min a 1) ≤
      (cdiv (S * (n - 2 - T)) (n - 1 - T) : ℝ) * g 0 +
      (cdiv S (n - 1 - T) : ℝ) * g 1 := by
  have hT := d.hT
  have hn : (n : ℝ) ≠ 0 := by have := d.n5; exact_mod_cast (by omega : n ≠ 0)
  have hd : (0 : ℝ) < (n - 1 - T : ℕ) := by exact_mod_cast d.Cd_pos
  rw [capOne_law d.C1 d.Cn (by have := d.n5; omega) hH g, d.cap]
  have h1 := div_le_cdiv (S * (n - 2 - T)) (n - 1 - T) d.Cd_pos
  have h2 := div_le_cdiv S (n - 1 - T) d.Cd_pos
  have hc : ((n - 2 - T : ℕ) : ℝ) = (n - 1 - T : ℕ) - 1 := by
    rw [show n - 2 - T = (n - 1 - T) - 1 by omega, Nat.cast_sub (by omega)]
    simp
  push_cast at h1
  rw [hc] at h1
  have he : (n : ℝ) / (n - 1 - T : ℕ) / n = 1 / (n - 1 - T : ℕ) := by field_simp
  rw [he]
  have e0 : (S : ℝ) * (1 - 1 / (n - 1 - T : ℕ)) =
      S * ((n - 1 - T : ℕ) - 1) / (n - 1 - T : ℕ) := by field_simp
  calc (S : ℝ) * ((1 - 1 / (n - 1 - T : ℕ)) * g 0 + 1 / (n - 1 - T : ℕ) * g 1)
      = (S * ((n - 1 - T : ℕ) - 1) / (n - 1 - T : ℕ)) * g 0 +
        (S / (n - 1 - T : ℕ)) * g 1 := by rw [mul_add, ← mul_assoc, e0]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 (hg.2 0))
      (mul_le_mul_of_nonneg_right h2 (hg.2 1))

end SchroederCovering.Capped.M5C
