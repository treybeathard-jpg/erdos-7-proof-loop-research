module
public import Flights.FD121T3.CappedM5Proposal
public import Flights.FD121T3.CappedM3Count
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5

lemma capOne_law {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p)
    (hp : 2 ≤ p) {H : ℕ} (hH : 1 ≤ H) (g : ℕ → ℝ) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * g (min a 1) =
      (1 - C / p) * g 0 + (C / p) * g 1 := by
  rw [trunc_push C p g hH]
  rw [show (1 : ℕ) + 1 = 2 from rfl, sum_range_succ, sum_range_one]
  rw [mass_zero hC1 hCp (by omega) (by omega), mass_top hCp (by omega) 0]
  simp

lemma capOne_mean {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p)
    (hp : 2 ≤ p) {H : ℕ} (hH : 1 ≤ H) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * (1 + (min a 1 : ℕ)) =
      1 + C / p := by
  rw [capOne_law hC1 hCp hp hH (fun a => 1 + (a : ℝ))]
  push_cast
  ring

lemma capOne_cube {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p)
    (hp : 2 ≤ p) {H : ℕ} (hH : 1 ≤ H) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * (1 + (min a 1 : ℕ)) ^ 3 =
      1 + 7 * C / p := by
  rw [capOne_law hC1 hCp hp hH (fun a => (1 + (a : ℝ)) ^ 3)]
  push_cast
  ring

lemma capOne_heights_ev {p Cn Cd H : ℕ} (hCd : 0 < Cd) (hC1 : Cd ≤ Cn)
    (hCp : Cn ≤ p * Cd) (hp : 2 ≤ p) (hH : 1 ≤ H)
    {g : ℕ → ℝ} (hg : AntiNN g) :
    S * ∑ a ∈ range (H + 1), truncHeightMass ((Cn : ℝ) / Cd) p H a * g (min a 1) ≤
      ev g (heights p Cn Cd 1) := by
  rw [trunc_push _ _ g hH]
  exact heights_ev hCd hC1 hCp hp (by decide) (by decide : 1 ≤ 1) hg

lemma moment_round (M Cd r : ℕ) (hd : 0 < Cd) :
    (M : ℝ) * (1 + r / (Cd : ℝ)) ≤ cdiv (M * (Cd + r)) Cd := by
  have hd' : (0 : ℝ) < Cd := by exact_mod_cast hd
  have hh := div_le_cdiv (M * (Cd + r)) Cd hd
  push_cast at hh
  convert hh using 1 <;> field_simp

end SchroederCovering.Capped.M5C
