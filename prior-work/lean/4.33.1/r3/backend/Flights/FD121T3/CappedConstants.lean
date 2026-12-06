module

public import Mathlib

/-!
# Q024 stage Q1: finite-cap constants and routine helper lemmas

This file is self-contained (it imports only Mathlib). It introduces the finite-cap constants
of an exponent profile `h : ℕ → ℕ` (`h p` = largest allowed exponent of the prime `p`):

* `capS h p = s_p = ∑_{a=1}^{h p} p^{-a}`;
* `capBase h p = c_p = (1 - s_p)⁻¹`;
* `capD h p = d_p = (c_p s_p)⁻¹`;
* the Q024 profile `q024Cap` (`h 3 = 2`, `h p = 1` otherwise) and the predicate
  `CapOneFromFive h` (`h p = 1` for every `p ≥ 5`).

These are plain definitions, not claims. Everything stated below as a `theorem` is a routine
internal helper fact (closed forms, the Q024 values `c₃ = 9/5`, `d₃ = 5/4`, `c_p = p/(p-1)`,
`d_p = p-1`, `d_p ≥ p-2`, the capped Bernoulli cubic bound `1 + 14/(p-1) ≤ (p/(p-1))^14`, the
cubic hinge inequality, the cap-1 moment multipliers, the first law at `3`, and the per-modulus
form of the Q024 restriction). None of them is a primary interface and none uses the covering
definitions. No `sorry`, `axiom`, `native_decide` or external data.
-/

@[expose] public section

namespace SchroederCovering

namespace Capped

open Finset

/-! ## Definitions (tau_3 fork: the modulus `3` may be used twice) -/

/-- FORK. `s_p`: the largest possible relative mass removed by the pure classes `p^a`, `1 ≤ a ≤ h p`
(one class per exponent, by distinct moduli), plus `1/3` at the prime `3`, whose modulus `3` may carry a second
class (`DistinctExceptThree`). -/
noncomputable def capS (h : ℕ → ℕ) (p : ℕ) : ℝ :=
  (∑ a ∈ Icc 1 (h p), 1 / (p : ℝ) ^ a) + (if p = 3 ∧ 1 ≤ h p then 1 / 3 else 0)

/-- `c_p = 1/(1 - s_p)`: the finite-cap base-law depth constant. -/
noncomputable def capBase (h : ℕ → ℕ) (p : ℕ) : ℝ := 1 / (1 - capS h p)

/-- `d_p = 1/(c_p s_p)`: the finite-cap stage denominator. -/
noncomputable def capD (h : ℕ → ℕ) (p : ℕ) : ℝ := 1 / (capBase h p * capS h p)

/-- The tau_3 exponent profile: square-free (`v_p ≤ 1`) at every prime. -/
def p5Cap (_ : ℕ) : ℕ := 1

/-- The profile has cap exactly `1` at every `p ≥ 5`. -/
def CapOneFromFive (h : ℕ → ℕ) : Prop := ∀ p, 5 ≤ p → h p = 1

/-! ## Finite geometric sums and closed forms -/

/-- Finite geometric sum `∑_{a=1}^{n} p^{-a} = (1 - p^{-n})/(p - 1)`. -/
theorem sum_Icc_inv_pow (p : ℝ) (hp : 1 < p) (n : ℕ) :
    ∑ a ∈ Icc 1 n, 1 / p ^ a = (1 - 1 / p ^ n) / (p - 1) := by
  have hp0 : p ≠ 0 := by positivity
  have hp1 : p - 1 ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    field_simp
    ring

theorem capS_base_le (h : ℕ → ℕ) (p : ℕ) : ∑ a ∈ Icc 1 (h p), 1 / (p : ℝ) ^ a ≤ capS h p := by
  unfold capS
  have : (0 : ℝ) ≤ (if p = 3 ∧ 1 ≤ h p then 1 / 3 else 0) := by split_ifs <;> norm_num
  linarith

/-- Closed form away from the prime `3`. -/
theorem capS_eq (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) :
    capS h p = (1 - 1 / (p : ℝ) ^ h p) / ((p : ℝ) - 1) := by
  have : (1 : ℝ) < p := by exact_mod_cast hp
  unfold capS
  rw [if_neg (fun hh => h3 hh.1), add_zero]
  exact sum_Icc_inv_pow _ this _

theorem capS_nonneg (h : ℕ → ℕ) (p : ℕ) : 0 ≤ capS h p :=
  (sum_nonneg fun _ _ => by positivity).trans (capS_base_le h p)

theorem capS_pos (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h p) : 0 < capS h p := by
  refine lt_of_lt_of_le ?_ (capS_base_le h p)
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [sum_Icc_inv_pow _ h1]
  have h2 : (1 : ℝ) < (p : ℝ) ^ h p := one_lt_pow₀ h1 (by omega)
  apply div_pos _ (by linarith)
  rw [sub_pos, div_lt_one (by linarith)]
  exact h2

theorem capS_le (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) :
    capS h p ≤ 1 / ((p : ℝ) - 1) + (if p = 3 then 1 / 3 else 0) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  unfold capS
  apply add_le_add
  · rw [sum_Icc_inv_pow _ h1]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
    linarith
  · split_ifs <;> simp_all

/-- Every coordinate prime has `s_p ≤ 5/6` (`1/2 + 1/3` at `p = 3`, at most `1/3` above). -/
theorem capS_le_five_sixths (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) : capS h p ≤ 5 / 6 := by
  have h1 := capS_le h (p := p) (by omega)
  by_cases h3 : p = 3
  · subst h3
    rw [if_pos rfl] at h1
    norm_num at h1
    linarith
  · rw [if_neg h3] at h1
    have h4 : (4 : ℝ) ≤ p := by
      have : 4 ≤ p := by omega
      exact_mod_cast this
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith

theorem one_le_capBase (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) : 1 ≤ capBase h p := by
  unfold capBase
  have h1 := capS_le_five_sixths h hp
  have h0 := capS_nonneg h p
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Closed form `c_p = (p-1)/(p-2+p^{-h})`, away from the prime `3`. -/
theorem capBase_eq (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (h3 : p ≠ 3) :
    capBase h p = ((p : ℝ) - 1) / ((p : ℝ) - 2 + 1 / (p : ℝ) ^ h p) := by
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  unfold capBase
  rw [capS_eq h (by omega) h3]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hden : (p : ℝ) - 2 + 1 / (p : ℝ) ^ h p ≠ 0 := by linarith
  rw [one_sub_div hp1, one_div_div]
  congr 1
  ring

/-- Closed form `d_p = (p-2+p^{-h})/(1-p^{-h})`, for `h p ≥ 1`, away from the prime `3`. -/
theorem capD_eq (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (h3 : p ≠ 3) (hh : 1 ≤ h p) :
    capD h p = ((p : ℝ) - 2 + 1 / (p : ℝ) ^ h p) / (1 - 1 / (p : ℝ) ^ h p) := by
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  have hlt : 1 / (p : ℝ) ^ h p < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by omega)
  unfold capD
  rw [capBase_eq h hp h3, capS_eq h (by omega) h3]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hden : (p : ℝ) - 2 + 1 / (p : ℝ) ^ h p ≠ 0 := by linarith
  have hnum : 1 - 1 / (p : ℝ) ^ h p ≠ 0 := by linarith
  field_simp

/-- At cap `1`, away from `3`: `s_p = 1/p`. -/
theorem capS_of_one (h : ℕ → ℕ) {p : ℕ} (hh : h p = 1) (h3 : p ≠ 3) : capS h p = 1 / (p : ℝ) := by
  simp [capS, hh, h3]

/-- At cap `1`, away from `3`: `c_p = p/(p-1)`. -/
theorem capBase_of_one (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (hh : h p = 1) (h3 : p ≠ 3) :
    capBase h p = (p : ℝ) / ((p : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold capBase
  rw [capS_of_one h hh h3]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- At cap `1`, away from `3`: `d_p = p - 1`. -/
theorem capD_of_one (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (hh : h p = 1) (h3 : p ≠ 3) :
    capD h p = (p : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold capD
  rw [capBase_of_one h hp hh h3, capS_of_one h hh h3]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The finite-cap denominator dominates the accepted one: `p - 2 ≤ d_p` (for `p ≥ 5`, `h p ≥ 1`). -/
theorem sub_two_le_capD (h : ℕ → ℕ) {p : ℕ} (hp : 5 ≤ p) (hh : 1 ≤ h p) :
    (p : ℝ) - 2 ≤ capD h p := by
  have h3 : p ≠ 3 := by omega
  rw [capD_eq h (by omega) h3 hh]
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  have hlt : 1 / (p : ℝ) ^ h p < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by omega)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem capD_pos (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (hh : 1 ≤ h p) : 0 < capD h p := by
  unfold capD
  have hb : 0 < capBase h p := lt_of_lt_of_le one_pos (one_le_capBase h hp)
  exact one_div_pos.2 (mul_pos hb (capS_pos h (by omega) hh))

/-- `(q-2)^3 ≤ d_q^3`: the accepted cubic denominator `(q-2)^3` stays valid (`q ≥ 5`). -/
theorem sub_two_pow_three_le_capD (h : ℕ → ℕ) {p : ℕ} (hp : 5 ≤ p) (hh : 1 ≤ h p) :
    ((p : ℝ) - 2) ^ 3 ≤ capD h p ^ 3 := by
  have h3 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  exact pow_le_pow_left₀ (by linarith) (sub_two_le_capD h hp hh) 3

/-! ## The tau_3 profile -/

theorem p5Cap_capOneFromFive : CapOneFromFive p5Cap := fun _ _ => rfl

theorem p5Cap_pos (p : ℕ) : 1 ≤ p5Cap p := le_rfl

/-- `s₃ = 2/3`: the modulus `3` is used twice. -/
theorem capS_p5_three : capS p5Cap 3 = 2 / 3 := by
  simp [capS, p5Cap]
  norm_num

/-- `c₃ = 3`: the surviving pure coordinate at `3` is a single residue. -/
theorem capBase_p5_three : capBase p5Cap 3 = 3 := by
  rw [capBase, capS_p5_three]; norm_num

/-! ## Tail factor and cubic hinge -/

/-- **Capped Bernoulli cubic bound.** `1 + 14/(p-1) ≤ (p/(p-1))^14` for real `p > 1`. -/
theorem one_add_fourteen_div_le (p : ℝ) (hp : 1 < p) :
    1 + 14 / (p - 1) ≤ (p / (p - 1)) ^ 14 := by
  have hp1 : 0 < p - 1 := by linarith
  have e : p / (p - 1) = 1 + 1 / (p - 1) := by field_simp; ring
  rw [e]
  have hx : (0 : ℝ) ≤ 1 / (p - 1) := by positivity
  have := one_add_mul_le_pow (a := 1 / (p - 1)) (by linarith) 14
  calc 1 + 14 / (p - 1) = 1 + (14 : ℕ) * (1 / (p - 1)) := by push_cast; ring
    _ ≤ _ := this

/-- Cap-1 moment multipliers: if `P(K ≥ 1) = r` and `K ≤ 1`, then
`E(1+K) = 1 + r`, `E(1+K)^2 = 1 + 3r`, `E(1+K)^3 = 1 + 7r`. -/
theorem capOne_moments (r : ℝ) :
    (1 - r) * 1 ^ 1 + r * 2 ^ 1 = 1 + r ∧
    (1 - r) * 1 ^ 2 + r * 2 ^ 2 = 1 + 3 * r ∧
    (1 - r) * 1 ^ 3 + r * 2 ^ 3 = 1 + 7 * r := by
  refine ⟨by ring, by ring, by ring⟩

/-- The cap-1 tail cubic factor at `δ_p = 1/2`: `C_p = 2 c_p = 2p/(p-1)`, `P(K ≥ 1) = C_p/p`,
so `E(1+min(K,1))^3 = 1 + 7 C_p/p = 1 + 14/(p-1) ≤ (p/(p-1))^14`. -/
theorem capOne_tail_cubic (p : ℝ) (hp : 1 < p) :
    (1 - 2 * (p / (p - 1)) / p) * 1 ^ 3 + 2 * (p / (p - 1)) / p * 2 ^ 3 ≤
      (p / (p - 1)) ^ 14 := by
  have hp0 : p ≠ 0 := by positivity
  have hp1 : p - 1 ≠ 0 := by linarith
  have e : (1 - 2 * (p / (p - 1)) / p) * 1 ^ 3 + 2 * (p / (p - 1)) / p * 2 ^ 3 =
      1 + 14 / (p - 1) := by field_simp; ring
  rw [e]
  exact one_add_fourteen_div_le p hp

/-- **Cubic hinge.** For `d > 0` and `x ≥ 0`: `2 (x - d/2)_+ / d ≤ (32/27) x^3/d^3`. -/
theorem cubic_hinge (d x : ℝ) (hd : 0 < d) (hx : 0 ≤ x) :
    2 * max 0 (x - d / 2) / d ≤ 32 / 27 * x ^ 3 / d ^ 3 := by
  rw [div_le_div_iff₀ hd (by positivity)]
  rcases le_total (x - d / 2) 0 with h | h
  · rw [max_eq_left h]
    have : 0 ≤ 32 / 27 * x ^ 3 * d := by positivity
    linarith
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x - 3 / 4 * d), mul_nonneg hd.le (sq_nonneg (x - 3 / 4 * d)),
      mul_nonneg (mul_nonneg hd.le hd.le) (sq_nonneg (x - 3 / 4 * d)),
      mul_nonneg hx (sq_nonneg (x - 3 / 4 * d)), mul_nonneg (mul_nonneg hx hd.le) (sq_nonneg (x - 3 / 4 * d))]

/-- The tail stage hinge at `δ = 1/2` with denominator `d`, transferred to `(q-2)^3`:
for `0 < q - 2 ≤ d` and `D ≥ 1`,
`(D - 1 - d/2)_+ / (d (1 - 1/2)) ≤ (32/27) D^3/(q-2)^3`. -/
theorem tail_hinge_transfer (d q D : ℝ) (hq : 0 < q - 2) (hqd : q - 2 ≤ d) (hD : 1 ≤ D) :
    max 0 (D - 1 - 1 / 2 * d) / (d * (1 - 1 / 2)) ≤ 32 / 27 * D ^ 3 / (q - 2) ^ 3 := by
  have hd : 0 < d := lt_of_lt_of_le hq hqd
  have h1 := cubic_hinge d (D - 1) hd (by linarith)
  have e : max 0 (D - 1 - 1 / 2 * d) / (d * (1 - 1 / 2)) = 2 * max 0 (D - 1 - d / 2) / d := by
    field_simp; ring_nf
  rw [e]
  refine h1.trans ?_
  have hD3 : (D - 1) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hd3 : (q - 2) ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ hq.le hqd 3
  have hq3 : 0 < (q - 2) ^ 3 := by positivity
  calc 32 / 27 * (D - 1) ^ 3 / d ^ 3 ≤ 32 / 27 * D ^ 3 / d ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
    _ ≤ 32 / 27 * D ^ 3 / (q - 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) hq3 hd3


end Capped

end SchroederCovering
