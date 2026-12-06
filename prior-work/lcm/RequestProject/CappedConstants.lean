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

/-! ## Definitions -/

/-- `s_p = ∑_{a=1}^{h p} p^{-a}`: the largest possible relative mass removed by the pure classes
`p^a`, `1 ≤ a ≤ h p` (at most one class per exponent, by distinct moduli). -/
noncomputable def capS (h : ℕ → ℕ) (p : ℕ) : ℝ := ∑ a ∈ Icc 1 (h p), 1 / (p : ℝ) ^ a

/-- `c_p = 1/(1 - s_p)`: the finite-cap base-law depth constant. -/
noncomputable def capBase (h : ℕ → ℕ) (p : ℕ) : ℝ := 1 / (1 - capS h p)

/-- `d_p = 1/(c_p s_p)`: the finite-cap stage denominator. -/
noncomputable def capD (h : ℕ → ℕ) (p : ℕ) : ℝ := 1 / (capBase h p * capS h p)

/-- The Q024 exponent profile: `v₃ ≤ 2`, and `v_p ≤ 1` at every other prime
(the value at `2` is irrelevant for odd moduli). -/
def q024Cap (p : ℕ) : ℕ := if p = 3 then 2 else 1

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

theorem capS_eq (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) :
    capS h p = (1 - 1 / (p : ℝ) ^ h p) / ((p : ℝ) - 1) := by
  have : (1 : ℝ) < p := by exact_mod_cast hp
  exact sum_Icc_inv_pow _ this _

theorem capS_nonneg (h : ℕ → ℕ) (p : ℕ) : 0 ≤ capS h p :=
  sum_nonneg fun _ _ => by positivity

theorem capS_pos (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (hh : 1 ≤ h p) : 0 < capS h p := by
  rw [capS_eq h hp]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (1 : ℝ) < (p : ℝ) ^ h p := one_lt_pow₀ h1 (by omega)
  apply div_pos _ (by linarith)
  rw [sub_pos, div_lt_one (by linarith)]
  exact h2

theorem capS_le (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) : capS h p ≤ 1 / ((p : ℝ) - 1) := by
  rw [capS_eq h hp]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  apply div_le_div_of_nonneg_right _ (by linarith)
  have : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  linarith

theorem capS_le_half (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) : capS h p ≤ 1 / 2 := by
  refine (capS_le h (by omega)).trans ?_
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem one_le_capBase (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) : 1 ≤ capBase h p := by
  unfold capBase
  have h1 := capS_le_half h hp
  have h0 := capS_nonneg h p
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem capBase_le_free (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) :
    capBase h p ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  unfold capBase
  have h1 := capS_le h (p := p) (by omega)
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < 1 - capS h p := by have := capS_le_half h hp; linarith
  rw [div_le_div_iff₀ hpos (by linarith)]
  rw [le_div_iff₀ (by linarith)] at h1
  nlinarith

/-- Closed form `c_p = (p-1)/(p-2+p^{-h})`. -/
theorem capBase_eq (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) :
    capBase h p = ((p : ℝ) - 1) / ((p : ℝ) - 2 + 1 / (p : ℝ) ^ h p) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  unfold capBase
  rw [capS_eq h (by omega)]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hden : (p : ℝ) - 2 + 1 / (p : ℝ) ^ h p ≠ 0 := by linarith
  rw [one_sub_div hp1, one_div_div]
  congr 1
  ring

/-- Closed form `d_p = (p-2+p^{-h})/(1-p^{-h})`, for `h p ≥ 1`. -/
theorem capD_eq (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (hh : 1 ≤ h p) :
    capD h p = ((p : ℝ) - 2 + 1 / (p : ℝ) ^ h p) / (1 - 1 / (p : ℝ) ^ h p) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  have hlt : 1 / (p : ℝ) ^ h p < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by omega)
  unfold capD
  rw [capBase_eq h hp, capS_eq h (by omega)]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hden : (p : ℝ) - 2 + 1 / (p : ℝ) ^ h p ≠ 0 := by linarith
  have hnum : 1 - 1 / (p : ℝ) ^ h p ≠ 0 := by linarith
  field_simp

/-- At cap `1`: `s_p = 1/p`. -/
theorem capS_of_one (h : ℕ → ℕ) {p : ℕ} (hh : h p = 1) : capS h p = 1 / (p : ℝ) := by
  simp [capS, hh]

/-- At cap `1`: `c_p = p/(p-1)`. -/
theorem capBase_of_one (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (hh : h p = 1) :
    capBase h p = (p : ℝ) / ((p : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold capBase
  rw [capS_of_one h hh]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- At cap `1`: `d_p = p - 1`. -/
theorem capD_of_one (h : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) (hh : h p = 1) :
    capD h p = (p : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold capD
  rw [capBase_of_one h hp hh, capS_of_one h hh]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The finite-cap denominator dominates the accepted one: `p - 2 ≤ d_p` (for `h p ≥ 1`). -/
theorem sub_two_le_capD (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (hh : 1 ≤ h p) :
    (p : ℝ) - 2 ≤ capD h p := by
  rw [capD_eq h hp hh]
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ 1 / (p : ℝ) ^ h p := by positivity
  have hlt : 1 / (p : ℝ) ^ h p < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by linarith) (by omega)
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem capD_pos (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (hh : 1 ≤ h p) : 0 < capD h p := by
  have := sub_two_le_capD h hp hh
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- `(q-2)^3 ≤ d_q^3`: the accepted cubic denominator `(q-2)^3` stays valid. -/
theorem sub_two_pow_three_le_capD (h : ℕ → ℕ) {p : ℕ} (hp : 3 ≤ p) (hh : 1 ≤ h p) :
    ((p : ℝ) - 2) ^ 3 ≤ capD h p ^ 3 := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact pow_le_pow_left₀ (by linarith) (sub_two_le_capD h hp hh) 3

/-! ## The Q024 profile -/

theorem q024Cap_three : q024Cap 3 = 2 := rfl

theorem q024Cap_of_ne {p : ℕ} (hp : p ≠ 3) : q024Cap p = 1 := by simp [q024Cap, hp]

theorem q024Cap_capOneFromFive : CapOneFromFive q024Cap :=
  fun p hp => q024Cap_of_ne (by omega)

theorem q024Cap_pos (p : ℕ) : 1 ≤ q024Cap p := by unfold q024Cap; split_ifs <;> omega

/-- `c₃ = 9/5` for Q024. -/
theorem capBase_q024_three : capBase q024Cap 3 = 9 / 5 := by
  simp [capBase, capS, q024Cap, Finset.sum_Icc_succ_top]
  norm_num

/-- `d₃ = 5/4` for Q024. -/
theorem capD_q024_three : capD q024Cap 3 = 5 / 4 := by
  simp [capD, capBase, capS, q024Cap, Finset.sum_Icc_succ_top]
  norm_num

/-- `c_p = p/(p-1)` for Q024 at every `p ≥ 5`. -/
theorem capBase_q024 {p : ℕ} (hp : 5 ≤ p) : capBase q024Cap p = (p : ℝ) / ((p : ℝ) - 1) :=
  capBase_of_one _ (by omega) (q024Cap_capOneFromFive p hp)

/-- `d_p = p - 1` for Q024 at every `p ≥ 5`. -/
theorem capD_q024 {p : ℕ} (hp : 5 ≤ p) : capD q024Cap p = (p : ℝ) - 1 :=
  capD_of_one _ (by omega) (q024Cap_capOneFromFive p hp)

/-- Per-modulus form of the Q024 restriction: for a nonzero odd `d`, the exponent profile
`v_p(d) ≤ q024Cap p` (all primes) is equivalent to `27 ∤ d` and `p² ∤ d` for every prime
`p ≥ 5`. -/
theorem q024Cap_restriction_iff {d : ℕ} (hd : d ≠ 0) (hodd : Odd d) :
    (∀ p, p.Prime → d.factorization p ≤ q024Cap p) ↔
      (¬ 27 ∣ d ∧ ∀ p, p.Prime → 5 ≤ p → ¬ p ^ 2 ∣ d) := by
  have h3 : Nat.Prime 3 := by decide
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro h27
      have : (3 : ℕ) ^ 3 ∣ d := by norm_num; exact h27
      rw [h3.pow_dvd_iff_le_factorization hd] at this
      have := h 3 h3
      rw [q024Cap_three] at this
      omega
    · intro p hp h5 hdvd
      rw [hp.pow_dvd_iff_le_factorization hd] at hdvd
      have := h p hp
      rw [q024Cap_of_ne (by omega)] at this
      omega
  · rintro ⟨h27, hsq⟩ p hp
    by_cases hp3 : p = 3
    · subst hp3
      rw [q024Cap_three]
      by_contra hlt
      apply h27
      have : (3 : ℕ) ^ 3 ∣ d := (h3.pow_dvd_iff_le_factorization hd).2 (by omega)
      norm_num at this
      exact this
    · rw [q024Cap_of_ne hp3]
      by_cases hp5 : 5 ≤ p
      · by_contra hlt
        exact hsq p hp hp5 ((hp.pow_dvd_iff_le_factorization hd).2 (by omega))
      · have hp2 : p = 2 := by
          have := hp.two_le
          interval_cases p <;> first | rfl | (exfalso; revert hp; decide) | omega
        subst hp2
        have : ¬ 2 ∣ d := by
          rintro ⟨k, rfl⟩
          exact (Nat.not_even_iff_odd.2 hodd) (even_two_mul k)
        rw [Nat.factorization_eq_zero_of_not_dvd this]
        omega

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

/-! ## First law at the prime `3` (Q024, `δ₃ = 0`) -/

/-- With `C₃ = 9/5`: `P(K₃ ≥ 1) = 3/5`, `P(K₃ ≥ 2) = 1/5`, so
`P(1 + min(K₃,2) = 1, 2, 3) = (2/5, 2/5, 1/5)`, with mean `9/5` and third moment `9`. -/
theorem q024_first_law :
    min 1 ((9 / 5 : ℝ) / 3 ^ 1) = 3 / 5 ∧ min 1 ((9 / 5 : ℝ) / 3 ^ 2) = 1 / 5 ∧
    (1 - 3 / 5 : ℝ) = 2 / 5 ∧ (3 / 5 - 1 / 5 : ℝ) = 2 / 5 ∧
    (2 / 5 * 1 + 2 / 5 * 2 + 1 / 5 * 3 : ℝ) = 9 / 5 ∧
    (2 / 5 * 1 ^ 3 + 2 / 5 * 2 ^ 3 + 1 / 5 * 3 ^ 3 : ℝ) = 9 := by
  norm_num

end Capped

end SchroederCovering
