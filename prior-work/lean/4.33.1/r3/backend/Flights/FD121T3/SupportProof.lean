module

public import Flights.FD121T3.M3Proof
public import Flights.FD121T3.SupportProposals

/-!
# Proofs of the accepted corrected support declarations (M4 inputs)

* `HeightLawV2Valid`, `HeightSurvivalV2AgreesAboveOne`, `CapConstAtLeastOne fam`;
* `TailStageBoundV2 fam` (pointwise cubic majorant of the hinge at `δ_q = 1/2`);
* `CubicMomentBoundTail` (closed form of the untruncated moment and a polynomial inequality);
* `MertensRatioFromThm8`, conditional on both Rosser–Schoenfeld Theorem 8 inequalities, which
  remain explicit hypotheses.
-/

@[expose] public section

namespace SchroederCovering

open Finset

/-! ## Height law V2 -/

lemma heightSurvivalV2_antitone {C : ℝ} (hC : 0 ≤ C) {p : ℕ} (hp : 1 ≤ p) {a b : ℕ}
    (hab : a ≤ b) : heightSurvivalV2 C p b ≤ heightSurvivalV2 C p a := by
  unfold heightSurvivalV2
  by_cases ha : a = 0
  · rw [if_pos ha]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  · rw [if_neg ha, if_neg (by omega)]
    apply min_le_min_left
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact pow_le_pow_right₀ (by exact_mod_cast hp) hab

lemma heightSurvivalV2_nonneg {C : ℝ} (hC : 0 ≤ C) (p a : ℕ) : 0 ≤ heightSurvivalV2 C p a := by
  unfold heightSurvivalV2; split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (by positivity)

/-- **PROVED.** -/
theorem heightLawV2Valid_holds : HeightLawV2Valid := by
  intro C p H hC hp
  refine ⟨fun a => ?_, ?_⟩
  · unfold truncHeightMassV2
    split_ifs
    · linarith [heightSurvivalV2_antitone hC (by omega : 1 ≤ p) (Nat.le_succ a)]
    · exact heightSurvivalV2_nonneg hC p H
    · exact le_rfl
  · have key : ∀ m, m ≤ H → ∑ a ∈ range m, truncHeightMassV2 C p H a =
        heightSurvivalV2 C p 0 - heightSurvivalV2 C p m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [sum_range_succ, ih (by omega)]
        unfold truncHeightMassV2
        rw [if_pos (by omega)]
        ring
    rw [sum_range_succ, key H le_rfl]
    unfold truncHeightMassV2
    simp [heightSurvivalV2]

/-- **PROVED.** -/
theorem heightSurvivalV2AgreesAboveOne_holds : HeightSurvivalV2AgreesAboveOne := by
  intro C p a hC
  unfold heightSurvivalV2 heightSurvival
  split_ifs with ha
  · subst ha; simp [hC]
  · rfl

/-- **PROVED** (for each family). -/
theorem capConstAtLeastOne_holds (fam : Family) : CapConstAtLeastOne fam :=
  fun δ p hδ _ hp3 => M3.capConst_ge_one fam δ hδ p hp3

/-! ## Tail-stage comparison -/

lemma heightExpect_mono (fam : Family) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H q : ℕ)
    {f g : (ℕ → ℕ) → ℝ} (hfg : ∀ K, f K ≤ g K) :
    heightExpect fam δ H q f ≤ heightExpect fam δ H q g := by
  unfold heightExpect
  refine sum_le_sum (fun K _ => mul_le_mul_of_nonneg_left (hfg _) (prod_nonneg (fun p _ => ?_)))
  have h3 := M3.mem_processed_ge_three p.2
  exact M3.truncHeightMass_nonneg (by linarith [M3.capConst_ge_one fam δ hδ p.1 h3]) (by omega) _ _

lemma heightExpect_const_mul (fam : Family) (δ : ℕ → ℝ) (H q : ℕ) (c : ℝ)
    (g : (ℕ → ℕ) → ℝ) :
    heightExpect fam δ H q (fun K => c * g K) = c * heightExpect fam δ H q g := by
  unfold heightExpect
  rw [mul_sum]
  refine sum_congr rfl (fun K _ => ?_)
  ring

/-- `(x - 1 - d/2)_+ ≤ (16/27) x³/d²` for `x ≥ 0`, `d > 0`. -/
lemma hinge_cubic (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) :
    max 0 (x - 1 - 1 / 2 * d) ≤ 16 / 27 * x ^ 3 / d ^ 2 := by
  have hd2 : 0 < d ^ 2 := by positivity
  rw [le_div_iff₀ hd2]
  rcases le_total (x - 1 - 1 / 2 * d) 0 with h | h
  · rw [max_eq_left h, zero_mul]; positivity
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (4 * x - 3 * d), mul_nonneg (sq_nonneg (4 * x - 3 * d))
      (by linarith : (0 : ℝ) ≤ x + 3 / 2 * d)]

/-- **PROVED** (for each family). -/
theorem tailStageBoundV2_holds (fam : Family) : TailStageBoundV2 fam := by
  intro δ H q _ hq3 hδ hδq
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have hd : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  unfold stageBound
  rw [hδq]
  have hpt : ∀ K, max 0 ((cofactorCount fam q K : ℝ) - 1 - 1 / 2 * ((q : ℝ) - 2)) ≤
      16 / 27 / ((q : ℝ) - 2) ^ 2 * (cofactorCount fam q K : ℝ) ^ 3 := by
    intro K
    have := hinge_cubic (cofactorCount fam q K : ℝ) ((q : ℝ) - 2) (by positivity) hd
    calc _ ≤ 16 / 27 * (cofactorCount fam q K : ℝ) ^ 3 / ((q : ℝ) - 2) ^ 2 := this
      _ = _ := by ring
  have h1 := heightExpect_mono fam δ hδ H q hpt
  rw [heightExpect_const_mul] at h1
  have hE := M3.heightExpect_nonneg fam δ hδ H q (fun K => (cofactorCount fam q K : ℝ) ^ 3)
    (fun K => by positivity)
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have e : (16 / 27 / ((q : ℝ) - 2) ^ 2 *
      heightExpect fam δ H q fun K => (cofactorCount fam q K : ℝ) ^ 3) * ((q : ℝ) - 2) ^ 3 =
      (32 / 27 * heightExpect fam δ H q fun K => (cofactorCount fam q K : ℝ) ^ 3) *
        (((q : ℝ) - 2) * (1 - 1 / 2)) := by
    field_simp; ring
  calc _ ≤ (16 / 27 / ((q : ℝ) - 2) ^ 2 *
        heightExpect fam δ H q fun K => (cofactorCount fam q K : ℝ) ^ 3) * ((q : ℝ) - 2) ^ 3 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := e

/-! ## Cubic moment bound -/

/-- Abel summation for the truncated height law. -/
lemma abel_trunc (s φ : ℕ → ℝ) (H : ℕ) :
    ∑ a ∈ range H, (s a - s (a + 1)) * φ a + s H * φ H =
      s 0 * φ 0 + ∑ a ∈ range H, s (a + 1) * (φ (a + 1) - φ a) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [ih]

/-- Tail potential `G(a) = (A a² + B a + C)/p^a` with `G(a) - G(a+1) = f(a+1)`. -/
noncomputable def tailPot (p : ℝ) (a : ℕ) : ℝ :=
  (3 / (p - 1) * (a : ℝ) ^ 2 + (9 * p - 3) / (p - 1) ^ 2 * a +
    (7 * p ^ 2 - 2 * p + 1) / (p - 1) ^ 3) / p ^ a

lemma tailPot_step (p : ℝ) (hp : 2 ≤ p) (a : ℕ) :
    tailPot p a - tailPot p (a + 1) =
      (3 * ((a : ℝ) + 1) ^ 2 + 3 * ((a : ℝ) + 1) + 1) / p ^ (a + 1) := by
  unfold tailPot
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma tailPot_nonneg (p : ℝ) (hp : 2 ≤ p) (a : ℕ) : 0 ≤ tailPot p a := by
  unfold tailPot
  have h1 : 0 < p - 1 := by linarith
  have : 0 ≤ 7 * p ^ 2 - 2 * p + 1 := by nlinarith
  have : 0 ≤ 9 * p - 3 := by linarith
  positivity

lemma partial_moment_sum (p : ℝ) (hp : 2 ≤ p) (H : ℕ) :
    ∑ a ∈ range H, (3 * ((a : ℝ) + 1) ^ 2 + 3 * ((a : ℝ) + 1) + 1) / p ^ (a + 1) ≤
      (7 * p ^ 2 - 2 * p + 1) / (p - 1) ^ 3 := by
  have key : ∀ H, ∑ a ∈ range H, (3 * ((a : ℝ) + 1) ^ 2 + 3 * ((a : ℝ) + 1) + 1) / p ^ (a + 1) +
      tailPot p H = tailPot p 0 := by
    intro H
    induction H with
    | zero => simp
    | succ H ih =>
      rw [sum_range_succ]
      have := tailPot_step p hp H
      linarith
  have h0 : tailPot p 0 = (7 * p ^ 2 - 2 * p + 1) / (p - 1) ^ 3 := by
    unfold tailPot; simp
  have := key H
  have := tailPot_nonneg p hp H
  linarith

/-- The polynomial inequality `(p² + 10p + 1)(p-1)^12 ≤ p^13 (p-2)` for `p ≥ 3`. -/
lemma cubic_poly_ineq (p : ℝ) (hp : 3 ≤ p) :
    (p ^ 2 + 10 * p + 1) * (p - 1) ^ 12 ≤ p ^ 13 * (p - 2) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ p = t + 3 := ⟨p - 3, by linarith, by ring⟩
  have e : (t + 3) ^ 13 * (t + 3 - 2) - ((t + 3) ^ 2 + 10 * (t + 3) + 1) * (t + 3 - 1) ^ 12 =
      1430483 + 7454480 * t + 17625527 * t ^ 2 + 25093960 * t ^ 3 + 24022735 * t ^ 4 +
        16322152 * t ^ 5 + 8082723 * t ^ 6 + 2942544 * t ^ 7 + 782265 * t ^ 8 +
        148192 * t ^ 9 + 18997 * t ^ 10 + 1480 * t ^ 11 + 53 * t ^ 12 := by ring
  have : 0 ≤ 1430483 + 7454480 * t + 17625527 * t ^ 2 + 25093960 * t ^ 3 + 24022735 * t ^ 4 +
        16322152 * t ^ 5 + 8082723 * t ^ 6 + 2942544 * t ^ 7 + 782265 * t ^ 8 +
        148192 * t ^ 9 + 18997 * t ^ 10 + 1480 * t ^ 11 + 53 * t ^ 12 := by positivity
  linarith

/-- **PROVED.** -/
theorem cubicMomentBoundTail_holds : CubicMomentBoundTail := by
  intro p H _ hp5
  unfold CubicMomentBound
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  set C : ℝ := 2 * ((p : ℝ) - 1) / ((p : ℝ) - 2) with hCdef
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hC1 : 1 ≤ C := by rw [hCdef, le_div_iff₀ hp2]; linarith
  have hCp : C ≤ p := by rw [hCdef, div_le_iff₀ hp2]; nlinarith
  -- survival values
  have hs0 : heightSurvival C p 0 = 1 := M3.heightSurvival_zero hC1 p
  have hsa : ∀ a, heightSurvival C p (a + 1) = C / (p : ℝ) ^ (a + 1) := by
    intro a
    unfold heightSurvival
    apply min_eq_right
    rw [div_le_one (by positivity)]
    calc C ≤ p := hCp
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (a + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  -- Abel summation
  have habel : ∑ a ∈ range (H + 1), truncHeightMass C p H a * (1 + (a : ℝ)) ^ 3 =
      1 + C * ∑ a ∈ range H, (3 * ((a : ℝ) + 1) ^ 2 + 3 * ((a : ℝ) + 1) + 1) /
        (p : ℝ) ^ (a + 1) := by
    rw [sum_range_succ]
    have h1 : ∑ a ∈ range H, truncHeightMass C p H a * (1 + (a : ℝ)) ^ 3 =
        ∑ a ∈ range H, (heightSurvival C p a - heightSurvival C p (a + 1)) *
          (1 + (a : ℝ)) ^ 3 := by
      refine sum_congr rfl (fun a ha => ?_)
      unfold truncHeightMass; rw [if_pos (mem_range.1 ha)]
    have h2 : truncHeightMass C p H H = heightSurvival C p H := by
      unfold truncHeightMass; simp
    rw [h1, h2]
    rw [abel_trunc (fun a => heightSurvival C p a) (fun a => (1 + (a : ℝ)) ^ 3) H]
    simp only [hs0, hsa]
    rw [mul_sum]
    congr 1
    · simp
    · refine sum_congr rfl (fun a _ => ?_)
      push_cast
      ring
  rw [habel]
  have hpart := partial_moment_sum p (by linarith) H
  have hclosed : 1 + C * ((7 * (p : ℝ) ^ 2 - 2 * p + 1) / ((p : ℝ) - 1) ^ 3) =
      (p : ℝ) * ((p : ℝ) ^ 2 + 10 * p + 1) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by
    rw [hCdef]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hC0 : 0 ≤ C := by linarith
  calc 1 + C * ∑ a ∈ range H, (3 * ((a : ℝ) + 1) ^ 2 + 3 * ((a : ℝ) + 1) + 1) /
        (p : ℝ) ^ (a + 1)
      ≤ 1 + C * ((7 * (p : ℝ) ^ 2 - 2 * p + 1) / ((p : ℝ) - 1) ^ 3) := by
        have := mul_le_mul_of_nonneg_left hpart hC0; linarith
    _ = (p : ℝ) * ((p : ℝ) ^ 2 + 10 * p + 1) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := hclosed
    _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 14 := by
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have := cubic_poly_ineq (p : ℝ) (by linarith)
        have e1 : (p : ℝ) * ((p : ℝ) ^ 2 + 10 * p + 1) * ((p : ℝ) - 1) ^ 14 =
            ((p : ℝ) * ((p : ℝ) - 1) ^ 2) * (((p : ℝ) ^ 2 + 10 * p + 1) * ((p : ℝ) - 1) ^ 12) := by
          ring
        have e2 : (p : ℝ) ^ 14 * (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) =
            ((p : ℝ) * ((p : ℝ) - 1) ^ 2) * ((p : ℝ) ^ 13 * ((p : ℝ) - 2)) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ## Prime-product ratio from Rosser–Schoenfeld Theorem 8 (conditional) -/

lemma mertensProduct_pos (x : ℝ) : 0 < mertensProduct x := by
  unfold mertensProduct
  apply prod_pos
  intro p hp
  have := (mem_filter.1 hp).2.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  apply div_pos <;> linarith

lemma mertensProduct_split (B T : ℝ) (hB : 0 ≤ B) (hBT : B ≤ T) :
    mertensProduct T = mertensProduct B *
      ∏ p ∈ (range (⌊T⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)),
        ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  unfold mertensProduct
  have hfl : ⌊B⌋₊ ≤ ⌊T⌋₊ := Nat.floor_le_floor hBT
  have hsplit : (range (⌊T⌋₊ + 1)).filter Nat.Prime =
      (range (⌊B⌋₊ + 1)).filter Nat.Prime ∪
        (range (⌊T⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)) := by
    ext p
    simp only [mem_filter, mem_range, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hpB : (p : ℝ) ≤ B
      · left; exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpB), h2⟩
      · right; exact ⟨h1, h2, lt_of_not_ge hpB⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h1, h2⟩
  have hdisj : Disjoint ((range (⌊B⌋₊ + 1)).filter Nat.Prime)
      ((range (⌊T⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ))) := by
    rw [disjoint_left]
    intro p h1 h2
    simp only [mem_filter, mem_range] at h1 h2
    have : (p : ℝ) ≤ B := by
      have := Nat.le_of_lt_succ h1.1
      exact (Nat.cast_le.2 this).trans (Nat.floor_le hB)
    linarith [h2.2.2]
  rw [hsplit, prod_union hdisj]

/-- **PROVED (conditional on both Theorem 8 inequalities, which stay hypotheses).** -/
theorem mertensRatioFromThm8_holds : MertensRatioFromThm8 := by
  intro hL hU B T hB hBT
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hsplit := mertensProduct_split B T hB0 hBT
  set R := ∏ p ∈ (range (⌊T⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ B < (p : ℝ)),
    ((p : ℝ) / ((p : ℝ) - 1))
  have hPB := mertensProduct_pos B
  have hR : 0 < R := by
    apply prod_pos
    intro p hp
    have := (mem_filter.1 hp).2.1.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    apply div_pos <;> linarith
  -- logarithms
  have he : Real.exp 1 < B := by
    have := Real.exp_one_lt_d9; linarith
  have hL1 : 1 < Real.log B := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact he
  have hLT : Real.log B ≤ Real.log T := Real.log_le_log (by linarith) hBT
  set L := Real.log B
  set LT := Real.log T
  have hEγ : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  set E := Real.exp Real.eulerMascheroniConstant
  have hlow := hL B (by linarith)
  have hup := hU T (by linarith)
  -- `R · E L (1 - 1/(2L²)) < E LT (1 + 1/(2L²))`
  have hL2 : 0 < 2 * L ^ 2 - 1 := by nlinarith
  have hcorr : 1 + 1 / (2 * LT ^ 2) ≤ 1 + 1 / (2 * L ^ 2) := by
    have : 2 * L ^ 2 ≤ 2 * LT ^ 2 := by nlinarith
    have := one_div_le_one_div_of_le (by nlinarith) this
    linarith
  have hmain : R * (E * L * (1 - 1 / (2 * L ^ 2))) < E * LT * (1 + 1 / (2 * L ^ 2)) := by
    have h1 : R * (E * L * (1 - 1 / (2 * L ^ 2))) < R * mertensProduct B :=
      mul_lt_mul_of_pos_left hlow hR
    have h2 : R * mertensProduct B = mertensProduct T := by rw [hsplit]; ring
    have h3 : E * LT * (1 + 1 / (2 * LT ^ 2)) ≤ E * LT * (1 + 1 / (2 * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hcorr (mul_nonneg hEγ.le (by linarith))
    linarith
  have hpos : 0 < E * L * (1 - 1 / (2 * L ^ 2)) := by
    have : 1 / (2 * L ^ 2) < 1 := by
      rw [div_lt_one (by nlinarith)]; nlinarith
    have : 0 < L := by linarith
    have : 0 < 1 - 1 / (2 * L ^ 2) := by linarith
    positivity
  have hR' : R ≤ E * LT * (1 + 1 / (2 * L ^ 2)) / (E * L * (1 - 1 / (2 * L ^ 2))) := by
    rw [le_div_iff₀ hpos]; exact hmain.le
  refine hR'.trans (le_of_eq ?_)
  have : L ≠ 0 := by linarith
  have : 2 * L ^ 2 - 1 ≠ 0 := hL2.ne'
  field_simp

end SchroederCovering
