module

public import Flights.FD121T3.M5ListSound
public import Flights.FD121T3.Expect

/-!
# M5: single-coordinate height-law facts (internal helper lemmas)

For a cap constant `C` with `1 ≤ C ≤ p` the truncated law at level `H` has
`P(K = 0) = 1 - C/p`, `P(K = a) = C/p^a - C/p^{a+1}` (`1 ≤ a < H`), `P(K = H) = C/p^H`.
* `trunc_push`: the law of `min(K, c)` under truncation `H ≥ c` is the truncation at `c`;
* `heights_ev`: the checker's rounded masses dominate the law against antitone tests;
* mean and third-moment bounds uniform in `H`; rounding of the checker's updates.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-! ## Truncation pushforward (any survival function) -/

lemma trunc_push (C : ℝ) (p : ℕ) (g : ℕ → ℝ) {c H : ℕ} (hcH : c ≤ H) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * g (min a c) =
      ∑ b ∈ range (c + 1), truncHeightMass C p c b * g b := by
  induction H, hcH using Nat.le_induction with
  | base =>
    refine sum_congr rfl fun a ha => ?_
    rw [min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 ha))]
  | succ H hcH ih =>
    rw [← ih, Finset.sum_range_succ _ (H + 1), Finset.sum_range_succ _ H,
      Finset.sum_range_succ (fun a => truncHeightMass C p H a * g (min a c)) H]
    have e : ∀ a ∈ range H, truncHeightMass C p (H + 1) a = truncHeightMass C p H a := by
      intro a ha
      have := mem_range.1 ha
      unfold truncHeightMass
      rw [if_pos (by omega), if_pos this]
    rw [sum_congr rfl (fun a ha => by rw [e a ha])]
    have h1 : truncHeightMass C p (H + 1) H =
        heightSurvival C p H - heightSurvival C p (H + 1) := by
      unfold truncHeightMass; rw [if_pos (by omega)]
    have h2 : truncHeightMass C p (H + 1) (H + 1) = heightSurvival C p (H + 1) := by
      unfold truncHeightMass; simp
    have h3 : truncHeightMass C p H H = heightSurvival C p H := by
      unfold truncHeightMass; simp
    rw [h1, h2, h3, min_eq_right hcH, min_eq_right (by omega)]
    ring

/-! ## Explicit survival values -/

lemma surv_succ {C : ℝ} {p : ℕ} (hCp : C ≤ p) (hp : 1 ≤ p) (a : ℕ) :
    heightSurvival C p (a + 1) = C / (p : ℝ) ^ (a + 1) := by
  unfold heightSurvival
  apply min_eq_right
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_one (by positivity)]
  calc C ≤ p := hCp
    _ = (p : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (p : ℝ) ^ (a + 1) := pow_le_pow_right₀ hp' (by omega)

lemma mass_zero {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p) (hp : 1 ≤ p) {H : ℕ} (hH : 1 ≤ H) :
    truncHeightMass C p H 0 = 1 - C / p := by
  unfold truncHeightMass
  rw [if_pos (by omega), M3.heightSurvival_zero hC1, surv_succ hCp hp 0]
  simp

lemma mass_mid {C : ℝ} {p : ℕ} (hCp : C ≤ p) (hp : 1 ≤ p) {H a : ℕ}
    (ha : a + 1 < H) :
    truncHeightMass C p H (a + 1) = C / (p : ℝ) ^ (a + 1) - C / (p : ℝ) ^ (a + 2) := by
  unfold truncHeightMass
  rw [if_pos ha, surv_succ hCp hp a, surv_succ hCp hp (a + 1)]

lemma mass_top {C : ℝ} {p : ℕ} (hCp : C ≤ p) (hp : 1 ≤ p) (a : ℕ) :
    truncHeightMass C p (a + 1) (a + 1) = C / (p : ℝ) ^ (a + 1) := by
  unfold truncHeightMass
  simp only [lt_irrefl, if_false, if_true]
  exact surv_succ hCp hp a

/-! ## Rounded masses of the checker -/

lemma cast_sub_one {p : ℕ} (hp : 1 ≤ p) : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.cast_sub hp]; simp

lemma hlist_ev {p Cn Cd : ℕ} (hCd : 0 < Cd) (hp : 2 ≤ p) {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n)
    (k i : ℕ) :
    S * (∑ j ∈ range k, ((Cn : ℝ) / Cd / (p : ℝ) ^ (i + j) - (Cn : ℝ) / Cd / (p : ℝ) ^ (i + j + 1))
        * g (i + j) + (Cn : ℝ) / Cd / (p : ℝ) ^ (i + k) * g (i + k)) ≤
      ev g (hlist p Cn Cd k i) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hCd' : (0 : ℝ) < Cd := by exact_mod_cast hCd
  induction k generalizing i with
  | zero =>
    have e : hlist p Cn Cd 0 i = [(i, cdiv (S * Cn) (Cd * p ^ i))] := rfl
    rw [e, ev_cons, ev_nil, add_zero]
    simp only [range_zero, sum_empty, zero_add, add_zero]
    have h := div_le_cdiv (S * Cn) (Cd * p ^ i) (by positivity)
    push_cast at h
    have hg := hg0 i
    calc (S : ℝ) * ((Cn : ℝ) / Cd / (p : ℝ) ^ i * g i)
        = (S * Cn : ℝ) / (Cd * (p : ℝ) ^ i) * g i := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h hg
  | succ k ih =>
    have e : hlist p Cn Cd (k + 1) i =
        (i, cdiv (S * Cn * (p - 1)) (Cd * p ^ (i + 1))) :: hlist p Cn Cd k (i + 1) := rfl
    rw [e, ev_cons, sum_range_succ']
    have hk := ih (i + 1)
    have h := div_le_cdiv (S * Cn * (p - 1)) (Cd * p ^ (i + 1)) (by positivity)
    push_cast at h
    rw [cast_sub_one (by omega)] at h
    have hg := hg0 i
    have key : (S : ℝ) * (((Cn : ℝ) / Cd / (p : ℝ) ^ (i + 0) -
        (Cn : ℝ) / Cd / (p : ℝ) ^ (i + 0 + 1)) * g (i + 0)) =
        (S * Cn * ((p : ℝ) - 1)) / (Cd * (p : ℝ) ^ (i + 1)) * g i := by
      simp only [add_zero]
      rw [pow_succ]
      field_simp
    have e1 : ∑ j ∈ range k, ((Cn : ℝ) / Cd / (p : ℝ) ^ (i + (j + 1)) -
        (Cn : ℝ) / Cd / (p : ℝ) ^ (i + (j + 1) + 1)) * g (i + (j + 1)) =
        ∑ j ∈ range k, ((Cn : ℝ) / Cd / (p : ℝ) ^ (i + 1 + j) -
        (Cn : ℝ) / Cd / (p : ℝ) ^ (i + 1 + j + 1)) * g (i + 1 + j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) = i + 1 + j from by omega]
    rw [e1, show i + (k + 1) = i + 1 + k from by omega]
    have := mul_le_mul_of_nonneg_right h hg
    nlinarith [key, hk, this]

lemma heights_law_eq {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p) (hp : 1 ≤ p) (g : ℕ → ℝ)
    (c : ℕ) :
    ∑ b ∈ range (c + 2), truncHeightMass C p (c + 1) b * g b =
      (1 - C / p) * g 0 + (∑ j ∈ range c, (C / (p : ℝ) ^ (1 + j) - C / (p : ℝ) ^ (1 + j + 1)) *
        g (1 + j) + C / (p : ℝ) ^ (1 + c) * g (1 + c)) := by
  rw [sum_range_succ, sum_range_succ', mass_top hCp hp c,
    mass_zero hC1 hCp hp (by omega)]
  have : ∀ j ∈ range c, truncHeightMass C p (c + 1) (j + 1) * g (j + 1) =
      (C / (p : ℝ) ^ (1 + j) - C / (p : ℝ) ^ (1 + j + 1)) * g (1 + j) := by
    intro j hj
    rw [mass_mid hCp hp (by have := mem_range.1 hj; omega)]
    rw [add_comm 1 j]
  rw [sum_congr rfl this, add_comm 1 c]
  ring

/-- The checker's rounded height masses dominate the truncated law (antitone tests). -/
lemma heights_ev {p Cn Cd c H : ℕ} (hCd : 0 < Cd) (hC1 : Cd ≤ Cn) (hCp : Cn ≤ p * Cd)
    (hp : 2 ≤ p) (hc : 1 ≤ c) (hcH : c ≤ H) {g : ℕ → ℝ} (hg : AntiNN g) :
    S * ∑ a ∈ range (H + 1), truncHeightMass ((Cn : ℝ) / Cd) p H a * g a ≤
      ev g (heights p Cn Cd c) := by
  have hCd' : (0 : ℝ) < Cd := by exact_mod_cast hCd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set C : ℝ := (Cn : ℝ) / Cd with hC
  have hC1' : 1 ≤ C := by rw [hC, le_div_iff₀ hCd', one_mul]; exact_mod_cast hC1
  have hCp' : C ≤ p := by
    rw [hC, div_le_iff₀ hCd']; exact_mod_cast hCp
  have hm0 : ∀ a, 0 ≤ truncHeightMass C p H a :=
    fun a => M3.truncHeightMass_nonneg (by linarith) (by omega) H a
  have step1 : ∑ a ∈ range (H + 1), truncHeightMass C p H a * g a ≤
      ∑ a ∈ range (H + 1), truncHeightMass C p H a * g (min a c) :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg.1 (min_le_left a c)) (hm0 a)
  rw [trunc_push C p g hcH] at step1
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [heights_law_eq hC1' hCp' (by omega) g c'] at step1
  have e : heights p Cn Cd (c' + 1) =
      (0, cdiv (S * (p * Cd - Cn)) (p * Cd)) :: hlist p Cn Cd c' 1 := rfl
  rw [e, ev_cons]
  have hh := hlist_ev (Cn := Cn) hCd hp hg.2 c' 1
  have h0 := div_le_cdiv (S * (p * Cd - Cn)) (p * Cd) (by positivity)
  rw [Nat.cast_mul, Nat.cast_sub hCp] at h0
  push_cast at h0
  have k0 : (S : ℝ) * ((1 - C / p) * g 0) = (S * (p * Cd - Cn) : ℝ) / (p * Cd) * g 0 := by
    rw [hC]; field_simp
  have := mul_le_mul_of_nonneg_right h0 (hg.2 0)
  have hS := S_pos
  nlinarith [mul_le_mul_of_nonneg_left step1 hS.le]

/-! ## Mean and third moment, uniform in the truncation -/

lemma geom_partial (p : ℝ) (hp : 2 ≤ p) (H : ℕ) :
    ∑ a ∈ range H, 1 / p ^ (a + 1) ≤ 1 / (p - 1) := by
  have key : ∀ H, ∑ a ∈ range H, 1 / p ^ (a + 1) + 1 / ((p - 1) * p ^ H) = 1 / (p - 1) := by
    intro H
    induction H with
    | zero => simp
    | succ H ih =>
      rw [sum_range_succ, ← ih]
      have : p - 1 ≠ 0 := by linarith
      have : p ≠ 0 := by linarith
      field_simp
      ring
  have := key H
  have : 0 ≤ 1 / ((p - 1) * p ^ H) := by
    have : 0 < p - 1 := by linarith
    positivity
  linarith

lemma abel_form {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p) (hp : 1 ≤ p) (H : ℕ)
    (φ : ℕ → ℝ) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * φ a =
      φ 0 + ∑ a ∈ range H, C / (p : ℝ) ^ (a + 1) * (φ (a + 1) - φ a) := by
  rw [sum_range_succ]
  have h1 : ∑ a ∈ range H, truncHeightMass C p H a * φ a =
      ∑ a ∈ range H, (heightSurvival C p a - heightSurvival C p (a + 1)) * φ a := by
    refine sum_congr rfl (fun a ha => ?_)
    unfold truncHeightMass; rw [if_pos (mem_range.1 ha)]
  have h2 : truncHeightMass C p H H = heightSurvival C p H := by
    unfold truncHeightMass; simp
  rw [h1, h2, abel_trunc (fun a => heightSurvival C p a) φ H, M3.heightSurvival_zero hC1]
  simp only [one_mul]
  congr 1
  refine sum_congr rfl (fun a _ => ?_)
  rw [surv_succ hCp hp a]

lemma mean_le {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p) (hp : 2 ≤ p) (H : ℕ) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * (1 + (a : ℝ)) ≤ 1 + C / ((p : ℝ) - 1) := by
  rw [abel_form hC1 hCp (by omega) H]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have e : ∑ a ∈ range H, C / (p : ℝ) ^ (a + 1) * ((1 + ((a + 1 : ℕ) : ℝ)) - (1 + (a : ℝ))) =
      C * ∑ a ∈ range H, 1 / (p : ℝ) ^ (a + 1) := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_; push_cast; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (geom_partial (p : ℝ) hp' H) (by linarith : (0 : ℝ) ≤ C)
  simp only [Nat.cast_zero, add_zero]
  have e2 : C * (1 / ((p : ℝ) - 1)) = C / ((p : ℝ) - 1) := by ring
  linarith

lemma cubic_le {C : ℝ} (hC1 : 1 ≤ C) {p : ℕ} (hCp : C ≤ p) (hp : 2 ≤ p) (H : ℕ) :
    ∑ a ∈ range (H + 1), truncHeightMass C p H a * (1 + (a : ℝ)) ^ 3 ≤
      1 + C * ((7 * (p : ℝ) ^ 2 - 2 * p + 1) / ((p : ℝ) - 1) ^ 3) := by
  rw [abel_form hC1 hCp (by omega) H]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have e : ∑ a ∈ range H, C / (p : ℝ) ^ (a + 1) *
      ((1 + ((a + 1 : ℕ) : ℝ)) ^ 3 - (1 + (a : ℝ)) ^ 3) =
      C * ∑ a ∈ range H, (3 * ((a : ℝ) + 1) ^ 2 + 3 * ((a : ℝ) + 1) + 1) / (p : ℝ) ^ (a + 1) := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_; push_cast; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (partial_moment_sum (p : ℝ) hp' H)
    (by linarith : (0 : ℝ) ≤ C)
  simp only [Nat.cast_zero, add_zero, one_pow]
  linarith

/-! ## Rounding of the checker's mean and third-moment updates -/

lemma m1Step_ge (M1 n Cn Cd : ℕ) (hCd : 0 < Cd) (hn : 2 ≤ n) :
    (M1 : ℝ) * (1 + (Cn : ℝ) / Cd / ((n : ℝ) - 1)) ≤ m1Step M1 n Cn Cd := by
  unfold m1Step
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := div_le_cdiv (M1 * (Cd * (n - 1) + Cn)) (Cd * (n - 1)) (Nat.mul_pos hCd (by omega))
  push_cast at h
  rw [cast_sub_one (by omega)] at h
  have hCd' : (0 : ℝ) < Cd := by exact_mod_cast hCd
  calc (M1 : ℝ) * (1 + (Cn : ℝ) / Cd / ((n : ℝ) - 1))
      = (M1 : ℝ) * (Cd * ((n : ℝ) - 1) + Cn) / (Cd * ((n : ℝ) - 1)) := by
        field_simp
    _ ≤ _ := h

lemma m3Step_ge (M3 n Cn Cd : ℕ) (hCd : 0 < Cd) (hn : 2 ≤ n) :
    (M3 : ℝ) * (1 + (Cn : ℝ) / Cd * ((7 * (n : ℝ) ^ 2 - 2 * n + 1) / ((n : ℝ) - 1) ^ 3)) ≤
      m3Step M3 n Cn Cd := by
  unfold m3Step
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : 0 < Cd * (n - 1) ^ 3 := Nat.mul_pos hCd (pow_pos (by omega) 3)
  have h := div_le_cdiv (M3 * (Cd * (n - 1) ^ 3 + Cn * (7 * n ^ 2 - 2 * n + 1)))
    (Cd * (n - 1) ^ 3) hpos
  have h7 : 2 * n ≤ 7 * n ^ 2 := by nlinarith
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_sub h7] at h
  push_cast at h
  rw [cast_sub_one (by omega)] at h
  have hCd' : (0 : ℝ) < Cd := by exact_mod_cast hCd
  calc (M3 : ℝ) * (1 + (Cn : ℝ) / Cd * ((7 * (n : ℝ) ^ 2 - 2 * n + 1) / ((n : ℝ) - 1) ^ 3))
      = (M3 : ℝ) * (Cd * ((n : ℝ) - 1) ^ 3 + Cn * (7 * (n : ℝ) ^ 2 - 2 * n + 1)) /
          (Cd * ((n : ℝ) - 1) ^ 3) := by
        field_simp
    _ ≤ _ := h

end M5

end SchroederCovering
