module

public import RequestProject.M5Run

/-!
# M5: the seed states satisfy the invariant (internal helper lemmas)

At the first block boundary (`5` for T1, `7` for T2/T3) the checker starts from the explicit
states `seedT1`, `seedT2`, `seedT3`. Here we prove `Inv` for them, for every truncation level
`H ≥ Hnum` and every valid schedule with `δ 3 = 0` (and `δ 5 = 0` for T3).
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-! ## Generic facts -/

lemma ev_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) (l : Meas) :
    ev (fun n => ∑ i ∈ s, F i n) l = ∑ i ∈ s, ev (F i) l := by
  induction l with
  | nil => simp
  | cons p t ih => rw [ev_cons, ih]; simp only [ev_cons, mul_sum, sum_add_distrib]

lemma cast_divS (k d : ℕ) (h : d ∣ k * S) (hd : 0 < d) :
    (((k * S) / d : ℕ) : ℝ) = k * S / d := by
  rw [Nat.cast_div h (by exact_mod_cast hd.ne')]; push_cast; ring

lemma ev_one_S (g : ℕ → ℝ) : ev g [(1, S)] = S * g 1 := by simp

section

variable (fam : Family) (δ : ℕ → ℝ) (H : ℕ)

lemma heightExpect_single {n p : ℕ} (h : processedPrimes fam n = {p}) (g : (ℕ → ℕ) → ℝ) :
    heightExpect fam δ H n g =
      ∑ a ∈ range (H + 1), mu fam δ H p a * g (fun x => if x = p then a else 0) := by
  rw [Ex.heightExpect_eq_pexp, h, Ex.pexp_singleton]
  exact Fin.sum_univ_eq_sum_range
    (fun a => mu fam δ H p a * g (fun x => if x = p then a else 0)) (H + 1)

lemma heightExpect_zero (q : ℕ) : heightExpect fam δ H q (fun _ => 0) = 0 := by
  have := Ex.pexp_const_mul H (fun p a => truncHeightMass (capConst fam δ p) p H a)
    (processedPrimes fam q) 0 (fun _ => 0)
  simp only [zero_mul] at this
  rw [Ex.heightExpect_eq_pexp, this]

lemma stageBound_trivial (hδ : ValidSchedule δ) {q : ℕ} (hq : 3 ≤ q)
    (h1 : ∀ K, cofactorCount fam q K = 1) : stageBound fam δ H q = 0 := by
  unfold stageBound
  have e : (fun K => max 0 ((cofactorCount fam q K : ℝ) - 1 - δ q * ((q : ℝ) - 2))) =
      fun _ => (0 : ℝ) := by
    funext K
    rw [h1]
    have := (hδ q).1
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    apply max_eq_left
    push_cast
    nlinarith
  rw [e, heightExpect_zero, zero_div]

lemma mu_sum_one (hδ : ValidSchedule δ) {p : ℕ} (hp : 3 ≤ p) :
    ∑ a ∈ range (H + 1), mu fam δ H p a = 1 :=
  M3.truncHeightMass_sum_range (M3.capConst_ge_one fam δ hδ p hp) p H

end

lemma cof_T1_5 (K : ℕ → ℕ) : cofactorCount .T1 5 K = 1 + min (K 3) 1 := by
  have : (range 5).filter (fun p => p.Prime ∧ 5 ≤ p) = ∅ := by decide
  simp [cofactorCount, this]

lemma cof_T2_7 (K : ℕ → ℕ) : cofactorCount .T2 7 K = 1 + K 3 := by
  have : (range 7).filter (fun p => p.Prime ∧ 7 ≤ p) = ∅ := by decide
  simp [cofactorCount, this]

lemma cof_T3_7 (K : ℕ → ℕ) : cofactorCount .T3 7 K = 1 + min (K 3) 2 + K 5 := by
  have : (range 7).filter (fun p => p.Prime ∧ 7 ≤ p) = ∅ := by decide
  simp [cofactorCount, this]

lemma cof_three (fam : Family) (K : ℕ → ℕ) : cofactorCount fam 3 K = 1 := by
  cases fam <;> simp [cofactorCount]

lemma cof_T3_5 (K : ℕ → ℕ) : cofactorCount .T3 5 K = 1 := by simp [cofactorCount]

/-! ## T1 seed (stage 5) -/

lemma law_T1_3 (δ : ℕ → ℝ) (h3 : δ 3 = 0) {H : ℕ} (hH : 1 ≤ H) (φ : ℕ → ℝ) :
    ∑ a ∈ range (H + 1), mu .T1 δ H 3 a * φ (min a 1) = φ 0 / 2 + φ 1 / 2 := by
  have hc : capConst .T1 δ 3 = 3 / 2 := by simp [capConst, baseCap, h3]
  simp only [mu, hc]
  rw [trunc_push (3 / 2) 3 φ hH]
  simp [sum_range_succ, truncHeightMass, heightSurvival]
  norm_num
  ring

lemma heightExpect_T1_5 (δ : ℕ → ℝ) (h3 : δ 3 = 0) {H : ℕ} (hH : 1 ≤ H) (G : ℕ → ℝ) :
    heightExpect .T1 δ H 5 (fun K => G (cofactorCount .T1 5 K)) = G 1 / 2 + G 2 / 2 := by
  have hp : processedPrimes .T1 5 = {3} := by decide
  rw [heightExpect_single .T1 δ H hp]
  simp only [cof_T1_5, if_true]
  exact law_T1_3 δ h3 hH (fun b => G (1 + b))

theorem seedT1_inv (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (h3 : δ 3 = 0) {H : ℕ} (hH : 1 ≤ H) :
    Inv .T1 δ H 5 seedT1 := by
  have hS := S_pos
  have hS2 : ((S / 2 : ℕ) : ℝ) = S / 2 := by
    have := cast_divS 1 2 (by norm_num [S]) (by norm_num); simpa using this
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [heightExpect_T1_5 δ h3 hH]
    have hE := expand_ev hf [(1, S)] (heights 3 3 2 1)
    have hh : heights 3 3 2 1 = [(0, S / 2), (1, S / 2)] := by decide +kernel
    rw [hh] at hE
    simp only [ev_cons, ev_nil, hS2] at hE
    simp only [seedT1]
    rw [hh, le_div_iff₀ hS]
    norm_num at hE
    nlinarith
  · rw [heightExpect_T1_5 δ h3 hH (fun n => (n : ℝ) ^ 1)]
    simp only [seedT1]
    rw [show 3 * S / 2 = (3 * S) / 2 from rfl, cast_divS 3 2 (by norm_num [S]) (by norm_num)]
    field_simp
    norm_num
  · rw [heightExpect_T1_5 δ h3 hH (fun n => (n : ℝ) ^ 3)]
    simp only [seedT1]
    rw [cast_divS 9 2 (by norm_num [S]) (by norm_num)]
    field_simp
    norm_num
  · have hs : stagePrimes .T1 (5 - 1) = {3} := by decide
    rw [hs, sum_singleton, stageBound_trivial .T1 δ H hδ le_rfl (cof_three .T1)]
    simp [seedT1]

/-! ## T2 seed (stage 7) -/

lemma heightExpect_T2_7 (δ : ℕ → ℝ) (H : ℕ) (G : ℕ → ℝ) :
    heightExpect .T2 δ H 7 (fun K => G (cofactorCount .T2 7 K)) =
      ∑ a ∈ range (H + 1), truncHeightMass (capConst .T2 δ 3) 3 H a * G (1 + a) := by
  have hp : processedPrimes .T2 7 = {3} := by decide
  rw [heightExpect_single .T2 δ H hp]
  simp only [cof_T2_7, if_true]

theorem seedT2_inv (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (h3 : δ 3 = 0) {H : ℕ} (hH : Hnum ≤ H) :
    Inv .T2 δ H 7 seedT2 := by
  have hS := S_pos
  have hc : capConst .T2 δ 3 = ((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    simp [capConst, baseCap, h3]; norm_num
  have hC1 : (1 : ℝ) ≤ (2 : ℕ) / (1 : ℕ) := by norm_num
  have hCp : ((2 : ℕ) : ℝ) / (1 : ℕ) ≤ (3 : ℕ) := by norm_num
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [heightExpect_T2_7, hc]
    have hg : AntiNN (fun a => f (1 + a)) :=
      ⟨fun a b hab => hf.1 (by omega), fun _ => hf.2.1 _⟩
    have h1 := heights_ev (p := 3) (Cn := 2) (Cd := 1) (c := Hnum) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Hnum]) hH hg
    have hE := expand_ev hf [(1, S)] (heights 3 2 1 Hnum)
    have e : ev (fun a => ev (fun n => f ((1 + a) * n)) [(1, S)]) (heights 3 2 1 Hnum) =
        S * ev (fun a => f (1 + a)) (heights 3 2 1 Hnum) := by
      rw [← ev_const_mul]; congr 1; funext a; simp
    rw [e] at hE
    have h2 := le_of_mul_le_mul_left hE hS
    simp only [seedT2]
    rw [le_div_iff₀ hS]
    linarith
  · rw [heightExpect_T2_7 δ H (fun n => (n : ℝ) ^ 1), hc]
    have := mean_le hC1 hCp (by norm_num) H
    simp only [seedT2]
    rw [show ((2 * S : ℕ) : ℝ) / S = 2 by push_cast; field_simp]
    refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
    refine sum_congr rfl fun a _ => ?_
    push_cast; ring
  · rw [heightExpect_T2_7 δ H (fun n => (n : ℝ) ^ 3), hc]
    have := cubic_le hC1 hCp (by norm_num) H
    simp only [seedT2]
    rw [cast_divS 31 2 (by norm_num [S]) (by norm_num)]
    rw [show ((31 : ℕ) : ℝ) * S / ((2 : ℕ) : ℝ) / S = 31 / 2 by push_cast; field_simp]
    refine le_trans (le_of_eq ?_) (this.trans (by norm_num))
    refine sum_congr rfl fun a _ => ?_
    push_cast; ring
  · have hs : stagePrimes .T2 (7 - 1) = {3} := by decide
    rw [hs, sum_singleton, stageBound_trivial .T2 δ H hδ le_rfl (cof_three .T2)]
    simp [seedT2]

/-! ## T3 seed (stage 7) -/

lemma heightExpect_T3_7 (δ : ℕ → ℝ) (H : ℕ) (G : ℕ → ℝ) :
    heightExpect .T3 δ H 7 (fun K => G (cofactorCount .T3 7 K)) =
      ∑ a ∈ range (H + 1), mu .T3 δ H 3 a *
        ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * G (1 + min a 2 + b) := by
  have hp : processedPrimes .T3 7 = {3} ∪ {5} := by decide
  have hd : Disjoint ({3} : Finset ℕ) {5} := by decide
  rw [Ex.heightExpect_eq_pexp, hp, Ex.pexp_union _ _ _ _ hd, Ex.pexp_singleton]
  simp only [Ex.pexp_singleton, cof_T3_7, Pi.add_apply]
  simp only [← Fin.sum_univ_eq_sum_range (n := H + 1)]
  simp

lemma law_T3_3 (δ : ℕ → ℝ) (h3 : δ 3 = 0) {H : ℕ} (hH : 2 ≤ H) (φ : ℕ → ℝ) :
    ∑ a ∈ range (H + 1), mu .T3 δ H 3 a * φ (min a 2) =
      2 / 5 * φ 0 + 2 / 5 * φ 1 + 1 / 5 * φ 2 := by
  have hc : capConst .T3 δ 3 = 9 / 5 := by simp [capConst, baseCap, h3]
  simp only [mu, hc]
  rw [trunc_push (9 / 5) 3 φ hH]
  simp [sum_range_succ, truncHeightMass, heightSurvival]
  norm_num

theorem seedT3_inv (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (h3 : δ 3 = 0) (h5 : δ 5 = 0) {H : ℕ}
    (hH : Hnum ≤ H) : Inv .T3 δ H 7 seedT3 := by
  have hS := S_pos
  have hH2 : 2 ≤ H := le_trans (by norm_num [Hnum]) hH
  have hc5 : capConst .T3 δ 5 = ((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by
    simp [capConst, baseCap, h5]; norm_num
  have hC1 : (1 : ℝ) ≤ (4 : ℕ) / (3 : ℕ) := by norm_num
  have hCp : ((4 : ℕ) : ℝ) / (3 : ℕ) ≤ (5 : ℕ) := by norm_num
  have hmu3 : ∀ a, 0 ≤ mu .T3 δ H 3 a := mu_nonneg .T3 δ H hδ le_rfl
  have hmu5 : ∀ b, 0 ≤ mu .T3 δ H 5 b := mu_nonneg .T3 δ H hδ (by norm_num)
  have hsum5 : ∑ b ∈ range (H + 1), mu .T3 δ H 5 b = 1 := mu_sum_one .T3 δ H hδ (by norm_num)
  have hmu5e : ∀ b, mu .T3 δ H 5 b = truncHeightMass (((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) 5 H b := by
    intro b; simp only [mu, hc5]
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [heightExpect_T3_7]
    -- inner bound at fixed `a`
    have hA : ∀ a, ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * f (1 + min a 2 + b) ≤
        ev (fun b => f (1 + min a 2 + b)) (heights 5 4 3 Hnum) / S := by
      intro a
      have hg : AntiNN (fun b => f (1 + min a 2 + b)) :=
        ⟨fun x y hxy => hf.1 (by omega), fun _ => hf.2.1 _⟩
      have h1 := heights_ev (p := 5) (Cn := 4) (Cd := 3) (c := Hnum) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [Hnum]) hH hg
      simp only [← hmu5e] at h1
      rw [le_div_iff₀ hS]; linarith
    -- per-`b` bound
    have hB : ∀ b, 2 / 5 * f (1 + 0 + b) + 2 / 5 * f (1 + 1 + b) + 1 / 5 * f (1 + 2 + b) ≤
        ev (fun n => f (n + b)) (expand [(1, S)] (heights 3 9 5 2)) / S := by
      intro b
      have hfb : Dec (fun n => f (n + b)) :=
        ⟨fun x y h => hf.1 (by omega), fun _ => hf.2.1 _, fun n hn => hf.2.2 _ (by omega)⟩
      have hE := expand_ev hfb [(1, S)] (heights 3 9 5 2)
      have hh : heights 3 9 5 2 = [(0, 2 * S / 5), (1, 2 * S / 5), (2, 1 * S / 5)] := by
        decide +kernel
      have e : ev (fun a => ev (fun n => (fun n => f (n + b)) ((1 + a) * n)) [(1, S)])
          (heights 3 9 5 2) = S * S * (2 / 5 * f (1 + 0 + b) + 2 / 5 * f (1 + 1 + b) +
            1 / 5 * f (1 + 2 + b)) := by
        rw [hh]
        simp only [ev_cons, ev_nil, cast_divS 2 5 (by norm_num [S]) (by norm_num),
          cast_divS 1 5 (by norm_num [S]) (by norm_num)]
        norm_num
        ring
      rw [e] at hE
      rw [le_div_iff₀ hS]
      nlinarith
    calc ∑ a ∈ range (H + 1), mu .T3 δ H 3 a *
          ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * f (1 + min a 2 + b)
        ≤ ∑ a ∈ range (H + 1), mu .T3 δ H 3 a *
          (ev (fun b => f (1 + min a 2 + b)) (heights 5 4 3 Hnum) / S) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hA a) (hmu3 a)
      _ = ev (fun b => ∑ a ∈ range (H + 1), mu .T3 δ H 3 a * f (1 + min a 2 + b))
          (heights 5 4 3 Hnum) / S := by
          rw [ev_sum, sum_div]
          refine sum_congr rfl fun a _ => ?_
          rw [ev_const_mul]; ring
      _ = ev (fun b => 2 / 5 * f (1 + 0 + b) + 2 / 5 * f (1 + 1 + b) + 1 / 5 * f (1 + 2 + b))
          (heights 5 4 3 Hnum) / S := by
          congr 2; funext b
          exact law_T3_3 δ h3 hH2 (fun c => f (1 + c + b))
      _ ≤ ev (fun b => ev (fun n => f (n + b)) (expand [(1, S)] (heights 3 9 5 2)) / S)
          (heights 5 4 3 Hnum) / S :=
          div_le_div_of_nonneg_right (ev_mono hB _) hS.le
      _ = ev (fun b => ev (fun n => f (n + b)) (expand [(1, S)] (heights 3 9 5 2)))
          (heights 5 4 3 Hnum) / S / S := by
          congr 1
          rw [show (fun b => ev (fun n => f (n + b)) (expand [(1, S)] (heights 3 9 5 2)) / S) =
            fun b => (1 / (S : ℝ)) * ev (fun n => f (n + b)) (expand [(1, S)] (heights 3 9 5 2))
            by funext b; ring, ev_const_mul]
          ring
      _ ≤ S * ev f seedT3.ν / S / S := by
          refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hS.le) hS.le
          exact expandAdd_ev hf _ _
      _ = ev f seedT3.ν / S := by field_simp
  · rw [heightExpect_T3_7 δ H (fun n => (n : ℝ) ^ 1)]
    have hm := mean_le hC1 hCp (by norm_num) H
    simp only [← hmu5e] at hm
    have hA : ∀ a, ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * ((1 + min a 2 + b : ℕ) : ℝ) ^ 1 ≤
        ((min a 2 : ℕ) : ℝ) + 4 / 3 := by
      intro a
      have e : ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * ((1 + min a 2 + b : ℕ) : ℝ) ^ 1 =
          ((min a 2 : ℕ) : ℝ) * ∑ b ∈ range (H + 1), mu .T3 δ H 5 b +
            ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * (1 + (b : ℝ)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun b _ => ?_
        push_cast; ring
      rw [e, hsum5]
      have : (4 : ℝ) / 3 = 1 + ((4 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) / ((5 : ℕ) - 1) := by norm_num
      linarith
    calc _ ≤ ∑ a ∈ range (H + 1), mu .T3 δ H 3 a * (((min a 2 : ℕ) : ℝ) + 4 / 3) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hA a) (hmu3 a)
      _ = 32 / 15 := by
          rw [law_T3_3 δ h3 hH2 (fun c => (c : ℝ) + 4 / 3)]; norm_num
      _ ≤ (seedT3.M1 : ℝ) / S := by
          simp only [seedT3]
          have := div_le_cdiv (32 * S) 15 (by norm_num)
          rw [le_div_iff₀ hS]
          push_cast at this
          linarith
  · rw [heightExpect_T3_7 δ H (fun n => (n : ℝ) ^ 3)]
    have hm := cubic_le hC1 hCp (by norm_num) H
    simp only [← hmu5e] at hm
    have hA : ∀ a, ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * ((1 + min a 2 + b : ℕ) : ℝ) ^ 3 ≤
        ((1 + min a 2 : ℕ) : ℝ) ^ 3 * (107 / 24) := by
      intro a
      have hpt : ∀ b, ((1 + min a 2 + b : ℕ) : ℝ) ^ 3 ≤
          ((1 + min a 2 : ℕ) : ℝ) ^ 3 * (1 + (b : ℝ)) ^ 3 := by
        intro b
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have : ((1 + min a 2 + b : ℕ) : ℝ) ≤ ((1 + min a 2 : ℕ) : ℝ) * ((1 + b : ℕ) : ℝ) := by
          push_cast
          have hm0 : (0 : ℝ) ≤ min (a : ℝ) 2 := le_min (by positivity) (by norm_num)
          nlinarith [mul_nonneg hm0 (Nat.cast_nonneg (α := ℝ) b)]
        push_cast at this ⊢; linarith
      calc _ ≤ ∑ b ∈ range (H + 1), mu .T3 δ H 5 b *
            (((1 + min a 2 : ℕ) : ℝ) ^ 3 * (1 + (b : ℝ)) ^ 3) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (hmu5 b)
        _ = ((1 + min a 2 : ℕ) : ℝ) ^ 3 *
            ∑ b ∈ range (H + 1), mu .T3 δ H 5 b * (1 + (b : ℝ)) ^ 3 := by
            rw [mul_sum]; refine sum_congr rfl fun b _ => ?_; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (hm.trans (le_of_eq ?_)) (by positivity)
            norm_num
    calc _ ≤ ∑ a ∈ range (H + 1), mu .T3 δ H 3 a * (((1 + min a 2 : ℕ) : ℝ) ^ 3 * (107 / 24)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hA a) (hmu3 a)
      _ = 321 / 8 := by
          rw [law_T3_3 δ h3 hH2 (fun c => ((1 + c : ℕ) : ℝ) ^ 3 * (107 / 24))]; norm_num
      _ ≤ (seedT3.M3 : ℝ) / S := by
          simp only [seedT3]
          rw [cast_divS 321 8 (by norm_num [S]) (by norm_num)]
          rw [show ((321 : ℕ) : ℝ) * S / ((8 : ℕ) : ℝ) / S = 321 / 8 by push_cast; field_simp]
  · have hs : stagePrimes .T3 (7 - 1) = {3, 5} := by decide
    rw [hs, sum_pair (by norm_num), stageBound_trivial .T3 δ H hδ le_rfl (cof_three .T3),
      stageBound_trivial .T3 δ H hδ (by norm_num) cof_T3_5]
    simp [seedT3]

end M5

end SchroederCovering
