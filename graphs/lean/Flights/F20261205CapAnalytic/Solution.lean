import Flights.F20261205CapAnalytic.Target

namespace E7

private lemma dyadic_hundred_le_pow (k : ℕ) (hk : 15 ≤ k) : 100 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [pow_succ']
      omega

private lemma tail_prime_bounds (p : ℕ) (hp : 60000 < p) :
    survivorTailLB ≤ tailSurvivor p ∧ 0 < tailC1 p ∧ tailC1 p < tailC1UB ∧ tailC1UB < 45 / 352 := by
  have hk_ge : 15 ≤ Nat.log 2 p := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    omega
  have hdyad : 100 * Nat.log 2 p ≤ 2 ^ Nat.log 2 p := dyadic_hundred_le_pow _ hk_ge
  have hpow_le : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  have ha_le_nat : 100 * (Nat.log 2 p - 1) ≤ p := by omega
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
    linarith
  have hp_gt_60000 : (60000 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hterm1 : ((Nat.log 2 p - 1 : ℕ) : ℚ) / (p : ℚ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℚ) < 100)]
    have hq : (100 : ℚ) * ((Nat.log 2 p - 1 : ℕ) : ℚ) ≤ (p : ℚ) := by exact_mod_cast ha_le_nat
    linarith
  have hterm2 : 1 / ((p : ℚ) * ((p : ℚ) - 1)) ≤ 1 / (60000 * 59999) := by
    have hden_le : (60000 : ℚ) * 59999 ≤ (p : ℚ) * ((p : ℚ) - 1) := by nlinarith
    have hden_pos : (0 : ℚ) < 60000 * 59999 := by norm_num
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hsurv_le : survivorTailLB ≤ tailSurvivor p := by
    unfold survivorTailLB tailSurvivor
    linarith
  have hsurv_lb_pos : (0 : ℚ) < survivorTailLB := by
    unfold survivorTailLB
    norm_num
  have hsurv_pos : (0 : ℚ) < tailSurvivor p := lt_of_lt_of_le hsurv_lb_pos hsurv_le
  have h1md_pos : (0 : ℚ) < 1 - 89 / 200 := by norm_num
  have hc1_pos : 0 < tailC1 p := by
    unfold tailC1
    exact div_pos (div_pos one_pos hp_pos) (mul_pos hsurv_pos h1md_pos)
  have hgamma_bound : 1 / (tailSurvivor p * (1 - 89 / 200)) ≤ gammaTailUB := by
    unfold gammaTailUB
    exact one_div_le_one_div_of_le (mul_pos hsurv_lb_pos h1md_pos)
      (mul_le_mul_of_nonneg_right hsurv_le h1md_pos.le)
  have hgamma_pos : 0 < gammaTailUB := by
    unfold gammaTailUB survivorTailLB
    norm_num
  have hc1_lt : tailC1 p < tailC1UB := by
    unfold tailC1 tailC1UB
    have hrewrite : (1 / (p : ℚ)) / (tailSurvivor p * (1 - 89 / 200)) =
        (1 / (tailSurvivor p * (1 - 89 / 200))) / (p : ℚ) := by
      field_simp [hp_pos.ne', (mul_pos hsurv_pos h1md_pos).ne']
    rw [hrewrite]
    calc
      (1 / (tailSurvivor p * (1 - 89 / 200))) / (p : ℚ)
          ≤ gammaTailUB / (p : ℚ) := div_le_div_of_nonneg_right hgamma_bound hp_pos.le
      _ < gammaTailUB / 60000 :=
          div_lt_div_of_pos_left hgamma_pos (by norm_num) hp_gt_60000
  have htail_lt_11 : tailC1UB < 45 / 352 := by
    unfold tailC1UB gammaTailUB survivorTailLB
    norm_num
  exact ⟨hsurv_le, hc1_pos, hc1_lt, htail_lt_11⟩

private lemma exp_monotone (x : ℚ) (p e : ℕ) (hx : 0 ≤ x) (hp : 1 ≤ p) (he : 1 ≤ e) :
    x / (p : ℚ) ^ (e - 1) ≤ x := by
  have _ := he
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpow1 : (1 : ℚ) ≤ (p : ℚ) ^ (e - 1) := one_le_pow₀ hp1
  exact div_le_self hx hpow1

private lemma factorProductCap_nonneg_and_le_one
    (c1 : ℕ → ℚ)
    (h_unit : ∀ p, Nat.Prime p → 5 ≤ p → 0 < c1 p ∧ c1 p ≤ 4 / 15) :
    ∀ rest : List (ℕ × ℕ),
      (∀ pe ∈ rest, Nat.Prime pe.1 ∧ 5 ≤ pe.1 ∧ 1 ≤ pe.2) →
      0 ≤ factorProductCap c1 rest ∧ factorProductCap c1 rest ≤ 1 := by
  intro rest
  induction rest with
  | nil =>
      intro _
      simp [factorProductCap]
  | cons hd tl ih =>
      intro hmem
      have hhd := hmem hd (List.mem_cons_self ..)
      have htl := ih (fun pe hpe => hmem pe (List.mem_cons_of_mem _ hpe))
      have hc := h_unit hd.1 hhd.1 hhd.2.1
      have hpow_pos : (0 : ℚ) < (hd.1 : ℚ) ^ (hd.2 - 1) :=
        pow_pos (by exact_mod_cast (show 0 < hd.1 by omega)) _
      have hterm0 : 0 ≤ c1 hd.1 / (hd.1 : ℚ) ^ (hd.2 - 1) :=
        div_nonneg hc.1.le hpow_pos.le
      have hterm1 : c1 hd.1 / (hd.1 : ℚ) ^ (hd.2 - 1) ≤ 1 := by
        have hle := exp_monotone (c1 hd.1) hd.1 hd.2 hc.1.le (by omega) hhd.2.2
        linarith
      simp only [factorProductCap]
      exact ⟨mul_nonneg hterm0 htl.1, by nlinarith⟩

theorem universal_mixed_cap_reduction
    (c1 : ℕ → ℚ)
    (h_fin_unit : ∀ p, Nat.Prime p → 5 ≤ p → p ≤ 60000 → 0 < c1 p ∧ c1 p ≤ 4 / 15)
    (h_fin_pair : ∀ p q, Nat.Prime p → Nat.Prime q → 5 ≤ p → 5 ≤ q →
      p ≤ 60000 → q ≤ 60000 → p ≠ q → c1 p * c1 q ≤ 2 / 35)
    (h_tail_eq : ∀ p, Nat.Prime p → 60000 < p → c1 p = tailC1 p) :
    (∀ k : ℕ, 15 ≤ k → 100 * k ≤ 2 ^ k) ∧
    (∀ p : ℕ, 60000 < p →
      survivorTailLB ≤ tailSurvivor p ∧ 0 < tailC1 p ∧ tailC1 p < tailC1UB ∧ tailC1UB < 45 / 352) ∧
    (∀ (x : ℚ) (p e : ℕ), 0 ≤ x → 1 ≤ p → 1 ≤ e → x / (p : ℚ) ^ (e - 1) ≤ x) ∧
    (∀ factors : List (ℕ × ℕ), ValidMixedFactorization factors →
      factorProductCap c1 factors ≤ 2 / 35) := by
  have h_unit : ∀ p, Nat.Prime p → 5 ≤ p → 0 < c1 p ∧ c1 p ≤ 4 / 15 := by
    intro p hp h5
    by_cases hle : p ≤ 60000
    · exact h_fin_unit p hp h5 hle
    · have hgt : 60000 < p := by omega
      rw [h_tail_eq p hp hgt]
      have ht := tail_prime_bounds p hgt
      exact ⟨ht.2.1, by linarith [ht.2.2.1, ht.2.2.2]⟩
  have h_pair : ∀ p q, Nat.Prime p → Nat.Prime q → 5 ≤ p → 5 ≤ q → p ≠ q →
      c1 p * c1 q ≤ 2 / 35 := by
    intro p q hp hq h5p h5q hne
    by_cases hp_le : p ≤ 60000 <;> by_cases hq_le : q ≤ 60000
    · exact h_fin_pair p q hp hq h5p h5q hp_le hq_le hne
    · have hq_gt : 60000 < q := by omega
      have hcp := h_unit p hp h5p
      have htq := tail_prime_bounds q hq_gt
      rw [h_tail_eq q hq hq_gt]
      have hcq_le : tailC1 q ≤ 45 / 352 := by linarith [htq.2.2.1, htq.2.2.2]
      nlinarith
    · have hp_gt : 60000 < p := by omega
      have hcq := h_unit q hq h5q
      have htp := tail_prime_bounds p hp_gt
      rw [h_tail_eq p hp hp_gt]
      have hcp_le : tailC1 p ≤ 45 / 352 := by linarith [htp.2.2.1, htp.2.2.2]
      nlinarith
    · have hp_gt : 60000 < p := by omega
      have hq_gt : 60000 < q := by omega
      have htp := tail_prime_bounds p hp_gt
      have htq := tail_prime_bounds q hq_gt
      rw [h_tail_eq p hp hp_gt, h_tail_eq q hq hq_gt]
      nlinarith [htp.2.1, htq.2.1, htp.2.2.1, htp.2.2.2, htq.2.2.1, htq.2.2.2]
  refine ⟨dyadic_hundred_le_pow, tail_prime_bounds, exp_monotone, ?_⟩
  intro factors hvalid
  rcases hvalid with ⟨hlen, hmem, hpair⟩
  match factors with
  | [] => simp at hlen
  | [_] => simp at hlen
  | (p₁, e₁) :: (p₂, e₂) :: rest =>
      have h1 := hmem (p₁, e₁) (by simp)
      have h2 := hmem (p₂, e₂) (by simp)
      have hne : p₁ ≠ p₂ := (List.pairwise_cons.1 hpair).1 (p₂, e₂) (by simp)
      have hc1 := h_unit p₁ h1.1 h1.2.1
      have hc2 := h_unit p₂ h2.1 h2.2.1
      have hpow1_pos : (0 : ℚ) < (p₁ : ℚ) ^ (e₁ - 1) :=
        pow_pos (by exact_mod_cast (show 0 < p₁ by omega)) _
      have hpow2_pos : (0 : ℚ) < (p₂ : ℚ) ^ (e₂ - 1) :=
        pow_pos (by exact_mod_cast (show 0 < p₂ by omega)) _
      have ht1_0 : 0 ≤ c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1) := div_nonneg hc1.1.le hpow1_pos.le
      have ht2_0 : 0 ≤ c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1) := div_nonneg hc2.1.le hpow2_pos.le
      have ht1_le : c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1) ≤ c1 p₁ :=
        exp_monotone (c1 p₁) p₁ e₁ hc1.1.le (by omega) h1.2.2
      have ht2_le : c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1) ≤ c1 p₂ :=
        exp_monotone (c1 p₂) p₂ e₂ hc2.1.le (by omega) h2.2.2
      have hrest := factorProductCap_nonneg_and_le_one c1 h_unit rest
        (fun pe hpe => hmem pe (by simp [hpe]))
      have hprod2_le :
          (c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1)) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1)) ≤ 2 / 35 := by
        calc
          (c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1)) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1))
              ≤ c1 p₁ * c1 p₂ := mul_le_mul ht1_le ht2_le ht2_0 hc1.1.le
          _ ≤ 2 / 35 := h_pair p₁ p₂ h1.1 h2.1 h1.2.1 h2.2.1 hne
      simp only [factorProductCap]
      have hreassoc :
          c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1) * factorProductCap c1 rest) =
          ((c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1)) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1))) *
            factorProductCap c1 rest := by ring
      rw [hreassoc]
      calc
        ((c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1)) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1))) *
            factorProductCap c1 rest
            ≤ ((c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1)) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1))) * 1 :=
              mul_le_mul_of_nonneg_left hrest.2 (mul_nonneg ht1_0 ht2_0)
        _ = (c1 p₁ / (p₁ : ℚ) ^ (e₁ - 1)) * (c1 p₂ / (p₂ : ℚ) ^ (e₂ - 1)) := mul_one _
        _ ≤ 2 / 35 := hprod2_le

end E7
