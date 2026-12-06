import Flights.F20261205TripledAndCubefree.Target

namespace E7

open Finset BigOperators

-- ============================================================================
-- Part 0: Elementary Hinge, Telescoping, and e-Weight Helpers
-- ============================================================================

private lemma hinge_nonneg (z : ℚ) : 0 ≤ hinge z := le_max_left 0 z

private lemma hinge_ge_self (z : ℚ) : z ≤ hinge z := le_max_right 0 z

private lemma hinge_mono {a b : ℚ} (h : a ≤ b) : hinge a ≤ hinge b :=
  max_le_max_left 0 h

private lemma hinge_of_nonneg {z : ℚ} (hz : 0 ≤ z) : hinge z = z :=
  max_eq_right hz

private lemma hinge_add_le (a b : ℚ) : hinge (a + b) ≤ hinge a + hinge b := by
  refine max_le ?_ ?_
  · linarith [hinge_nonneg a, hinge_nonneg b]
  · linarith [hinge_ge_self a, hinge_ge_self b]

private lemma hinge_mul_nonneg {c : ℚ} (hc : 0 ≤ c) (z : ℚ) :
    c * hinge z = hinge (c * z) := by
  unfold hinge
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

private lemma hinge_sum_mul_le {ι : Type*} (s : Finset ι) (w z : ι → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    hinge (∑ i ∈ s, w i * z i) ≤ ∑ i ∈ s, w i * hinge (z i) := by
  refine max_le ?_ ?_
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hinge_nonneg _))
  · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hinge_ge_self _) (hw i hi))

private lemma hinge_inc_mono {a b d : ℚ} (hab : a ≤ b) (hd : 0 ≤ d) :
    hinge b - hinge a ≤ hinge (b + d) - hinge (a + d) := by
  unfold hinge
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 (a + d) with had | had <;> rcases le_total 0 (b + d) with hbd | hbd <;>
    simp only [max_eq_right, max_eq_left, ha, hb, had, hbd] <;> linarith

private lemma cubic_hinge_bound {z t : ℚ} (hz : 0 ≤ z) (ht : 0 < t) :
    hinge (z - t) ≤ (4 / 27 : ℚ) * (z ^ 3 / t ^ 2) := by
  by_cases hzt : z ≤ t
  · unfold hinge; rw [max_eq_left (by linarith : z - t ≤ 0)]
    positivity
  · rw [hinge_of_nonneg (by linarith)]
    rw [show (4 / 27 : ℚ) * (z ^ 3 / t ^ 2) = ((4 / 27 : ℚ) * z ^ 3) / t ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos ht)]
    have hfact : (4 / 27 : ℚ) * z ^ 3 - (z - t) * t ^ 2
        = (1 / 27 : ℚ) * (2 * z - 3 * t) ^ 2 * (z + 3 * t) := by ring
    have hnn : 0 ≤ (1 / 27 : ℚ) * (2 * z - 3 * t) ^ 2 * (z + 3 * t) := by positivity
    linarith

private lemma telescope_fin {m : ℕ} (f : Fin (m + 1) → ℚ) :
    ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h1 ⊢
    rw [hlast]
    linarith

private lemma eWeight_fin_sum_eq (p H : ℕ) (hp : 2 ≤ p) :
    (∑ e : Fin H, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) + 1 / (p : ℚ) ^ H = 1 := by
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hterm : ∀ e : Fin H,
      ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)
      = (1 / (p : ℚ) ^ e.castSucc.val) - (1 / (p : ℚ) ^ e.succ.val) := by
    intro e
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
    have hpe : (p : ℚ) ^ e.val ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
    field_simp [hpe, ne_of_gt hp_pos]
  have htel := telescope_fin (fun k : Fin (H + 1) => -(1 / (p : ℚ) ^ k.val))
  have hsum_eq : (∑ e : Fin H, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1))
      = ∑ e : Fin H, (-(1 / (p : ℚ) ^ e.succ.val) - -(1 / (p : ℚ) ^ e.castSucc.val)) :=
    Finset.sum_congr rfl (fun e _ => by rw [hterm e]; ring)
  rw [hsum_eq, htel]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, div_one]
  ring

private lemma eWeight_nonneg (p H : ℕ) (hp : 2 ≤ p) (a : Option (Fin H)) :
    0 ≤ eWeight p H a := by
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  cases a with
  | none => unfold eWeight; positivity
  | some e => unfold eWeight; positivity

private lemma eWeight_sum_one (p H : ℕ) (hp : 2 ≤ p) :
    ∑ a : Option (Fin H), eWeight p H a = 1 := by
  rw [Fintype.sum_option]
  unfold eWeight
  linarith [eWeight_fin_sum_eq p H hp]

-- ============================================================================
-- Part 1: Theorem XI — Forced Tripled Cofactor (`TripledCofactorProp`)
-- ============================================================================

private lemma ej_m_partition_jensen (m p H_p : ℕ) (K u α_bad : ℚ) (M : Fin H_p → Fin m → ℚ)
    (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hbad : α_bad ≤ u / ((p : ℚ) - 1) + ∑ e : Fin H_p, (∑ j : Fin m, M e j) / (p : ℚ) ^ (e.val + 1)) :
    ((∑ e : Fin H_p, ∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1)))
      + 1 / (p : ℚ) ^ H_p = 1) ∧
    (hinge (α_bad - K / ((p : ℚ) - 1))
      ≤ (1 / ((p : ℚ) - 1)) *
          ((∑ e : Fin H_p, ∑ j : Fin m,
              (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * hinge ((m : ℚ) * M e j + u - K))
           + (1 / (p : ℚ) ^ H_p) * hinge (u - K))) ∧
    (∀ z : ℚ, hinge ((m : ℚ) * z + u - K)
      = (m : ℚ) * hinge ((1 + z) - (1 + (K - u) / (m : ℚ)))) ∧
    (∀ {β : Type} [Fintype β] (Y : FinProb β) (yval : β → ℚ) (E_ej : Fin H_p → Fin m → ℚ),
      (∀ b, 1 ≤ yval b) →
      (∀ e j, E_ej e j ≤ Y.exp (fun b => hinge ((m : ℚ) * (yval b - 1) + u - K))) →
      (∑ e : Fin H_p, ∑ j : Fin m,
          (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * E_ej e j)
        + (1 / (p : ℚ) ^ H_p) * hinge (u - K)
        ≤ Y.exp (fun b => hinge ((m : ℚ) * (yval b - 1) + u - K))) := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hw_nn : ∀ e : Fin H_p, 0 ≤ ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1)) :=
    fun e => div_nonneg (le_of_lt hp1_pos) (mul_nonneg (le_of_lt hm_pos) (pow_nonneg (le_of_lt hp_pos) _))
  have hrem_nn : 0 ≤ (1 : ℚ) / (p : ℚ) ^ H_p :=
    div_nonneg zero_le_one (pow_nonneg (le_of_lt hp_pos) _)
  have hinner_const : ∀ e : Fin H_p,
      (∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1)))
      = ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1) := by
    intro e
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpe : (p : ℚ) ^ (e.val + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
    field_simp [hm_ne, hpe]
  have hw_sum :
      (∑ e : Fin H_p, ∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1)))
        + 1 / (p : ℚ) ^ H_p = 1 := by
    simp_rw [hinner_const]
    exact eWeight_fin_sum_eq p H_p hp
  refine ⟨hw_sum, ?_, ?_, ?_⟩
  · have hscale : ((p : ℚ) - 1) * (α_bad - K / ((p : ℚ) - 1))
        ≤ (∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K))
          + (1 / (p : ℚ) ^ H_p) * (u - K) := by
      have hmul := mul_le_mul_of_nonneg_left hbad (le_of_lt hp1_pos)
      have hrhs_eq :
          (∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K))
            + (1 / (p : ℚ) ^ H_p) * (u - K)
          = (∑ e : Fin H_p, ((p : ℚ) - 1) * ((∑ j : Fin m, M e j) / (p : ℚ) ^ (e.val + 1)))
            + (u - K) := by
        have hterm : ∀ e : Fin H_p,
            (∑ j : Fin m,
              (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K))
            = ((p : ℚ) - 1) * ((∑ j : Fin m, M e j) / (p : ℚ) ^ (e.val + 1))
              + (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * (u - K) := by
          intro e
          have hpe : (p : ℚ) ^ (e.val + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
          have hsplit : ∀ j : Fin m,
              (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K)
              = (((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) * M e j
                + (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * (u - K) := by
            intro j; field_simp [hm_ne, hpe]; ring
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hinner_const e]
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        calc _ = (∑ e : Fin H_p, ((p : ℚ) - 1) * ((∑ j : Fin m, M e j) / (p : ℚ) ^ (e.val + 1)))
                  + ((∑ e : Fin H_p, ((p : ℚ) - 1) / (p : ℚ) ^ (e.val + 1)) + 1 / (p : ℚ) ^ H_p) * (u - K) := by ring
          _ = _ := by rw [eWeight_fin_sum_eq p H_p hp, one_mul]
      rw [hrhs_eq, ← Finset.mul_sum]
      have hc1 : ((p : ℚ) - 1) * (u / ((p : ℚ) - 1)) = u := mul_div_cancel₀ u (ne_of_gt hp1_pos)
      have hc2 : ((p : ℚ) - 1) * (K / ((p : ℚ) - 1)) = K := mul_div_cancel₀ K (ne_of_gt hp1_pos)
      linarith
    have hh : ((p : ℚ) - 1) * hinge (α_bad - K / ((p : ℚ) - 1))
        ≤ (∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * hinge ((m : ℚ) * M e j + u - K))
          + (1 / (p : ℚ) ^ H_p) * hinge (u - K) := by
      rw [hinge_mul_nonneg (le_of_lt hp1_pos)]
      have hsum_step :
          hinge (∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K))
          ≤ ∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * hinge ((m : ℚ) * M e j + u - K) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        exact hinge_sum_mul_le (Finset.univ ×ˢ Finset.univ : Finset (Fin H_p × Fin m))
          (fun p_ej => ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (p_ej.1.val + 1)))
          (fun p_ej => (m : ℚ) * M p_ej.1 p_ej.2 + u - K)
          (fun p_ej _ => hw_nn p_ej.1)
      calc hinge (((p : ℚ) - 1) * (α_bad - K / ((p : ℚ) - 1)))
          ≤ hinge ((∑ e : Fin H_p, ∑ j : Fin m,
              (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K))
              + (1 / (p : ℚ) ^ H_p) * (u - K)) := hinge_mono hscale
        _ ≤ hinge (∑ e : Fin H_p, ∑ j : Fin m,
              (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * ((m : ℚ) * M e j + u - K))
            + hinge ((1 / (p : ℚ) ^ H_p) * (u - K)) := hinge_add_le _ _
        _ ≤ _ := by
          rw [← hinge_mul_nonneg hrem_nn]
          exact add_le_add hsum_step (le_refl _)
    have hdiv := mul_le_mul_of_nonneg_left hh (div_nonneg zero_le_one (le_of_lt hp1_pos))
    have hcancel : (1 / ((p : ℚ) - 1)) * (((p : ℚ) - 1) * hinge (α_bad - K / ((p : ℚ) - 1)))
        = hinge (α_bad - K / ((p : ℚ) - 1)) := by field_simp [ne_of_gt hp1_pos]
    linarith
  · intro z
    rw [hinge_mul_nonneg (le_of_lt hm_pos)]
    congr 1
    field_simp [hm_ne]
    ring
  · intro β _ Y yval E_ej hy hEej
    set R := Y.exp (fun b => hinge ((m : ℚ) * (yval b - 1) + u - K))
    have hrem_le : hinge (u - K) ≤ R := by
      calc hinge (u - K) = (∑ b : β, Y.pmf b) * hinge (u - K) := by rw [Y.sum_eq_one, one_mul]
        _ = ∑ b : β, Y.pmf b * hinge (u - K) := Finset.sum_mul _ _ _
        _ ≤ ∑ b : β, Y.pmf b * hinge ((m : ℚ) * (yval b - 1) + u - K) :=
          Finset.sum_le_sum (fun b _ => by
            have hmy : 0 ≤ (m : ℚ) * (yval b - 1) := mul_nonneg (le_of_lt hm_pos) (by linarith [hy b])
            exact mul_le_mul_of_nonneg_left (hinge_mono (by linarith)) (Y.nonneg b))
    have hsum_le :
        (∑ e : Fin H_p, ∑ j : Fin m,
          (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * E_ej e j)
        ≤ (∑ e : Fin H_p, ∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * R := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun e _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hEej e j) (hw_nn e))
    calc (∑ e : Fin H_p, ∑ j : Fin m,
            (((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * E_ej e j)
            + (1 / (p : ℚ) ^ H_p) * hinge (u - K)
        ≤ (∑ e : Fin H_p, ∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1))) * R
            + (1 / (p : ℚ) ^ H_p) * R :=
          add_le_add hsum_le (mul_le_mul_of_nonneg_left hrem_le hrem_nn)
      _ = ((∑ e : Fin H_p, ∑ _j : Fin m, ((p : ℚ) - 1) / ((m : ℚ) * (p : ℚ) ^ (e.val + 1)))
            + 1 / (p : ℚ) ^ H_p) * R := by ring
      _ = R := by rw [hw_sum, one_mul]

private theorem tripled_cofactor_proof : TripledCofactorProp := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, fixture_thm11_witness⟩⟩
  · -- (1a) (e, j) m-partition Jensen & alignment rescaling
    exact ej_m_partition_jensen
  · -- (1b.1) Coupled G ⊆ Gbr inclusion at m-scaled threshold
    intro α _ ν G Gbr _ _ m y K X hsub hX
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Gbr) G
      (fun x => ν.pmf x * hinge ((m : ℚ) * (y - 1) + X x - K))
    have hGG : (Finset.univ.filter Gbr).filter G = Finset.univ.filter G := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
    rw [hGG] at hsplit
    have hprob_split := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter Gbr) G ν.pmf
    rw [hGG] at hprob_split
    have hprob_diff : ∑ x ∈ (Finset.univ.filter Gbr).filter (fun x => ¬ G x), ν.pmf x
        = ν.prob Gbr - ν.prob G := by
      have h1 : ∑ x ∈ Finset.univ.filter Gbr, ν.pmf x = ν.prob Gbr := rfl
      have h2 : ∑ x ∈ Finset.univ.filter G, ν.pmf x = ν.prob G := rfl
      linarith
    have hdiff_ge :
        (ν.prob Gbr - ν.prob G) * hinge ((m : ℚ) * (y - 1) - K)
        ≤ ∑ x ∈ (Finset.univ.filter Gbr).filter (fun x => ¬ G x),
            ν.pmf x * hinge ((m : ℚ) * (y - 1) + X x - K) := by
      rw [← hprob_diff, Finset.sum_mul]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hX x])) (ν.nonneg x))
    linarith
  · -- (1b.2) Global L_true ≤ L_H monotonicity under J_base^{(m)} < 1
    intro ι _ c J_m A_m M_br L_true L_H _ hJlt hLle hmain
    set J_base : ℚ := ∑ p : ι, c p * J_m p
    have hrew : ∀ L : ℚ,
        L + ∑ p : ι, c p * (A_m p - (M_br - (1 - L)) * J_m p)
        = (1 - J_base) * L + ∑ p : ι, c p * (A_m p - (M_br - 1) * J_m p) := by
      intro L
      have ht : ∀ p : ι, c p * (A_m p - (M_br - (1 - L)) * J_m p)
          = c p * (A_m p - (M_br - 1) * J_m p) - L * (c p * J_m p) := fun p => by ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hrew L_true] at hmain
    rw [hrew L_H]
    have hmono : (1 - J_base) * L_true ≤ (1 - J_base) * L_H :=
      mul_le_mul_of_nonneg_left hLle (by linarith)
    linarith
  · -- (1b.3) Non-convex m-multiplicity Branch-LiveBox per-bin integrand h_p^{(m)}(y)
    intro ι _ w x m M_br L_H K_p hm hw hx hsum hL0 hL1 hMbr hK0
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    have hlow : ∀ y, (1 - L_H) * hinge ((m : ℚ) * (y - 1) - K_p)
        ≤ multBranchBinIntegrand w x m M_br L_H K_p y := by
      intro y
      unfold multBranchBinIntegrand
      have hge : M_br * hinge ((m : ℚ) * (y - 1) - K_p)
          ≤ ∑ i : ι, w i * hinge ((m : ℚ) * (y - 1) + x i - K_p) := by
        rw [← hsum, Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hx i])) (hw i))
      linarith
    have hnn : ∀ y, 0 ≤ multBranchBinIntegrand w x m M_br L_H K_p y :=
      fun y => le_trans (mul_nonneg (by linarith) (hinge_nonneg _)) (hlow y)
    have hmono : ∀ y₁ y₂, y₁ ≤ y₂ →
        multBranchBinIntegrand w x m M_br L_H K_p y₁
          ≤ multBranchBinIntegrand w x m M_br L_H K_p y₂ := by
      intro y₁ y₂ hle
      unfold multBranchBinIntegrand
      have hm_le : (m : ℚ) * (y₁ - 1) - K_p ≤ (m : ℚ) * (y₂ - 1) - K_p := by nlinarith
      have hinc : M_br * (hinge ((m : ℚ) * (y₂ - 1) - K_p) - hinge ((m : ℚ) * (y₁ - 1) - K_p))
          ≤ (∑ i : ι, w i * hinge ((m : ℚ) * (y₂ - 1) + x i - K_p))
            - (∑ i : ι, w i * hinge ((m : ℚ) * (y₁ - 1) + x i - K_p)) := by
        rw [← hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 := hinge_inc_mono hm_le (hx i)
        have heq1 : (m : ℚ) * (y₂ - 1) - K_p + x i = (m : ℚ) * (y₂ - 1) + x i - K_p := by ring
        have heq2 : (m : ℚ) * (y₁ - 1) - K_p + x i = (m : ℚ) * (y₁ - 1) + x i - K_p := by ring
        rw [heq1, heq2] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
        linarith
      have hΔ_nn : 0 ≤ hinge ((m : ℚ) * (y₂ - 1) - K_p) - hinge ((m : ℚ) * (y₁ - 1) - K_p) :=
        sub_nonneg.mpr (hinge_mono hm_le)
      have hsub_le : (M_br - (1 - L_H)) * (hinge ((m : ℚ) * (y₂ - 1) - K_p) - hinge ((m : ℚ) * (y₁ - 1) - K_p))
          ≤ M_br * (hinge ((m : ℚ) * (y₂ - 1) - K_p) - hinge ((m : ℚ) * (y₁ - 1) - K_p)) := by nlinarith
      linarith
    have hright : ∀ y, K_p ≤ (m : ℚ) * (y - 1) →
        multBranchBinIntegrand w x m M_br L_H K_p y
          = (∑ i : ι, w i * x i) + (1 - L_H) * ((m : ℚ) * (y - 1) - K_p) := by
      intro y hy
      unfold multBranchBinIntegrand
      have h1 : ∀ i : ι, w i * hinge ((m : ℚ) * (y - 1) + x i - K_p)
          = w i * x i + w i * ((m : ℚ) * (y - 1) - K_p) := by
        intro i; rw [hinge_of_nonneg (by linarith [hx i])]; ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, hinge_of_nonneg (by linarith)]
      ring
    refine ⟨hlow, hnn, hmono, hright, ?_⟩
    intro G_max y hG hy
    have hGK : K_p ≤ (m : ℚ) * (G_max - 1) := by
      have h1 : K_p / (m : ℚ) ≤ G_max - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
      rwa [mul_div_cancel₀ K_p (ne_of_gt hm_pos)] at h2
    have hyK : K_p ≤ (m : ℚ) * (y - 1) := by nlinarith
    rw [hright y hyK, hright G_max hGK]
    have hdiff : ((∑ i : ι, w i * x i) + (1 - L_H) * ((m : ℚ) * (y - 1) - K_p))
        - ((∑ i : ι, w i * x i) + (1 - L_H) * ((m : ℚ) * (G_max - 1) - K_p))
        = (1 - L_H) * ((m : ℚ) * (y - G_max)) := by ring
    rw [hdiff]
    have hG_ge1 : 1 ≤ G_max := by
      have : 0 ≤ K_p / (m : ℚ) := div_nonneg hK0 (le_of_lt hm_pos)
      linarith
    have hGp1_pos : 0 < G_max + 1 := by linarith
    have hy_le : y - G_max ≤ y ^ 3 / (G_max + 1) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hGp1_pos)]
      have h1 : (G_max + 1) ^ 2 ≤ y ^ 2 := by nlinarith
      have h2 : (y - G_max) * (G_max + 1) ^ 2 ≤ y * (G_max + 1) ^ 2 := by nlinarith
      have h3 : y * (G_max + 1) ^ 2 ≤ y * y ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_le (le_of_lt hm_pos)) (by linarith)
  · -- (1c.1) Exact m^3 tail scaling
    intro m θ y x K hm _ hθ1 hy _ hK
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_⟩
    · have hle : (m : ℚ) * (y - 1) + x - K ≤ ((m : ℚ) * y - (1 - θ) * K) + (x - θ * K) := by
        nlinarith
      exact le_trans (hinge_mono hle) (hinge_add_le _ _)
    · have h1 := cubic_hinge_bound (z := (m : ℚ) * y) (t := (1 - θ) * K)
        (mul_nonneg (le_of_lt hm_pos) (by linarith)) (mul_pos (by linarith) hK)
      have hpow : ((m : ℚ) * y) ^ 3 = (m : ℚ) ^ 3 * y ^ 3 := mul_pow _ _ 3
      rwa [hpow] at h1

-- ============================================================================
-- Part 2: Theorem XII — Forced Cubefree Cofactor (`CubefreeCofactorProp`)
-- ============================================================================

private theorem cubefree_cofactor_proof : CubefreeCofactorProp := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, fixture_thm12_witness⟩⟩
  · -- (2a.1) 3-way η_p hinge split
    intro A B C η K _ _ _
    have hid : A + B + C - K = (A - (1 - η) * K) + ((B - (9 / 10 : ℚ) * η * K) + (C - (1 / 10 : ℚ) * η * K)) := by
      ring
    rw [hid]
    calc hinge ((A - (1 - η) * K) + ((B - (9 / 10 : ℚ) * η * K) + (C - (1 / 10 : ℚ) * η * K)))
        ≤ hinge (A - (1 - η) * K) + hinge ((B - (9 / 10 : ℚ) * η * K) + (C - (1 / 10 : ℚ) * η * K)) :=
          hinge_add_le _ _
      _ ≤ hinge (A - (1 - η) * K) + (hinge (B - (9 / 10 : ℚ) * η * K) + hinge (C - (1 / 10 : ℚ) * η * K)) :=
          add_le_add (le_refl _) (hinge_add_le _ _)
      _ = _ := by ring
  · -- (2a.2) Term A (e ∈ {1, 2}) cubefree Jensen
    intro p M₁ M₂ u K_eff hp
    have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hpp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by linarith
    have hsum_id : ((p : ℚ) - 1) / (p : ℚ) + ((p : ℚ) - 1) / (p : ℚ) ^ 2 = 1 - 1 / (p : ℚ) ^ 2 := by
      field_simp [ne_of_gt hp_pos]; ring
    refine ⟨hsum_id, ?_⟩
    have hlin : (((p : ℚ) - 1) / (p : ℚ)) * M₁ + (((p : ℚ) - 1) / (p : ℚ) ^ 2) * M₂ + u - K_eff
        = ((p : ℚ) / ((p : ℚ) + 1)) * ((1 - 1 / (p : ℚ) ^ 2) * M₁ + u - K_eff)
          + (1 / ((p : ℚ) + 1)) * ((1 - 1 / (p : ℚ) ^ 2) * M₂ + u - K_eff) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hpp1_pos]; ring
    rw [hlin]
    calc hinge _
        ≤ hinge (((p : ℚ) / ((p : ℚ) + 1)) * ((1 - 1 / (p : ℚ) ^ 2) * M₁ + u - K_eff))
          + hinge ((1 / ((p : ℚ) + 1)) * ((1 - 1 / (p : ℚ) ^ 2) * M₂ + u - K_eff)) := hinge_add_le _ _
      _ = ((p : ℚ) / ((p : ℚ) + 1)) * hinge ((1 - 1 / (p : ℚ) ^ 2) * M₁ + u - K_eff)
          + (1 / ((p : ℚ) + 1)) * hinge ((1 - 1 / (p : ℚ) ^ 2) * M₂ + u - K_eff) := by
        rw [← hinge_mul_nonneg (div_nonneg (le_of_lt hp_pos) (le_of_lt hpp1_pos)),
            ← hinge_mul_nonneg (div_nonneg zero_le_one (le_of_lt hpp1_pos))]
  · -- (2a.3) Exact cubefree 1-prime moments
    intro q γ _
    constructor <;> ring
  · -- (2a.4) Non-product I_ncf exact alignment sum = Y_all - Y_cf
    intro n H r u
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (@IsCubefreeTuple n H) (fun e => ∏ i : Fin n, expInd (r i) (u i) (e i))
    have hfull : ∑ e : ∀ i : Fin n, Fin (H i + 1), ∏ i : Fin n, expInd (r i) (u i) (e i)
        = ∏ i : Fin n, alignedFullCoord (r i) (u i) := by
      unfold alignedFullCoord
      rw [Fintype.prod_sum]
    have hcf_set : Finset.univ.filter (@IsCubefreeTuple n H)
        = Fintype.piFinset (fun i : Fin n => Finset.univ.filter (fun e_i : Fin (H i + 1) => e_i.val ≤ 2)) := by
      ext e
      simp [IsCubefreeTuple, Fintype.mem_piFinset]
    have hcf : ∑ e ∈ Finset.univ.filter (@IsCubefreeTuple n H), ∏ i : Fin n, expInd (r i) (u i) (e i)
        = ∏ i : Fin n, alignedCfCoord (r i) (u i) := by
      rw [hcf_set]
      unfold alignedCfCoord
      rw [Finset.prod_univ_sum]
    linarith
  · -- (2a.5) Pointwise cubic difference (Y - Y_cf)^3 ≤ Y^3 - Y_cf^3
    intro Y Y_cf h0 hle
    have hfact : (Y ^ 3 - Y_cf ^ 3) - (Y - Y_cf) ^ 3 = 3 * Y * Y_cf * (Y - Y_cf) := by ring
    have hnn : 0 ≤ 3 * Y * Y_cf * (Y - Y_cf) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h0) (by linarith)
    linarith
  · -- (2a.6) Term C (e = 3..H_p) finite e-Jensen
    intro p H_p N_hi T_C hp
    have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hw_sum := eWeight_fin_sum_eq p (H_p - 2) hp
    refine ⟨hw_sum, ?_⟩
    have hw_nn : ∀ k : Fin (H_p - 2), 0 ≤ ((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1) :=
      fun k => div_nonneg (le_of_lt hp1_pos) (pow_nonneg (le_of_lt hp_pos) _)
    have hrem_nn : 0 ≤ (1 : ℚ) / (p : ℚ) ^ (H_p - 2) :=
      div_nonneg zero_le_one (pow_nonneg (le_of_lt hp_pos) _)
    have hlin : (∑ k : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 3)) * N_hi k) - T_C
        = (∑ k : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1)) * ((1 / (p : ℚ) ^ 2) * N_hi k - T_C))
          + (1 / (p : ℚ) ^ (H_p - 2)) * (-T_C) := by
      have hterm : ∀ k : Fin (H_p - 2),
          (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1)) * ((1 / (p : ℚ) ^ 2) * N_hi k - T_C)
          = (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 3)) * N_hi k
            - (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1)) * T_C := by
        intro k
        have hpow : (p : ℚ) ^ (k.val + 3) = (p : ℚ) ^ (k.val + 1) * (p : ℚ) ^ 2 := by
          rw [← pow_add]
        rw [hpow]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      calc _ = (∑ k : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 3)) * N_hi k)
                - ((∑ k : Fin (H_p - 2), ((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1))
                    + 1 / (p : ℚ) ^ (H_p - 2)) * T_C := by rw [hw_sum]; ring
        _ = _ := by ring
    rw [hlin]
    calc hinge _
        ≤ hinge (∑ k : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (k.val + 1)) * ((1 / (p : ℚ) ^ 2) * N_hi k - T_C))
          + hinge ((1 / (p : ℚ) ^ (H_p - 2)) * (-T_C)) := hinge_add_le _ _
      _ ≤ _ := by
        rw [← hinge_mul_nonneg hrem_nn]
        exact add_le_add (hinge_sum_mul_le Finset.univ _ _ (fun k _ => hw_nn k)) (le_refl _)
  · -- (2b.1) Step-3 Piece-3 joint (e₁, e₂) convex coupling
    intro p H_p N_pure N_hi T hp
    have hw1 := eWeight_sum_one p H_p hp
    have hw2 := eWeight_sum_one p (H_p - 2) hp
    have hprod_one : ∑ a : Option (Fin H_p), ∑ b : Option (Fin (H_p - 2)),
        eWeight p H_p a * eWeight p (H_p - 2) b = 1 := by
      simp_rw [← Finset.mul_sum, hw2, mul_one]
      exact hw1
    refine ⟨hprod_one, ?_⟩
    have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hsum1 : ∑ a : Option (Fin H_p), eWeight p H_p a * optVal N_pure a
        = ∑ e₁ : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e₁.val + 1)) * N_pure e₁ := by
      rw [Fintype.sum_option]; simp [eWeight, optVal]
    have hsum2 : ∑ b : Option (Fin (H_p - 2)), eWeight p (H_p - 2) b * ((1 / (p : ℚ) ^ 2) * optVal N_hi b)
        = ∑ e₂ : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (e₂.val + 3)) * N_hi e₂ := by
      rw [Fintype.sum_option]
      simp only [eWeight, optVal, mul_zero, zero_add]
      refine Finset.sum_congr rfl (fun e₂ _ => ?_)
      have hpow : (p : ℚ) ^ (e₂.val + 3) = (p : ℚ) ^ (e₂.val + 1) * (p : ℚ) ^ 2 := by rw [← pow_add]
      rw [hpow]; ring
    have hlin :
        (∑ e₁ : Fin H_p, (((p : ℚ) - 1) / (p : ℚ) ^ (e₁.val + 1)) * N_pure e₁)
        + (∑ e₂ : Fin (H_p - 2), (((p : ℚ) - 1) / (p : ℚ) ^ (e₂.val + 3)) * N_hi e₂) - T
        = ∑ a : Option (Fin H_p), ∑ b : Option (Fin (H_p - 2)),
            (eWeight p H_p a * eWeight p (H_p - 2) b)
              * (optVal N_pure a + (1 / (p : ℚ) ^ 2) * optVal N_hi b - T) := by
      have hinner : ∀ a : Option (Fin H_p),
          (∑ b : Option (Fin (H_p - 2)),
            (eWeight p H_p a * eWeight p (H_p - 2) b)
              * (optVal N_pure a + (1 / (p : ℚ) ^ 2) * optVal N_hi b - T))
          = eWeight p H_p a * (optVal N_pure a - T)
            + eWeight p H_p a * (∑ b : Option (Fin (H_p - 2)),
                eWeight p (H_p - 2) b * ((1 / (p : ℚ) ^ 2) * optVal N_hi b)) := by
        intro a
        have hsep : ∀ b : Option (Fin (H_p - 2)),
            (eWeight p H_p a * eWeight p (H_p - 2) b)
              * (optVal N_pure a + (1 / (p : ℚ) ^ 2) * optVal N_hi b - T)
            = eWeight p (H_p - 2) b * (eWeight p H_p a * (optVal N_pure a - T))
              + eWeight p H_p a * (eWeight p (H_p - 2) b * ((1 / (p : ℚ) ^ 2) * optVal N_hi b)) := fun _ => by ring
        simp_rw [hsep]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw2, one_mul, ← Finset.mul_sum]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, hsum2]
      have hsub : ∀ a : Option (Fin H_p), eWeight p H_p a * (optVal N_pure a - T)
          = eWeight p H_p a * optVal N_pure a - eWeight p H_p a * T := fun _ => by ring
      simp_rw [hsub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hsum1]
      ring
    rw [hlin, ← Finset.sum_product', ← Finset.sum_product']
    exact hinge_sum_mul_le
      (Finset.univ ×ˢ Finset.univ : Finset (Option (Fin H_p) × Option (Fin (H_p - 2))))
      (fun ab => eWeight p H_p ab.1 * eWeight p (H_p - 2) ab.2)
      (fun ab => optVal N_pure ab.1 + (1 / (p : ℚ) ^ 2) * optVal N_hi ab.2 - T)
      (fun ab _ => mul_nonneg (eWeight_nonneg p H_p hp ab.1) (eWeight_nonneg p (H_p - 2) hp ab.2))
  · -- (2b.2) Exact cubic sum bound (u + v)^3 ≤ 4 (u^3 + v^3)
    intro u v hu hv
    have hfact : 4 * (u ^ 3 + v ^ 3) - (u + v) ^ 3 = 3 * (u + v) * (u - v) ^ 2 := by ring
    have hnn : 0 ≤ 3 * (u + v) * (u - v) ^ 2 := by positivity
    linarith
  · -- (2b.3) Full 0.45 / 0.45 / 0.10 Step-3 tail & Lock 12-B Term-3b bound
    intro p Y_cf Y X hp hYcf hY hX
    dsimp only
    have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
    have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hKp_pos : (0 : ℚ) < ((p : ℚ) - 1) / 2 := by linarith
    have hs_le1 : 1 - 1 / (p : ℚ) ^ 2 ≤ 1 := by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ 2 := by positivity
      linarith
    have h1 : (1 - 1 / (p : ℚ) ^ 2) * (Y_cf - 1) ≤ Y_cf := by nlinarith
    have h2 : (1 - 1 / (p : ℚ) ^ 2) * X * (Y - Y_cf) ≤ X * (Y - Y_cf) := by
      have : 0 ≤ X * (Y - Y_cf) := mul_nonneg hX (by linarith)
      nlinarith
    have h3 : X * (1 + (Y - 1) / (p : ℚ) ^ 2) ≤ X * (1 + Y / (p : ℚ) ^ 2) := by
      have : (Y - 1) / (p : ℚ) ^ 2 ≤ Y / (p : ℚ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith) hX
    have hsplit :
        hinge ((1 - 1 / (p : ℚ) ^ 2) * (Y_cf - 1)
               + (1 - 1 / (p : ℚ) ^ 2) * X * (Y - Y_cf)
               + X * (1 + (Y - 1) / (p : ℚ) ^ 2) - ((p : ℚ) - 1) / 2)
        ≤ hinge (Y_cf - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
          + hinge (X * (Y - Y_cf) - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
          + hinge (X * (1 + Y / (p : ℚ) ^ 2) - (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2)) := by
      have hle : (1 - 1 / (p : ℚ) ^ 2) * (Y_cf - 1)
            + (1 - 1 / (p : ℚ) ^ 2) * X * (Y - Y_cf)
            + X * (1 + (Y - 1) / (p : ℚ) ^ 2) - ((p : ℚ) - 1) / 2
          ≤ (Y_cf - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
            + ((X * (Y - Y_cf) - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
               + (X * (1 + Y / (p : ℚ) ^ 2) - (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2))) := by linarith
      calc hinge _
          ≤ hinge ((Y_cf - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
              + ((X * (Y - Y_cf) - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
                 + (X * (1 + Y / (p : ℚ) ^ 2) - (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2)))) := hinge_mono hle
        _ ≤ hinge (Y_cf - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
            + hinge ((X * (Y - Y_cf) - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
               + (X * (1 + Y / (p : ℚ) ^ 2) - (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2))) := hinge_add_le _ _
        _ ≤ _ := by linarith [hinge_add_le (X * (Y - Y_cf) - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
                              (X * (1 + Y / (p : ℚ) ^ 2) - (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2))]
    have hc1 : hinge (Y_cf - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
        ≤ ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) * ((400 / 81 : ℚ) * Y_cf ^ 3) := by
      have h := cubic_hinge_bound (z := Y_cf) (t := (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
        (by linarith) (by positivity)
      have heq : (4 / 27 : ℚ) * (Y_cf ^ 3 / ((9 / 20 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2)
          = ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) * ((400 / 81 : ℚ) * Y_cf ^ 3) := by
        field_simp [ne_of_gt hp1_pos]; ring
      linarith
    have hc2 : hinge (X * (Y - Y_cf) - (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
        ≤ ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) * ((400 / 81 : ℚ) * (X ^ 3 * (Y ^ 3 - Y_cf ^ 3))) := by
      have h := cubic_hinge_bound (z := X * (Y - Y_cf)) (t := (9 / 20 : ℚ) * (((p : ℚ) - 1) / 2))
        (mul_nonneg hX (by linarith)) (by positivity)
      have hdiff3 : (Y - Y_cf) ^ 3 ≤ Y ^ 3 - Y_cf ^ 3 := by
        have hfact : (Y ^ 3 - Y_cf ^ 3) - (Y - Y_cf) ^ 3 = 3 * Y * Y_cf * (Y - Y_cf) := by ring
        have : 0 ≤ 3 * Y * Y_cf * (Y - Y_cf) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
        linarith
      have hmul3 : (X * (Y - Y_cf)) ^ 3 ≤ X ^ 3 * (Y ^ 3 - Y_cf ^ 3) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hdiff3 (pow_nonneg hX 3)
      have hscale : (4 / 27 : ℚ) * ((X * (Y - Y_cf)) ^ 3 / ((9 / 20 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2)
          ≤ (4 / 27 : ℚ) * ((X ^ 3 * (Y ^ 3 - Y_cf ^ 3)) / ((9 / 20 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul3 (by positivity)) (by norm_num)
      have heq : (4 / 27 : ℚ) * ((X ^ 3 * (Y ^ 3 - Y_cf ^ 3)) / ((9 / 20 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2)
          = ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) * ((400 / 81 : ℚ) * (X ^ 3 * (Y ^ 3 - Y_cf ^ 3))) := by
        field_simp [ne_of_gt hp1_pos]; ring
      linarith
    have hc3 : hinge (X * (1 + Y / (p : ℚ) ^ 2) - (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2))
        ≤ ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) * (400 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)) := by
      have hY_nn : 0 ≤ Y := by linarith
      have h1pY : 0 ≤ 1 + Y / (p : ℚ) ^ 2 := by positivity
      have h := cubic_hinge_bound (z := X * (1 + Y / (p : ℚ) ^ 2)) (t := (1 / 10 : ℚ) * (((p : ℚ) - 1) / 2))
        (mul_nonneg hX h1pY) (by positivity)
      have hcub : (1 + Y / (p : ℚ) ^ 2) ^ 3 ≤ 4 * (1 + Y ^ 3 / (p : ℚ) ^ 6) := by
        have hfact : 4 * (1 ^ 3 + (Y / (p : ℚ) ^ 2) ^ 3) - (1 + Y / (p : ℚ) ^ 2) ^ 3
            = 3 * (1 + Y / (p : ℚ) ^ 2) * (1 - Y / (p : ℚ) ^ 2) ^ 2 := by ring
        have hnn : 0 ≤ 3 * (1 + Y / (p : ℚ) ^ 2) * (1 - Y / (p : ℚ) ^ 2) ^ 2 := by positivity
        have hpow6 : (Y / (p : ℚ) ^ 2) ^ 3 = Y ^ 3 / (p : ℚ) ^ 6 := by
          rw [div_pow, ← pow_mul]
        rw [hpow6] at hfact
        linarith
      have hmul3 : (X * (1 + Y / (p : ℚ) ^ 2)) ^ 3 ≤ 4 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6) := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_left hcub (pow_nonneg hX 3)
        linarith
      have hscale : (4 / 27 : ℚ) * ((X * (1 + Y / (p : ℚ) ^ 2)) ^ 3 / ((1 / 10 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2)
          ≤ (4 / 27 : ℚ) * ((4 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)) / ((1 / 10 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul3 (by positivity)) (by norm_num)
      have heq : (4 / 27 : ℚ) * ((4 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)) / ((1 / 10 : ℚ) * (((p : ℚ) - 1) / 2)) ^ 2)
          = ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) * (400 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)) := by
        field_simp [ne_of_gt hp1_pos]; ring
      linarith
    have hcomb :
        hinge ((1 - 1 / (p : ℚ) ^ 2) * (Y_cf - 1)
               + (1 - 1 / (p : ℚ) ^ 2) * X * (Y - Y_cf)
               + X * (1 + (Y - 1) / (p : ℚ) ^ 2) - ((p : ℚ) - 1) / 2)
        ≤ ((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) *
            ((400 / 81 : ℚ) * (Y_cf ^ 3 + X ^ 3 * (Y ^ 3 - Y_cf ^ 3))
             + 400 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℚ) ≤ 2 / ((p : ℚ) - 1))
    have heq_fac : (2 / ((p : ℚ) - 1)) * (((16 / 27 : ℚ) / ((p : ℚ) - 1) ^ 2) *
        ((400 / 81 : ℚ) * (Y_cf ^ 3 + X ^ 3 * (Y ^ 3 - Y_cf ^ 3))
         + 400 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)))
        = ((32 / 27 : ℚ) / (((p : ℚ) - 1) ^ 3)) *
          ((400 / 81 : ℚ) * (Y_cf ^ 3 + X ^ 3 * (Y ^ 3 - Y_cf ^ 3))
           + 400 * X ^ 3 * (1 + Y ^ 3 / (p : ℚ) ^ 6)) := by
      field_simp [ne_of_gt hp1_pos]; ring
    linarith
  · -- (2b.4) Lock 12-B Terminal Term-3b monotonicity (N_cut < p => p^-6 <= N_cut^-6)
    intro p N_cut X Y hN hNp hX hY
    have hNq : (1 : ℚ) ≤ (N_cut : ℚ) := by exact_mod_cast hN
    have hNltp : (N_cut : ℚ) < (p : ℚ) := by exact_mod_cast hNp
    have hpow : (N_cut : ℚ) ^ 6 ≤ (p : ℚ) ^ 6 := pow_le_pow_left₀ (by linarith) (le_of_lt hNltp) 6
    have hdiv : Y ^ 3 / (p : ℚ) ^ 6 ≤ Y ^ 3 / (N_cut : ℚ) ^ 6 :=
      div_le_div_of_nonneg_left (pow_nonneg hY 3) (by positivity) hpow
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 400 * X ^ 3)
    have hrhs : 400 * X ^ 3 * (Y ^ 3 / (N_cut : ℚ) ^ 6) = (400 * X ^ 3 / (N_cut : ℚ) ^ 6) * Y ^ 3 := by ring
    linarith
  · -- (2c.1) Lock 12-A Dual Directed-Rounding Sign Monotonicity
    intro M3_cf_lo M3_cf_true M3_cf_up M3_true M3_up
      E1_cf_lo E1_cf_true E1_true E1_up
      c_cf_lo c_cf_true c_tot_true c_tot_up
      E3X α_ov β_B γ_tail δ_0
      hMlo0 hMlo hMup hMcfM hMMup
      _ hElo _ hEup
      hclo0 hclo hcc hcup
      hE3X hα hβ hγ hδ
    refine ⟨mul_le_mul_of_nonneg_left hMup hα,
            mul_le_mul_of_nonneg_left (by linarith) hβ,
            mul_le_mul_of_nonneg_left (by linarith) hδ, ?_⟩
    have hid : M3_cf_true * c_cf_true + E3X * (M3_true * c_tot_true - M3_cf_true * c_cf_true)
        = E3X * (M3_true * c_tot_true) - (E3X - 1) * (M3_cf_true * c_cf_true) := by ring
    have hprod_hi : M3_true * c_tot_true ≤ M3_up * c_tot_up :=
      mul_le_mul hMMup hcup (by linarith) (by linarith)
    have hprod_lo : M3_cf_lo * c_cf_lo ≤ M3_cf_true * c_cf_true :=
      mul_le_mul hMlo hclo hclo0 (by linarith)
    have hcore : M3_cf_true * c_cf_true + E3X * (M3_true * c_tot_true - M3_cf_true * c_cf_true)
        ≤ E3X * M3_up * c_tot_up - (E3X - 1) * M3_cf_lo * c_cf_lo := by
      rw [hid]
      have h1 : E3X * (M3_true * c_tot_true) ≤ E3X * (M3_up * c_tot_up) :=
        mul_le_mul_of_nonneg_left hprod_hi (by linarith)
      have h2 : (E3X - 1) * (M3_cf_lo * c_cf_lo) ≤ (E3X - 1) * (M3_cf_true * c_cf_true) :=
        mul_le_mul_of_nonneg_left hprod_lo (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_left hcore hγ
  · -- (2c.2) Lock 12-C Head-Only J_base^{cf} soundness
    intro ι _ c J A L_true L_H tail_cost _ hJlt hLle hmain
    set J_base : ℚ := ∑ p : ι, c p * J p
    have hrew : ∀ L : ℚ,
        L + (∑ p : ι, c p * (A p - L * J p)) + tail_cost
        = (1 - J_base) * L + (∑ p : ι, c p * A p) + tail_cost := by
      intro L
      have ht : ∀ p : ι, c p * (A p - L * J p) = c p * A p - L * (c p * J p) := fun p => by ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hrew L_true] at hmain
    rw [hrew L_H]
    have hmono : (1 - J_base) * L_true ≤ (1 - J_base) * L_H :=
      mul_le_mul_of_nonneg_left hLle (by linarith)
    linarith
  · -- (2c.3) Cubefree per-bin integrand f_p^{cf}(y) & overflow clamp
    intro α _ μX X p L_H K_eff hp hX hL0 hL1 hK0
    set s : ℚ := 1 - 1 / (p : ℚ) ^ 2
    have hpq : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hp2_ge : (9 : ℚ) ≤ (p : ℚ) ^ 2 := by nlinarith
    have hs_pos : 0 < s := by
      dsimp only [s]
      have : 1 / (p : ℚ) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hp2_ge
      linarith
    have hs_le1 : s ≤ 1 := by
      dsimp only [s]
      have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ 2 := by positivity
      linarith
    have hlow : ∀ y, (1 - L_H) * hinge (s * (y - 1) - K_eff) ≤ cubefreeBinIntegrand μX X p L_H K_eff y := by
      intro y
      unfold cubefreeBinIntegrand FinProb.exp
      dsimp only
      have hge : hinge (s * (y - 1) - K_eff) ≤ ∑ a : α, μX.pmf a * hinge (s * (y - 1) + X a - K_eff) := by
        calc hinge (s * (y - 1) - K_eff)
            = (∑ a : α, μX.pmf a) * hinge (s * (y - 1) - K_eff) := by rw [μX.sum_eq_one, one_mul]
          _ = ∑ a : α, μX.pmf a * hinge (s * (y - 1) - K_eff) := Finset.sum_mul _ _ _
          _ ≤ ∑ a : α, μX.pmf a * hinge (s * (y - 1) + X a - K_eff) :=
            Finset.sum_le_sum (fun a _ =>
              mul_le_mul_of_nonneg_left (hinge_mono (by linarith [hX a])) (μX.nonneg a))
      linarith
    have hnn : ∀ y, 0 ≤ cubefreeBinIntegrand μX X p L_H K_eff y :=
      fun y => le_trans (mul_nonneg (by linarith) (hinge_nonneg _)) (hlow y)
    have hmono : ∀ y₁ y₂, y₁ ≤ y₂ →
        cubefreeBinIntegrand μX X p L_H K_eff y₁ ≤ cubefreeBinIntegrand μX X p L_H K_eff y₂ := by
      intro y₁ y₂ hle
      unfold cubefreeBinIntegrand FinProb.exp
      dsimp only
      have hs_le : s * (y₁ - 1) - K_eff ≤ s * (y₂ - 1) - K_eff := by nlinarith
      have hinc : hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff)
          ≤ (∑ a : α, μX.pmf a * hinge (s * (y₂ - 1) + X a - K_eff))
            - (∑ a : α, μX.pmf a * hinge (s * (y₁ - 1) + X a - K_eff)) := by
        rw [← Finset.sum_sub_distrib]
        calc hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff)
            = (∑ a : α, μX.pmf a) * (hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff)) := by
              rw [μX.sum_eq_one, one_mul]
          _ = ∑ a : α, μX.pmf a * (hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff)) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ a : α, (μX.pmf a * hinge (s * (y₂ - 1) + X a - K_eff)
                        - μX.pmf a * hinge (s * (y₁ - 1) + X a - K_eff)) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            have h1 := hinge_inc_mono hs_le (hX a)
            have heq1 : s * (y₂ - 1) - K_eff + X a = s * (y₂ - 1) + X a - K_eff := by ring
            have heq2 : s * (y₁ - 1) - K_eff + X a = s * (y₁ - 1) + X a - K_eff := by ring
            rw [heq1, heq2] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (μX.nonneg a)
            linarith
      have hΔ_nn : 0 ≤ hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff) :=
        sub_nonneg.mpr (hinge_mono hs_le)
      have hLΔ : L_H * (hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff))
          ≤ hinge (s * (y₂ - 1) - K_eff) - hinge (s * (y₁ - 1) - K_eff) := by nlinarith
      linarith
    have hright : ∀ y, K_eff ≤ s * (y - 1) →
        cubefreeBinIntegrand μX X p L_H K_eff y = μX.exp X + (1 - L_H) * (s * (y - 1) - K_eff) := by
      intro y hy
      unfold cubefreeBinIntegrand FinProb.exp
      dsimp only
      have hs_def : (1 : ℚ) - 1 / (p : ℚ) ^ 2 = s := rfl
      rw [hs_def]
      have h1 : ∀ a : α, μX.pmf a * hinge (s * (y - 1) + X a - K_eff)
          = μX.pmf a * X a + μX.pmf a * (s * (y - 1) - K_eff) := by
        intro a; rw [hinge_of_nonneg (by linarith [hX a])]; ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, μX.sum_eq_one, one_mul,
          hinge_of_nonneg (by linarith)]
      ring
    refine ⟨hlow, hnn, hmono, ?_⟩
    intro G_max y hG hy
    have hyK : K_eff ≤ s * (y - 1) := by nlinarith
    rw [hright y hyK, hright G_max hG]
    have hdiff : (μX.exp X + (1 - L_H) * (s * (y - 1) - K_eff))
        - (μX.exp X + (1 - L_H) * (s * (G_max - 1) - K_eff))
        = (1 - L_H) * (s * (y - G_max)) := by ring
    rw [hdiff]
    have hG_ge1 : 1 ≤ G_max := by nlinarith
    have hGp1_pos : 0 < G_max + 1 := by linarith
    have hy_le : s * (y - G_max) ≤ y ^ 3 / (G_max + 1) ^ 2 := by
      have hs_y : s * (y - G_max) ≤ y - G_max := by nlinarith
      have h2 : y - G_max ≤ y ^ 3 / (G_max + 1) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hGp1_pos)]
        have ha : (G_max + 1) ^ 2 ≤ y ^ 2 := by nlinarith
        have hb : (y - G_max) * (G_max + 1) ^ 2 ≤ y * (G_max + 1) ^ 2 := by nlinarith
        have hc : y * (G_max + 1) ^ 2 ≤ y * y ^ 2 := by nlinarith
        nlinarith
      linarith
    exact mul_le_mul_of_nonneg_left hy_le (by linarith)

-- ============================================================================
-- Main Theorem Export (Matching `Challenge.lean` Exactly)
-- ============================================================================

theorem tripled_and_cubefree_cofactors :
    TripledCofactorProp ∧ CubefreeCofactorProp :=
  ⟨tripled_cofactor_proof, cubefree_cofactor_proof⟩

end E7
