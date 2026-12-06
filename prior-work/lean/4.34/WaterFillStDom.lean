import GlobalDhiWaterFill
import WaterFillKappaBridge

open scoped BigOperators

namespace WaterFillStDom

open GlobalDhiWaterFill KappaMinTransport WaterFillKappaBridge

/-! ## Section 1: Pointwise Tail Dominance Helper -/

/-- For two probability distributions on `Fin (n + 1)` summing to `1`,
checking `tailMass μ k ≤ tailMass ν k` for `1 ≤ k.val` suffices for `stDom μ ν`. -/
theorem stDom_of_tail_le {n : ℕ} (μ ν : Fin (n + 1) → ℚ)
    (hμ1 : ∑ i : Fin (n + 1), μ i = 1)
    (hν1 : ∑ i : Fin (n + 1), ν i = 1)
    (htail : ∀ k : Fin (n + 1), 1 ≤ k.val → tailMass μ k ≤ tailMass ν k) :
    stDom μ ν := by
  refine ⟨hμ1.trans hν1.symm, ?_⟩
  intro k
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    have h0 : ∀ f : Fin (n + 1) → ℚ, tailMass f 0 = ∑ i : Fin (n + 1), f i := by
      intro f
      unfold tailMass
      apply Finset.sum_congr rfl
      intro j _
      exact ite_eq_left (Fin.zero_le j)
    rw [h0 μ, h0 ν, hμ1, hν1]
  · exact htail k (by omega)

/-! ## Section 2: Geometric-Power Atomic & Mixture Distributions on `Fin (m + 1)` -/

/-- Atomic truncated geometric distribution with failure probability `x ∈ [0, 1]` on `Fin (m + 1)`:
assigns `x^k * (1 - x)` to `k < m` and `x^m` to `k = m`. -/
def geomAtom (m : ℕ) (x : ℚ) (k : Fin (m + 1)) : ℚ :=
  if k.val < m then x ^ k.val * (1 - x) else x ^ m

theorem geomAtom_nonneg (m : ℕ) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Fin (m + 1)) :
    0 ≤ geomAtom m x k := by
  unfold geomAtom
  split_ifs
  · exact mul_nonneg (pow_nonneg hx0 _) (sub_nonneg.mpr hx1)
  · exact pow_nonneg hx0 _

/-- Exact tail formula for `geomAtom m x`: `tailMass (geomAtom m x) k = x ^ k.val`
for every `k : Fin (m + 1)`. -/
theorem tailMass_geomAtom (m : ℕ) (x : ℚ) :
    ∀ k : Fin (m + 1), tailMass (geomAtom m x) k = x ^ k.val := by
  induction m with
  | zero =>
    intro k
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    unfold tailMass geomAtom
    simp
  | succ m ih =>
    intro k
    by_cases hklast : k = Fin.last (m + 1)
    · subst hklast
      unfold tailMass
      rw [Finset.sum_eq_single (Fin.last (m + 1))]
      · simp [geomAtom]
      · intro j _ hne
        have hnot : ¬ Fin.last (m + 1) ≤ j := fun hle =>
          hne (le_antisymm (Fin.le_last j) hle)
        exact ite_eq_right hnot
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hklt : k.val < m + 1 := by
        have hle := k.isLt
        have hne : k.val ≠ m + 1 := fun h => hklast (Fin.ext h)
        omega
      let k' : Fin (m + 1) := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      rw [hk_eq]
      unfold tailMass
      rw [Fin.sum_univ_castSucc]
      have hlast_le : k'.castSucc ≤ Fin.last (m + 1) := Fin.le_last _
      rw [ite_eq_left hlast_le]
      have hlast_val : geomAtom (m + 1) x (Fin.last (m + 1)) = x ^ (m + 1) := by
        simp [geomAtom]
      rw [hlast_val]
      have hsplit :
          (∑ j : Fin (m + 1), if k'.castSucc ≤ j.castSucc then geomAtom (m + 1) x j.castSucc else 0) =
          (∑ j : Fin (m + 1), if k' ≤ j then geomAtom m x j else 0) - x ^ (m + 1) := by
        have hlast_diff :
            (∑ j : Fin (m + 1), if k'.castSucc ≤ j.castSucc then geomAtom (m + 1) x j.castSucc else 0) +
              x ^ (m + 1) =
            ∑ j : Fin (m + 1), if k' ≤ j then geomAtom m x j else 0 := by
          have hterm : ∀ j : Fin (m + 1),
              (if k'.castSucc ≤ j.castSucc then geomAtom (m + 1) x j.castSucc else 0) +
                (if j = Fin.last m then x ^ (m + 1) else 0) =
              if k' ≤ j then geomAtom m x j else 0 := by
            intro j
            have hiff : k'.castSucc ≤ j.castSucc ↔ k' ≤ j := Fin.castSucc_le_castSucc_iff
            by_cases hj : j = Fin.last m
            · subst hj
              have hle : k' ≤ Fin.last m := Fin.le_last k'
              rw [ite_eq_left (hiff.mpr hle), ite_eq_left rfl, ite_eq_left hle]
              unfold geomAtom
              simp only [Fin.val_castSucc, Fin.val_last, lt_add_iff_pos_right, zero_lt_one,
                ite_true, lt_self_iff_false, ite_false]
              rw [pow_succ]
              ring
            · have hjlt : j.val < m := by
                have := j.isLt
                have hne : j.val ≠ m := fun h => hj (Fin.ext h)
                omega
              rw [ite_eq_right hj, add_zero]
              by_cases hkj : k' ≤ j
              · rw [ite_eq_left (hiff.mpr hkj), ite_eq_left hkj]
                unfold geomAtom
                simp [Fin.val_castSucc, hjlt, Nat.lt_succ_of_lt hjlt]
              · rw [ite_eq_right (fun h => hkj (hiff.mp h)), ite_eq_right hkj]
          calc
            (∑ j : Fin (m + 1), if k'.castSucc ≤ j.castSucc then geomAtom (m + 1) x j.castSucc else 0) +
                x ^ (m + 1)
                = (∑ j : Fin (m + 1), if k'.castSucc ≤ j.castSucc then geomAtom (m + 1) x j.castSucc else 0) +
                    ∑ j : Fin (m + 1), if j = Fin.last m then x ^ (m + 1) else 0 := by
                  simp
            _ = ∑ j : Fin (m + 1),
                  ((if k'.castSucc ≤ j.castSucc then geomAtom (m + 1) x j.castSucc else 0) +
                    (if j = Fin.last m then x ^ (m + 1) else 0)) := (Finset.sum_add_distrib).symm
            _ = ∑ j : Fin (m + 1), if k' ≤ j then geomAtom m x j else 0 :=
                  Finset.sum_congr rfl fun j _ => hterm j
        linarith
      rw [hsplit]
      have hih := ih k'
      unfold tailMass at hih
      rw [hih]
      simp [Fin.val_castSucc]

theorem geomAtom_sum_one (m : ℕ) (x : ℚ) :
    ∑ k : Fin (m + 1), geomAtom m x k = 1 := by
  have h0 := tailMass_geomAtom m x 0
  unfold tailMass at h0
  simpa using h0

/-- Weighted mixture of truncated geometric distributions over `Fin L` with weights `w`
and per-digit failure probabilities `d`. -/
def geomMix {L : ℕ} (m : ℕ) (w d : Fin L → ℚ) (k : Fin (m + 1)) : ℚ :=
  ∑ i : Fin L, w i * geomAtom m (d i) k

theorem geomMix_nonneg {L : ℕ} (m : ℕ) (w d : Fin L → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (k : Fin (m + 1)) :
    0 ≤ geomMix m w d k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (geomAtom_nonneg m (hd0 i) (hd1 i) k)

theorem geomMix_sum_one {L : ℕ} (m : ℕ) (w d : Fin L → ℚ)
    (hw1 : ∑ i : Fin L, w i = 1) :
    ∑ k : Fin (m + 1), geomMix m w d k = 1 := by
  unfold geomMix
  rw [Finset.sum_comm]
  have h : (∑ i : Fin L, ∑ k : Fin (m + 1), w i * geomAtom m (d i) k) = ∑ i : Fin L, w i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, geomAtom_sum_one, mul_one]
  rw [h, hw1]

/-- **Exact Geometric-Power Tail Formula**:
`tailMass (geomMix m w d) k = ∑ i, w i * (d i) ^ k.val` for every `k : Fin (m + 1)`. -/
theorem tailMass_geomMix {L : ℕ} (m : ℕ) (w d : Fin L → ℚ) (k : Fin (m + 1)) :
    tailMass (geomMix m w d) k = ∑ i : Fin L, w i * (d i) ^ k.val := by
  unfold tailMass geomMix
  have h1 : (∑ j : Fin (m + 1), if k ≤ j then ∑ i : Fin L, w i * geomAtom m (d i) j else 0) =
      ∑ j : Fin (m + 1), ∑ i : Fin L, w i * (if k ≤ j then geomAtom m (d i) j else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : k ≤ j <;> simp [h]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  exact tailMass_geomAtom m (d i) k

/-! ## Section 3: Global-`D_hi` Extremal Water-Filling Dominance (`stDom`) -/

/-- Extremal water-filling distribution on `Fin (m + 1)`:
concentrates mass `B / u` at the cap `u` and remaining mass `1 - B / u` at `0`. -/
def wfExtremal (m : ℕ) (B u : ℚ) (k : Fin (m + 1)) : ℚ :=
  (1 - B / u) * geomAtom m 0 k + (B / u) * geomAtom m u k

theorem wfExtremal_sum_one (m : ℕ) (B u : ℚ) :
    ∑ k : Fin (m + 1), wfExtremal m B u k = 1 := by
  unfold wfExtremal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    geomAtom_sum_one, geomAtom_sum_one]
  ring

theorem tailMass_wfExtremal_pos (m : ℕ) (B u : ℚ) (k : Fin (m + 1)) (hk : 1 ≤ k.val) :
    tailMass (wfExtremal m B u) k = (B / u) * u ^ k.val := by
  unfold tailMass wfExtremal
  have hsplit :
      (∑ j : Fin (m + 1), if k ≤ j then (1 - B / u) * geomAtom m 0 j + (B / u) * geomAtom m u j else 0) =
      (1 - B / u) * (∑ j : Fin (m + 1), if k ≤ j then geomAtom m 0 j else 0) +
      (B / u) * (∑ j : Fin (m + 1), if k ≤ j then geomAtom m u j else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : k ≤ j <;> simp [h]
  rw [hsplit]
  change (1 - B / u) * tailMass (geomAtom m 0) k + (B / u) * tailMass (geomAtom m u) k = _
  rw [tailMass_geomAtom m 0 k, tailMass_geomAtom m u k, zero_pow (by omega : k.val ≠ 0)]
  ring

/-- **Global-`D_hi` Water-Filling First-Order Stochastic Dominance (`stDom`)**:
if `w ≥ 0`, `∑ w = 1`, `0 ≤ d i ≤ u` (`0 < u`), and `∑ w i * d i ≤ B`, then
`geomMix m w d ⪯_{st} wfExtremal m B u`! -/
theorem globalDhi_stDom_waterFill {L : ℕ} (m : ℕ) (w d : Fin L → ℚ) (B u : ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin L, w i = 1)
    (hu : 0 < u)
    (hd0 : ∀ i, 0 ≤ d i) (hdu : ∀ i, d i ≤ u)
    (hB : ∑ i : Fin L, w i * d i ≤ B) :
    stDom (geomMix m w d) (wfExtremal m B u) := by
  apply stDom_of_tail_le _ _ (geomMix_sum_one m w d hw1) (wfExtremal_sum_one m B u)
  intro k hk
  rw [tailMass_geomMix, tailMass_wfExtremal_pos m B u k hk]
  have hpow_le : ∀ i : Fin L, (d i) ^ k.val ≤ d i * u ^ (k.val - 1) := by
    intro i
    have heq : (d i) ^ k.val = d i * (d i) ^ (k.val - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd0 i) (hdu i) (k.val - 1)) (hd0 i)
  have hu_pow : (B / u) * u ^ k.val = B * u ^ (k.val - 1) := by
    have heq : u ^ k.val = u * u ^ (k.val - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [heq]
    field_simp [hu.ne']
  rw [hu_pow]
  calc
    ∑ i : Fin L, w i * (d i) ^ k.val
        ≤ ∑ i : Fin L, w i * (d i * u ^ (k.val - 1)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpow_le i) (hw i)
    _ = (∑ i : Fin L, w i * d i) * u ^ (k.val - 1) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ B * u ^ (k.val - 1) :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hu.le _)

/-! ## Section 4: Complete End-to-End Composition with `WaterFillKappaBridge` -/

/-- **Complete Zero-Gap End-to-End Chain**:
composes `globalDhi_stDom_waterFill` directly into `WaterFillKappaBridge.wf_kappa_transport_combined`,
reducing the actual geometric-mixture expectation under `U_ext` to the extremal water-filling
expectation of `U_comp - S`! -/
theorem globalDhi_wf_kappa_expect_le {L m : ℕ} {m_dim : ℕ → ℕ}
    (w_dig d_dig : Fin L → ℚ) (B u : ℚ)
    (hw_dig : ∀ i, 0 ≤ w_dig i) (hw_dig1 : ∑ i : Fin L, w_dig i = 1)
    (hu : 0 < u) (hu1 : u ≤ 1)
    (hd0 : ∀ i, 0 ≤ d_dig i) (hdu : ∀ i, d_dig i ≤ u)
    (hB : ∑ i : Fin L, w_dig i * d_dig i ≤ B)
    (D : (q : ℕ) → Fin (m_dim q + 1) → ℚ)
    (w : (q : ℕ) → Fin (m_dim q) → ℚ)
    (r κ_min U_ext U_comp : ℕ → ℚ → ℚ)
    (hD0 : ∀ q, D q 0 = 1) (hD1 : ∀ q i, 1 ≤ D q i) (hw : ∀ q i, 0 ≤ w q i)
    (hr0 : ∀ q x, 0 ≤ x → 0 ≤ r q x)
    (hrmono : ∀ q x₁ x₂, 0 ≤ x₁ → x₁ ≤ x₂ → r q x₁ ≤ r q x₂)
    (hκ0 : ∀ q x, 0 ≤ x → 0 ≤ κ_min q x)
    (hκ1 : ∀ q x, 0 ≤ x → κ_min q x * tailSum (w q) ≤ 1)
    (hκmono : ∀ q x₁ x₂, 0 ≤ x₁ → x₁ ≤ x₂ → κ_min q x₁ ≤ κ_min q x₂)
    (hstep : ∀ q x, 0 ≤ x →
      ∃ κ₁ κ₂ : ℚ,
        κ_min q x ≤ κ₁ ∧ κ₁ * tailSum (w q) ≤ 1 ∧
        κ_min q x ≤ κ₂ ∧ κ₂ * tailSum (w q) ≤ 1 ∧
        r q x + min
          (expectKappa (D q) (w q) κ₁ (fun z => U_comp (q + 1) (x * z) - U_ext (q + 1) (x * z)))
          (expectKappa (D q) (w q) κ₂ (fun z => U_comp (q + 1) (x * z) - U_ext (q + 1) (x * z))) ≤
          U_comp q x - U_ext q x)
    (steps q : ℕ) (hbase : ∀ x, 0 ≤ x → U_ext (q + steps) x ≤ U_comp (q + steps) x)
    (state : Fin (m + 1) → ℚ) (hstate : ∀ k, 0 ≤ state k)
    (hmono : ∀ i j : Fin (m + 1), i ≤ j →
      U_comp q (state i) - transportRec D w r κ_min steps q (state i) ≤
        U_comp q (state j) - transportRec D w r κ_min steps q (state j)) :
    ∑ k : Fin (m + 1), geomMix m w_dig d_dig k * U_ext q (state k) ≤
      ∑ k : Fin (m + 1), wfExtremal m B u k *
        (U_comp q (state k) - transportRec D w r κ_min steps q (state k)) :=
  wf_kappa_transport_combined D w r κ_min U_ext U_comp
    hD0 hD1 hw hr0 hrmono hκ0 hκ1 hκmono hstep steps q hbase state hstate
    (geomMix m w_dig d_dig) (wfExtremal m B u)
    (geomMix_nonneg m w_dig d_dig hw_dig hd0 (fun i => (hdu i).trans hu1))
    (globalDhi_stDom_waterFill m w_dig d_dig B u hw_dig hw_dig1 hu hd0 hdu hB)
    hmono

#print axioms stDom_of_tail_le
#print axioms tailMass_geomAtom
#print axioms geomMix_sum_one
#print axioms tailMass_geomMix
#print axioms wfExtremal_sum_one
#print axioms tailMass_wfExtremal_pos
#print axioms globalDhi_stDom_waterFill
#print axioms globalDhi_wf_kappa_expect_le

end WaterFillStDom
