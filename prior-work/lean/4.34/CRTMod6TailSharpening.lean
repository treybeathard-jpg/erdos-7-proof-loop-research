import CRTS13InfiniteTail

open scoped BigOperators

namespace CRTMod6TailSharpening

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail

/-! ## Section 1: Prime `mod 6` Dichotomy & `mod 6` Telescoping Inverse-Square Sum -/

/-- **Prime `mod 6` Dichotomy**: every prime `p ≥ 5` satisfies `p % 6 = 1 ∨ p % 6 = 5`. -/
theorem prime_ge_five_mod_six {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬(2 ∣ p) := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2' <;> omega
  have h3 : ¬(3 ∣ p) := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h3' <;> omega
  have hm2 : p % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have hm3 : p % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Pointwise `mod 6` twin-pair telescoping bound:
`1 / (6*m - 1)^2 + 1 / (6*m + 1)^2 ≤ (1 / (6*m - 3) - 1 / (6*m + 3)) / 3` for all `m ≥ 1`. -/
private theorem mod6_pair_inv_sq_le_telescope (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℚ) / ((6 * m - 1 : ℕ) : ℚ) ^ 2 + (1 : ℚ) / ((6 * m + 1 : ℕ) : ℚ) ^ 2 ≤
      ((1 : ℚ) / ((6 * m - 3 : ℕ) : ℚ) - (1 : ℚ) / ((6 * m + 3 : ℕ) : ℚ)) / 3 := by
  have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hsub1 : ((6 * m - 1 : ℕ) : ℚ) = 6 * (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub3 : ((6 * m - 3 : ℕ) : ℚ) = 6 * (m : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub1, hsub3]
  push_cast
  have h1 : (0 : ℚ) < 6 * (m : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < 6 * (m : ℚ) + 1 := by linarith
  have h3 : (0 : ℚ) < 6 * (m : ℚ) - 3 := by linarith
  have h4 : (0 : ℚ) < 6 * (m : ℚ) + 3 := by linarith
  have hden_pos : (0 : ℚ) < (6 * (m : ℚ) - 1) ^ 2 * (6 * (m : ℚ) + 1) ^ 2 *
      (6 * (m : ℚ) - 3) * (6 * (m : ℚ) + 3) := by positivity
  rw [← sub_nonneg]
  have hrew : ((1 : ℚ) / (6 * (m : ℚ) - 3) - (1 : ℚ) / (6 * (m : ℚ) + 3)) / 3 -
      ((1 : ℚ) / (6 * (m : ℚ) - 1) ^ 2 + (1 : ℚ) / (6 * (m : ℚ) + 1) ^ 2) =
      (432 * (m : ℚ) ^ 2 + 20) /
        ((6 * (m : ℚ) - 1) ^ 2 * (6 * (m : ℚ) + 1) ^ 2 * (6 * (m : ℚ) - 3) * (6 * (m : ℚ) + 3)) := by
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne']
    ring
  rw [hrew]
  exact div_nonneg (by positivity) hden_pos.le

private theorem mod6_telescope_sum_Ico (a : ℕ) :
    ∀ (d : ℕ),
      ∑ m ∈ Finset.Ico (a + 1) (a + 1 + d),
        ((1 : ℚ) / ((6 * m - 3 : ℕ) : ℚ) - (1 : ℚ) / ((6 * m + 3 : ℕ) : ℚ)) / 3 =
        ((1 : ℚ) / ((6 * a + 3 : ℕ) : ℚ) - (1 : ℚ) / ((6 * (a + d) + 3 : ℕ) : ℚ)) / 3 := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico (a + 1) (a + 1 + (d + 1)) =
        insert (a + 1 + d) (Finset.Ico (a + 1) (a + 1 + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have h1 : 6 * (a + 1 + d) - 3 = 6 * (a + d) + 3 := by omega
    have h2 : 6 * (a + 1 + d) + 3 = 6 * (a + (d + 1)) + 3 := by omega
    rw [h1, h2]
    ring

/-- **`mod 6` Telescoping Inverse-Square Sum (`mod6_inv_sq_sum_lt`)**:
for any `a : ℕ` and any finite set `S` of primes `p > 6 * a + 3`,
`∑ p ∈ S, (1 : ℚ) / p^2 < 1 / (3 * (6 * a + 3))`. -/
theorem mod6_inv_sq_sum_lt (a : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 5 ≤ p ∧ p.Prime ∧ 6 * a + 3 < p) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 < 1 / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by
  let M : ℕ := S.sup (fun p => (p + 1) / 6) + 1
  let d : ℕ := M - (a + 1)
  let I : Finset ℕ := Finset.Ico (a + 1) (a + 1 + d)
  let U : Finset ℕ := I.biUnion (fun m => ({6 * m - 1, 6 * m + 1} : Finset ℕ))
  have hSsub : S ⊆ U := by
    intro p hp
    obtain ⟨h5, hpP, hgt⟩ := hS p hp
    have hmod := prime_ge_five_mod_six h5 hpP
    let m : ℕ := (p + 1) / 6
    have hm_ge : a + 1 ≤ m := by omega
    have hm_lt : m < a + 1 + d := by
      have hsup : m ≤ S.sup (fun q => (q + 1) / 6) :=
        Finset.le_sup (f := fun q => (q + 1) / 6) hp
      omega
    have hmI : m ∈ I := Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩
    refine Finset.mem_biUnion.mpr ⟨m, hmI, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmod with h1 | h5'
    · right; omega
    · left; omega
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun m => ({6 * m - 1, 6 * m + 1} : Finset ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ hne
    have h1 : 1 ≤ m₁ := by
      have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hm₁)).1; omega
    have h2 : 1 ≤ m₂ := by
      have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hm₂)).1; omega
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    omega
  have h1 : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 ≤ ∑ p ∈ U, (1 : ℚ) / (p : ℚ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by positivity
  have h2 : ∑ p ∈ U, (1 : ℚ) / (p : ℚ) ^ 2 =
      ∑ m ∈ I, ((1 : ℚ) / ((6 * m - 1 : ℕ) : ℚ) ^ 2 + (1 : ℚ) / ((6 * m + 1 : ℕ) : ℚ) ^ 2) := by
    unfold U
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
    rw [Finset.sum_pair (by omega : 6 * m - 1 ≠ 6 * m + 1)]
  have h3 : ∑ m ∈ I, ((1 : ℚ) / ((6 * m - 1 : ℕ) : ℚ) ^ 2 + (1 : ℚ) / ((6 * m + 1 : ℕ) : ℚ) ^ 2) ≤
      ∑ m ∈ I, ((1 : ℚ) / ((6 * m - 3 : ℕ) : ℚ) - (1 : ℚ) / ((6 * m + 3 : ℕ) : ℚ)) / 3 := by
    refine Finset.sum_le_sum fun m hm => mod6_pair_inv_sq_le_telescope m ?_
    have := (Finset.mem_Ico.mp hm).1; omega
  have h4 := mod6_telescope_sum_Ico a d
  have hpos_end : (0 : ℚ) < (1 : ℚ) / ((6 * (a + d) + 3 : ℕ) : ℚ) := by
    have : 0 < 6 * (a + d) + 3 := by omega
    exact div_pos zero_lt_one (Nat.cast_pos.mpr this)
  have h5 : ((1 : ℚ) / ((6 * a + 3 : ℕ) : ℚ) - (1 : ℚ) / ((6 * (a + d) + 3 : ℕ) : ℚ)) / 3 <
      1 / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by
    have hrew : ((1 : ℚ) / ((6 * a + 3 : ℕ) : ℚ)) / 3 = 1 / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by ring
    linarith
  exact ((h1.trans h2.le).trans h3).trans_lt (h4.trans_lt h5)

/-- **Sharpened `mod 6` Infinite Tail Dual-Price Sum Bound**:
for any `a ≥ 25` (`6 * a + 3 ≥ 153`) and ANY finite set `P_supp` of primes `≥ 5`,
`∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p < 2 / (3 * (6 * a + 3))`. -/
theorem s13_mod6_tail_symDualPrice_sum_lt (a : ℕ) (ha : 25 ≤ a) (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p <
      2 / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by
  let S := P_supp.filter (6 * a + 3 < ·)
  have hS : ∀ p ∈ S, 5 ≤ p ∧ p.Prime ∧ 6 * a + 3 < p := by
    intro p hp
    have hpP := hP p (Finset.mem_filter.mp hp).1
    exact ⟨hpP.1, hpP.2, (Finset.mem_filter.mp hp).2⟩
  have hpt : ∀ p ∈ S, symDualPrice s13FirstCap p ≤ 2 * ((1 : ℚ) / (p : ℚ) ^ 2) := by
    intro p hp
    have hgt := (hS p hp).2.2
    obtain ⟨hpos, hlt⟩ := s13FirstCap_lt_two_div p (by omega)
    unfold symDualPrice
    rw [ite_eq_right (by intro h; rcases h with rfl | rfl <;> omega)]
    have hsq : (s13FirstCap p) ^ 2 ≤ (2 / (p : ℚ)) ^ 2 :=
      pow_le_pow_left₀ hpos.le hlt.le 2
    have hrew : (2 / (p : ℚ)) ^ 2 / 2 = 2 * ((1 : ℚ) / (p : ℚ) ^ 2) := by ring
    linarith
  have hsum_le : ∑ p ∈ S, symDualPrice s13FirstCap p ≤
      2 * ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt
  have htel := mod6_inv_sq_sum_lt a S hS
  have hrew : 2 * (1 / (3 * ((6 * a + 3 : ℕ) : ℚ))) = 2 / (3 * ((6 * a + 3 : ℕ) : ℚ)) := by ring
  linarith

/-! ## Section 2: Zero-Extra-Primes Sharpened Infinite Sum (`< 95121 / 10^6`) -/

/-- **Zero-Extra-Primes Sharpened Infinite Prime-Sum Bound**:
reusing ONLY `s13_head500_symDualPrice_sum_le` (`≤ 93790 / 10^6`) + `a = 83` (`6*83 + 3 = 501`,
composite `3 * 167`, tail `< 2 / 1503 < 1331 / 10^6`), proves
`∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 1000000` for ANY finite `P_supp` of primes `≥ 5`! -/
theorem s13_mod6_infinite_symDualPrice_sum_lt (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95121 / 1000000 := by
  have hsplit : ∑ p ∈ P_supp, symDualPrice s13FirstCap p =
      ∑ p ∈ P_supp.filter (· ≤ 500), symDualPrice s13FirstCap p +
      ∑ p ∈ P_supp.filter (500 < ·), symDualPrice s13FirstCap p := by
    have h := (Finset.sum_filter_add_sum_filter_not P_supp (· ≤ 500) (symDualPrice s13FirstCap)).symm
    have hneg : P_supp.filter (fun p => ¬p ≤ 500) = P_supp.filter (500 < ·) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at h
    exact h
  have hfilter_eq : P_supp.filter (500 < ·) = P_supp.filter (6 * 83 + 3 < ·) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hp, hgt⟩
      refine ⟨hp, ?_⟩
      have hne501 : p ≠ 501 := by
        intro heq; subst heq
        have hpP := (hP 501 hp).2
        have hdvd : 3 ∣ 501 := by decide
        rcases hpP.eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega
      omega
    · intro ⟨hp, hgt⟩; exact ⟨hp, by omega⟩
  rw [hsplit, hfilter_eq]
  have hhead := s13_head500_symDualPrice_sum_le P_supp hP
  have htail := s13_mod6_tail_symDualPrice_sum_lt 83 (by decide) P_supp hP
  have htail_num : (2 : ℚ) / (3 * ((6 * 83 + 3 : ℕ) : ℚ)) < 1331 / 1000000 := by norm_num
  linarith

/-- Sharpened positive `S13` margin `s13MarginMod6 := s13Deficit - 95121 / 10^6 > 1 / 980`
(nearly `3×` larger than `s13Margin > 1 / 3000`!). -/
def s13MarginMod6 : ℚ :=
  s13Deficit - 95121 / 1000000

theorem one_div_980_lt_s13MarginMod6 : (1 / 980 : ℚ) < s13MarginMod6 := by
  unfold s13MarginMod6 s13Deficit s13Background
  norm_num

/-! ## Section 3: Nearly `5×` Sharper Lean Asymptotic Blowup (`P_0(2) = 651`!) -/

/-- **Sharpened `mod 6` Asymptotic Prime-Load Blowup (`s13_mod6_asymptotic_blowup`)**:
for ANY `a ≥ 25` (`P_0 = 6 * a + 3 ≥ 153`), if NO prime `p ≤ 6 * a + 3` has `primeLoad R A p > 1`,
then SOME prime `p > 6 * a + 3` satisfies `1 + (3 / 2) * s13MarginMod6 * (6 * a + 3) < primeLoad R A p`! -/
theorem s13_mod6_asymptotic_blowup (a : ℕ) (ha : 25 ≤ a)
    (R P_supp : Finset ℕ) (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsmall : ∀ p ∈ P_supp, p ≤ 6 * a + 3 → primeLoad R A p ≤ 1) :
    ∃ p ∈ P_supp, 6 * a + 3 < p ∧
      1 + (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  have hc5 : s13FirstCap 5 = 4 / 15 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
  have hc7 : s13FirstCap 7 = 3 / 14 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
  have hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
    fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hP p hp).1 (hP p hp).2 hne5 hne7
  have hsum := arbitrary_count_symDual_sum_le R P_supp A c s13FirstCap p₁ p₂
    hA0 hpair hc hc5 hc7 hcp_le
  have hsplit_load : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * primeLoad R A p =
      ∑ p ∈ P_supp.filter (· ≤ 6 * a + 3), symDualPrice s13FirstCap p * primeLoad R A p +
      ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p * primeLoad R A p := by
    have h := (Finset.sum_filter_add_sum_filter_not P_supp (· ≤ 6 * a + 3)
      (fun p => symDualPrice s13FirstCap p * primeLoad R A p)).symm
    have hneg : P_supp.filter (fun p => ¬p ≤ 6 * a + 3) = P_supp.filter (6 * a + 3 < ·) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at h; exact h
  have hsplit_pi : ∑ p ∈ P_supp, symDualPrice s13FirstCap p =
      ∑ p ∈ P_supp.filter (· ≤ 6 * a + 3), symDualPrice s13FirstCap p +
      ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p := by
    have h := (Finset.sum_filter_add_sum_filter_not P_supp (· ≤ 6 * a + 3)
      (symDualPrice s13FirstCap)).symm
    have hneg : P_supp.filter (fun p => ¬p ≤ 6 * a + 3) = P_supp.filter (6 * a + 3 < ·) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hneg] at h; exact h
  have hle_part : ∑ p ∈ P_supp.filter (· ≤ 6 * a + 3), symDualPrice s13FirstCap p * primeLoad R A p ≤
      ∑ p ∈ P_supp.filter (· ≤ 6 * a + 3), symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hL := hsmall p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have hgt_part : ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p * primeLoad R A p ≤
      (1 + (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ)) *
        ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hL := hnot p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have htail := s13_mod6_tail_symDualPrice_sum_lt a ha P_supp hP
  have hP0_pos : (0 : ℚ) < ((6 * a + 3 : ℕ) : ℚ) := by
    have : 0 < 6 * a + 3 := by omega
    exact Nat.cast_pos.mpr this
  have hmpos : 0 < s13MarginMod6 := (by norm_num : (0 : ℚ) < 1 / 980).trans one_div_980_lt_s13MarginMod6
  have hmargin_tail : (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) *
      ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p ≤ s13MarginMod6 := by
    have hmul : (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) *
        ∑ p ∈ P_supp.filter (6 * a + 3 < ·), symDualPrice s13FirstCap p ≤
        (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) * (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) :=
      mul_le_mul_of_nonneg_left htail.le (by positivity)
    have hcancel : (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) *
        (2 / (3 * ((6 * a + 3 : ℕ) : ℚ))) = s13MarginMod6 := by
      field_simp [hP0_pos.ne']
    linarith
  have htot := s13_mod6_infinite_symDualPrice_sum_lt P_supp hP
  have hdef_eq : (95121 / 1000000 : ℚ) + s13MarginMod6 = s13Deficit := by
    unfold s13MarginMod6; ring
  linarith

/-- **Sharpened `P_0 = 651` Corollary (`forbid_le_651_forces_load_gt_two`)**:
if no prime `p ≤ 651` has `primeLoad R A p > 1`, then some prime `p > 651` has
`2 < primeLoad R A p` and some live ternary fibre `t ∈ T` carries `3 ≤ E p t`!
(Nearly `5×` tighter than `3000`, with ZERO extra primes!) -/
theorem forbid_le_651_forces_load_gt_two {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsmall : ∀ p ∈ P_supp, p ≤ 651 → primeLoad R A p ≤ 1)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, 651 < p ∧ 2 < primeLoad R A p ∧ ∃ t ∈ T, 3 ≤ E p t := by
  obtain ⟨p, hp, hgt, hload⟩ := s13_mod6_asymptotic_blowup 108 (by decide)
    R P_supp A c p₁ p₂ hP hA0 hpair hc hdef hsmall
  have h2 : (2 : ℚ) < 1 + (3 / 2 : ℚ) * s13MarginMod6 * ((6 * 108 + 3 : ℕ) : ℚ) := by
    unfold s13MarginMod6 s13Deficit s13Background
    norm_num
  have hload2 : (2 : ℚ) < primeLoad R A p := h2.trans hload
  have hmean : ((2 : ℕ) : ℚ) < (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ) := by
    rw [← hE p hp]; simpa using hload2
  obtain ⟨t, ht, h3⟩ := exists_fibre_ge_of_mean_gt 2 T hT (E p) hmean
  exact ⟨p, hp, hgt, hload2, t, ht, h3⟩

/-- **Sharpened Unbounded Extra Phases (`unbounded_extra_phases_mod6`)**:
for EVERY `k : ℕ`, with explicit cutoff `P_0(k) = 6 * (109 * k + 25) + 3 = 654 * k + 153`,
forbidding `primeLoad R A p > 1` on `p ≤ P_0(k)` forces `∃ p > P_0(k), ∃ t ∈ T, k + 2 ≤ E p t`! -/
theorem unbounded_extra_phases_mod6 {α : Type*} (k : ℕ)
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hsmall : ∀ p ∈ P_supp, p ≤ 6 * (109 * k + 25) + 3 → primeLoad R A p ≤ 1)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, 6 * (109 * k + 25) + 3 < p ∧ ∃ t ∈ T, k + 2 ≤ E p t := by
  let a : ℕ := 109 * k + 25
  obtain ⟨p, hp, hgt, hload⟩ := s13_mod6_asymptotic_blowup a (by omega)
    R P_supp A c p₁ p₂ hP hA0 hpair hc hdef hsmall
  have hk1 : ((k + 1 : ℕ) : ℚ) < 1 + (3 / 2 : ℚ) * s13MarginMod6 * ((6 * a + 3 : ℕ) : ℚ) := by
    have hmar := one_div_980_lt_s13MarginMod6
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hP0_eq : ((6 * a + 3 : ℕ) : ℚ) = (k : ℚ) * 654 + 153 := by
      dsimp only [a]; push_cast; ring
    rw [hP0_eq, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hmean : ((k + 1 : ℕ) : ℚ) < (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ) := by
    rw [← hE p hp]; exact hk1.trans hload
  obtain ⟨t, ht, hk2⟩ := exists_fibre_ge_of_mean_gt (k + 1) T hT (E p) hmean
  exact ⟨p, hp, hgt, t, ht, hk2⟩

#print axioms prime_ge_five_mod_six
#print axioms mod6_inv_sq_sum_lt
#print axioms s13_mod6_tail_symDualPrice_sum_lt
#print axioms s13_mod6_infinite_symDualPrice_sum_lt
#print axioms one_div_980_lt_s13MarginMod6
#print axioms s13_mod6_asymptotic_blowup
#print axioms forbid_le_651_forces_load_gt_two
#print axioms unbounded_extra_phases_mod6

end CRTMod6TailSharpening
