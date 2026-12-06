import CRTTernaryHeightTail

open scoped BigOperators

namespace CRTConcreteRepeatCounts

open CRTTernaryHeightTail

/-! ## Section 1: Concrete Top-52 Cofactor Caps, Tail Cap, and Height Budget Floors

Pinned read-only from Codex's weighted-repeat-counts.json (27077ab7...) and
weighted-repeat-pure.json (ef1338c4..., height_budget_lower_decimal_1e8). -/

/-- Uniform tail cap u = 4 / 785 for all repeating exterior mixed cofactors outside the top 52. -/
def tailCapU : ℚ := 4 / 785

/-- Exact descending list of the 52 leading exterior mixed cofactor caps (≥ 4 / 785). -/
def leadingCaps : List ℚ := [
  2 / 35, 3 / 88, 176 / 5265, 135 / 4928,
  22 / 819, 16 / 663, 68 / 3325, 30 / 1547,
  77 / 4370, 153 / 9310, 5 / 312, 252 / 17425,
  99 / 6992, 116 / 8877, 81 / 6970, 225 / 19448,
  2 / 175, 880 / 77571, 435 / 41426, 4 / 395,
  104 / 10339, 459 / 46816, 748 / 77805, 1148 / 122625,
  945 / 111872, 847 / 102258, 276 / 33575, 2 / 245,
  9 / 1106, 585 / 72373, 884 / 114525, 41 / 5450,
  9 / 1232, 88 / 12285, 12 / 1729, 1701 / 245344,
  3 / 440, 308 / 45305, 176 / 26325, 621 / 94010,
  2204 / 334635, 236 / 37587, 6525 / 1041568, 221 / 35630,
  580 / 94419, 1155 / 193154, 572 / 102225, 1653 / 312326,
  8 / 1547, 644 / 124659, 1136 / 220185, 4004 / 778815
]

/-- Rational 10^6-ceiling upper bounds for each entry of leadingCaps (for fast 
orm_num). -/
def leadingCapsCeil : List ℚ := [
  57143 / 1000000, 34091 / 1000000, 33429 / 1000000, 27395 / 1000000,
  26863 / 1000000, 24133 / 1000000, 20452 / 1000000, 19393 / 1000000,
  17621 / 1000000, 16434 / 1000000, 16026 / 1000000, 14462 / 1000000,
  14160 / 1000000, 13068 / 1000000, 11622 / 1000000, 11570 / 1000000,
  11429 / 1000000, 11345 / 1000000, 10501 / 1000000, 10127 / 1000000,
  10059 / 1000000, 9805 / 1000000, 9614 / 1000000, 9362 / 1000000,
  8448 / 1000000, 8283 / 1000000, 8221 / 1000000, 8164 / 1000000,
  8138 / 1000000, 8084 / 1000000, 7719 / 1000000, 7523 / 1000000,
  7306 / 1000000, 7164 / 1000000, 6941 / 1000000, 6934 / 1000000,
  6819 / 1000000, 6799 / 1000000, 6686 / 1000000, 6606 / 1000000,
  6587 / 1000000, 6279 / 1000000, 6265 / 1000000, 6203 / 1000000,
  6143 / 1000000, 5980 / 1000000, 5596 / 1000000, 5293 / 1000000,
  5172 / 1000000, 5167 / 1000000, 5160 / 1000000, 5142 / 1000000
]

/-- Archived exact 10^-8 floor lower bounds B_h on the repeating-cofactor budget at height h. -/
def budgetFloor : ℕ → ℚ
  | 1 => 41954680 / 100000000
  | 2 => 24094448 / 100000000
  | 3 => 13631078 / 100000000
  | 4 => 9017516 / 100000000
  | _ => 0

theorem leadingCaps_length : leadingCaps.length = 52 := rfl

theorem tailCapU_nonneg : 0 ≤ tailCapU := by
  unfold tailCapU
  norm_num

/-! ## Section 2: Monotonicity, Tail-Cap Floor, and Elementwise Upper Bound -/

theorem leadingCaps_isChain_ge : List.IsChain (· ≥ ·) leadingCaps := by
  unfold leadingCaps
  repeat first | exact List.IsChain.nil | exact List.IsChain.singleton _ | (refine List.IsChain.cons_cons (by norm_num) ?_)

theorem leadingCaps_pairwise_ge : leadingCaps.Pairwise (· ≥ ·) :=
  List.isChain_iff_pairwise.mp leadingCaps_isChain_ge

theorem tailCapU_le_leadingCaps : ∀ i : Fin leadingCaps.length, tailCapU ≤ leadingCaps[i.val] := by
  intro i
  have hlast : tailCapU ≤ leadingCaps[51]'(by decide) := by
    unfold tailCapU leadingCaps
    norm_num
  have hle : i.val ≤ 51 := by
    have := i.isLt
    change i.val < 52 at this
    omega
  exact hlast.trans (list_pairwise_ge_getElem leadingCaps_pairwise_ge hle (by decide))

theorem list_sum_le_of_forall₂ {xs ys : List ℚ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.sum_cons]
    linarith

theorem leadingCaps_le_ceil : List.Forall₂ (· ≤ ·) leadingCaps leadingCapsCeil := by
  unfold leadingCaps leadingCapsCeil
  repeat first | exact List.Forall₂.nil | (refine List.Forall₂.cons (by norm_num) ?_)

theorem leadingCaps_sum_le : leadingCaps.sum ≤ leadingCapsCeil.sum :=
  list_sum_le_of_forall₂ leadingCaps_le_ceil

theorem list_forall₂_take {α β : Type*} {R : α → β → Prop} :
    ∀ (n : ℕ) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.take n) (ys.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], _ => by simp
  | n + 1, _ :: _, _ :: _, List.Forall₂.cons hxy htl =>
    List.Forall₂.cons hxy (list_forall₂_take n htl)

theorem leadingCaps_take11_sum_le :
    (leadingCaps.take 11).sum ≤ (leadingCapsCeil.take 11).sum := by
  apply list_sum_le_of_forall₂
  exact list_forall₂_take 11 leadingCaps_le_ceil

/-! ## Section 3: Exact Finite-Height Ternary Tail Ratios at h ∈ {1, 2, 3, 4} -/

theorem height_tail_ratio_1 : (tailSum 1 0 : ℚ) / (liveCount 1 : ℚ) = 1 / 2 := by
  rw [ternary_height_tail_eq (by omega)]
  norm_num

theorem height_tail_ratio_2 : (tailSum 2 0 : ℚ) / (liveCount 2 : ℚ) = 4 / 5 := by
  rw [ternary_height_tail_eq (by omega)]
  norm_num

theorem height_tail_ratio_3 : (tailSum 3 0 : ℚ) / (liveCount 3 : ℚ) = 13 / 14 := by
  rw [ternary_height_tail_eq (by omega)]
  norm_num

theorem height_tail_ratio_4 : (tailSum 4 0 : ℚ) / (liveCount 4 : ℚ) = 40 / 41 := by
  rw [ternary_height_tail_eq (by omega)]
  norm_num

/-! ## Section 4: Concrete Greedy Budget Inequalities at k ∈ {93, 11, 3, 2} -/

theorem greedyBudget_93_le :
    greedyBudget leadingCaps tailCapU 93 * ((tailSum 1 0 : ℚ) / (liveCount 1 : ℚ)) ≤
      budgetFloor 1 := by
  rw [height_tail_ratio_1]
  unfold greedyBudget topPrefixSum
  rw [leadingCaps_length]
  have htake : leadingCaps.take (min 93 52) = leadingCaps := by
    rw [show min 93 52 = 52 by decide, List.take_of_length_le (by rw [leadingCaps_length])]
  rw [htake]
  have hceil : leadingCapsCeil.sum = 628926 / 1000000 := by
    unfold leadingCapsCeil
    norm_num
  have hsum : leadingCaps.sum ≤ 628926 / 1000000 := by
    rw [← hceil]
    exact leadingCaps_sum_le
  have hcalc : ((628926 : ℚ) / 1000000 +
      ((93 - min 93 52 : ℕ) : ℚ) * tailCapU) * (1 / 2) ≤ budgetFloor 1 := by
    unfold tailCapU budgetFloor
    norm_num
  linarith

theorem greedyBudget_11_le :
    greedyBudget leadingCaps tailCapU 11 * ((tailSum 2 0 : ℚ) / (liveCount 2 : ℚ)) ≤
      budgetFloor 2 := by
  rw [height_tail_ratio_2]
  unfold greedyBudget topPrefixSum
  rw [leadingCaps_length]
  have hmin : min 11 52 = 11 := by decide
  rw [hmin, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  have hceil : (leadingCapsCeil.take 11).sum = 292980 / 1000000 := by
    unfold leadingCapsCeil
    norm_num
  have hsum : (leadingCaps.take 11).sum ≤ 292980 / 1000000 := by
    rw [← hceil]
    exact leadingCaps_take11_sum_le
  have hcalc : ((292980 : ℚ) / 1000000) * (4 / 5) ≤
      budgetFloor 2 := by
    unfold budgetFloor
    norm_num
  linarith

theorem greedyBudget_3_le :
    greedyBudget leadingCaps tailCapU 3 * ((tailSum 3 0 : ℚ) / (liveCount 3 : ℚ)) ≤
      budgetFloor 3 := by
  rw [height_tail_ratio_3]
  unfold greedyBudget topPrefixSum
  rw [leadingCaps_length]
  have hmin : min 3 52 = 3 := by decide
  rw [hmin, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  unfold leadingCaps budgetFloor
  norm_num

theorem greedyBudget_2_le :
    greedyBudget leadingCaps tailCapU 2 * ((tailSum 4 0 : ℚ) / (liveCount 4 : ℚ)) ≤
      budgetFloor 4 := by
  rw [height_tail_ratio_4]
  unfold greedyBudget topPrefixSum
  rw [leadingCaps_length]
  have hmin : min 2 52 = 2 := by decide
  rw [hmin, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  unfold leadingCaps budgetFloor
  norm_num

/-! ## Section 5: Concrete Repeating-Cofactor Lower Bounds [94, 12, 4, 3] at Heights [1, 2, 3, 4] -/

/-- Helper reducing a weighted budget inequality (∑ w) * weight > B to greedy_repeat_count_lower_bound. -/
private theorem repeat_count_of_weighted_budget {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (f : α → Fin leadingCaps.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ leadingCaps[(f x).val])
    (htail : ∀ x, x ∉ Top → w x ≤ tailCapU)
    {weight B : ℚ} {k : ℕ}
    (hw_pos : 0 < weight)
    (hdef : B < (∑ x ∈ R, w x) * weight)
    (hbud : greedyBudget leadingCaps tailCapU k * weight ≤ B) :
    k + 1 ≤ R.card := by
  apply greedy_repeat_count_lower_bound R Top w leadingCaps tailCapU (B / weight) k f
    hf_inj hf_le leadingCaps_pairwise_ge tailCapU_nonneg tailCapU_le_leadingCaps htail
  · exact (div_lt_iff₀ hw_pos).mpr hdef
  · exact (le_div_iff₀ hw_pos).mpr hbud

/-- **Height h = 1 Concrete Lower Bound (94 ≤ R.card)**:
under the top-52 cofactor cap assignment, tail cap 4/785, and height-1 budget deficit
41954680/10^8 < (∑ x ∈ R, w x) * (tailSum 1 0 / liveCount 1), any repeating set R has 94 ≤ R.card. -/
theorem repeat_count_ge_94_at_height_1 {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (f : α → Fin leadingCaps.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ leadingCaps[(f x).val])
    (htail : ∀ x, x ∉ Top → w x ≤ tailCapU)
    (hdef : budgetFloor 1 < (∑ x ∈ R, w x) * ((tailSum 1 0 : ℚ) / (liveCount 1 : ℚ))) :
    94 ≤ R.card :=
  repeat_count_of_weighted_budget R Top w f hf_inj hf_le htail
    (by rw [height_tail_ratio_1]; norm_num) hdef greedyBudget_93_le

/-- **Height h = 2 Concrete Lower Bound (12 ≤ R.card)**:
under the top-52 cofactor cap assignment, tail cap 4/785, and height-2 budget deficit
24094448/10^8 < (∑ x ∈ R, w x) * (tailSum 2 0 / liveCount 2), any repeating set R has 12 ≤ R.card. -/
theorem repeat_count_ge_12_at_height_2 {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (f : α → Fin leadingCaps.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ leadingCaps[(f x).val])
    (htail : ∀ x, x ∉ Top → w x ≤ tailCapU)
    (hdef : budgetFloor 2 < (∑ x ∈ R, w x) * ((tailSum 2 0 : ℚ) / (liveCount 2 : ℚ))) :
    12 ≤ R.card :=
  repeat_count_of_weighted_budget R Top w f hf_inj hf_le htail
    (by rw [height_tail_ratio_2]; norm_num) hdef greedyBudget_11_le

/-- **Height h = 3 Concrete Lower Bound (4 ≤ R.card)**:
under the top-52 cofactor cap assignment, tail cap 4/785, and height-3 budget deficit
13631078/10^8 < (∑ x ∈ R, w x) * (tailSum 3 0 / liveCount 3), any repeating set R has 4 ≤ R.card. -/
theorem repeat_count_ge_4_at_height_3 {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (f : α → Fin leadingCaps.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ leadingCaps[(f x).val])
    (htail : ∀ x, x ∉ Top → w x ≤ tailCapU)
    (hdef : budgetFloor 3 < (∑ x ∈ R, w x) * ((tailSum 3 0 : ℚ) / (liveCount 3 : ℚ))) :
    4 ≤ R.card :=
  repeat_count_of_weighted_budget R Top w f hf_inj hf_le htail
    (by rw [height_tail_ratio_3]; norm_num) hdef greedyBudget_3_le

/-- **Height h = 4 Concrete Lower Bound (3 ≤ R.card)**:
under the top-52 cofactor cap assignment, tail cap 4/785, and height-4 budget deficit
9017516/10^8 < (∑ x ∈ R, w x) * (tailSum 4 0 / liveCount 4), any repeating set R has 3 ≤ R.card. -/
theorem repeat_count_ge_3_at_height_4 {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (f : α → Fin leadingCaps.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ leadingCaps[(f x).val])
    (htail : ∀ x, x ∉ Top → w x ≤ tailCapU)
    (hdef : budgetFloor 4 < (∑ x ∈ R, w x) * ((tailSum 4 0 : ℚ) / (liveCount 4 : ℚ))) :
    3 ≤ R.card :=
  repeat_count_of_weighted_budget R Top w f hf_inj hf_le htail
    (by rw [height_tail_ratio_4]; norm_num) hdef greedyBudget_2_le

#print axioms leadingCaps_pairwise_ge
#print axioms tailCapU_le_leadingCaps
#print axioms greedyBudget_93_le
#print axioms greedyBudget_11_le
#print axioms greedyBudget_3_le
#print axioms greedyBudget_2_le
#print axioms repeat_count_ge_94_at_height_1
#print axioms repeat_count_ge_12_at_height_2
#print axioms repeat_count_ge_4_at_height_3
#print axioms repeat_count_ge_3_at_height_4

end CRTConcreteRepeatCounts
