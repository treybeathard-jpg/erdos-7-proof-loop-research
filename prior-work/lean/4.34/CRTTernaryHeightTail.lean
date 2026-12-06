import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

open scoped BigOperators

namespace CRTTernaryHeightTail

/-! ## Section 1: Exact Finite-Height Ternary Tail Identity & Monotonicity -/

/-- Number of live fibres at ternary height `h`: `(3^h + 1) / 2`. -/
def liveCount (h : ℕ) : ℕ :=
  (3 ^ h + 1) / 2

theorem two_mul_liveCount (h : ℕ) : 2 * liveCount h = 3 ^ h + 1 := by
  unfold liveCount
  have hodd : Odd (3 ^ h) := Odd.pow (by decide : Odd (3 : ℕ))
  rcases hodd with ⟨k, hk⟩
  omega

theorem liveCount_pos (h : ℕ) : 0 < liveCount h := by
  have h2 := two_mul_liveCount h
  have hpow : 0 < 3 ^ h := pow_pos (by decide : 0 < 3) h
  omega

/-- Finite-height ternary tail count above level `r`: `∑ j ∈ Icc (r + 1) h, 3^(h - j)`. -/
def tailSum (h r : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (r + 1) h, 3 ^ (h - j)

theorem tailSum_eq_zero_of_le {h r : ℕ} (hhr : h ≤ r) : tailSum h r = 0 := by
  unfold tailSum
  have hempty : Finset.Icc (r + 1) h = ∅ := by
    rw [Finset.Icc_eq_empty_iff]
    omega
  rw [hempty, Finset.sum_empty]

theorem tailSum_eq_zero_of_lt {h r : ℕ} (hhr : h < r) : tailSum h r = 0 :=
  tailSum_eq_zero_of_le (le_of_lt hhr)

theorem two_mul_geom_sum_three (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, 3 ^ i = 3 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    omega

theorem tailSum_eq_geom_sum {h r : ℕ} (hrh : r ≤ h) :
    tailSum h r = ∑ i ∈ Finset.range (h - r), 3 ^ i := by
  unfold tailSum
  symm
  refine Finset.sum_bij (fun i _ => h - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨h - j, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hsub : h - (h - i) = i := by omega
    rw [hsub]

theorem two_mul_tailSum {h r : ℕ} (hrh : r ≤ h) :
    2 * tailSum h r = 3 ^ (h - r) - 1 := by
  rw [tailSum_eq_geom_sum hrh, two_mul_geom_sum_three]

/-- **Exact Finite-Height Ternary Tail Identity**:
for `r ≤ h`, `(tailSum h r : ℚ) / liveCount h = (3^(h - r) - 1) / (3^h + 1)`. -/
theorem ternary_height_tail_eq {h r : ℕ} (hrh : r ≤ h) :
    (tailSum h r : ℚ) / (liveCount h : ℚ) =
      ((3 ^ (h - r) : ℚ) - 1) / ((3 ^ h : ℚ) + 1) := by
  have hlc_pos : (0 : ℚ) < (liveCount h : ℚ) := Nat.cast_pos.mpr (liveCount_pos h)
  have hden_pos : (0 : ℚ) < (3 ^ h : ℚ) + 1 := by positivity
  rw [div_eq_div_iff hlc_pos.ne' hden_pos.ne']
  have hts : (2 : ℚ) * (tailSum h r : ℚ) = (3 ^ (h - r) : ℚ) - 1 := by
    have h1 : 1 ≤ 3 ^ (h - r) := Nat.one_le_pow (h - r) 3 (by decide)
    have hnat := two_mul_tailSum hrh
    have hq : ((2 * tailSum h r : ℕ) : ℚ) = ((3 ^ (h - r) - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hq
    exact hq
  have hlc : (2 : ℚ) * (liveCount h : ℚ) = (3 ^ h : ℚ) + 1 := by
    have hnat := two_mul_liveCount h
    have hq : ((2 * liveCount h : ℕ) : ℚ) = ((3 ^ h + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at hq
    exact hq
  rw [← hlc, ← hts]
  ring

/-- **Strict Infinite-Limit Dominance**:
for all `h r : ℕ`, `(tailSum h r : ℚ) / liveCount h < 1 / 3^r`. -/
theorem ternary_height_tail_lt_inv_pow (h r : ℕ) :
    (tailSum h r : ℚ) / (liveCount h : ℚ) < 1 / (3 ^ r : ℚ) := by
  by_cases hrh : r ≤ h
  · rw [ternary_height_tail_eq hrh]
    have hden1 : (0 : ℚ) < (3 ^ h : ℚ) + 1 := by positivity
    have hden2 : (0 : ℚ) < (3 ^ r : ℚ) := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hpow : (3 ^ (h - r) : ℚ) * (3 ^ r : ℚ) = (3 ^ h : ℚ) := by
      rw [← pow_add, Nat.sub_add_cancel hrh]
    have h3r : (0 : ℚ) < (3 ^ r : ℚ) := by positivity
    nlinarith
  · have hlt : h < r := by omega
    rw [tailSum_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    positivity

/-- **Height Monotonicity**:
the finite-height ternary tail ratio increases monotonically with `h`. -/
theorem ternary_height_tail_mono_h (h r : ℕ) :
    (tailSum h r : ℚ) / (liveCount h : ℚ) ≤
      (tailSum (h + 1) r : ℚ) / (liveCount (h + 1) : ℚ) := by
  by_cases hrh : r ≤ h
  · have hrh1 : r ≤ h + 1 := Nat.le_succ_of_le hrh
    rw [ternary_height_tail_eq hrh, ternary_height_tail_eq hrh1]
    have hden1 : (0 : ℚ) < (3 ^ h : ℚ) + 1 := by positivity
    have hden2 : (0 : ℚ) < (3 ^ (h + 1) : ℚ) + 1 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hsub : h + 1 - r = (h - r) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]
    have h3hr : (0 : ℚ) < (3 ^ (h - r) : ℚ) := by positivity
    have h3h : (0 : ℚ) < (3 ^ h : ℚ) := by positivity
    nlinarith
  · have hlt : h < r := by omega
    rw [tailSum_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
    positivity

theorem ternary_height_tail_mono_le {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (r : ℕ) :
    (tailSum h₁ r : ℚ) / (liveCount h₁ : ℚ) ≤
      (tailSum h₂ r : ℚ) / (liveCount h₂ : ℚ) := by
  induction hle with
  | refl => exact le_refl _
  | @step m _ ih => exact ih.trans (ternary_height_tail_mono_h m r)

/-! ## Section 2: Greedy Tail-Cap Lower Bound on Repeating Cofactor Count -/

/-- Sum of the first `m` entries of `L`. -/
def topPrefixSum (L : List ℚ) (m : ℕ) : ℚ :=
  (L.take m).sum

/-- Greedy budget at cardinality `k` given descending top-list `L` and tail cap `u`:
takes the top `min k L.length` entries from `L` and charges `u` for the remaining `k - min k L.length`. -/
def greedyBudget (L : List ℚ) (u : ℚ) (k : ℕ) : ℚ :=
  topPrefixSum L (min k L.length) + ((k - min k L.length : ℕ) : ℚ) * u

theorem list_pairwise_ge_getElem {L : List ℚ} (hL : L.Pairwise (· ≥ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[j] ≤ L[i]'(lt_of_le_of_lt hij hj) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp hL i j (lt_trans hlt hj) hj hlt

theorem take_sum_eq_fin_sum (L : List ℚ) (m : ℕ) (hm : m ≤ L.length) :
    (L.take m).sum = ∑ i : Fin m, L[i.val]'(lt_of_lt_of_le i.isLt hm) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (Nat.le_of_succ_le hm)]
    rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hm), List.sum_append,
      List.sum_singleton]

theorem orderEmb_self_le {n m : ℕ} (e : Fin m ↪o Fin n) (j : Fin m) :
    j.val ≤ (e j).val := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩ := by
      simp [Fin.lt_def]
    have he := e.strictMono hlt
    have hprev := ih (Nat.lt_of_succ_lt hk)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev he)

/-- Any `S.card` distinct indices from a descending list `L` sum to at most the top `S.card` prefix sum. -/
theorem finset_sum_le_take_sum {L : List ℚ} (hL : L.Pairwise (· ≥ ·))
    (S : Finset (Fin L.length)) :
    ∑ i ∈ S, L[i.val] ≤ topPrefixSum L S.card := by
  unfold topPrefixSum
  have hcard : S.card ≤ L.length := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [take_sum_eq_fin_sum L S.card hcard]
  let e : Fin S.card ↪o Fin L.length := S.orderEmbOfFin rfl
  have hsum : ∑ i ∈ S, L[i.val] = ∑ j : Fin S.card, L[(e j).val] := by
    symm
    refine Finset.sum_bij (fun j _ => e j) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.orderEmbOfFin_mem S rfl j
    · intro j₁ _ j₂ _ heq
      exact e.injective heq
    · intro i hi
      have hmem : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro j _
      rfl
  rw [hsum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact list_pairwise_ge_getElem hL (orderEmb_self_le e j) (e j).isLt

/-- Replacing a tail-cap entry `u` with an entry `L[m] ≥ u` can only increase the budget. -/
theorem topPrefixSum_tail_le_step {L : List ℚ} {u : ℚ}
    (hLu : ∀ i : Fin L.length, u ≤ L[i.val])
    {m k : ℕ} (hm : m < L.length) (hk : m + 1 ≤ k) :
    topPrefixSum L m + ((k - m : ℕ) : ℚ) * u ≤
      topPrefixSum L (m + 1) + ((k - (m + 1) : ℕ) : ℚ) * u := by
  unfold topPrefixSum
  rw [List.take_succ_eq_append_getElem hm, List.sum_append, List.sum_singleton]
  have hsub : k - m = (k - (m + 1)) + 1 := by omega
  rw [hsub, Nat.cast_add, Nat.cast_one]
  have hLm : u ≤ L[m] := hLu ⟨m, hm⟩
  linarith

theorem topPrefixSum_tail_le_of_le {L : List ℚ} {u : ℚ}
    (hLu : ∀ i : Fin L.length, u ≤ L[i.val])
    {m₁ m₂ k : ℕ} (hm : m₁ ≤ m₂) (hm2 : m₂ ≤ L.length) (hk : m₂ ≤ k) :
    topPrefixSum L m₁ + ((k - m₁ : ℕ) : ℚ) * u ≤
      topPrefixSum L m₂ + ((k - m₂ : ℕ) : ℚ) * u := by
  induction hm with
  | refl => exact le_refl _
  | @step m _ ih =>
    have hm_lt : m < L.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm2
    have hm_le : m ≤ L.length := Nat.le_of_lt hm_lt
    have hk_le : m ≤ k := Nat.le_of_succ_le hk
    exact (ih hm_le hk_le).trans (topPrefixSum_tail_le_step hLu hm_lt hk)

theorem greedyBudget_step {L : List ℚ} {u : ℚ}
    (hu : 0 ≤ u) (hLu : ∀ i : Fin L.length, u ≤ L[i.val]) (k : ℕ) :
    greedyBudget L u k ≤ greedyBudget L u (k + 1) := by
  unfold greedyBudget topPrefixSum
  by_cases hk : k < L.length
  · have hmin1 : min k L.length = k := min_eq_left (Nat.le_of_lt hk)
    have hmin2 : min (k + 1) L.length = k + 1 := min_eq_left hk
    rw [hmin1, hmin2, Nat.sub_self, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, add_zero]
    rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
    have hLk : 0 ≤ L[k] := hu.trans (hLu ⟨k, hk⟩)
    linarith
  · have hge : L.length ≤ k := by omega
    have hmin1 : min k L.length = L.length := min_eq_right hge
    have hmin2 : min (k + 1) L.length = L.length := min_eq_right (Nat.le_succ_of_le hge)
    rw [hmin1, hmin2]
    have hsub : k + 1 - L.length = (k - L.length) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    linarith

theorem greedyBudget_mono {L : List ℚ} {u : ℚ}
    (hu : 0 ≤ u) (hLu : ∀ i : Fin L.length, u ≤ L[i.val])
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    greedyBudget L u k₁ ≤ greedyBudget L u k₂ := by
  induction hk with
  | refl => exact le_refl _
  | @step m _ ih => exact ih.trans (greedyBudget_step hu hLu m)

/-- **Intersection + Tail Split Upper Bound**:
splits `∑ x ∈ R, w x` into `R ∩ Top` (bounded by the top `(R ∩ Top).card` entries of `L`)
plus `R \ Top` (bounded by `(R.card - (R ∩ Top).card) * u`). -/
theorem greedy_sum_le_inter_tail {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (L : List ℚ) (u : ℚ)
    (f : α → Fin L.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ L[(f x).val])
    (hL : L.Pairwise (· ≥ ·))
    (htail : ∀ x, x ∉ Top → w x ≤ u) :
    ∑ x ∈ R, w x ≤
      topPrefixSum L (R ∩ Top).card + ((R.card - (R ∩ Top).card : ℕ) : ℚ) * u := by
  have hdisj : Disjoint (R ∩ Top) (R \ Top) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (R ∩ Top) ∪ (R \ Top) = R := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsplit : ∑ x ∈ R, w x = ∑ x ∈ R ∩ Top, w x + ∑ x ∈ R \ Top, w x := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have hinter : ∑ x ∈ R ∩ Top, w x ≤ topPrefixSum L (R ∩ Top).card := by
    have hinj_inter : Set.InjOn f ((R ∩ Top : Finset α) : Set α) :=
      hf_inj.mono (by intro x hx; exact (Finset.mem_inter.mp hx).2)
    calc
      ∑ x ∈ R ∩ Top, w x
          ≤ ∑ x ∈ R ∩ Top, L[(f x).val] :=
            Finset.sum_le_sum fun x hx => hf_le x (Finset.mem_inter.mp hx).2
      _ = ∑ i ∈ (R ∩ Top).image f, L[i.val] := by
            rw [Finset.sum_image hinj_inter]
      _ ≤ topPrefixSum L ((R ∩ Top).image f).card :=
            finset_sum_le_take_sum hL ((R ∩ Top).image f)
      _ = topPrefixSum L (R ∩ Top).card := by
            rw [Finset.card_image_of_injOn hinj_inter]
  have hsdiff_card : (R \ Top).card = R.card - (R ∩ Top).card := by
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hadd
    omega
  have hsdiff : ∑ x ∈ R \ Top, w x ≤ ((R.card - (R ∩ Top).card : ℕ) : ℚ) * u := by
    calc
      ∑ x ∈ R \ Top, w x
          ≤ ∑ _x ∈ R \ Top, u :=
            Finset.sum_le_sum fun x hx => htail x (Finset.mem_sdiff.mp hx).2
      _ = ((R \ Top).card : ℚ) * u := by
            simp
      _ = ((R.card - (R ∩ Top).card : ℕ) : ℚ) * u := by
            rw [hsdiff_card]
  linarith

/-- **Greedy Budget Upper Bound on `R`**:
`∑ x ∈ R, w x ≤ greedyBudget L u R.card`. -/
theorem greedy_sum_le_budget {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (L : List ℚ) (u : ℚ)
    (f : α → Fin L.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ L[(f x).val])
    (hL : L.Pairwise (· ≥ ·))
    (hLu : ∀ i : Fin L.length, u ≤ L[i.val])
    (htail : ∀ x, x ∉ Top → w x ≤ u) :
    ∑ x ∈ R, w x ≤ greedyBudget L u R.card := by
  have h1 := greedy_sum_le_inter_tail R Top w L u f hf_inj hf_le hL htail
  have hinj_inter : Set.InjOn f ((R ∩ Top : Finset α) : Set α) :=
    hf_inj.mono (by intro x hx; exact (Finset.mem_inter.mp hx).2)
  have hm_le_L : (R ∩ Top).card ≤ L.length := by
    calc
      (R ∩ Top).card = ((R ∩ Top).image f).card := (Finset.card_image_of_injOn hinj_inter).symm
      _ ≤ Fintype.card (Fin L.length) := Finset.card_le_univ _
      _ = L.length := Fintype.card_fin L.length
  have hm_le_R : (R ∩ Top).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
  have hm_le_min : (R ∩ Top).card ≤ min R.card L.length := le_min hm_le_R hm_le_L
  have h2 := topPrefixSum_tail_le_of_le hLu hm_le_min (min_le_right R.card L.length)
    (min_le_left R.card L.length)
  exact h1.trans h2

/-- **Greedy Tail-Cap Lower Bound on Repeating Cofactor Count**:
if `∑ x ∈ R, w x > B` and `greedyBudget L u k ≤ B`, then `k + 1 ≤ R.card`. -/
theorem greedy_repeat_count_lower_bound {α : Type*} [DecidableEq α]
    (R Top : Finset α) (w : α → ℚ) (L : List ℚ) (u B : ℚ) (k : ℕ)
    (f : α → Fin L.length)
    (hf_inj : Set.InjOn f (Top : Set α))
    (hf_le : ∀ x ∈ Top, w x ≤ L[(f x).val])
    (hL : L.Pairwise (· ≥ ·))
    (hu : 0 ≤ u)
    (hLu : ∀ i : Fin L.length, u ≤ L[i.val])
    (htail : ∀ x, x ∉ Top → w x ≤ u)
    (hdef : B < ∑ x ∈ R, w x)
    (hbud : greedyBudget L u k ≤ B) :
    k + 1 ≤ R.card := by
  by_contra hnot
  have hle : R.card ≤ k := by omega
  have hsum := greedy_sum_le_budget R Top w L u f hf_inj hf_le hL hLu htail
  have hmono := greedyBudget_mono hu hLu hle
  linarith

#print axioms two_mul_liveCount
#print axioms liveCount_pos
#print axioms tailSum_eq_zero_of_lt
#print axioms two_mul_tailSum
#print axioms ternary_height_tail_eq
#print axioms ternary_height_tail_lt_inv_pow
#print axioms ternary_height_tail_mono_h
#print axioms ternary_height_tail_mono_le
#print axioms finset_sum_le_take_sum
#print axioms greedyBudget_mono
#print axioms greedy_sum_le_inter_tail
#print axioms greedy_sum_le_budget
#print axioms greedy_repeat_count_lower_bound

end CRTTernaryHeightTail
