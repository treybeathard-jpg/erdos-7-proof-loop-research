import CRTTwoRepeatElimination

open scoped BigOperators

namespace CRTSharedPrimeLoad

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination

/-! ## Section 1: Mean-Load Pigeonhole on Live Fibres -/

/-- **Mean-Load Pigeonhole**: if the average extra-phase count `E : α → ℕ` across a nonempty
finite set `T` of live fibres strictly exceeds `1`, then some fibre `t ∈ T` carries at least
`2` extra phases (`2 ≤ E t`). -/
theorem exists_fibre_two_extras_of_mean_gt_one {α : Type*} (T : Finset α)
    (hT : T.Nonempty) (E : α → ℕ)
    (hmean : 1 < (∑ t ∈ T, (E t : ℚ)) / (T.card : ℚ)) :
    ∃ t ∈ T, 2 ≤ E t := by
  by_contra hnot
  push Not at hnot
  have hcard_pos : (0 : ℚ) < (T.card : ℚ) := Nat.cast_pos.mpr hT.card_pos
  have hsum : ∑ t ∈ T, (E t : ℚ) ≤ (T.card : ℚ) := by
    calc
      ∑ t ∈ T, (E t : ℚ) ≤ ∑ _t ∈ T, (1 : ℚ) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hle1 : E t ≤ 1 := Nat.lt_succ_iff.mp (hnot t ht)
        exact_mod_cast hle1
      _ = (T.card : ℚ) := by simp
  have hdiv : (∑ t ∈ T, (E t : ℚ)) / (T.card : ℚ) ≤ 1 :=
    (div_le_one hcard_pos).mpr hsum
  linarith

/-! ## Section 2: Exact S13 3-Label `(L_5, L_7)` Load Lower Bound -/

/-- Exact audited `S13` background ladder from `s13-shared-prime-load.json` (`45fb674d...`). -/
def s13Background : ℚ :=
  58307857305863286835576684949884945920829876231 /
    64510248874430598864124500000000000000000000000

/-- Exact `S13` repeating-cofactor deficit `1 - s13Background`. -/
def s13Deficit : ℚ :=
  1 - s13Background

/-- Abstract 3-label affine dual-price bound for `(L_5, L_7)`. -/
theorem three_label_affine_load_bound (R : Finset ℕ) (A c : ℕ → ℚ)
    (base p5 p7 B : ℚ)
    (hbase : 0 ≤ base) (hp5 : 0 ≤ p5) (hp7 : 0 ≤ p7)
    (hcard : R.card ≤ 3)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hc : ∀ d ∈ R, c d ≤ base + (if 5 ∣ d then p5 else 0) + (if 7 ∣ d then p7 else 0))
    (hdef : B < ∑ d ∈ R, c d * A d) :
    B - 3 * base <
      (p5 + p7) * max (∑ d ∈ R.filter (5 ∣ ·), A d) (∑ d ∈ R.filter (7 ∣ ·), A d) := by
  set L5 : ℚ := ∑ d ∈ R.filter (5 ∣ ·), A d
  set L7 : ℚ := ∑ d ∈ R.filter (7 ∣ ·), A d
  set M : ℚ := max L5 L7
  have hsumA : ∑ d ∈ R, A d ≤ 3 := by
    calc
      ∑ d ∈ R, A d ≤ ∑ _d ∈ R, (1 : ℚ) := Finset.sum_le_sum hA1
      _ = (R.card : ℚ) := by simp
      _ ≤ 3 := by exact_mod_cast hcard
  have hsplit5 : ∑ d ∈ R, (if 5 ∣ d then p5 else 0) * A d = p5 * L5 := by
    have h1 : ∑ d ∈ R, (if 5 ∣ d then p5 else 0) * A d =
        ∑ d ∈ R, if 5 ∣ d then p5 * A d else 0 := by
      apply Finset.sum_congr rfl; intro d _; by_cases h : 5 ∣ d <;> simp [h]
    rw [h1, ← Finset.sum_filter, ← Finset.mul_sum]
  have hsplit7 : ∑ d ∈ R, (if 7 ∣ d then p7 else 0) * A d = p7 * L7 := by
    have h1 : ∑ d ∈ R, (if 7 ∣ d then p7 else 0) * A d =
        ∑ d ∈ R, if 7 ∣ d then p7 * A d else 0 := by
      apply Finset.sum_congr rfl; intro d _; by_cases h : 7 ∣ d <;> simp [h]
    rw [h1, ← Finset.sum_filter, ← Finset.mul_sum]
  have hbound : ∑ d ∈ R, c d * A d ≤ 3 * base + (p5 + p7) * M := by
    calc
      ∑ d ∈ R, c d * A d
          ≤ ∑ d ∈ R, (base + (if 5 ∣ d then p5 else 0) + (if 7 ∣ d then p7 else 0)) * A d :=
            Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hc d hd) (hA0 d hd)
      _ = ∑ d ∈ R, (base * A d + (if 5 ∣ d then p5 else 0) * A d +
            (if 7 ∣ d then p7 else 0) * A d) := by
            apply Finset.sum_congr rfl; intro d _; ring
      _ = base * (∑ d ∈ R, A d) + p5 * L5 + p7 * L7 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              hsplit5, hsplit7]
      _ ≤ base * 3 + p5 * M + p7 * M := by
            have h1 : base * (∑ d ∈ R, A d) ≤ base * 3 := mul_le_mul_of_nonneg_left hsumA hbase
            have h2 : p5 * L5 ≤ p5 * M := mul_le_mul_of_nonneg_left (le_max_left L5 L7) hp5
            have h3 : p7 * L7 ≤ p7 * M := mul_le_mul_of_nonneg_left (le_max_right L5 L7) hp7
            linarith
      _ = 3 * base + (p5 + p7) * M := by ring
  linarith

/-- **Exact `S13` 3-Label Sharp Load Lower Bound (`1.072769 < max(L_5, L_7)`)**:
under Codex's exact affine dual prices `(55/3042, 31/1521, 17/910)` and `s13Deficit`,
any `R` with `R.card ≤ 3` forces `1072769 / 1000000 < max L_5 L_7`. -/
theorem three_label_max_L5_L7_gt_1072769 (R : Finset ℕ) (A c : ℕ → ℚ)
    (hcard : R.card ≤ 3)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hc : ∀ d ∈ R, c d ≤ 55 / 3042 + (if 5 ∣ d then 31 / 1521 else 0) +
      (if 7 ∣ d then 17 / 910 else 0))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    (1072769 / 1000000 : ℚ) <
      max (∑ d ∈ R.filter (5 ∣ ·), A d) (∑ d ∈ R.filter (7 ∣ ·), A d) := by
  have h := three_label_affine_load_bound R A c (55 / 3042) (31 / 1521) (17 / 910) s13Deficit
    (by norm_num) (by norm_num) (by norm_num) hcard hA0 hA1 hc hdef
  have hnum : (31 / 1521 + 17 / 910 : ℚ) * (1072769 / 1000000) ≤ s13Deficit - 3 * (55 / 3042) := by
    unfold s13Deficit s13Background
    norm_num
  have hpos : (0 : ℚ) < 31 / 1521 + 17 / 910 := by norm_num
  nlinarith

/-- **Exact `S13` 3-Label Load Strictly Exceeds `1` (`1 < max(L_5, L_7)`)**. -/
theorem three_label_max_L5_L7_gt_one (R : Finset ℕ) (A c : ℕ → ℚ)
    (hcard : R.card ≤ 3)
    (hA0 : ∀ d ∈ R, 0 ≤ A d) (hA1 : ∀ d ∈ R, A d ≤ 1)
    (hc : ∀ d ∈ R, c d ≤ 55 / 3042 + (if 5 ∣ d then 31 / 1521 else 0) +
      (if 7 ∣ d then 17 / 910 else 0))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    1 < max (∑ d ∈ R.filter (5 ∣ ·), A d) (∑ d ∈ R.filter (7 ∣ ·), A d) :=
  (by norm_num : (1 : ℚ) < 1072769 / 1000000).trans
    (three_label_max_L5_L7_gt_1072769 R A c hcard hA0 hA1 hc hdef)

/-! ## Section 3: Adjacent-Pairing Matching Rearrangement Inequality -/

/-- Flattened list of `2 * ps.length` endpoints of a matching `ps : List (ℕ × ℕ)`. -/
def flatPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap (fun p => [p.1, p.2])

/-- Sum of pairwise products `∑ (a, b) ∈ ps, w a * w b`. -/
def pairSum (w : ℕ → ℚ) (ps : List (ℕ × ℕ)) : ℚ :=
  (ps.map (fun p => w p.1 * w p.2)).sum

private theorem flatPairs_length (ps : List (ℕ × ℕ)) :
    (flatPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [flatPairs]
  | cons p tl ih =>
    simp only [flatPairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- Extracting the unique pair containing a given endpoint `x ∈ flatPairs ps`. -/
private theorem extract_pair_of_mem (w : ℕ → ℚ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), x ∈ flatPairs ps →
      ∃ (y : ℕ) (rest : List (ℕ × ℕ)),
        rest.length + 1 = ps.length ∧
        pairSum w ps = w x * w y + pairSum w rest ∧
        (flatPairs ps).Perm (x :: y :: flatPairs rest)
  | [], _, hx => by simp [flatPairs] at hx
  | (a, b) :: tl, x, hx => by
    have hmem : x = a ∨ x = b ∨ x ∈ flatPairs tl := by
      simpa [flatPairs] using hx
    rcases hmem with rfl | rfl | htl
    · exact ⟨b, tl, rfl, by simp [pairSum], List.Perm.refl _⟩
    · refine ⟨a, tl, rfl, ?_, ?_⟩
      · simp [pairSum, mul_comm]
      · simpa [flatPairs] using List.Perm.swap x a (flatPairs tl)
    · obtain ⟨y, rest, hlen, hsum, hperm⟩ := extract_pair_of_mem w tl x htl
      refine ⟨y, (a, b) :: rest, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [pairSum, List.map_cons, List.sum_cons] at hsum ⊢
        linarith
      · have h1 : (a :: b :: flatPairs tl).Perm (a :: b :: x :: y :: flatPairs rest) :=
          (hperm.cons b).cons a
        have h2 : (a :: b :: x :: y :: flatPairs rest).Perm (x :: y :: a :: b :: flatPairs rest) :=
          (((List.Perm.swap x b (y :: flatPairs rest)).cons a).trans
            (List.Perm.swap x a (b :: y :: flatPairs rest))).trans
            ((((List.Perm.swap y b (flatPairs rest)).cons a).trans
              (List.Perm.swap y a (b :: flatPairs rest))).cons x)
        simpa [flatPairs] using h1.trans h2

private theorem flatPairs_shift_eq : ∀ (ps : List (ℕ × ℕ)),
    flatPairs (ps.map (fun p => (p.1 - 2, p.2 - 2))) =
      (flatPairs ps).map (fun u => u - 2)
  | [] => rfl
  | p :: tl => by
    simp only [flatPairs, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [← flatPairs, ← flatPairs, flatPairs_shift_eq tl]

private theorem flatPairs_shift_nodup {ps : List (ℕ × ℕ)}
    (hnod : (flatPairs ps).Nodup) (hge2 : ∀ u ∈ flatPairs ps, 2 ≤ u) :
    (flatPairs (ps.map (fun p => (p.1 - 2, p.2 - 2)))).Nodup := by
  rw [flatPairs_shift_eq]
  refine List.Nodup.map_on ?_ hnod
  intro u hu v hv huv
  have hu2 := hge2 u hu
  have hv2 := hge2 v hv
  omega

private theorem pairSum_shift (w : ℕ → ℚ) :
    ∀ {ps : List (ℕ × ℕ)}, (∀ u ∈ flatPairs ps, 2 ≤ u) →
      pairSum w ps = pairSum (fun i => w (i + 2)) (ps.map (fun p => (p.1 - 2, p.2 - 2)))
  | [], _ => by simp [pairSum]
  | p :: tl, hge2 => by
    have hp1 : 2 ≤ p.1 := hge2 p.1 (by simp [flatPairs])
    have hp2 : 2 ≤ p.2 := hge2 p.2 (by simp [flatPairs])
    have htl : ∀ u ∈ flatPairs tl, 2 ≤ u := fun u hu => by
      apply hge2 u
      change u ∈ p.1 :: p.2 :: flatPairs tl
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)
    change w p.1 * w p.2 + pairSum w tl =
      w ((p.1 - 2) + 2) * w ((p.2 - 2) + 2) +
        pairSum (fun i => w (i + 2)) (tl.map (fun q => (q.1 - 2, q.2 - 2)))
    rw [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hp2, pairSum_shift w htl]

/-- Core induction: any `n`-pair matching on distinct indices in `ℕ` has pairwise product sum
bounded by the greedy adjacent-pair sum `∑ k < n, w (2*k) * w (2*k + 1)`. -/
theorem list_matching_prod_le_adjacent (n : ℕ) :
    ∀ (w : ℕ → ℚ), (∀ i j, i ≤ j → w j ≤ w i) → (∀ i, 0 ≤ w i) →
      ∀ (ps : List (ℕ × ℕ)), ps.length = n → (flatPairs ps).Nodup →
        pairSum w ps ≤ ∑ k ∈ Finset.range n, w (2 * k) * w (2 * k + 1) := by
  induction n with
  | zero =>
    intro w _ _ ps hlen _
    cases ps with
    | nil => simp [pairSum]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro w hw_anti hw_nonneg ps hlen hnod
    have hflat_len : (flatPairs ps).length = 2 * (n + 1) := by
      rw [flatPairs_length, hlen]
    let S : Finset ℕ := (flatPairs ps).toFinset
    have hScard : S.card = 2 * (n + 1) := by
      rw [List.toFinset_card_of_nodup hnod, hflat_len]
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ : ℕ := S.min' hSne
    have hx₀_S : x₀ ∈ S := Finset.min'_mem S hSne
    have hx₀_le : ∀ u ∈ S, x₀ ≤ u := fun u hu => Finset.min'_le S u hu
    have hS1_card : (S.erase x₀).card = 2 * n + 1 := by
      rw [Finset.card_erase_of_mem hx₀_S, hScard]; omega
    have hS1_ne : (S.erase x₀).Nonempty := Finset.card_pos.mp (by omega)
    let x₁ : ℕ := (S.erase x₀).min' hS1_ne
    have hx₁_erase : x₁ ∈ S.erase x₀ := Finset.min'_mem _ hS1_ne
    have hx₁_S : x₁ ∈ S := Finset.mem_of_mem_erase hx₁_erase
    have hx₁_ne : x₁ ≠ x₀ := Finset.ne_of_mem_erase hx₁_erase
    have hx₀_lt_x₁ : x₀ < x₁ := lt_of_le_of_ne (hx₀_le x₁ hx₁_S) hx₁_ne.symm
    have hx₁_ge1 : 1 ≤ x₁ := by omega
    have hx₁_le : ∀ u ∈ S, u ≠ x₀ → x₁ ≤ u := fun u hu hne =>
      Finset.min'_le (S.erase x₀) u (Finset.mem_erase.mpr ⟨hne, hu⟩)
    have hge2_of_ne : ∀ u ∈ S, u ≠ x₀ → u ≠ x₁ → 2 ≤ u := by
      intro u hu hne0 hne1
      have hle := hx₁_le u hu hne0
      omega
    have hx01_bound : w x₀ * w x₁ ≤ w 0 * w 1 :=
      mul_le_mul (hw_anti 0 x₀ (Nat.zero_le x₀)) (hw_anti 1 x₁ hx₁_ge1)
        (hw_nonneg x₁) (hw_nonneg 0)
    have hsum_succ' : ∑ k ∈ Finset.range (n + 1), w (2 * k) * w (2 * k + 1) =
        w 0 * w 1 + ∑ k ∈ Finset.range n, w (2 * k + 2) * w (2 * k + 3) := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [mul_zero, zero_add]
      congr 1
    -- Helper to close once we have a remaining n-pair list `rem` with all endpoints ≥ 2
    have hclose : ∀ (rem : List (ℕ × ℕ)), rem.length = n → (flatPairs rem).Nodup →
        (∀ u ∈ flatPairs rem, 2 ≤ u) →
        pairSum w rem ≤ ∑ k ∈ Finset.range n, w (2 * k + 2) * w (2 * k + 3) := by
      intro rem hrem_len hrem_nod hrem_ge2
      let w' : ℕ → ℚ := fun i => w (i + 2)
      have hw'_anti : ∀ i j, i ≤ j → w' j ≤ w' i := fun i j hij =>
        hw_anti (i + 2) (j + 2) (by omega)
      have hw'_nonneg : ∀ i, 0 ≤ w' i := fun i => hw_nonneg (i + 2)
      let rem' := rem.map (fun p => (p.1 - 2, p.2 - 2))
      have hrem'_len : rem'.length = n := by simp [rem', hrem_len]
      have hrem'_nod : (flatPairs rem').Nodup := flatPairs_shift_nodup hrem_nod hrem_ge2
      rw [pairSum_shift w hrem_ge2]
      have hih := ih w' hw'_anti hw'_nonneg rem' hrem'_len hrem'_nod
      simpa [w', Nat.add_assoc] using hih
    obtain ⟨y, ps₁, hlen₁, hsum₁, hperm₁⟩ := extract_pair_of_mem w ps x₀ (List.mem_toFinset.mp hx₀_S)
    have hnod₁ : (x₀ :: y :: flatPairs ps₁).Nodup := hperm₁.nodup_iff.mp hnod
    have hps₁_len : ps₁.length = n := by omega
    by_cases hy : y = x₁
    · subst hy
      have hps₁_nod : (flatPairs ps₁).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnod₁).2).2
      have hps₁_ge2 : ∀ u ∈ flatPairs ps₁, 2 ≤ u := by
        intro u hu
        have huS : u ∈ S := List.mem_toFinset.mpr (hperm₁.symm.subset (by simp [hu]))
        have hne0 : u ≠ x₀ := fun h => (List.nodup_cons.mp hnod₁).1 (by subst h; simp [hu])
        have hne1 : u ≠ x₁ := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnod₁).2).1 (by subst h; exact hu)
        exact hge2_of_ne u huS hne0 hne1
      rw [hsum₁, hsum_succ']
      linarith [hclose ps₁ hps₁_len hps₁_nod hps₁_ge2]
    · have hx₁_in_ps₁ : x₁ ∈ flatPairs ps₁ := by
        have h1 : x₁ ∈ x₀ :: y :: flatPairs ps₁ :=
          hperm₁.subset (List.mem_toFinset.mp hx₁_S)
        simp only [List.mem_cons] at h1
        rcases h1 with h0 | hy' | hmem
        · exact absurd h0 hx₁_ne
        · exact absurd hy'.symm hy
        · exact hmem
      obtain ⟨z, ps₂, hlen₂, hsum₂, hperm₂⟩ := extract_pair_of_mem w ps₁ x₁ hx₁_in_ps₁
      have hperm_all : (flatPairs ps).Perm (x₀ :: y :: x₁ :: z :: flatPairs ps₂) :=
        hperm₁.trans ((hperm₂.cons y).cons x₀)
      have hnod_all : (x₀ :: y :: x₁ :: z :: flatPairs ps₂).Nodup :=
        hperm_all.nodup_iff.mp hnod
      have hy_S : y ∈ S := List.mem_toFinset.mpr (hperm_all.symm.subset (by simp))
      have hz_S : z ∈ S := List.mem_toFinset.mpr (hperm_all.symm.subset (by simp))
      have hy_ne0 : y ≠ x₀ := fun h => (List.nodup_cons.mp hnod_all).1 (by subst h; simp)
      have hz_ne0 : z ≠ x₀ := fun h => (List.nodup_cons.mp hnod_all).1 (by subst h; simp)
      have hz_ne1 : z ≠ x₁ := fun h =>
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnod_all).2).2).1 (by subst h; simp)
      have hx₀_le_z : x₀ ≤ z := hx₀_le z hz_S
      have hx₁_le_y : x₁ ≤ y := hx₁_le y hy_S hy_ne0
      have hswap : w x₀ * w y + w x₁ * w z ≤ w x₀ * w x₁ + w y * w z := by
        have h0 : 0 ≤ (w x₀ - w z) * (w x₁ - w y) :=
          mul_nonneg (sub_nonneg.mpr (hw_anti x₀ z hx₀_le_z))
            (sub_nonneg.mpr (hw_anti x₁ y hx₁_le_y))
        linarith
      let ps_new : List (ℕ × ℕ) := (y, z) :: ps₂
      have hnew_len : ps_new.length = n := by simp [ps_new]; omega
      have hnew_nod : (flatPairs ps_new).Nodup := by
        have hnod_yz : (y :: z :: flatPairs ps₂).Nodup := by
          have h1 := (List.nodup_cons.mp hnod_all).2
          have hy_not : y ∉ z :: flatPairs ps₂ := fun h => (List.nodup_cons.mp h1).1 (by simp [h])
          have hz_nod : (z :: flatPairs ps₂).Nodup :=
            (List.nodup_cons.mp (List.nodup_cons.mp h1).2).2
          exact List.nodup_cons.mpr ⟨hy_not, hz_nod⟩
        simpa [ps_new, flatPairs] using hnod_yz
      have hnew_ge2 : ∀ u ∈ flatPairs ps_new, 2 ≤ u := by
        intro u hu
        have hu' : u = y ∨ u = z ∨ u ∈ flatPairs ps₂ := by simpa [ps_new, flatPairs] using hu
        rcases hu' with rfl | rfl | hps2
        · exact hge2_of_ne u hy_S hy_ne0 hy
        · exact hge2_of_ne u hz_S hz_ne0 hz_ne1
        · have huS : u ∈ S := List.mem_toFinset.mpr (hperm_all.symm.subset (by simp [hps2]))
          have hne0 : u ≠ x₀ := fun h => (List.nodup_cons.mp hnod_all).1 (by subst h; simp [hps2])
          have hne1 : u ≠ x₁ := fun h =>
            (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnod_all).2).2).1
              (by subst h; simp [hps2])
          exact hge2_of_ne u huS hne0 hne1
      have hnew_sum : pairSum w ps_new = w y * w z + pairSum w ps₂ := by simp [ps_new, pairSum]
      rw [hsum₁, hsum₂, hsum_succ']
      linarith [hclose ps_new hnew_len hnew_nod hnew_ge2, hswap, hnew_sum]

/-- **Adjacent-Pairing Matching Rearrangement Inequality (`Fin m` interface)**:
for any antitone nonnegative sequence `w : ℕ → ℚ` and `m` pairwise-disjoint pairs `(a k, b k)`,
`∑ k : Fin m, w (a k) * w (b k) ≤ ∑ k : Fin m, w (2 * k.val) * w (2 * k.val + 1)`. -/
theorem matching_prod_le_adjacent_pairs {m : ℕ} (w : ℕ → ℚ)
    (hw_anti : ∀ i j, i ≤ j → w j ≤ w i) (hw_nonneg : ∀ i, 0 ≤ w i)
    (a b : Fin m → ℕ)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ k₁ k₂ : Fin m, a k₁ ≠ b k₂) :
    ∑ k : Fin m, w (a k) * w (b k) ≤
      ∑ k : Fin m, w (2 * k.val) * w (2 * k.val + 1) := by
  let ps : List (ℕ × ℕ) := (List.finRange m).map (fun k => (a k, b k))
  have hlen : ps.length = m := by simp [ps]
  have hnod : (flatPairs ps).Nodup := by
    have hsub : ∀ (l : List (Fin m)), l.Nodup →
        (flatPairs (l.map (fun k => (a k, b k)))).Nodup := by
      intro l hl
      induction l with
      | nil => simp [flatPairs]
      | cons k tl ih =>
        have hktl := List.nodup_cons.mp hl
        have ih' := ih hktl.2
        simp only [flatPairs, List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
        have hmem_tl : ∀ u ∈ flatPairs (tl.map (fun j => (a j, b j))),
            ∃ j ∈ tl, u = a j ∨ u = b j := by
          intro u hu
          simp only [flatPairs, List.mem_flatMap, List.mem_map] at hu
          rcases hu with ⟨⟨x, y⟩, ⟨j, hj, hxy⟩, hmem⟩
          injection hxy with hx hy
          subst hx; subst hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact ⟨j, hj, hmem⟩
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih'⟩⟩
        · intro ha_in
          simp only [List.mem_cons] at ha_in
          rcases ha_in with hab | htl_in
          · exact hdisj k k hab
          · obtain ⟨j, hj, hju | hju⟩ := hmem_tl (a k) htl_in
            · exact hktl.1 (ha_inj hju ▸ hj)
            · exact hdisj k j hju
        · intro hb_in
          obtain ⟨j, hj, hju | hju⟩ := hmem_tl (b k) hb_in
          · exact hdisj j k hju.symm
          · exact hktl.1 (hb_inj hju ▸ hj)
    exact hsub (List.finRange m) (List.nodup_finRange m)
  have hsum_lhs : pairSum w ps = ∑ k : Fin m, w (a k) * w (b k) := by
    unfold pairSum
    simp only [ps, List.map_map]
    rw [← Fin.sum_univ_def]
    rfl
  have hsum_rhs : ∑ k ∈ Finset.range m, w (2 * k) * w (2 * k + 1) =
      ∑ k : Fin m, w (2 * k.val) * w (2 * k.val + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => w (2 * k) * w (2 * k + 1)) m]
  rw [← hsum_lhs, ← hsum_rhs]
  exact list_matching_prod_le_adjacent m w hw_anti hw_nonneg ps hlen hnod

/-! ## Section 4: Same-Schedule `240k` `{55, 65}` Elimination (`35 ∈ R` Forced!) -/

/-- Exact audited `240k` occupancy from Codex's `shared-prime-and-cutoff-receipt.json` (`54a80bec...`). -/
def occupancy240k : ℚ :=
  1683591139974713377205405534863669 / 1807052247000000000000000000000000

/-- Exact audited `240k` repeating-cofactor deficit `1 - occupancy240k ≈ 0.068321825`. -/
def deficit240k : ℚ :=
  1 - occupancy240k

/-- **Same-Schedule `240k` Unconditional `35 ∈ R` Theorem**:
any finite set `R` of at most 2 odd exterior mixed cofactors (`d.Coprime 6 ∧ d.primeFactors.Nontrivial`)
whose `MixedCapSchedule.cofactorCap` sum exceeds `deficit240k` MUST contain `35` (`35 ∈ R`) —
eliminating `{55, 65}` unconditionally! -/
theorem two_repeat_forces_35_at_240k {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hcard : R.card ≤ 2)
    (hdef : deficit240k < ∑ d ∈ R, cofactorCap d) :
    35 ∈ R := by
  by_contra h35
  have hle := two_repeat_sum_le_without_35 hR hcard h35
  have hgap : (3 / 88 + 176 / 5265 : ℚ) ≤ deficit240k := by
    unfold deficit240k occupancy240k
    norm_num
  linarith

#print axioms exists_fibre_two_extras_of_mean_gt_one
#print axioms three_label_affine_load_bound
#print axioms three_label_max_L5_L7_gt_1072769
#print axioms three_label_max_L5_L7_gt_one
#print axioms list_matching_prod_le_adjacent
#print axioms matching_prod_le_adjacent_pairs
#print axioms two_repeat_forces_35_at_240k

end CRTSharedPrimeLoad
