import CRTPrimeLoadCascade

open scoped BigOperators

namespace CRTS13InfiniteTail

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade

/-! ## Section 1: Exact `S13` `first_cap` Schedule & `< 2 / p` Tail Bound -/

/-- Exact `S13` first-level prime cap matching `check_s13_forward_interval.py` (`9a64ab9a...`):
identical to `MixedCapSchedule.firstCap p` for every `p ≠ 11`, and `15 / 104` at `p = 11`. -/
def s13FirstCap (p : ℕ) : ℚ :=
  if p = 11 then 15 / 104 else MixedCapSchedule.firstCap p

private theorem scaled_index_le_pow_s13 (c b : ℕ) (hb : 1 ≤ b) (hbase : c * b ≤ 2 ^ b)
    (m : ℕ) (hm : b ≤ m) : c * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ n hbn ih =>
    have hn : 1 ≤ n := hb.trans hbn
    have hs : n + 1 ≤ n * 2 := by omega
    calc
      c * (n + 1) ≤ c * (n * 2) := Nat.mul_le_mul_left _ hs
      _ = c * n * 2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (n + 1) := (pow_succ (2 : ℕ) n).symm

private theorem scaled_log2_le_s13 (p c b : ℕ) (hp : 0 < p) (hb : 1 ≤ b)
    (hp2 : 2 ^ b ≤ p) (hbase : c * b ≤ 2 ^ b) : c * p.log2 ≤ p := by
  have hl : b ≤ p.log2 := (Nat.le_log2 hp.ne').mpr hp2
  exact (scaled_index_le_pow_s13 c b hb hbase p.log2 hl).trans (Nat.log2_self_le hp.ne')

/-- For EVERY `p > 151`, `0 < s13FirstCap p` and `s13FirstCap p < 2 / p`. -/
theorem s13FirstCap_lt_two_div (p : ℕ) (hp : 151 < p) :
    0 < s13FirstCap p ∧ s13FirstCap p < 2 / (p : ℚ) := by
  have hne11 : p ≠ 11 := by omega
  unfold s13FirstCap
  rw [ite_eq_right hne11]
  have hlog : 16 * p.log2 ≤ p :=
    scaled_log2_le_s13 p 16 7 (by omega) (by decide) (by norm_num; omega) (by decide)
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hp151Q : (151 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 151 ≤ p by omega)
  have hbare : bareCap p ≤ p.log2 := by
    unfold bareCap
    rw [ite_eq_right (by omega : p ≠ 5), ite_eq_right (by omega : ¬p ≤ 11),
      ite_eq_right hp.not_ge]
    exact Nat.sub_le _ _
  have hscaledQ : (16 : ℚ) * (bareCap p : ℚ) ≤ (p : ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_left 16 hbare).trans hlog
  have hratio1 : (bareCap p : ℚ) / (p : ℚ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hpQ (by norm_num)]
    linarith
  have hprod : (151 : ℚ) * (151 - 1) ≤ (p : ℚ) * ((p : ℚ) - 1) :=
    mul_le_mul hp151Q (by linarith) (by norm_num) hpQ.le
  have hratio2 : 1 / ((p : ℚ) * ((p : ℚ) - 1)) ≤ 1 / (151 * (151 - 1)) :=
    one_div_le_one_div_of_le (by norm_num) hprod
  have hhc : higherCap p = 1 := by
    unfold higherCap
    rw [ite_eq_right (by omega : p ≠ 5), ite_eq_right (by omega : ¬p ≤ 11),
      ite_eq_right hp.not_ge]
  let L : ℚ := 1 - 1 / 16 - 1 / (151 * (151 - 1))
  have hS : L ≤ survivor p := by
    unfold survivor
    rw [hhc, Nat.cast_one]
    linarith
  have hL : 0 < L := by norm_num [L]
  have hSp : 0 < survivor p := hL.trans_le hS
  have hD : threshold p ≤ 89 / 200 := by
    unfold threshold
    rw [ite_eq_right (by omega : ¬p ≤ 7), ite_eq_right (by omega : ¬p ≤ 97)]
    split <;> norm_num
  have hSD : L * (111 / 200) ≤ survivor p * (1 - threshold p) :=
    mul_le_mul hS (by linarith) (by norm_num) hSp.le
  have h2 : (1 : ℚ) < 2 * (survivor p * (1 - threshold p)) :=
    (by norm_num [L] : (1 : ℚ) < 2 * (L * (111 / 200))).trans_le
      (mul_le_mul_of_nonneg_left hSD (by norm_num))
  have hden_pos : 0 < (p : ℚ) * survivor p * (1 - threshold p) :=
    mul_pos (mul_pos hpQ hSp) (by linarith)
  refine ⟨?_, ?_⟩
  · unfold firstCap; exact div_pos zero_lt_one hden_pos
  · unfold firstCap
    rw [div_lt_div_iff₀ hden_pos hpQ]
    nlinarith

/-! ## Section 2: Odd-Integer Telescoping Bound (`∑_{odd k > N} 1/k^2 < 1 / (2*N)`) -/

private theorem odd_inv_sq_le_telescope (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 ≤
      ((1 : ℚ) / ((2 * m : ℕ) : ℚ) - (1 : ℚ) / ((2 * (m + 1) : ℕ) : ℚ)) / 2 := by
  have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  push_cast
  have h2 : (0 : ℚ) < 2 * (m : ℚ) := by positivity
  have h3 : (0 : ℚ) < 2 * ((m : ℚ) + 1) := by positivity
  have hdiff : ((1 : ℚ) / (2 * (m : ℚ)) - (1 : ℚ) / (2 * ((m : ℚ) + 1))) / 2 =
      1 / (2 * (m : ℚ) * (2 * ((m : ℚ) + 1))) := by
    field_simp
    ring
  rw [hdiff]
  apply one_div_le_one_div_of_le (mul_pos h2 h3)
  nlinarith

private theorem telescope_sum_Ico (a : ℕ) :
    ∀ (d : ℕ),
      ∑ m ∈ Finset.Ico a (a + d),
        ((1 : ℚ) / ((2 * m : ℕ) : ℚ) - (1 : ℚ) / ((2 * (m + 1) : ℕ) : ℚ)) / 2 =
        ((1 : ℚ) / ((2 * a : ℕ) : ℚ) - (1 : ℚ) / ((2 * (a + d) : ℕ) : ℚ)) / 2 := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hEq : a + (d + 1) = (a + d) + 1 := by omega
    rw [hEq]
    ring

/-- **Odd-Integer Telescoping Bound**:
for any even `N = 2 * a` (`a ≥ 1`) and any finite set `S` of odd integers strictly greater than `2 * a`,
`∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 2 < 1 / (4 * a)` (`= 1 / (2 * N)`). -/
theorem odd_inv_sq_sum_lt (a : ℕ) (ha : 1 ≤ a) (S : Finset ℕ)
    (hodd : ∀ k ∈ S, Odd k ∧ 2 * a < k) :
    ∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 2 < 1 / (2 * ((2 * a : ℕ) : ℚ)) := by
  let M : ℕ := S.sup (fun k => k / 2) + 1
  let d : ℕ := M - a
  have hmap_sub : S.image (fun k => k / 2) ⊆ Finset.Ico a (a + d) := by
    intro m hm
    obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨⟨r, rfl⟩, hgt⟩ := hodd k hkS
    have hleM : (2 * r + 1) / 2 < M := by
      have hsup : (2 * r + 1) / 2 ≤ S.sup (fun k => k / 2) :=
        Finset.le_sup (f := fun k => k / 2) hkS
      omega
    rw [Finset.mem_Ico]
    omega
  have hinj : Set.InjOn (fun k => k / 2) (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨⟨r₁, rfl⟩, _⟩ := hodd k₁ (Finset.mem_coe.mp hk₁)
    obtain ⟨⟨r₂, rfl⟩, _⟩ := hodd k₂ (Finset.mem_coe.mp hk₂)
    dsimp only at heq
    omega
  have hsum_img : ∑ k ∈ S, (1 : ℚ) / (k : ℚ) ^ 2 =
      ∑ m ∈ S.image (fun k => k / 2), (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨⟨r, rfl⟩, _⟩ := hodd k hk
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
  rw [hsum_img]
  have h1 : ∑ m ∈ S.image (fun k => k / 2), (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 ≤
      ∑ m ∈ Finset.Ico a (a + d), (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ => by positivity
  have h2 : ∑ m ∈ Finset.Ico a (a + d), (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ^ 2 ≤
      ∑ m ∈ Finset.Ico a (a + d),
        ((1 : ℚ) / ((2 * m : ℕ) : ℚ) - (1 : ℚ) / ((2 * (m + 1) : ℕ) : ℚ)) / 2 := by
    refine Finset.sum_le_sum fun m hm => odd_inv_sq_le_telescope m ?_
    rw [Finset.mem_Ico] at hm; omega
  have h3 := telescope_sum_Ico a d
  have hpos_end : (0 : ℚ) < (1 : ℚ) / ((2 * (a + d) : ℕ) : ℚ) := by
    have : 0 < 2 * (a + d) := by omega
    exact div_pos zero_lt_one (Nat.cast_pos.mpr this)
  have h4 : ((1 : ℚ) / ((2 * a : ℕ) : ℚ) - (1 : ℚ) / ((2 * (a + d) : ℕ) : ℚ)) / 2 <
      1 / (2 * ((2 * a : ℕ) : ℚ)) := by
    have hrew : ((1 : ℚ) / ((2 * a : ℕ) : ℚ)) / 2 = 1 / (2 * ((2 * a : ℕ) : ℚ)) := by ring
    linarith
  exact (h1.trans h2).trans_lt (h3.trans_lt h4)

/-- **Infinite Tail Dual-Price Sum Bound**:
for any even `N = 2 * a ≥ 152` and ANY finite set `P_supp` of primes `≥ 5`,
`∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p < 1 / (2 * a)`. -/
theorem s13_tail_symDualPrice_sum_lt (a : ℕ) (ha : 76 ≤ a) (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ P_supp.filter (2 * a < ·), symDualPrice s13FirstCap p < 1 / ((2 * a : ℕ) : ℚ) := by
  let S := P_supp.filter (2 * a < ·)
  have hodd : ∀ p ∈ S, Odd p ∧ 2 * a < p := by
    intro p hp
    have hpP := (hP p (Finset.mem_filter.mp hp).1).2
    have hp_gt := (Finset.mem_filter.mp hp).2
    refine ⟨hpP.odd_of_ne_two (by omega), hp_gt⟩
  have hpt : ∀ p ∈ S, symDualPrice s13FirstCap p ≤ 2 * ((1 : ℚ) / (p : ℚ) ^ 2) := by
    intro p hp
    have hp_gt := (Finset.mem_filter.mp hp).2
    have h151 : 151 < p := by omega
    obtain ⟨hpos, hlt⟩ := s13FirstCap_lt_two_div p h151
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
  have htel := odd_inv_sq_sum_lt a (by omega) S hodd
  have hrew : 2 * (1 / (2 * ((2 * a : ℕ) : ℚ))) = 1 / ((2 * a : ℕ) : ℚ) := by ring
  linarith

/-! ## Section 3: Explicit 93-Prime Head Bound (`5 ≤ p ≤ 500`, `sum ≤ 93790 / 10^6`) -/

/-- The 93 primes in `[5, 500]`. -/
def primes500List : List ℕ := [
  5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
  223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389,
  397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
  487, 491, 499
]

/-- Exact `10^6`-ceiling upper bounds on `symDualPrice s13FirstCap p` for the 93 primes in `[5, 500]`. -/
def primes500Ceils : List ℚ := [
  28572 / 1000000, 28572 / 1000000, 10402 / 1000000, 7858 / 1000000, 4095 / 1000000, 2941 / 1000000, 2183 / 1000000, 1471 / 1000000,
  1201 / 1000000, 722 / 1000000, 712 / 1000000, 617 / 1000000, 476 / 1000000, 419 / 1000000, 306 / 1000000, 278 / 1000000,
  221 / 1000000, 188 / 1000000, 188 / 1000000, 186 / 1000000, 161 / 1000000, 132 / 1000000, 103 / 1000000, 115 / 1000000,
  110 / 1000000, 101 / 1000000, 98 / 1000000, 91 / 1000000, 72 / 1000000, 68 / 1000000, 62 / 1000000, 60 / 1000000,
  52 / 1000000, 50 / 1000000, 47 / 1000000, 43 / 1000000, 41 / 1000000, 38 / 1000000, 36 / 1000000, 35 / 1000000,
  31 / 1000000, 31 / 1000000, 29 / 1000000, 29 / 1000000, 25 / 1000000, 23 / 1000000, 22 / 1000000, 22 / 1000000,
  21 / 1000000, 20 / 1000000, 20 / 1000000, 18 / 1000000, 17 / 1000000, 17 / 1000000, 16 / 1000000, 16 / 1000000,
  15 / 1000000, 14 / 1000000, 14 / 1000000, 13 / 1000000, 12 / 1000000, 12 / 1000000, 12 / 1000000, 11 / 1000000,
  11 / 1000000, 10 / 1000000, 10 / 1000000, 9 / 1000000, 9 / 1000000, 9 / 1000000, 9 / 1000000, 8 / 1000000,
  8 / 1000000, 8 / 1000000, 8 / 1000000, 7 / 1000000, 7 / 1000000, 7 / 1000000, 7 / 1000000, 7 / 1000000,
  6 / 1000000, 6 / 1000000, 6 / 1000000, 6 / 1000000, 6 / 1000000, 6 / 1000000, 6 / 1000000, 6 / 1000000,
  5 / 1000000, 5 / 1000000, 5 / 1000000, 5 / 1000000, 5 / 1000000
]

private def isComposite500 (n : ℕ) : Bool :=
  (n > 2 && n % 2 == 0) || (n > 3 && n % 3 == 0) || (n > 5 && n % 5 == 0) ||
  (n > 7 && n % 7 == 0) || (n > 11 && n % 11 == 0) || (n > 13 && n % 13 == 0) ||
  (n > 17 && n % 17 == 0) || (n > 19 && n % 19 == 0)

private theorem not_isComposite500_of_prime {p : ℕ} (hp : p.Prime) :
    isComposite500 p = false := by
  have hnotdvd : ∀ q : ℕ, 1 < q → ¬(p > q ∧ p % q = 0) := by
    intro q hq ⟨hgt, hmod⟩
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega
  unfold isComposite500
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    (by_contra h; push Not at h; exact hnotdvd _ (by decide) h)

private theorem mem_primes500List_chunk (offset : ℕ) (hchunk :
    ((List.range 100).map (· + offset)).filter (fun p => decide (5 ≤ p) && !isComposite500 p) ⊆
      primes500List)
    {p : ℕ} (h5 : 5 ≤ p) (hlo : offset ≤ p) (hhi : p < offset + 100) (hp : p.Prime) :
    p ∈ primes500List := by
  apply hchunk
  rw [List.mem_filter, List.mem_map]
  refine ⟨⟨p - offset, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
  simp [decide_eq_true h5, not_isComposite500_of_prime hp]

private theorem mem_primes500List_of_prime {p : ℕ} (h5 : 5 ≤ p) (h500 : p ≤ 500) (hp : p.Prime) :
    p ∈ primes500List := by
  by_cases h1 : p < 100
  · exact mem_primes500List_chunk 0 (by decide) h5 (by omega) h1 hp
  · by_cases h2 : p < 200
    · exact mem_primes500List_chunk 100 (by decide) h5 (by omega) h2 hp
    · by_cases h3 : p < 300
      · exact mem_primes500List_chunk 200 (by decide) h5 (by omega) h3 hp
      · by_cases h4 : p < 400
        · exact mem_primes500List_chunk 300 (by decide) h5 (by omega) h4 hp
        · by_cases h5' : p < 500
          · exact mem_primes500List_chunk 400 (by decide) h5 (by omega) h5' hp
          · have h500eq : p = 500 := by omega
            subst h500eq
            have hcomp : isComposite500 500 = true := by decide
            have hfalse := not_isComposite500_of_prime hp
            simp [hcomp] at hfalse

private theorem primes500List_nodup : primes500List.Nodup := by decide

private theorem list_sum_le_of_forall₂_s13 {xs ys : List ℚ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.sum_cons]; linarith

private theorem primes500_symDualPrice_forall₂ :
    List.Forall₂ (fun p u => symDualPrice s13FirstCap p ≤ u) primes500List primes500Ceils := by
  unfold primes500List primes500Ceils
  refine List.Forall₂.cons (by unfold symDualPrice; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 157 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 163 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 167 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 173 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 179 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 181 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 191 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 193 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 197 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 199 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 211 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 223 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 227 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 229 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 233 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 239 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 241 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 251 = 7 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 257 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 263 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 269 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 271 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 277 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 281 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 283 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 293 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 307 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 311 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 313 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 317 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 331 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 337 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 347 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 349 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 353 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 359 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 367 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 373 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 379 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 383 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 389 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 397 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 401 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 409 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 419 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 421 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 431 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 433 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 439 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 443 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 449 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 457 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 461 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 463 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 467 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 479 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 487 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 491 = 8 by decide]; norm_num) ?_
  refine List.Forall₂.cons (by unfold symDualPrice s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; rw [show Nat.log2 499 = 8 by decide]; norm_num) ?_
  exact List.Forall₂.nil

private theorem primes151_cap_le_15_104 {p : ℕ} (h5 : 5 ≤ p) (h151 : p ≤ 151) (hp : p.Prime)
    (hne5 : p ≠ 5) (hne7 : p ≠ 7) :
    0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 := by
  have hmem : p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] : List ℕ) := by
    by_cases h1 : p < 100
    · have hsub : ((List.range 100).map (· + 0)).filter (fun q => decide (5 ≤ q) && !isComposite500 q) ⊆
          ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] : List ℕ) := by decide
      apply hsub; rw [List.mem_filter, List.mem_map]
      refine ⟨⟨p, List.mem_range.mpr h1, by omega⟩, ?_⟩
      simp [decide_eq_true h5, not_isComposite500_of_prime hp]
    · have hsub : ((List.range 52).map (· + 100)).filter (fun q => decide (5 ≤ q) && !isComposite500 q) ⊆
          ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] : List ℕ) := by decide
      apply hsub; rw [List.mem_filter, List.mem_map]
      refine ⟨⟨p - 100, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      simp [decide_eq_true h5, not_isComposite500_of_prime hp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | contradiction
    | (unfold s13FirstCap firstCap survivor bareCap higherCap threshold earlyCut; norm_num)

/-- For EVERY prime `p ≥ 5` with `p ≠ 5, 7`, `0 ≤ s13FirstCap p ≤ 15 / 104`. -/
theorem s13FirstCap_le_15_104 {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hne5 : p ≠ 5) (hne7 : p ≠ 7) :
    0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 := by
  by_cases h151 : p ≤ 151
  · exact primes151_cap_le_15_104 h5 h151 hp hne5 hne7
  · obtain ⟨hpos, hlt⟩ := s13FirstCap_lt_two_div p (by omega)
    have hpQ : (152 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 152 ≤ p by omega)
    have hdiv : (2 : ℚ) / (p : ℚ) ≤ 2 / 152 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact ⟨hpos.le, hlt.le.trans (hdiv.trans (by norm_num))⟩

/-- **93-Prime Head Dual-Price Sum Bound**:
for ANY finite set `P_supp` of primes `≥ 5`,
`∑ p ∈ P_supp.filter (· ≤ 500), symDualPrice s13FirstCap p ≤ 93790 / 1000000`. -/
theorem s13_head500_symDualPrice_sum_le (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ P_supp.filter (· ≤ 500), symDualPrice s13FirstCap p ≤ 93790 / 1000000 := by
  have hsub : P_supp.filter (· ≤ 500) ⊆ primes500List.toFinset := by
    intro p hp
    have hpP := hP p (Finset.mem_filter.mp hp).1
    have hp500 := (Finset.mem_filter.mp hp).2
    exact List.mem_toFinset.mpr (mem_primes500List_of_prime hpP.1 hp500 hpP.2)
  have h1 : ∑ p ∈ P_supp.filter (· ≤ 500), symDualPrice s13FirstCap p ≤
      ∑ p ∈ primes500List.toFinset, symDualPrice s13FirstCap p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => symDualPrice_nonneg s13FirstCap p
  have h2 : ∑ p ∈ primes500List.toFinset, symDualPrice s13FirstCap p =
      (primes500List.map (symDualPrice s13FirstCap)).sum := by
    rw [List.sum_toFinset _ primes500List_nodup]
  have h3 : (primes500List.map (symDualPrice s13FirstCap)).sum ≤ primes500Ceils.sum := by
    apply list_sum_le_of_forall₂_s13
    exact List.forall₂_map_left_iff.mpr primes500_symDualPrice_forall₂
  have h4 : primes500Ceils.sum = 93790 / 1000000 := by
    unfold primes500Ceils; norm_num
  linarith

/-! ## Section 4: Complete Zero-Table Infinite Prime-Sum Bound (`< 95790 / 10^6 < s13Deficit`) -/

/-- **Unconditional Infinite Prime-Sum Bound (`ZERO 60k table`)**:
for ANY finite set `P_supp` of primes `≥ 5`,
`∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95790 / 1000000`. -/
theorem s13_infinite_symDualPrice_sum_lt (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ P_supp, symDualPrice s13FirstCap p < 95790 / 1000000 := by
  have hsplit : ∑ p ∈ P_supp, symDualPrice s13FirstCap p =
      ∑ p ∈ P_supp.filter (· ≤ 500), symDualPrice s13FirstCap p +
      ∑ p ∈ P_supp.filter (500 < ·), symDualPrice s13FirstCap p := by
    have h := (Finset.sum_filter_add_sum_filter_not P_supp (· ≤ 500) (symDualPrice s13FirstCap)).symm
    have hnot : P_supp.filter (fun p => ¬p ≤ 500) = P_supp.filter (500 < ·) := by
      ext p; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hnot] at h
    exact h
  rw [hsplit]
  have hhead := s13_head500_symDualPrice_sum_le P_supp hP
  have htail : ∑ p ∈ P_supp.filter (500 < ·), symDualPrice s13FirstCap p < 1 / 500 := by
    simpa using s13_tail_symDualPrice_sum_lt 250 (by decide) P_supp hP
  linarith

/-- **Unconditional Infinite Prime-Sum Strictly Below `s13Deficit` (`ZERO 60k table`)**. -/
theorem s13_infinite_symDualPrice_sum_lt_deficit (P_supp : Finset ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime) :
    ∑ p ∈ P_supp, symDualPrice s13FirstCap p < s13Deficit := by
  have h1 := s13_infinite_symDualPrice_sum_lt P_supp hP
  have h2 : (95790 / 1000000 : ℚ) ≤ s13Deficit := by
    unfold s13Deficit s13Background; norm_num
  linarith

/-! ## Section 5: Zero-`hU`-Hypothesis End-to-End Arbitrary-Count Load Theorems -/

/-- **Zero-`hU`-Hypothesis Arbitrary-Count Load `> 1` Theorem**:
for ANY finite set `R` of ANY size, ANY finite set `P_supp` of primes `≥ 5`, and ANY
distinct-prime-divisor selector `(p₁ d, p₂ d)` in `P_supp`, `s13Deficit < ∑ d ∈ R, c d * A d`
forces `∃ p ∈ P_supp, 1 < primeLoad R A p` — with ZERO dual-price sum hypothesis `hU`! -/
theorem s13_unconditional_prime_load_gt_one (R P_supp : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    ∃ p ∈ P_supp, 1 < primeLoad R A p := by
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
  have hle : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * primeLoad R A p ≤
      ∑ p ∈ P_supp, symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hL := hnot p hp
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have hU := s13_infinite_symDualPrice_sum_lt_deficit P_supp hP
  linarith

/-- **Zero-`hU`-Hypothesis Simultaneous Fibre-Collision Theorem (Arbitrary `|R|`)**:
forces SOME exterior prime `p ∈ P_supp` and SOME live ternary fibre `t ∈ T` to carry
`≥ 2` simultaneous extra phases (`2 ≤ E p t`), with ZERO dual-price sum hypothesis `hU`! -/
theorem s13_unconditional_exists_prime_and_fibre_two_extras {α : Type*}
    (R P_supp : Finset ℕ) (T : Finset α) (hT : T.Nonempty)
    (A c : ℕ → ℚ) (p₁ p₂ : ℕ → ℕ) (E : ℕ → α → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d)
    (hE : ∀ p ∈ P_supp, primeLoad R A p = (∑ t ∈ T, (E p t : ℚ)) / (T.card : ℚ)) :
    ∃ p ∈ P_supp, ∃ t ∈ T, 2 ≤ E p t := by
  obtain ⟨p, hp, hload⟩ := s13_unconditional_prime_load_gt_one R P_supp A c p₁ p₂ hP hA0 hpair hc hdef
  rw [hE p hp] at hload
  obtain ⟨t, ht, h2⟩ := exists_fibre_ge_of_mean_gt 1 T hT (E p) hload
  exact ⟨p, hp, t, ht, h2⟩

/-- **Zero-`hU`-Hypothesis Global Arbitrary-`|R|` Dichotomy**:
`2 < L_5 + L_7 ∨ ∃ p ∈ P_supp \ {5, 7}, 1 < L_p`, with ZERO dual-price sum hypothesis `hU`! -/
theorem s13_unconditional_dichotomy_L5_L7_or_ge11 (R P_supp : Finset ℕ) (A c : ℕ → ℚ)
    (p₁ p₂ : ℕ → ℕ)
    (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (h5 : 5 ∈ P_supp) (h7 : 7 ∈ P_supp)
    (hA0 : ∀ d ∈ R, 0 ≤ A d)
    (hpair : ∀ d ∈ R, p₁ d ≠ p₂ d ∧ p₁ d ∈ P_supp ∧ p₂ d ∈ P_supp ∧ p₁ d ∣ d ∧ p₂ d ∣ d)
    (hc : ∀ d ∈ R, c d ≤ s13FirstCap (p₁ d) * s13FirstCap (p₂ d))
    (hdef : s13Deficit < ∑ d ∈ R, c d * A d) :
    2 < primeLoad R A 5 + primeLoad R A 7 ∨
      ∃ p ∈ P_supp, p ≠ 5 ∧ p ≠ 7 ∧ 1 < primeLoad R A p := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h57, hge11⟩ := hnot
  have hc5 : s13FirstCap 5 = 4 / 15 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_five
  have hc7 : s13FirstCap 7 = 3 / 14 := by
    unfold s13FirstCap; rw [ite_eq_right (by decide)]; exact firstCap_seven
  have hcp_le : ∀ p ∈ P_supp, p ≠ 5 → p ≠ 7 → 0 ≤ s13FirstCap p ∧ s13FirstCap p ≤ 15 / 104 :=
    fun p hp hne5 hne7 => s13FirstCap_le_15_104 (hP p hp).1 (hP p hp).2 hne5 hne7
  have hsub : ({5, 7} : Finset ℕ) ⊆ P_supp := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := arbitrary_count_symDual_sum_le R P_supp A c s13FirstCap p₁ p₂
    hA0 hpair hc hc5 hc7 hcp_le
  have hU := s13_infinite_symDualPrice_sum_lt P_supp hP
  rw [← Finset.sum_sdiff hsub] at hsum hU
  have hpair_val : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p = 2 / 35 := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num
  have hpair_load : ∑ p ∈ ({5, 7} : Finset ℕ), symDualPrice s13FirstCap p * primeLoad R A p =
      (1 / 35 : ℚ) * (primeLoad R A 5 + primeLoad R A 7) := by
    rw [Finset.sum_pair (by decide)]; unfold symDualPrice; norm_num; ring
  have hrest_le : ∑ p ∈ P_supp \ {5, 7}, symDualPrice s13FirstCap p * primeLoad R A p ≤
      ∑ p ∈ P_supp \ {5, 7}, symDualPrice s13FirstCap p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hp_not := (Finset.mem_sdiff.mp hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
    have hL1 := hge11 p hp_mem hp_not.1 hp_not.2
    have hpi0 := symDualPrice_nonneg s13FirstCap p
    nlinarith
  have hnum : (1 / 35 : ℚ) * 2 + (95790 / 1000000 - 2 / 35) ≤ s13Deficit := by
    unfold s13Deficit s13Background; norm_num
  linarith

#print axioms s13FirstCap_lt_two_div
#print axioms odd_inv_sq_sum_lt
#print axioms s13_tail_symDualPrice_sum_lt
#print axioms s13FirstCap_le_15_104
#print axioms s13_head500_symDualPrice_sum_le
#print axioms s13_infinite_symDualPrice_sum_lt
#print axioms s13_infinite_symDualPrice_sum_lt_deficit
#print axioms s13_unconditional_prime_load_gt_one
#print axioms s13_unconditional_exists_prime_and_fibre_two_extras
#print axioms s13_unconditional_dichotomy_L5_L7_or_ge11

end CRTS13InfiniteTail
