import MixedCapSchedule
import CRTConcreteRepeatCounts

open scoped BigOperators

namespace CRTTop52CapTable

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts

/-! ## Section 1: Prime Classification & `firstCap` Upper-Bound Ladder -/

private theorem prime_mem_5_79 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h79 : p ≤ 79) :
    p ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide

private theorem prime_mem_83_151 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) (h151 : p ≤ 151) :
    p ∈ ([83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151] : List ℕ) := by
  interval_cases p <;> first | exact absurd hp (by decide) | decide

private theorem prime_ge_157_of_gt_151 {p : ℕ} (hp : p.Prime) (h151 : 151 < p) : 157 ≤ p := by
  by_contra hlt
  have hle : p ≤ 156 := by omega
  interval_cases p <;> exact absurd hp (by decide)

/-- Exact `firstCap` values for the 20 primes in `[5, 79]`. -/
theorem firstCap_5 : firstCap 5 = 4 / 15 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_7 : firstCap 7 = 3 / 14 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_11 : firstCap 11 = 45 / 352 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_13 : firstCap 13 = 44 / 351 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_17 : firstCap 17 = 20 / 221 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_19 : firstCap 19 = 51 / 665 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_23 : firstCap 23 = 231 / 3496 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_29 : firstCap 29 = 189 / 3485 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_31 : firstCap 31 = 145 / 2959 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_37 : firstCap 37 = 3 / 79 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_41 : firstCap 41 = 390 / 10339 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_43 : firstCap 43 = 287 / 8175 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_47 : firstCap 47 = 207 / 6715 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_53 : firstCap 53 = 221 / 7635 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_59 : firstCap 59 = 551 / 22309 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_61 : firstCap 61 = 295 / 12529 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_67 : firstCap 67 = 143 / 6815 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_71 : firstCap 71 = 805 / 41553 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_73 : firstCap 73 = 284 / 14679 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
theorem firstCap_79 : firstCap 79 = 1001 / 51921 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]

/-- Unified tail bound: for ALL primes `p ≥ 83`, `firstCap p ≤ 3 / 157`. -/
theorem firstCap_le_of_ge_83 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) :
    firstCap p ≤ 3 / 157 := by
  by_cases h151 : p ≤ 151
  · have hmem := prime_mem_83_151 hp h83 h151
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [firstCap, survivor, bareCap, higherCap, threshold, earlyCut]
  · have h157 : 157 ≤ p := prime_ge_157_of_gt_151 hp (by omega)
    have hlt := (tail_firstCap_lt_three_div p (by omega)).2.2.2
    have hpQ : (157 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h157
    have hdiv : (3 : ℚ) / (p : ℚ) ≤ 3 / 157 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact hlt.le.trans hdiv

private theorem firstCap_le_of_ge_61 {p : ℕ} (hp : p.Prime) (h61 : 61 ≤ p) :
    firstCap p ≤ 295 / 12529 := by
  by_cases h79 : p ≤ 79
  · have hmem := prime_mem_5_79 hp (by omega) h79
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_61, firstCap_67, firstCap_71, firstCap_73, firstCap_79])
  · have h83 : 83 ≤ p := by
      by_contra hlt
      have h82 : p ≤ 82 := by omega
      have h80 : 80 ≤ p := by omega
      interval_cases p <;> exact absurd hp (by decide)
    exact (firstCap_le_of_ge_83 hp h83).trans (by norm_num)

private theorem firstCap_le_of_ge_37 {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) :
    firstCap p ≤ 3 / 79 := by
  by_cases h61 : p < 61
  · have hmem := prime_mem_5_79 hp (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_37, firstCap_41, firstCap_43, firstCap_47, firstCap_53, firstCap_59])
  · exact (firstCap_le_of_ge_61 hp (by omega)).trans (by norm_num)

private theorem firstCap_le_of_ge_29 {p : ℕ} (hp : p.Prime) (h29 : 29 ≤ p) :
    firstCap p ≤ 189 / 3485 := by
  by_cases h37 : p < 37
  · have hmem := prime_mem_5_79 hp (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_29, firstCap_31])
  · exact (firstCap_le_of_ge_37 hp (by omega)).trans (by norm_num)

private theorem firstCap_le_of_ge_23 {p : ℕ} (hp : p.Prime) (h23 : 23 ≤ p) :
    firstCap p ≤ 231 / 3496 := by
  by_cases h29 : p < 29
  · have hmem := prime_mem_5_79 hp (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_23])
  · exact (firstCap_le_of_ge_29 hp (by omega)).trans (by norm_num)

private theorem firstCap_le_of_ge_19 {p : ℕ} (hp : p.Prime) (h19 : 19 ≤ p) :
    firstCap p ≤ 51 / 665 := by
  by_cases h23 : p < 23
  · have hmem := prime_mem_5_79 hp (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_19])
  · exact (firstCap_le_of_ge_23 hp (by omega)).trans (by norm_num)

private theorem firstCap_le_of_ge_17 {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    firstCap p ≤ 20 / 221 := by
  by_cases h19 : p < 19
  · have hmem := prime_mem_5_79 hp (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_17])
  · exact (firstCap_le_of_ge_19 hp (by omega)).trans (by norm_num)

private theorem firstCap_le_of_ge_11 {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    firstCap p ≤ 45 / 352 := by
  by_cases h17 : p < 17
  · have hmem := prime_mem_5_79 hp (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (norm_num [firstCap_11, firstCap_13])
  · exact (firstCap_le_of_ge_17 hp (by omega)).trans (by norm_num)

/-! ## Section 2: `cofactorCap` Formulas for Pairs, Squares, and Triples -/

private theorem cofactorCap_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    cofactorCap (p * q) = firstCap p * firstCap q := by
  have hP : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      Finset.singleton_union]
  have hep : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)),
      add_zero]
  have heq : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply, hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm),
      zero_add]
  rw [cofactorCap, hP, Finset.prod_pair hne, hep, heq]
  simp [depthCap]

private theorem cofactorCap_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    cofactorCap (p ^ 2 * q) = (firstCap p / (p : ℚ)) * firstCap q := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have hP : (p ^ 2 * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp2 hq.ne_zero, Nat.primeFactors_pow p (by decide : 2 ≠ 0),
      hp.primeFactors, hq.primeFactors, Finset.singleton_union]
  have hep : (p ^ 2 * q).factorization p = 2 := by
    rw [Nat.factorization_mul hp2 hq.ne_zero, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)),
      add_zero]
  have heq : (p ^ 2 * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp2 hq.ne_zero, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm),
      mul_zero, hq.factorization_self, zero_add]
  rw [cofactorCap, hP, Finset.prod_pair hne, hep, heq]
  simp [depthCap]

private theorem cofactorCap_triple_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    cofactorCap (p * q * r) = firstCap p * firstCap q * firstCap r := by
  have hpq0 : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hP : (p * q * r).primeFactors = {p, q, r} := by
    rw [Nat.primeFactors_mul hpq0 hr.ne_zero, Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
      hp.primeFactors, hq.primeFactors, hr.primeFactors]
    ext x; simp
  have hep : (p * q * r).factorization p = 1 := by
    rw [Nat.factorization_mul hpq0 hr.ne_zero, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)),
      Nat.factorization_eq_zero_of_not_dvd (fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))]
  have heq : (p * q * r).factorization q = 1 := by
    rw [Nat.factorization_mul hpq0 hr.ne_zero, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, hq.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm),
      Nat.factorization_eq_zero_of_not_dvd (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))]
  have her : (p * q * r).factorization r = 1 := by
    rw [Nat.factorization_mul hpq0 hr.ne_zero, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, hr.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm),
      Nat.factorization_eq_zero_of_not_dvd (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm)]
  rw [cofactorCap, hP, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr, hep, heq, her]
  simp [depthCap, mul_assoc]

/-! ## Section 3: Exact Top-52 Cofactor Table & Identity -/

/-- Exact descending list of the 52 leading exterior mixed cofactors matching `leadingCaps`. -/
def top52List : List ℕ := [
  35, 55, 65, 77, 91, 85, 95, 119, 115, 133, 143, 145, 161,
  155, 203, 187, 175, 221, 217, 185, 205, 209, 247, 215, 253, 299,
  235, 245, 259, 287, 265, 301, 385, 455, 323, 319, 275, 377, 325,
  329, 295, 305, 341, 371, 403, 391, 335, 413, 595, 355, 365, 395
]

def top52Set : Finset ℕ := top52List.toFinset

theorem top52List_length : top52List.length = 52 := rfl

theorem top52List_nodup : top52List.Nodup := by decide

/-- Index lookup mapping each `d ∈ top52Set` to its exact position in `Fin leadingCaps.length`. -/
def top52Index (d : ℕ) : Fin leadingCaps.length :=
  let idx := top52List.idxOf d
  if h : idx < leadingCaps.length then ⟨idx, h⟩ else ⟨0, by decide⟩

theorem top52Index_getElem {d : ℕ} (hd : d ∈ top52Set) :
    top52List[(top52Index d).val]'(by rw [top52List_length]; exact (top52Index d).isLt) = d := by
  have hmem : d ∈ top52List := List.mem_toFinset.mp hd
  have hlt : top52List.idxOf d < leadingCaps.length := by
    rw [leadingCaps_length, ← top52List_length]
    exact List.idxOf_lt_length_of_mem hmem
  unfold top52Index
  simp only [dite_eq_left hlt]
  exact List.getElem_idxOf (lt_of_lt_of_eq hlt (by rw [leadingCaps_length, top52List_length]))

theorem top52Index_injOn : Set.InjOn top52Index (top52Set : Set ℕ) := by
  intro x hx y hy hxy
  have h1 := top52Index_getElem (Finset.mem_coe.mp hx)
  have h2 := top52Index_getElem (Finset.mem_coe.mp hy)
  rw [← h1, ← h2]
  simp [hxy]

private theorem list_forall₂_getElem {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : ℕ) (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]
  | _ :: _, _ :: _, List.Forall₂.cons h _, 0, _, _ => h
  | _ :: _, _ :: _, List.Forall₂.cons _ htl, i + 1, hx, hy =>
    list_forall₂_getElem htl i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem cofactorCap_top52_forall₂ :
    List.Forall₂ (fun d c => cofactorCap d = c) top52List leadingCaps := by
  unfold top52List leadingCaps
  refine List.Forall₂.cons (by rw [show (35 : ℕ) = 5 * 7 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_7]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (55 : ℕ) = 5 * 11 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_11]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (65 : ℕ) = 5 * 13 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_13]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (77 : ℕ) = 7 * 11 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_11]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (91 : ℕ) = 7 * 13 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_13]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (85 : ℕ) = 5 * 17 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_17]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (95 : ℕ) = 5 * 19 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_19]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (119 : ℕ) = 7 * 17 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_17]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (115 : ℕ) = 5 * 23 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_23]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (133 : ℕ) = 7 * 19 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_19]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (143 : ℕ) = 11 * 13 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_11, firstCap_13]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (145 : ℕ) = 5 * 29 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_29]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (161 : ℕ) = 7 * 23 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_23]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (155 : ℕ) = 5 * 31 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_31]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (203 : ℕ) = 7 * 29 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_29]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (187 : ℕ) = 11 * 17 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_11, firstCap_17]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (175 : ℕ) = 5 ^ 2 * 7 by norm_num]; rw [cofactorCap_sq_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_7]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (221 : ℕ) = 13 * 17 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_13, firstCap_17]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (217 : ℕ) = 7 * 31 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_31]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (185 : ℕ) = 5 * 37 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_37]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (205 : ℕ) = 5 * 41 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_41]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (209 : ℕ) = 11 * 19 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_11, firstCap_19]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (247 : ℕ) = 13 * 19 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_13, firstCap_19]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (215 : ℕ) = 5 * 43 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_43]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (253 : ℕ) = 11 * 23 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_11, firstCap_23]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (299 : ℕ) = 13 * 23 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_13, firstCap_23]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (235 : ℕ) = 5 * 47 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_47]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (245 : ℕ) = 7 ^ 2 * 5 by norm_num]; rw [cofactorCap_sq_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_5]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (259 : ℕ) = 7 * 37 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_37]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (287 : ℕ) = 7 * 41 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_41]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (265 : ℕ) = 5 * 53 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_53]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (301 : ℕ) = 7 * 43 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_43]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (385 : ℕ) = 5 * 7 * 11 by norm_num]; rw [cofactorCap_triple_prime (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), firstCap_5, firstCap_7, firstCap_11]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (455 : ℕ) = 5 * 7 * 13 by norm_num]; rw [cofactorCap_triple_prime (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), firstCap_5, firstCap_7, firstCap_13]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (323 : ℕ) = 17 * 19 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_17, firstCap_19]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (319 : ℕ) = 11 * 29 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_11, firstCap_29]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (275 : ℕ) = 5 ^ 2 * 11 by norm_num]; rw [cofactorCap_sq_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_11]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (377 : ℕ) = 13 * 29 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_13, firstCap_29]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (325 : ℕ) = 5 ^ 2 * 13 by norm_num]; rw [cofactorCap_sq_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_13]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (329 : ℕ) = 7 * 47 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_47]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (295 : ℕ) = 5 * 59 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_59]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (305 : ℕ) = 5 * 61 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_61]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (341 : ℕ) = 11 * 31 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_11, firstCap_31]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (371 : ℕ) = 7 * 53 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_53]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (403 : ℕ) = 13 * 31 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_13, firstCap_31]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (391 : ℕ) = 17 * 23 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_17, firstCap_23]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (335 : ℕ) = 5 * 67 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_67]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (413 : ℕ) = 7 * 59 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_7, firstCap_59]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (595 : ℕ) = 5 * 7 * 17 by norm_num]; rw [cofactorCap_triple_prime (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), firstCap_5, firstCap_7, firstCap_17]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (355 : ℕ) = 5 * 71 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_71]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (365 : ℕ) = 5 * 73 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_73]; norm_num) ?_
  refine List.Forall₂.cons (by rw [show (395 : ℕ) = 5 * 79 by norm_num]; rw [cofactorCap_mul_prime (by decide) (by decide) (by decide), firstCap_5, firstCap_79]; norm_num) ?_
  exact List.Forall₂.nil

/-- **Exact Top-52 Identity**: `cofactorCap (top52List[i]) = leadingCaps[i]` for every `i < 52`. -/
theorem cofactorCap_top52List_eq :
    ∀ i : Fin 52,
      cofactorCap (top52List[i.val]'(by rw [top52List_length]; exact i.isLt)) =
        leadingCaps[i.val]'(by rw [leadingCaps_length]; exact i.isLt) := by
  intro i
  exact list_forall₂_getElem cofactorCap_top52_forall₂ i.val (by rw [top52List_length]; exact i.isLt) (by rw [leadingCaps_length]; exact i.isLt)

theorem cofactorCap_eq_leadingCaps {d : ℕ} (hd : d ∈ top52Set) :
    cofactorCap d = leadingCaps[(top52Index d).val] := by
  have hget := top52Index_getElem hd
  have hlt : (top52Index d).val < 52 := by
    simpa [leadingCaps_length] using (top52Index d).isLt
  have h := cofactorCap_top52List_eq ⟨(top52Index d).val, hlt⟩
  simpa [hget] using h

/-! ## Section 4: Unenumerated Tail Cap `cofactorCap d ≤ 4 / 785` for ALL `d ∉ top52Set` -/

private theorem admissible_of_coprime_six {d p : ℕ} (hc : d.Coprime 6) (hp : p ∈ d.primeFactors) :
    5 ≤ p ∧ p.Prime := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpc := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨?_, hprime⟩
  by_contra hn
  have h2 := hprime.two_le
  interval_cases p
  · exact (by decide : ¬ Nat.Coprime 2 6) hpc
  · exact (by decide : ¬ Nat.Coprime 3 6) hpc
  · exact (by decide : ¬ Nat.Prime 4) hprime

private theorem prod_depthCap_le_of_subset {P S : Finset ℕ} (e : ℕ → ℕ)
    (hsub : S ⊆ P) (hadm : ∀ p ∈ P, 5 ≤ p ∧ p.Prime) :
    (∏ p ∈ P, depthCap p (e p)) ≤ ∏ p ∈ S, depthCap p (e p) := by
  have hnonneg : ∀ p ∈ P, 0 ≤ depthCap p (e p) := fun p hp =>
    (depthCap_le_firstCap p (e p) (hadm p hp).1 (hadm p hp).2).1
  have hle1 : ∀ p ∈ P, depthCap p (e p) ≤ 1 := fun p hp =>
    (depthCap_le_firstCap p (e p) (hadm p hp).1 (hadm p hp).2).2.trans
      ((scheduled_prime_bounds p (hadm p hp).1 (hadm p hp).2).2.2.2.1.trans (by norm_num))
  rw [← Finset.prod_sdiff hsub]
  have h1 : (∏ p ∈ P \ S, depthCap p (e p)) ≤ 1 := by
    calc
      ∏ p ∈ P \ S, depthCap p (e p)
          ≤ ∏ _p ∈ P \ S, (1 : ℚ) :=
            Finset.prod_le_prod₀ (fun p hp => hnonneg p (Finset.mem_sdiff.mp hp).1)
              (fun p hp => hle1 p (Finset.mem_sdiff.mp hp).1)
      _ = 1 := Finset.prod_const_one
  have hS0 : 0 ≤ ∏ p ∈ S, depthCap p (e p) :=
    Finset.prod_nonneg fun p hp => hnonneg p (hsub hp)
  nlinarith

/-- Case 1: any prime factor `p ≥ 83` forces `cofactorCap d ≤ 4 / 785`. -/
private theorem cofactorCap_le_of_exists_ge_83 {d : ℕ} (hc : d.Coprime 6)
    (hmix : d.primeFactors.Nontrivial) (h83 : ∃ p ∈ d.primeFactors, 83 ≤ p) :
    cofactorCap d ≤ tailCapU := by
  obtain ⟨p, hp, hp83⟩ := h83
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ d.primeFactors, q ≠ p := by
    obtain ⟨a, ha, b, hb, hab⟩ := hmix
    by_cases hap : a = p
    · exact ⟨b, hb, fun h => hab (hap.trans h.symm)⟩
    · exact ⟨a, ha, hap⟩
  have hadm : ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r.Prime := fun r hr => admissible_of_coprime_six hc hr
  have hsub : ({p, q} : Finset ℕ) ⊆ d.primeFactors := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := prod_depthCap_le_of_subset (fun r => d.factorization r) hsub hadm
  rw [Finset.prod_pair hqp.symm] at h1
  have hp_le : depthCap p (d.factorization p) ≤ 3 / 157 :=
    (depthCap_le_firstCap p _ (hadm p hp).1 (hadm p hp).2).2.trans
      (firstCap_le_of_ge_83 (hadm p hp).2 hp83)
  have hq_le : depthCap q (d.factorization q) ≤ 4 / 15 :=
    (depthCap_le_firstCap q _ (hadm q hq).1 (hadm q hq).2).2.trans
      (scheduled_prime_bounds q (hadm q hq).1 (hadm q hq).2).2.2.2.1
  have hq0 := (depthCap_le_firstCap q (d.factorization q) (hadm q hq).1 (hadm q hq).2).1
  have hprod : depthCap p (d.factorization p) * depthCap q (d.factorization q) ≤ (3 / 157) * (4 / 15) :=
    mul_le_mul hp_le hq_le hq0 (by norm_num)
  exact h1.trans (hprod.trans (by unfold tailCapU; norm_num))

/-- Case 2: `4 ≤ d.primeFactors.card` forces `cofactorCap d ≤ (4/15) * (3/14)^3 ≤ 4 / 785`. -/
private theorem cofactorCap_le_of_four_primes {d : ℕ} (hc : d.Coprime 6)
    (h4 : 4 ≤ d.primeFactors.card) :
    cofactorCap d ≤ tailCapU := by
  have hadm : ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r.Prime := fun r hr => admissible_of_coprime_six hc hr
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h4
  have h1 := prod_depthCap_le_of_subset (fun r => d.factorization r) hSsub hadm
  have hnonneg : ∀ r ∈ S, 0 ≤ depthCap r (d.factorization r) := fun r hr =>
    (depthCap_le_firstCap r _ (hadm r (hSsub hr)).1 (hadm r (hSsub hr)).2).1
  by_cases h5 : 5 ∈ S
  · have h5le : depthCap 5 (d.factorization 5) ≤ 4 / 15 :=
      (depthCap_le_firstCap 5 _ (hadm 5 (hSsub h5)).1 (hadm 5 (hSsub h5)).2).2.trans
        (scheduled_prime_bounds 5 (hadm 5 (hSsub h5)).1 (hadm 5 (hSsub h5)).2).2.2.2.1
    have herase : (S.erase 5).card = 3 := by rw [Finset.card_erase_of_mem h5, hScard]
    have hrest : (∏ r ∈ S.erase 5, depthCap r (d.factorization r)) ≤ (3 / 14 : ℚ) ^ 3 := by
      calc
        ∏ r ∈ S.erase 5, depthCap r (d.factorization r)
            ≤ ∏ _r ∈ S.erase 5, (3 / 14 : ℚ) :=
              Finset.prod_le_prod₀ (fun r hr => hnonneg r (Finset.mem_of_mem_erase hr)) fun r hr =>
                (depthCap_le_firstCap r _ (hadm r (hSsub (Finset.mem_of_mem_erase hr))).1
                  (hadm r (hSsub (Finset.mem_of_mem_erase hr))).2).2.trans
                  ((scheduled_prime_bounds r (hadm r (hSsub (Finset.mem_of_mem_erase hr))).1
                    (hadm r (hSsub (Finset.mem_of_mem_erase hr))).2).2.2.2.2
                    (Finset.ne_of_mem_erase hr))
        _ = (3 / 14 : ℚ) ^ (S.erase 5).card := Finset.prod_const _
        _ = (3 / 14 : ℚ) ^ 3 := by rw [herase]
    have hsplit : ∏ r ∈ S, depthCap r (d.factorization r) =
        depthCap 5 (d.factorization 5) * ∏ r ∈ S.erase 5, depthCap r (d.factorization r) :=
      (Finset.mul_prod_erase S _ h5).symm
    have hrest0 : 0 ≤ ∏ r ∈ S.erase 5, depthCap r (d.factorization r) :=
      Finset.prod_nonneg fun r hr => hnonneg r (Finset.mem_of_mem_erase hr)
    have hmul : depthCap 5 (d.factorization 5) * ∏ r ∈ S.erase 5, depthCap r (d.factorization r) ≤
        (4 / 15 : ℚ) * (3 / 14) ^ 3 := mul_le_mul h5le hrest hrest0 (by norm_num)
    exact h1.trans (hsplit.le.trans (hmul.trans (by unfold tailCapU; norm_num)))
  · have hall : (∏ r ∈ S, depthCap r (d.factorization r)) ≤ (3 / 14 : ℚ) ^ 4 := by
      calc
        ∏ r ∈ S, depthCap r (d.factorization r)
            ≤ ∏ _r ∈ S, (3 / 14 : ℚ) :=
              Finset.prod_le_prod₀ hnonneg fun r hr =>
                (depthCap_le_firstCap r _ (hadm r (hSsub hr)).1 (hadm r (hSsub hr)).2).2.trans
                  ((scheduled_prime_bounds r (hadm r (hSsub hr)).1 (hadm r (hSsub hr)).2).2.2.2.2
                    (fun h => h5 (h ▸ hr)))
        _ = (3 / 14 : ℚ) ^ S.card := Finset.prod_const _
        _ = (3 / 14 : ℚ) ^ 4 := by rw [hScard]
    exact h1.trans (hall.trans (by unfold tailCapU; norm_num))

/-- Reconstruct `d` from its prime factorization when `d ≠ 0`. -/
private theorem eq_prod_primeFactors_pow {d : ℕ} (hd : d ≠ 0) :
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
  (Nat.prod_factorization_pow_eq_self hd).symm

/-- Case 3 (`card = 3`): every odd 3-prime cofactor outside `top52Set` has `cofactorCap d ≤ 4 / 785`. -/
private theorem cofactorCap_le_of_three_primes {d : ℕ} (hc : d.Coprime 6)
    (h3 : d.primeFactors.card = 3) (hnot : d ∉ top52Set) :
    cofactorCap d ≤ tailCapU := by
  have hd0 : d ≠ 0 := by
    intro h0; subst h0; simp at h3
  have hadm : ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r.Prime := fun r hr => admissible_of_coprime_six hc hr
  by_cases h83 : ∃ p ∈ d.primeFactors, 83 ≤ p
  · exact cofactorCap_le_of_exists_ge_83 hc (Finset.one_lt_card.mp (by omega)) h83
  · push Not at h83
    let e := d.primeFactors.orderEmbOfFin h3
    set p := e ⟨0, by decide⟩
    set q := e ⟨1, by decide⟩
    set r := e ⟨2, by decide⟩
    have hp_mem : p ∈ d.primeFactors := Finset.orderEmbOfFin_mem _ h3 ⟨0, by decide⟩
    have hq_mem : q ∈ d.primeFactors := Finset.orderEmbOfFin_mem _ h3 ⟨1, by decide⟩
    have hr_mem : r ∈ d.primeFactors := Finset.orderEmbOfFin_mem _ h3 ⟨2, by decide⟩
    have hpq : p < q := e.strictMono (Fin.mk_lt_mk.mpr (by decide))
    have hqr : q < r := e.strictMono (Fin.mk_lt_mk.mpr (by decide))
    have hpr : p < r := lt_trans hpq hqr
    have hP : d.primeFactors = {p, q, r} := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨i, rfl⟩
        fin_cases i <;> simp [p, q, r]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    clear_value p q r
    have hprod_eq : cofactorCap d =
        depthCap p (d.factorization p) * depthCap q (d.factorization q) *
          depthCap r (d.factorization r) := by
      rw [cofactorCap, hP, Finset.prod_insert (by simp [hpq.ne, hpr.ne]),
        Finset.prod_pair hqr.ne, mul_assoc]
    have hp5 : 5 ≤ p := (hadm p hp_mem).1
    have hpP : p.Prime := (hadm p hp_mem).2
    have hqP : q.Prime := (hadm q hq_mem).2
    have hrP : r.Prime := (hadm r hr_mem).2
    have hq0 := (depthCap_le_firstCap q (d.factorization q) (hadm q hq_mem).1 hqP).1
    have hr0 := (depthCap_le_firstCap r (d.factorization r) (hadm r hr_mem).1 hrP).1
    have hp_fc : depthCap p (d.factorization p) ≤ 4 / 15 :=
      (depthCap_le_firstCap p _ hp5 hpP).2.trans (scheduled_prime_bounds p hp5 hpP).2.2.2.1
    have hq_fc : depthCap q (d.factorization q) ≤ 3 / 14 :=
      (depthCap_le_firstCap q _ (hadm q hq_mem).1 hqP).2.trans
        ((scheduled_prime_bounds q (hadm q hq_mem).1 hqP).2.2.2.2 (by omega))
    have hr_fc : depthCap r (d.factorization r) ≤ 3 / 14 :=
      (depthCap_le_firstCap r _ (hadm r hr_mem).1 hrP).2.trans
        ((scheduled_prime_bounds r (hadm r hr_mem).1 hrP).2.2.2.2 (by omega))
    by_cases hr19 : 19 ≤ r
    · have hr_le : depthCap r (d.factorization r) ≤ 51 / 665 :=
        (depthCap_le_firstCap r _ (hadm r hr_mem).1 hrP).2.trans (firstCap_le_of_ge_19 hrP hr19)
      rw [hprod_eq]
      have h1 : depthCap p (d.factorization p) * depthCap q (d.factorization q) ≤ (4 / 15) * (3 / 14) :=
        mul_le_mul hp_fc hq_fc hq0 (by norm_num)
      have h2 : depthCap p (d.factorization p) * depthCap q (d.factorization q) *
          depthCap r (d.factorization r) ≤ (4 / 15) * (3 / 14) * (51 / 665) :=
        mul_le_mul h1 hr_le hr0 (by norm_num)
      exact h2.trans (by unfold tailCapU; norm_num)
    · have hdiv5 : ∀ x : ℕ, 5 ≤ x → x.Prime → 2 ≤ d.factorization x →
          depthCap x (d.factorization x) ≤ firstCap x / 5 := by
        intro x hx5 hxP hxe
        unfold depthCap
        have hfc0 : 0 ≤ firstCap x := by
          have := (depthCap_le_firstCap x 1 hx5 hxP).1
          simpa [depthCap] using this
        have hxQ : (5 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx5
        have hpow : (5 : ℚ) ≤ (x : ℚ) ^ (d.factorization x - 1) := by
          have h1 : 1 ≤ d.factorization x - 1 := by omega
          calc
            (5 : ℚ) = 5 ^ 1 := by ring
            _ ≤ (x : ℚ) ^ 1 := by simpa using hxQ
            _ ≤ (x : ℚ) ^ (d.factorization x - 1) := pow_le_pow_right₀ (by linarith) h1
        exact div_le_div_of_nonneg_left hfc0 (by norm_num) hpow
      by_cases hexp : 2 ≤ d.factorization p ∨ 2 ≤ d.factorization q ∨ 2 ≤ d.factorization r
      · rw [hprod_eq]
        rcases hexp with hep | heq | her
        · have hp' : depthCap p (d.factorization p) ≤ (4 / 15) / 5 :=
            (hdiv5 p hp5 hpP hep).trans
              (div_le_div_of_nonneg_right (scheduled_prime_bounds p hp5 hpP).2.2.2.1 (by norm_num))
          have h1 := mul_le_mul hp' hq_fc hq0 (by norm_num)
          have h2 := mul_le_mul h1 hr_fc hr0 (by norm_num)
          exact h2.trans (by unfold tailCapU; norm_num)
        · have hq' : depthCap q (d.factorization q) ≤ (3 / 14) / 5 :=
            (hdiv5 q (hadm q hq_mem).1 hqP heq).trans
              (div_le_div_of_nonneg_right
                ((scheduled_prime_bounds q (hadm q hq_mem).1 hqP).2.2.2.2 (by omega)) (by norm_num))
          have h1 := mul_le_mul hp_fc hq' hq0 (by norm_num)
          have h2 := mul_le_mul h1 hr_fc hr0 (by norm_num)
          exact h2.trans (by unfold tailCapU; norm_num)
        · have hr' : depthCap r (d.factorization r) ≤ (3 / 14) / 5 :=
            (hdiv5 r (hadm r hr_mem).1 hrP her).trans
              (div_le_div_of_nonneg_right
                ((scheduled_prime_bounds r (hadm r hr_mem).1 hrP).2.2.2.2 (by omega)) (by norm_num))
          have h1 := mul_le_mul hp_fc hq_fc hq0 (by norm_num)
          have h2 := mul_le_mul h1 hr' hr0 (by norm_num)
          exact h2.trans (by unfold tailCapU; norm_num)
      · have hep1 : d.factorization p = 1 := by
          have := Nat.Prime.factorization_pos_of_dvd hpP hd0 (Nat.dvd_of_mem_primeFactors hp_mem)
          omega
        have heq1 : d.factorization q = 1 := by
          have := Nat.Prime.factorization_pos_of_dvd hqP hd0 (Nat.dvd_of_mem_primeFactors hq_mem)
          omega
        have her1 : d.factorization r = 1 := by
          have := Nat.Prime.factorization_pos_of_dvd hrP hd0 (Nat.dvd_of_mem_primeFactors hr_mem)
          omega
        have hd_eq : d = p * q * r := by
          rw [eq_prod_primeFactors_pow hd0, hP, Finset.prod_insert (by simp [hpq.ne, hpr.ne]),
            Finset.prod_pair hqr.ne, hep1, heq1, her1]
          ring
        have hpm := prime_mem_5_79 hpP hp5 (by omega)
        have hqm := prime_mem_5_79 hqP (by omega) (by omega)
        have hrm := prime_mem_5_79 hrP (by omega) (by omega)
        have hp_sm : p ∈ ([5, 7, 11, 13, 17] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm ⊢; omega
        have hq_sm : q ∈ ([5, 7, 11, 13, 17] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm ⊢; omega
        have hr_sm : r ∈ ([5, 7, 11, 13, 17] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm ⊢; omega
        rw [hprod_eq, hep1, heq1, her1]
        simp only [depthCap, Nat.sub_self, pow_zero, div_one]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_sm hq_sm hr_sm
        rcases hp_sm with rfl | rfl | rfl | rfl | rfl <;>
          rcases hq_sm with rfl | rfl | rfl | rfl | rfl <;>
          rcases hr_sm with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | omega
          | (exfalso; apply hnot; rw [hd_eq]; decide)
          | (norm_num [firstCap_5, firstCap_7, firstCap_11, firstCap_13, firstCap_17, tailCapU])

/-- Case 4 (`card = 2`): every odd 2-prime cofactor outside `top52Set` has `cofactorCap d ≤ 4 / 785`. -/
private theorem cofactorCap_le_of_two_primes {d : ℕ} (hc : d.Coprime 6)
    (h2 : d.primeFactors.card = 2) (hnot : d ∉ top52Set) :
    cofactorCap d ≤ tailCapU := by
  have hd0 : d ≠ 0 := by
    intro h0; subst h0; simp at h2
  have hadm : ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r.Prime := fun r hr => admissible_of_coprime_six hc hr
  by_cases h83 : ∃ p ∈ d.primeFactors, 83 ≤ p
  · exact cofactorCap_le_of_exists_ge_83 hc (Finset.one_lt_card.mp (by omega)) h83
  · push Not at h83
    let e := d.primeFactors.orderEmbOfFin h2
    set p := e ⟨0, by decide⟩
    set q := e ⟨1, by decide⟩
    have hp_mem : p ∈ d.primeFactors := Finset.orderEmbOfFin_mem _ h2 ⟨0, by decide⟩
    have hq_mem : q ∈ d.primeFactors := Finset.orderEmbOfFin_mem _ h2 ⟨1, by decide⟩
    have hpq : p < q := e.strictMono (Fin.mk_lt_mk.mpr (by decide))
    have hP : d.primeFactors = {p, q} := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        rcases hmem with ⟨i, rfl⟩
        fin_cases i <;> simp [p, q]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    clear_value p q
    have hprod_eq : cofactorCap d =
        depthCap p (d.factorization p) * depthCap q (d.factorization q) := by
      rw [cofactorCap, hP, Finset.prod_pair hpq.ne]
    have hp5 : 5 ≤ p := (hadm p hp_mem).1
    have hpP : p.Prime := (hadm p hp_mem).2
    have hq5 : 5 ≤ q := (hadm q hq_mem).1
    have hqP : q.Prime := (hadm q hq_mem).2
    have hq79 : q ≤ 79 := by
      have hlt := h83 q hq_mem
      have h82 : q ≤ 82 := by omega
      by_contra hgt
      have h80 : 80 ≤ q := by omega
      interval_cases q <;> exact absurd hqP (by decide)
    have hep_pos : 1 ≤ d.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hpP hd0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have heq_pos : 1 ≤ d.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqP hd0 (Nat.dvd_of_mem_primeFactors hq_mem)
    by_cases hex2 : 2 ≤ (d.factorization p - 1) + (d.factorization q - 1)
    · rw [hprod_eq]
      unfold depthCap
      have hqfc0 : 0 ≤ firstCap q := by
        simpa [depthCap] using (depthCap_le_firstCap q 1 hq5 hqP).1
      have hpfc_le : firstCap p ≤ 4 / 15 := (scheduled_prime_bounds p hp5 hpP).2.2.2.1
      have hqfc_le : firstCap q ≤ 3 / 14 := (scheduled_prime_bounds q hq5 hqP).2.2.2.2 (by omega)
      have hnum : firstCap p * firstCap q ≤ 2 / 35 :=
        (mul_le_mul hpfc_le hqfc_le hqfc0 (by norm_num)).trans (by norm_num)
      have hden_ge : (25 : ℚ) ≤ (p : ℚ) ^ (d.factorization p - 1) * (q : ℚ) ^ (d.factorization q - 1) := by
        have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
        have hqQ : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq5
        calc
          (25 : ℚ) = 5 ^ 2 := by ring
          _ ≤ (5 : ℚ) ^ ((d.factorization p - 1) + (d.factorization q - 1)) :=
            pow_le_pow_right₀ (by norm_num) hex2
          _ = 5 ^ (d.factorization p - 1) * 5 ^ (d.factorization q - 1) := pow_add _ _ _
          _ ≤ (p : ℚ) ^ (d.factorization p - 1) * (q : ℚ) ^ (d.factorization q - 1) :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) hpQ _)
              (pow_le_pow_left₀ (by norm_num) hqQ _) (by positivity) (by positivity)
      rw [div_mul_div_comm]
      have hle : firstCap p * firstCap q /
          ((p : ℚ) ^ (d.factorization p - 1) * (q : ℚ) ^ (d.factorization q - 1)) ≤
          (2 / 35) / 25 := by
        calc
          firstCap p * firstCap q /
              ((p : ℚ) ^ (d.factorization p - 1) * (q : ℚ) ^ (d.factorization q - 1))
              ≤ (2 / 35) /
                ((p : ℚ) ^ (d.factorization p - 1) * (q : ℚ) ^ (d.factorization q - 1)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (2 / 35) / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
      exact hle.trans (by unfold tailCapU; norm_num)
    · have hsq_helper : ∀ (a b : ℕ), 5 ≤ a → a.Prime → 5 ≤ b → b.Prime → a ≠ b →
          d = a ^ 2 * b → (firstCap a / (a : ℚ)) * firstCap b ≤ tailCapU := by
        intro a b ha5 haP hb5 hbP hab hdeq
        have hb_fc0 : 0 ≤ firstCap b := by
          simpa [depthCap] using (depthCap_le_firstCap b 1 hb5 hbP).1
        by_cases ha11 : 11 ≤ a
        · have ha_le : firstCap a / (a : ℚ) ≤ (45 / 352) / 11 := by
            have h1 := firstCap_le_of_ge_11 haP ha11
            have haQ : (11 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha11
            exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num) haQ)
          have hb_le : firstCap b ≤ 4 / 15 := (scheduled_prime_bounds b hb5 hbP).2.2.2.1
          exact (mul_le_mul ha_le hb_le hb_fc0 (by norm_num)).trans (by unfold tailCapU; norm_num)
        · have ha_57 : a = 5 ∨ a = 7 := by
            interval_cases a <;> first | exact absurd haP (by decide) | omega
          rcases ha_57 with rfl | rfl
          · by_cases hb17 : 17 ≤ b
            · have hb_le := firstCap_le_of_ge_17 hbP hb17
              have ha_eq : firstCap 5 / ((5 : ℕ) : ℚ) = 4 / 75 := by rw [firstCap_5]; norm_num
              rw [ha_eq]
              exact (mul_le_mul_of_nonneg_left hb_le (by norm_num)).trans
                (by unfold tailCapU; norm_num)
            · have hb_sm : b = 7 ∨ b = 11 ∨ b = 13 := by
                interval_cases b <;> first | exact absurd hbP (by decide) | omega
              rcases hb_sm with rfl | rfl | rfl <;>
                (exfalso; apply hnot; rw [hdeq]; decide)
          · by_cases hb17 : 17 ≤ b
            · have hb_le := firstCap_le_of_ge_17 hbP hb17
              have ha_eq : firstCap 7 / ((7 : ℕ) : ℚ) = 3 / 98 := by rw [firstCap_7]; norm_num
              rw [ha_eq]
              exact (mul_le_mul_of_nonneg_left hb_le (by norm_num)).trans
                (by unfold tailCapU; norm_num)
            · have hb_sm : b = 5 ∨ b = 11 ∨ b = 13 := by
                interval_cases b <;> first | exact absurd hbP (by decide) | omega
              rcases hb_sm with rfl | rfl | rfl
              · exfalso; apply hnot; rw [hdeq]; decide
              · norm_num [firstCap_7, firstCap_11, tailCapU]
              · norm_num [firstCap_7, firstCap_13, tailCapU]
      by_cases hex1 : (d.factorization p = 2 ∧ d.factorization q = 1) ∨
          (d.factorization p = 1 ∧ d.factorization q = 2)
      · rcases hex1 with ⟨hep2, heq1⟩ | ⟨hep1, heq2⟩
        · have hdeq : d = p ^ 2 * q := by
            rw [eq_prod_primeFactors_pow hd0, hP, Finset.prod_pair hpq.ne, hep2, heq1]; ring
          rw [hprod_eq, hep2, heq1]
          simpa [depthCap] using hsq_helper p q hp5 hpP hq5 hqP hpq.ne hdeq
        · have hdeq : d = q ^ 2 * p := by
            rw [eq_prod_primeFactors_pow hd0, hP, Finset.prod_pair hpq.ne, hep1, heq2]; ring
          rw [hprod_eq, hep1, heq2, mul_comm]
          simpa [depthCap] using hsq_helper q p hq5 hqP hp5 hpP hpq.ne.symm hdeq
      · have hep1 : d.factorization p = 1 := by omega
        have heq1 : d.factorization q = 1 := by omega
        have hdeq : d = p * q := by
          rw [eq_prod_primeFactors_pow hd0, hP, Finset.prod_pair hpq.ne, hep1, heq1]; ring
        rw [hprod_eq, hep1, heq1]
        simp only [depthCap, Nat.sub_self, pow_zero, div_one]
        have hqfc0 : 0 ≤ firstCap q := by
          simpa [depthCap] using (depthCap_le_firstCap q 1 hq5 hqP).1
        by_cases hp19 : 19 ≤ p
        · have hq23 : 23 ≤ q := by
            by_contra hlt
            have hle : q ≤ 22 := by omega
            interval_cases q <;> first | exact absurd hqP (by decide) | omega
          have hp_le := firstCap_le_of_ge_19 hpP hp19
          have hq_le := firstCap_le_of_ge_23 hqP hq23
          exact (mul_le_mul hp_le hq_le hqfc0 (by norm_num)).trans (by unfold tailCapU; norm_num)
        · have hp_sm : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
            interval_cases p <;> first | exact absurd hpP (by decide) | omega
          rcases hp_sm with rfl | rfl | rfl | rfl | rfl
          · have hqm := prime_mem_5_79 hqP hq5 hq79
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first | omega | (exfalso; apply hnot; rw [hdeq]; decide)
          · by_cases hq61 : 61 ≤ q
            · have hq_le := firstCap_le_of_ge_61 hqP hq61
              rw [firstCap_7]
              exact (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans
                (by unfold tailCapU; norm_num)
            · have hqm := prime_mem_5_79 hqP hq5 (by omega)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | (exfalso; apply hnot; rw [hdeq]; decide)
          · by_cases hq37 : 37 ≤ q
            · have hq_le := firstCap_le_of_ge_37 hqP hq37
              rw [firstCap_11]
              exact (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans
                (by unfold tailCapU; norm_num)
            · have hqm := prime_mem_5_79 hqP hq5 (by omega)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | (exfalso; apply hnot; rw [hdeq]; decide)
          · by_cases hq37 : 37 ≤ q
            · have hq_le := firstCap_le_of_ge_37 hqP hq37
              rw [firstCap_13]
              exact (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans
                (by unfold tailCapU; norm_num)
            · have hqm := prime_mem_5_79 hqP hq5 (by omega)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | (exfalso; apply hnot; rw [hdeq]; decide)
          · by_cases hq29 : 29 ≤ q
            · have hq_le := firstCap_le_of_ge_29 hqP hq29
              rw [firstCap_17]
              exact (mul_le_mul_of_nonneg_left hq_le (by norm_num)).trans
                (by unfold tailCapU; norm_num)
            · have hqm := prime_mem_5_79 hqP hq5 (by omega)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
              rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | omega | (exfalso; apply hnot; rw [hdeq]; decide)

/-- **Unenumerated Tail Cap Theorem (`4 / 785`)**:
for EVERY odd mixed integer `d` (`d.Coprime 6` and `d.primeFactors.Nontrivial`) not in `top52Set`,
`MixedCapSchedule.cofactorCap d ≤ 4 / 785`. -/
theorem cofactorCap_le_tailCapU_of_not_mem_top52 {d : ℕ}
    (hc : d.Coprime 6) (hmix : d.primeFactors.Nontrivial) (hnot : d ∉ top52Set) :
    cofactorCap d ≤ tailCapU := by
  have hge2 : 2 ≤ d.primeFactors.card := Finset.one_lt_card.mpr hmix
  by_cases h4 : 4 ≤ d.primeFactors.card
  · exact cofactorCap_le_of_four_primes hc h4
  · by_cases h3 : d.primeFactors.card = 3
    · exact cofactorCap_le_of_three_primes hc h3 hnot
    · exact cofactorCap_le_of_two_primes hc (by omega) hnot

/-! ## Section 5: Combined Zero-Table-Hypothesis Repeating-Cofactor Lower Bounds -/

/-- Indicator-restricted cofactor cap weight: equals `cofactorCap d` on odd mixed `d`, `0` otherwise. -/
noncomputable def mixedCofactorWeight (d : ℕ) : ℚ :=
  if d.Coprime 6 ∧ d.primeFactors.Nontrivial then cofactorCap d else 0

private theorem mixedCofactorWeight_le_top52 {d : ℕ} (hd : d ∈ top52Set) :
    mixedCofactorWeight d ≤ leadingCaps[(top52Index d).val] := by
  unfold mixedCofactorWeight
  split_ifs
  · exact (cofactorCap_eq_leadingCaps hd).le
  · exact tailCapU_nonneg.trans (tailCapU_le_leadingCaps (top52Index d))

private theorem mixedCofactorWeight_le_tail {d : ℕ} (hnot : d ∉ top52Set) :
    mixedCofactorWeight d ≤ tailCapU := by
  unfold mixedCofactorWeight
  split_ifs with h
  · exact cofactorCap_le_tailCapU_of_not_mem_top52 h.1 h.2 hnot
  · exact tailCapU_nonneg

private theorem sum_mixedCofactorWeight_eq {R : Finset ℕ}
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial) :
    ∑ d ∈ R, mixedCofactorWeight d = ∑ d ∈ R, cofactorCap d := by
  apply Finset.sum_congr rfl
  intro d hd
  unfold mixedCofactorWeight
  exact ite_eq_left (hR d hd)

/-- **Combined Height-1 Lower Bound (`94 ≤ R.card`)**:
for any finite set `R` of odd mixed cofactors (`d.Coprime 6`, `d.primeFactors.Nontrivial`) whose
height-1 weighted `MixedCapSchedule.cofactorCap` sum exceeds `budgetFloor 1`, `94 ≤ R.card`. -/
theorem mixed_repeat_count_ge_94_at_height_1 (R : Finset ℕ)
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hdef : budgetFloor 1 < (∑ d ∈ R, cofactorCap d) * ((tailSum 1 0 : ℚ) / (liveCount 1 : ℚ))) :
    94 ≤ R.card := by
  apply repeat_count_ge_94_at_height_1 R top52Set mixedCofactorWeight top52Index
    top52Index_injOn (fun d hd => mixedCofactorWeight_le_top52 hd) (fun d hd => mixedCofactorWeight_le_tail hd)
  rwa [sum_mixedCofactorWeight_eq hR]

/-- **Combined Height-2 Lower Bound (`12 ≤ R.card`)**. -/
theorem mixed_repeat_count_ge_12_at_height_2 (R : Finset ℕ)
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hdef : budgetFloor 2 < (∑ d ∈ R, cofactorCap d) * ((tailSum 2 0 : ℚ) / (liveCount 2 : ℚ))) :
    12 ≤ R.card := by
  apply repeat_count_ge_12_at_height_2 R top52Set mixedCofactorWeight top52Index
    top52Index_injOn (fun d hd => mixedCofactorWeight_le_top52 hd) (fun d hd => mixedCofactorWeight_le_tail hd)
  rwa [sum_mixedCofactorWeight_eq hR]

/-- **Combined Height-3 Lower Bound (`4 ≤ R.card`)**. -/
theorem mixed_repeat_count_ge_4_at_height_3 (R : Finset ℕ)
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hdef : budgetFloor 3 < (∑ d ∈ R, cofactorCap d) * ((tailSum 3 0 : ℚ) / (liveCount 3 : ℚ))) :
    4 ≤ R.card := by
  apply repeat_count_ge_4_at_height_3 R top52Set mixedCofactorWeight top52Index
    top52Index_injOn (fun d hd => mixedCofactorWeight_le_top52 hd) (fun d hd => mixedCofactorWeight_le_tail hd)
  rwa [sum_mixedCofactorWeight_eq hR]

/-- **Combined Height-4 Lower Bound (`3 ≤ R.card`)**. -/
theorem mixed_repeat_count_ge_3_at_height_4 (R : Finset ℕ)
    (hR : ∀ d ∈ R, d.Coprime 6 ∧ d.primeFactors.Nontrivial)
    (hdef : budgetFloor 4 < (∑ d ∈ R, cofactorCap d) * ((tailSum 4 0 : ℚ) / (liveCount 4 : ℚ))) :
    3 ≤ R.card := by
  apply repeat_count_ge_3_at_height_4 R top52Set mixedCofactorWeight top52Index
    top52Index_injOn (fun d hd => mixedCofactorWeight_le_top52 hd) (fun d hd => mixedCofactorWeight_le_tail hd)
  rwa [sum_mixedCofactorWeight_eq hR]

#print axioms firstCap_le_of_ge_83
#print axioms cofactorCap_top52List_eq
#print axioms cofactorCap_eq_leadingCaps
#print axioms cofactorCap_le_tailCapU_of_not_mem_top52
#print axioms mixed_repeat_count_ge_94_at_height_1
#print axioms mixed_repeat_count_ge_12_at_height_2
#print axioms mixed_repeat_count_ge_4_at_height_3
#print axioms mixed_repeat_count_ge_3_at_height_4

end CRTTop52CapTable
