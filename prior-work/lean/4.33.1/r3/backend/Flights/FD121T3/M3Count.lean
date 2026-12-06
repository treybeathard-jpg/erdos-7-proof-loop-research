module

public import Flights.FD121T3.M1Kernel

/-!
# M3: counting eligible cofactors

For each family and each stage prime `q` in its charged range, the number of eligible cofactors
`d` (odd, prime factors `< q`, exponents `≤ K_p`, family restriction) is at most
`cofactorCount fam q K`. The empty cofactor `d = 1` is the forced dummy.
-/

@[expose] public section

namespace SchroederCovering

namespace M3

open Finset

/-- Charged stages are `q > threshold fam`. -/
def threshold : Family → ℕ
  | .T1 => 3
  | .T2 => 3
  | .T3 => 5

/-- First prime of the multiplicative part of the count. -/
def firstBig : Family → ℕ
  | .T1 => 5
  | .T2 => 7
  | .T3 => 7

/-- Primes of the multiplicative part `∏ (1 + K_p)`. -/
def bigPrimes (fam : Family) (q : ℕ) : Finset ℕ :=
  (range q).filter (fun p => p.Prime ∧ firstBig fam ≤ p)

/-- The seed factor. -/
def smallBound : Family → (ℕ → ℕ) → ℕ
  | .T1, K => 1 + min (K 3) 1
  | .T2, K => 1 + K 3
  | .T3, K => 1 + min (K 3) 2 + K 5

/-- Code of the small-prime part of a cofactor. -/
def smallCode : Family → (ℕ → ℕ) → ℕ → ℕ
  | .T1, _, d => d.factorization 3
  | .T2, _, d => d.factorization 3
  | .T3, K, d => if d.factorization 5 = 0 then d.factorization 3 else min (K 3) 2 + d.factorization 5

/-- The family restriction on a single number. -/
def Restr : Family → ℕ → Prop
  | .T1, d => ¬ 9 ∣ d
  | .T2, d => ¬ 5 ∣ d
  | .T3, d => ¬ 15 ∣ d ∧ ¬ 27 ∣ d

/-- An eligible cofactor at stage `q` with exponent bounds `K`. -/
structure Elig (fam : Family) (q : ℕ) (K : ℕ → ℕ) (d : ℕ) : Prop where
  ne0 : d ≠ 0
  odd : Odd d
  lt : ∀ p, p.Prime → p ∣ d → p < q
  le : ∀ p, p.Prime → p < q → d.factorization p ≤ K p
  restr : Restr fam d

lemma cofactorCount_eq (fam : Family) (q : ℕ) (hq : threshold fam < q) (K : ℕ → ℕ) :
    cofactorCount fam q K = smallBound fam K * ∏ p ∈ bigPrimes fam q, (1 + K p) := by
  cases fam <;> simp only [threshold] at hq
  · simp [cofactorCount, smallBound, bigPrimes, firstBig, show ¬ q ≤ 3 by omega] <;> rfl
  · simp [cofactorCount, smallBound, bigPrimes, firstBig, show ¬ q ≤ 3 by omega] <;> rfl
  · simp [cofactorCount, smallBound, bigPrimes, firstBig, show ¬ q ≤ 5 by omega] <;> rfl

/-- Codes of cofactors. -/
noncomputable def enc (fam : Family) (q : ℕ) (K : ℕ → ℕ) (d : ℕ) :
    ℕ × (bigPrimes fam q → ℕ) :=
  (smallCode fam K d, fun p => d.factorization p)

/-- The code box, of cardinality `cofactorCount`. -/
noncomputable def target (fam : Family) (q : ℕ) (K : ℕ → ℕ) :
    Finset (ℕ × (bigPrimes fam q → ℕ)) :=
  range (smallBound fam K) ×ˢ Fintype.piFinset (fun p : bigPrimes fam q => range (K p + 1))

lemma card_target (fam : Family) (q : ℕ) (K : ℕ → ℕ) :
    (target fam q K).card = smallBound fam K * ∏ p ∈ bigPrimes fam q, (1 + K p) := by
  classical
  unfold target
  rw [card_product, card_range, Fintype.card_piFinset]
  congr 1
  simp only [card_range]
  rw [Finset.prod_coe_sort (bigPrimes fam q) (fun p => K p + 1)]
  exact prod_congr rfl (fun p _ => add_comm _ _)

lemma fact_le_of_not_dvd {d p b : ℕ} (hp : p.Prime) (hd : d ≠ 0) (h : ¬ p ^ (b + 1) ∣ d) :
    d.factorization p ≤ b := by
  by_contra hlt
  exact h ((hp.pow_dvd_iff_le_factorization hd).2 (by omega))

lemma fact_zero_of_not_dvd {d p : ℕ} (h : ¬ p ∣ d) : d.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd h

lemma smallCode_lt {fam : Family} {q : ℕ} {K : ℕ → ℕ} {d : ℕ} (h : Elig fam q K d)
    (hq : threshold fam < q) : smallCode fam K d < smallBound fam K := by
  have h3 := h.le 3 Nat.prime_three
  cases fam
  · simp only [threshold] at hq
    have hb := fact_le_of_not_dvd (b := 1) Nat.prime_three h.ne0 (by simpa [Restr] using h.restr)
    have := h3 (by omega)
    simp only [smallCode, smallBound]; omega
  · simp only [threshold] at hq
    have := h3 (by omega)
    simp only [smallCode, smallBound]; omega
  · simp only [threshold] at hq
    have hb := fact_le_of_not_dvd (b := 2) Nat.prime_three h.ne0 (by simpa using h.restr.2)
    have h33 := h3 (by omega)
    have h55 := h.le 5 Nat.prime_five (by omega)
    simp only [smallCode, smallBound]
    split_ifs <;> omega

lemma enc_mem {fam : Family} {q : ℕ} {K : ℕ → ℕ} {d : ℕ} (h : Elig fam q K d)
    (hq : threshold fam < q) : enc fam q K d ∈ target fam q K := by
  unfold enc target
  rw [mem_product, mem_range, Fintype.mem_piFinset]
  refine ⟨smallCode_lt h hq, fun p => ?_⟩
  have hp := (mem_filter.1 p.2).2.1
  have hpq := mem_range.1 (mem_filter.1 p.2).1
  rw [mem_range]
  exact Nat.lt_succ_of_le (h.le p hp hpq)

lemma t3_decode {q : ℕ} {K : ℕ → ℕ} {d d' : ℕ} (h : Elig .T3 q K d)
    (h' : Elig .T3 q K d') (hq : threshold .T3 < q)
    (h1 : smallCode .T3 K d = smallCode .T3 K d') :
    d.factorization 3 = d'.factorization 3 ∧ d.factorization 5 = d'.factorization 5 := by
  simp only [threshold] at hq
  have bnd : ∀ {e : ℕ}, Elig .T3 q K e → e.factorization 3 ≤ min (K 3) 2 := by
    intro e he
    have hb := fact_le_of_not_dvd (b := 2) Nat.prime_three he.ne0 (by simpa using he.restr.2)
    have := he.le 3 Nat.prime_three (by omega)
    omega
  have excl : ∀ {e : ℕ}, Elig .T3 q K e → e.factorization 5 ≠ 0 → e.factorization 3 = 0 := by
    intro e he h5
    by_contra h3
    apply he.restr.1
    have d3 : 3 ∣ e := Nat.dvd_of_factorization_pos h3
    have d5 : 5 ∣ e := Nat.dvd_of_factorization_pos h5
    exact (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 d5 : 3 * 5 ∣ e)
  have b1 := bnd h
  have b2 := bnd h'
  simp only [smallCode] at h1
  by_cases ha : d.factorization 5 = 0 <;> by_cases hb : d'.factorization 5 = 0 <;>
    simp only [ha, hb, if_true, if_false] at h1
  · omega
  · omega
  · omega
  · have := excl h ha; have := excl h' hb; omega

/-- Classification of a prime below `q` relative to the code. -/
lemma fact_eq_of_enc {fam : Family} {q : ℕ} {K : ℕ → ℕ} {d d' : ℕ} (h : Elig fam q K d)
    (h' : Elig fam q K d') (hq : threshold fam < q) (he : enc fam q K d = enc fam q K d')
    (p : ℕ) : d.factorization p = d'.factorization p := by
  have h1 : smallCode fam K d = smallCode fam K d' := congrArg Prod.fst he
  have h2 : ∀ r : bigPrimes fam q, d.factorization r = d'.factorization r := fun r =>
    congrFun (congrArg Prod.snd he) r
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  by_cases hpq : p < q
  swap
  · rw [fact_zero_of_not_dvd (fun hd => hpq (h.lt p hp hd)),
      fact_zero_of_not_dvd (fun hd => hpq (h'.lt p hp hd))]
  by_cases hbig : firstBig fam ≤ p
  · exact h2 ⟨p, mem_filter.2 ⟨mem_range.2 hpq, hp, hbig⟩⟩
  -- small primes: `p ∈ {2, 3, 5}`
  have hp7 : p < 7 := by cases fam <;> simp only [firstBig] at hbig <;> omega
  have hz2 : ∀ {e : ℕ}, Elig fam q K e → e.factorization 2 = 0 := fun he =>
    fact_zero_of_not_dvd (fun hd => (Nat.not_even_iff_odd.2 he.odd) (even_iff_two_dvd.2 hd))
  interval_cases p
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · rw [hz2 h, hz2 h']
  · cases fam
    · exact h1
    · exact h1
    · exact (t3_decode h h' hq h1).1
  · exact absurd hp (by norm_num)
  · cases fam
    · simp [firstBig] at hbig
    · rw [fact_zero_of_not_dvd h.restr, fact_zero_of_not_dvd h'.restr]
    · exact (t3_decode h h' hq h1).2
  · exact absurd hp (by norm_num)

lemma enc_injOn {fam : Family} {q : ℕ} {K : ℕ → ℕ} {d d' : ℕ} (h : Elig fam q K d)
    (h' : Elig fam q K d') (hq : threshold fam < q) (he : enc fam q K d = enc fam q K d') :
    d = d' :=
  Nat.eq_of_factorization_eq h.ne0 h'.ne0 (fact_eq_of_enc h h' hq he)

lemma elig_one (fam : Family) (q : ℕ) (K : ℕ → ℕ) : Elig fam q K 1 where
  ne0 := one_ne_zero
  odd := odd_one
  lt := fun p hp hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  le := fun p _ _ => by simp
  restr := by cases fam <;> simp [Restr]

/-- **Counting bound.** A set of eligible nonempty cofactors has at most `N_q - 1` elements. -/
theorem card_add_one_le (fam : Family) (q : ℕ) (hq : threshold fam < q) (K : ℕ → ℕ)
    (D : Finset ℕ) (hD : ∀ d ∈ D, Elig fam q K d) (h1 : 1 ∉ D) :
    D.card + 1 ≤ cofactorCount fam q K := by
  classical
  rw [cofactorCount_eq fam q hq, ← card_target, ← card_insert_of_notMem h1]
  have hE : ∀ d ∈ insert 1 D, Elig fam q K d := by
    intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact elig_one fam q K
    · exact hD d hd
  refine card_le_card_of_injOn (enc fam q K) (fun d hd => enc_mem (hE d hd) hq) ?_
  intro d hd d' hd' he
  exact enc_injOn (hE d hd) (hE d' hd') hq he

end M3

end SchroederCovering
