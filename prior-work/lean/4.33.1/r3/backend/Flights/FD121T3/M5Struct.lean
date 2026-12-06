module

public import Flights.FD121T3.M5Trunc
public import Flights.FD121T3.M4Proof

/-!
# M5: structure of the processed coordinates and the cofactor count (internal helper lemmas)

From the first multiplicative prime `M3.firstBig fam` (`5` for T1, `7` for T2/T3) on, the
processed set grows by the primes and the count is multiplied by `1 + K_p`:
`P(m) = J(s,m) ∪ P(s)`, `N_m = N_s · ∏_{p ∈ J(s,m)} (1 + K_p)` with `J(s,m)` the primes in
`[s, m)`. Expectations decompose accordingly (independence).
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-- Primes in `[s, m)`. -/
def Jset (s m : ℕ) : Finset ℕ := (Ico s m).filter Nat.Prime

/-- `∏_{p ∈ J} (1 + K_p)`. -/
def MJ (J : Finset ℕ) (K : ℕ → ℕ) : ℕ := ∏ x ∈ J, (1 + K x)

lemma firstBig_ge (fam : Family) : 5 ≤ M3.firstBig fam := by
  cases fam <;> simp [M3.firstBig]

lemma threshold_lt_firstBig (fam : Family) : M3.threshold fam < M3.firstBig fam := by
  cases fam <;> simp [M3.firstBig, M3.threshold]

lemma firstBig_T2 {fam : Family} (h : fam = .T2) : M3.firstBig fam = 7 := by
  subst h; rfl

lemma processed_split' (fam : Family) {s m : ℕ} (hs : M3.firstBig fam ≤ s) (hsm : s ≤ m) :
    processedPrimes fam m = Jset s m ∪ processedPrimes fam s := by
  have h5 := firstBig_ge fam
  have h7 : fam = .T2 → 7 ≤ s := fun h => by rw [firstBig_T2 h] at hs; exact hs
  ext p
  simp only [processedPrimes, Jset, mem_union, mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hp : p < s
    · exact Or.inr ⟨hp, h2, h3, h4⟩
    · exact Or.inl ⟨⟨by omega, h1⟩, h2⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h2, h3, by omega, fun hf => by have := h7 hf; omega⟩
    · exact ⟨by omega, h2, h3, h4⟩

lemma processed_disj (fam : Family) (s m : ℕ) : Disjoint (Jset s m) (processedPrimes fam s) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [processedPrimes, Jset, mem_filter, mem_range, mem_Ico] at h1 h2
  omega

lemma cofactor_split' (fam : Family) {s m : ℕ} (hs : M3.firstBig fam ≤ s) (hsm : s ≤ m)
    (K : ℕ → ℕ) : cofactorCount fam m K = cofactorCount fam s K * MJ (Jset s m) K := by
  have ht := threshold_lt_firstBig fam
  rw [M3.cofactorCount_eq fam m (by omega) K, M3.cofactorCount_eq fam s (by omega) K, mul_assoc]
  congr 1
  have e : M3.bigPrimes fam m = M3.bigPrimes fam s ∪ Jset s m := by
    ext p
    simp only [M3.bigPrimes, Jset, mem_union, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hp : p < s
      · exact Or.inl ⟨hp, h2, h3⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2, h3⟩
      · exact ⟨h2, h3, by omega⟩
  have hd : Disjoint (M3.bigPrimes fam s) (Jset s m) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [M3.bigPrimes, Jset, mem_filter, mem_range, mem_Ico] at h1 h2
    omega
  rw [e, prod_union hd]
  rfl

lemma Jset_self (s : ℕ) : Jset s s = ∅ := by simp [Jset]

lemma Jset_succ_prime {s n : ℕ} (hsn : s ≤ n) (hn : n.Prime) :
    Jset s (n + 1) = insert n (Jset s n) := by
  ext p
  simp only [Jset, mem_insert, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hp : p = n
    · exact Or.inl hp
    · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨hsn, by omega⟩, hn⟩
    · exact ⟨⟨h1, by omega⟩, h3⟩

lemma Jset_succ_nonprime {s n : ℕ} (hn : ¬ n.Prime) : Jset s (n + 1) = Jset s n := by
  ext p
  simp only [Jset, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
    · exact h
    · subst h; exact absurd h3 hn
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

lemma not_mem_Jset_self (s n : ℕ) : n ∉ Jset s n := by simp [Jset]

lemma MJ_pos (J : Finset ℕ) (K : ℕ → ℕ) : 1 ≤ MJ J K := by
  unfold MJ
  exact Finset.one_le_prod' (fun x _ => by omega)

/-! ## Expectation decompositions -/

variable (H : ℕ) (m : ℕ → ℕ → ℝ)

/-- Adding one coordinate. -/
lemma pexp_insert {p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (G : (ℕ → ℕ) → ℝ) :
    Ex.pexp H m (insert p J) G =
      ∑ a : Fin (H + 1), m p a * Ex.pexp H m J (fun K => G ((fun x => if x = p then (a : ℕ) else 0) + K)) := by
  have hdisj : Disjoint ({p} : Finset ℕ) J := Finset.disjoint_singleton_left.2 hp
  rw [Finset.insert_eq, Ex.pexp_union _ _ _ _ hdisj, Ex.pexp_singleton]

/-- Multiplier recursion. -/
lemma pexp_MJ_insert {p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (φ : ℕ → ℝ) :
    Ex.pexp H m (insert p J) (fun K => φ (MJ (insert p J) K)) =
      ∑ a : Fin (H + 1), m p a * Ex.pexp H m J (fun K => φ (MJ J K * (1 + (a : ℕ)))) := by
  rw [pexp_insert H m hp]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Ex.pexp_congr _ _ _ fun K hK _ => ?_
  congr 1
  unfold MJ
  rw [prod_insert hp, mul_comm]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    have : x ≠ p := fun h => hp (h ▸ hx)
    simp [this]
  · simp [hK p hp]

lemma MJ_empty (K : ℕ → ℕ) : MJ ∅ K = 1 := by simp [MJ]

end M5

end SchroederCovering
