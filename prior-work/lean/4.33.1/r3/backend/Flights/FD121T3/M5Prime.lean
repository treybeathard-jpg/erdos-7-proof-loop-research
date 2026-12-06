module

public import Flights.FD121T3.M5ListSound

/-!
# M5: correctness of the checker's primality test (internal helper lemmas)

`isPrimeK (1010!) n = true ↔ n.Prime` for every `n < 1011²`: trial division for `n ≤ 1010`,
and `gcd(n, 1010!) = 1` for `1010 < n < 1011²`.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

lemma noSmallDiv_sound (n : ℕ) (k : ℕ) :
    ∀ d, n < (d + k) * (d + k) → noSmallDiv n k d = true →
      ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction k with
  | zero =>
    intro d hd _ m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ k ih =>
    intro d hd h m hm hmm
    have e : noSmallDiv n (k + 1) d =
        cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (noSmallDiv n k (d + 1))) :=
      rfl
    rw [e] at h
    cases h1 : Nat.blt n (d * d)
    · rw [h1] at h
      have h1' := blt_false h1
      cases h2 : Nat.beq (n % d) 0
      · rw [h2] at h
        simp only [cond_false] at h
        rcases Nat.eq_or_lt_of_le hm with heq | hlt
        · intro hdvd
          rw [← heq] at hdvd
          have := Nat.mod_eq_zero_of_dvd hdvd
          rw [this] at h2
          simp at h2
        · exact ih (d + 1) (by
            have : d + 1 + k = d + (k + 1) := by omega
            rw [this]; exact hd) h m hlt hmm
      · rw [h2] at h; simp at h
    · have h1' := blt_true h1
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega

lemma noSmallDiv_complete (n : ℕ) (hn : n.Prime) (k : ℕ) :
    ∀ d, 2 ≤ d → noSmallDiv n k d = true := by
  induction k with
  | zero => intro d _; rfl
  | succ k ih =>
    intro d hd
    have e : noSmallDiv n (k + 1) d =
        cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (noSmallDiv n k (d + 1))) :=
      rfl
    rw [e]
    cases h1 : Nat.blt n (d * d)
    · have h1' := blt_false h1
      cases h2 : Nat.beq (n % d) 0
      · exact ih (d + 1) (by omega)
      · exfalso
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)
        rcases (Nat.dvd_prime hn).1 hdvd with h | h
        · omega
        · subst h; nlinarith
    · rfl

lemma prime_of_no_small_div {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ m, 2 ≤ m → m * m ≤ n → ¬ m ∣ n) : n.Prime := by
  by_contra hp
  have h1 := Nat.minFac_sq_le_self (by omega) hp
  have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact h _ h2 (by nlinarith [h1]) (Nat.minFac_dvd n)

/-- **Correctness of the primality test** below `1011²`. -/
theorem isPrimeK_iff (n : ℕ) (hn : n < 1011 * 1011) :
    isPrimeK (Nat.factorial 1010) n = true ↔ n.Prime := by
  unfold isPrimeK
  cases h1 : Nat.blt n 2
  · have h1' := blt_false h1
    simp only [cond_false]
    cases h2 : Nat.ble n 1010
    · have h2' := ble_false h2
      simp only [cond_false]
      constructor
      · intro hg
        have hg' : Nat.gcd n (Nat.factorial 1010) = 1 := Nat.eq_of_beq_eq_true hg
        refine prime_of_no_small_div h1' fun m hm hmm hdvd => ?_
        have hm1010 : m ≤ 1010 := by nlinarith
        have hmf : m ∣ Nat.factorial 1010 := Nat.dvd_factorial (by omega) hm1010
        have := Nat.dvd_gcd hdvd hmf
        rw [hg'] at this
        have := Nat.le_of_dvd one_pos this
        omega
      · intro hp
        have hcop : Nat.Coprime n (Nat.factorial 1010) := by
          rw [Nat.Prime.coprime_iff_not_dvd hp, Nat.Prime.dvd_factorial hp]
          omega
        simp [Nat.Coprime] at hcop
        simp [hcop]
    · have h2' := ble_true h2
      simp only [cond_true]
      constructor
      · intro h
        exact prime_of_no_small_div h1' fun m hm hmm =>
          noSmallDiv_sound n 40 2 (by nlinarith) h m hm hmm
      · intro hp
        exact noSmallDiv_complete n hp 40 2 le_rfl
  · have h1' := blt_true h1
    simp only [cond_true]
    constructor
    · intro h; simp at h
    · intro hp; have := hp.two_le; omega

end M5

end SchroederCovering
