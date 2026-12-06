import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace S4ToErdos7Lift

/-!
# `{3^a * 5^b * 7^e}`-Tree + 3-Fresh-Prime Lifting of Odd `S_4(M_0)` (`gcd(M_0, 210) = 1`) to Erdős #7

Proves unconditionally that if `M₀ > 0` is odd and coprime to `3`, `5`, and `7` (so `gcd(M₀, 210) = 1`),
and a finite `S₄(M₀)` covering system exists (each divisor `d ∈ Divs` of `M₀` with `d > 1`
is assigned up to 4 residue classes `A₁ d, A₂ d, A₃ d, A₄ d` covering `ℤ`), then for any three
pairwise coprime odd primes/integers `q₁, q₂, q₃ > 1` coprime to `210 * M₀`, the explicit finite list
`liftedSystem` satisfies:
1. Every modulus in `liftedSystem` is odd and strictly greater than `1`;
2. All moduli in `liftedSystem` are pairwise distinct (`Nodup`);
3. Every integer `n : ℤ` satisfies at least one congruence `(m, r) ∈ liftedSystem`.
-/

-- ============================================================================
-- Section 1: CRT Helpers and Uniqueness of `(3^a * 5^b * 7^e * d)` Factorizations
-- ============================================================================

def crtInt {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (a b : ℤ) : ℤ :=
  ((Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).1 : ℤ)

private lemma natMod_coe_modEq {m : ℕ} (hm : 0 < m) (a : ℤ) :
    ((a.natMod m : ℕ) : ℤ) ≡ a [ZMOD m] := by
  have hm0 : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (ne_of_gt hm0)
  have hcast : ((a.natMod m : ℕ) : ℤ) = a % (m : ℤ) := by
    unfold Int.natMod
    exact Int.toNat_of_nonneg hnn
  rw [hcast]
  exact Int.mod_modEq a (m : ℤ)

lemma crtInt_modEq_left {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (hm₁ : 0 < m₁) (a b : ℤ) :
    crtInt hcop a b ≡ a [ZMOD m₁] := by
  unfold crtInt
  have h1 : (Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).1 ≡ a.natMod m₁ [MOD m₁] :=
    (Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).2.1
  have h1z : ((Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).1 : ℤ) ≡ (a.natMod m₁ : ℤ) [ZMOD m₁] :=
    Int.natCast_modEq_iff.mpr h1
  exact h1z.trans (natMod_coe_modEq hm₁ a)

lemma crtInt_modEq_right {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂) (hm₂ : 0 < m₂) (a b : ℤ) :
    crtInt hcop a b ≡ b [ZMOD m₂] := by
  unfold crtInt
  have h2 : (Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).1 ≡ b.natMod m₂ [MOD m₂] :=
    (Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).2.2
  have h2z : ((Nat.chineseRemainder hcop (a.natMod m₁) (b.natMod m₂)).1 : ℤ) ≡ (b.natMod m₂ : ℤ) [ZMOD m₂] :=
    Int.natCast_modEq_iff.mpr h2
  exact h2z.trans (natMod_coe_modEq hm₂ b)

lemma modEq_crtInt_of_modEq {m₁ m₂ : ℕ} (hcop : m₁.Coprime m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {n a b : ℤ}
    (ha : n ≡ a [ZMOD m₁]) (hb : n ≡ b [ZMOD m₂]) :
    n ≡ crtInt hcop a b [ZMOD ↑(m₁ * m₂)] := by
  have ha' : n ≡ crtInt hcop a b [ZMOD (m₁ : ℤ)] :=
    ha.trans (crtInt_modEq_left hcop hm₁ a b).symm
  have hb' : n ≡ crtInt hcop a b [ZMOD (m₂ : ℤ)] :=
    hb.trans (crtInt_modEq_right hcop hm₂ a b).symm
  have hcopz : (m₁ : ℤ).natAbs.Coprime (m₂ : ℤ).natAbs := by
    simpa using hcop
  have hmul := (Int.modEq_and_modEq_iff_modEq_mul hcopz).mp ⟨ha', hb'⟩
  simpa [Nat.cast_mul] using hmul

private lemma pow_inj_of_coprime {p a₁ a₂ x₁ x₂ : ℕ} (hp : 1 < p)
    (h1 : p.Coprime x₁) (h2 : p.Coprime x₂)
    (heq : p ^ a₁ * x₁ = p ^ a₂ * x₂) : a₁ = a₂ := by
  have hd12 : p ^ a₁ ∣ p ^ a₂ :=
    (h2.pow_left a₁).dvd_of_dvd_mul_right ⟨x₁, heq.symm⟩
  have hd21 : p ^ a₂ ∣ p ^ a₁ :=
    (h1.pow_left a₂).dvd_of_dvd_mul_right ⟨x₂, heq⟩
  exact Nat.pow_right_injective hp (Nat.dvd_antisymm hd12 hd21)

lemma three_five_seven_mul_inj {a₁ b₁ e₁ d₁ a₂ b₂ e₂ d₂ : ℕ}
    (h31 : Nat.Coprime 3 d₁) (h51 : Nat.Coprime 5 d₁) (h71 : Nat.Coprime 7 d₁)
    (h32 : Nat.Coprime 3 d₂) (h52 : Nat.Coprime 5 d₂) (h72 : Nat.Coprime 7 d₂)
    (heq : 3 ^ a₁ * 5 ^ b₁ * 7 ^ e₁ * d₁ = 3 ^ a₂ * 5 ^ b₂ * 7 ^ e₂ * d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ ∧ d₁ = d₂ := by
  have hc35 : Nat.Coprime 3 5 := by decide
  have hc37 : Nat.Coprime 3 7 := by decide
  have hc57 : Nat.Coprime 5 7 := by decide
  have hc31 : Nat.Coprime 3 (5 ^ b₁ * 7 ^ e₁ * d₁) :=
    ((hc35.pow_right b₁).mul_right (hc37.pow_right e₁)).mul_right h31
  have hc32 : Nat.Coprime 3 (5 ^ b₂ * 7 ^ e₂ * d₂) :=
    ((hc35.pow_right b₂).mul_right (hc37.pow_right e₂)).mul_right h32
  have heq3 : 3 ^ a₁ * (5 ^ b₁ * 7 ^ e₁ * d₁) = 3 ^ a₂ * (5 ^ b₂ * 7 ^ e₂ * d₂) := by
    calc 3 ^ a₁ * (5 ^ b₁ * 7 ^ e₁ * d₁) = 3 ^ a₁ * 5 ^ b₁ * 7 ^ e₁ * d₁ := by ring
      _ = 3 ^ a₂ * 5 ^ b₂ * 7 ^ e₂ * d₂ := heq
      _ = 3 ^ a₂ * (5 ^ b₂ * 7 ^ e₂ * d₂) := by ring
  have ha : a₁ = a₂ := pow_inj_of_coprime (by decide) hc31 hc32 heq3
  subst ha
  have hrem3 : 5 ^ b₁ * (7 ^ e₁ * d₁) = 5 ^ b₂ * (7 ^ e₂ * d₂) := by
    have hrem := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq3
    calc 5 ^ b₁ * (7 ^ e₁ * d₁) = 5 ^ b₁ * 7 ^ e₁ * d₁ := by ring
      _ = 5 ^ b₂ * 7 ^ e₂ * d₂ := hrem
      _ = 5 ^ b₂ * (7 ^ e₂ * d₂) := by ring
  have hc51 : Nat.Coprime 5 (7 ^ e₁ * d₁) := (hc57.pow_right e₁).mul_right h51
  have hc52 : Nat.Coprime 5 (7 ^ e₂ * d₂) := (hc57.pow_right e₂).mul_right h52
  have hb : b₁ = b₂ := pow_inj_of_coprime (by decide) hc51 hc52 hrem3
  subst hb
  have hrem5 : 7 ^ e₁ * d₁ = 7 ^ e₂ * d₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hrem3
  have he : e₁ = e₂ := pow_inj_of_coprime (by decide) h71 h72 hrem5
  subst he
  have hd : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hrem5
  exact ⟨rfl, rfl, rfl, hd⟩

-- ============================================================================
-- Section 2: Shared `p`-adic Prefix Expansion & Branch Dichotomies (`p ∈ {3, 5, 7}`)
-- ============================================================================

def repStep (p : ℕ) (step : ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => repStep p step j + step * (p : ℤ) ^ j

lemma repStep_succ (p : ℕ) (step : ℤ) (j : ℕ) :
    repStep p step (j + 1) = repStep p step j + step * (p : ℤ) ^ j := rfl

lemma repStep_modEq_of_le (p : ℕ) (step : ℤ) {j m : ℕ} (hjm : j ≤ m) :
    repStep p step m ≡ repStep p step j [ZMOD ↑(p ^ j)] := by
  induction m with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjm
    subst hj
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
    · rfl
    · have hm : j ≤ m := Nat.lt_succ_iff.mp hlt
      have h1 : repStep p step m ≡ repStep p step j [ZMOD ↑(p ^ j)] := ih hm
      have hpow : (↑(p ^ j) : ℤ) ∣ step * (p : ℤ) ^ m :=
        dvd_mul_of_dvd_right (by exact_mod_cast Nat.pow_dvd_pow p hm) step
      have h2 : repStep p step m + step * (p : ℤ) ^ m ≡ repStep p step m [ZMOD ↑(p ^ j)] := by
        rw [Int.modEq_iff_dvd]
        rcases hpow with ⟨u, hu⟩
        refine ⟨-u, ?_⟩
        calc repStep p step m - (repStep p step m + step * (p : ℤ) ^ m)
            = -(step * (p : ℤ) ^ m) := by ring
          _ = -(↑(p ^ j) * u) := by rw [hu]
          _ = ↑(p ^ j) * (-u) := by ring
      exact (repStep_succ p step m) ▸ h2.trans h1

private lemma modEq_add_mul_pow {n r t p : ℤ} {m : ℕ} (hm : n - r = p ^ m * t)
    {d : ℤ} (ht : t ≡ d [ZMOD p]) :
    n ≡ r + d * p ^ m [ZMOD p ^ (m + 1)] := by
  rw [Int.modEq_iff_dvd] at ht ⊢
  rcases ht with ⟨u, hu⟩
  exact ⟨u, by
    have h2 : n = r + p ^ m * t := by linarith
    rw [h2]
    calc r + d * p ^ m - (r + p ^ m * t) = (d - t) * p ^ m := by ring
      _ = (p * u) * p ^ m := by rw [hu]
      _ = p ^ (m + 1) * u := by ring⟩

theorem three_branch_dichotomy (m : ℕ) (n : ℤ) :
    n ≡ repStep 3 1 m [ZMOD ↑(3 ^ m)] ∨
    (∃ c < m, n ≡ repStep 3 1 c + 2 * (3 : ℤ) ^ c [ZMOD ↑(3 ^ (c + 1))]) ∨
    (∃ k < m, n ≡ repStep 3 1 k [ZMOD ↑(3 ^ (k + 1))]) := by
  induction m with
  | zero =>
    left
    simp [repStep, Int.ModEq]
  | succ m ih =>
    rcases ih with h | ⟨c, hc, h⟩ | ⟨k, hk, h⟩
    · have hdvd : (3 ^ m : ℤ) ∣ n - repStep 3 1 m := Int.modEq_iff_dvd.mp h.symm
      rcases hdvd with ⟨t, ht⟩
      have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · right; right
        refine ⟨m, Nat.lt_succ_self m, ?_⟩
        have htm : t ≡ 0 [ZMOD 3] := by rw [Int.ModEq]; simpa using h0
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · left
        have htm : t ≡ 1 [ZMOD 3] := by rw [Int.ModEq]; simpa using h1
        simpa [repStep_succ, Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; left
        refine ⟨m, Nat.lt_succ_self m, ?_⟩
        have htm : t ≡ 2 [ZMOD 3] := by rw [Int.ModEq]; simpa using h2
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
    · right; left; exact ⟨c, Nat.lt_succ_of_lt hc, h⟩
    · right; right; exact ⟨k, Nat.lt_succ_of_lt hk, h⟩

theorem five_branch_dichotomy (B : ℕ) (n : ℤ) :
    n ≡ repStep 5 3 B [ZMOD ↑(5 ^ B)] ∨
    (∃ b < B, n ≡ repStep 5 3 b + 4 * (5 : ℤ) ^ b [ZMOD ↑(5 ^ (b + 1))]) ∨
    (∃ b < B, n ≡ repStep 5 3 b + 2 * (5 : ℤ) ^ b [ZMOD ↑(5 ^ (b + 1))]) ∨
    (∃ b < B,
      n ≡ repStep 5 3 b [ZMOD ↑(5 ^ (b + 1))] ∨
      n ≡ repStep 5 3 b + 1 * (5 : ℤ) ^ b [ZMOD ↑(5 ^ (b + 1))]) := by
  induction B with
  | zero =>
    left
    simp [repStep, Int.ModEq]
  | succ B ih =>
    rcases ih with h | ⟨b, hb, h⟩ | ⟨b, hb, h⟩ | ⟨b, hb, h⟩
    · have hdvd : (5 ^ B : ℤ) ∣ n - repStep 5 3 B := Int.modEq_iff_dvd.mp h.symm
      rcases hdvd with ⟨t, ht⟩
      have hcases : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4
      · right; right; right
        refine ⟨B, Nat.lt_succ_self B, Or.inl ?_⟩
        have htm : t ≡ 0 [ZMOD 5] := by rw [Int.ModEq]; simpa using h0
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; right; right
        refine ⟨B, Nat.lt_succ_self B, Or.inr ?_⟩
        have htm : t ≡ 1 [ZMOD 5] := by rw [Int.ModEq]; simpa using h1
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; right; left
        refine ⟨B, Nat.lt_succ_self B, ?_⟩
        have htm : t ≡ 2 [ZMOD 5] := by rw [Int.ModEq]; simpa using h2
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · left
        have htm : t ≡ 3 [ZMOD 5] := by rw [Int.ModEq]; simpa using h3
        simpa [repStep_succ, Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; left
        refine ⟨B, Nat.lt_succ_self B, ?_⟩
        have htm : t ≡ 4 [ZMOD 5] := by rw [Int.ModEq]; simpa using h4
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
    · right; left; exact ⟨b, Nat.lt_succ_of_lt hb, h⟩
    · right; right; left; exact ⟨b, Nat.lt_succ_of_lt hb, h⟩
    · right; right; right; exact ⟨b, Nat.lt_succ_of_lt hb, h⟩

theorem seven_branch_dichotomy (E : ℕ) (n : ℤ) :
    n ≡ repStep 7 5 E [ZMOD ↑(7 ^ E)] ∨
    (∃ e < E, n ≡ repStep 7 5 e + 6 * (7 : ℤ) ^ e [ZMOD ↑(7 ^ (e + 1))]) ∨
    (∃ e < E, n ≡ repStep 7 5 e + 4 * (7 : ℤ) ^ e [ZMOD ↑(7 ^ (e + 1))]) ∨
    (∃ e < E, n ≡ repStep 7 5 e + 3 * (7 : ℤ) ^ e [ZMOD ↑(7 ^ (e + 1))]) ∨
    (∃ e < E,
      n ≡ repStep 7 5 e [ZMOD ↑(7 ^ (e + 1))] ∨
      n ≡ repStep 7 5 e + 1 * (7 : ℤ) ^ e [ZMOD ↑(7 ^ (e + 1))] ∨
      n ≡ repStep 7 5 e + 2 * (7 : ℤ) ^ e [ZMOD ↑(7 ^ (e + 1))]) := by
  induction E with
  | zero =>
    left
    simp [repStep, Int.ModEq]
  | succ E ih =>
    rcases ih with h | ⟨e, he, h⟩ | ⟨e, he, h⟩ | ⟨e, he, h⟩ | ⟨e, he, h⟩
    · have hdvd : (7 ^ E : ℤ) ∣ n - repStep 7 5 E := Int.modEq_iff_dvd.mp h.symm
      rcases hdvd with ⟨t, ht⟩
      have hcases :
          t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨
          t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · right; right; right; right
        refine ⟨E, Nat.lt_succ_self E, Or.inl ?_⟩
        have htm : t ≡ 0 [ZMOD 7] := by rw [Int.ModEq]; simpa using h0
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; right; right; right
        refine ⟨E, Nat.lt_succ_self E, Or.inr (Or.inl ?_)⟩
        have htm : t ≡ 1 [ZMOD 7] := by rw [Int.ModEq]; simpa using h1
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; right; right; right
        refine ⟨E, Nat.lt_succ_self E, Or.inr (Or.inr ?_)⟩
        have htm : t ≡ 2 [ZMOD 7] := by rw [Int.ModEq]; simpa using h2
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; right; right; left
        refine ⟨E, Nat.lt_succ_self E, ?_⟩
        have htm : t ≡ 3 [ZMOD 7] := by rw [Int.ModEq]; simpa using h3
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; right; left
        refine ⟨E, Nat.lt_succ_self E, ?_⟩
        have htm : t ≡ 4 [ZMOD 7] := by rw [Int.ModEq]; simpa using h4
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
      · left
        have htm : t ≡ 5 [ZMOD 7] := by rw [Int.ModEq]; simpa using h5
        simpa [repStep_succ, Nat.cast_pow] using modEq_add_mul_pow ht htm
      · right; left
        refine ⟨E, Nat.lt_succ_self E, ?_⟩
        have htm : t ≡ 6 [ZMOD 7] := by rw [Int.ModEq]; simpa using h6
        simpa [Nat.cast_pow] using modEq_add_mul_pow ht htm
    · right; left; exact ⟨e, Nat.lt_succ_of_lt he, h⟩
    · right; right; left; exact ⟨e, Nat.lt_succ_of_lt he, h⟩
    · right; right; right; left; exact ⟨e, Nat.lt_succ_of_lt he, h⟩
    · right; right; right; right; exact ⟨e, Nat.lt_succ_of_lt he, h⟩

-- ============================================================================
-- Section 3: Explicit `{3,5,7}` + 3-Fresh-Prime Lifted System Construction
-- ============================================================================

section Construction

private lemma cop35pow (a b : ℕ) : Nat.Coprime (3 ^ a) (5 ^ b) :=
  ((by decide : Nat.Coprime 3 5).pow_left a).pow_right b

private lemma cop35_7pow (a b e : ℕ) : Nat.Coprime (3 ^ a * 5 ^ b) (7 ^ e) :=
  ((by decide : Nat.Coprime 3 7).pow_left a |>.mul_left ((by decide : Nat.Coprime 5 7).pow_left b)).pow_right e

private lemma cop357_d {a b e d : ℕ}
    (h3 : Nat.Coprime 3 d) (h5 : Nat.Coprime 5 d) (h7 : Nat.Coprime 7 d) :
    Nat.Coprime (3 ^ a * 5 ^ b * 7 ^ e) d :=
  ((h3.pow_left a).mul_left (h5.pow_left b)).mul_left (h7.pow_left e)

def allTriples (A B E : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range A).flatMap fun a =>
    (List.range B).flatMap fun b =>
      (List.range E).map fun e => (a, b, e)

private lemma mem_allTriples {A B E a b e : ℕ} :
    (a, b, e) ∈ allTriples A B E ↔ a < A ∧ b < B ∧ e < E := by
  unfold allTriples
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a', ha', b', hb', e', he', heq⟩
    injection heq with h1 h2
    injection h2 with h2' h3'
    subst h1; subst h2'; subst h3'
    exact ⟨ha', hb', he'⟩
  · rintro ⟨ha, hb, he⟩
    exact ⟨a, ha, b, hb, e, he, rfl⟩

private lemma allTriples_nodup (A B E : ℕ) : (allTriples A B E).Nodup := by
  unfold allTriples
  refine List.nodup_flatMap.2 ⟨?_, ?_⟩
  · intro a _
    refine List.nodup_flatMap.2 ⟨?_, ?_⟩
    · intro b _
      refine (List.nodup_range).map ?_
      intro e₁ e₂ heq
      simp only [Prod.mk.injEq, true_and] at heq
      exact heq
    · refine List.Pairwise.imp (fun {b₁ b₂} hne t ht₁ ht₂ => ?_) (List.nodup_range)
      simp only [List.mem_map] at ht₁ ht₂
      rcases ht₁ with ⟨e₁, _, rfl⟩
      rcases ht₂ with ⟨e₂, _, heq⟩
      injection heq with _ h2
      injection h2 with hb
      exact hne hb.symm
  · refine List.Pairwise.imp (fun {a₁ a₂} hne t ht₁ ht₂ => ?_) (List.nodup_range)
    simp only [List.mem_flatMap, List.mem_map] at ht₁ ht₂
    rcases ht₁ with ⟨b₁, _, e₁, _, rfl⟩
    rcases ht₂ with ⟨b₂, _, e₂, _, heq⟩
    injection heq with ha
    exact hne ha.symm

def pureRes : ℕ → ℕ → ℕ → ℤ
  | a, 0, 0 =>
    match a with
    | 0 => 0
    | c + 1 => repStep 3 1 c + 2 * (3 : ℤ) ^ c
  | a, b0 + 1, 0 =>
    match a with
    | 0 => repStep 5 3 b0 + 4 * (5 : ℤ) ^ b0
    | k + 1 => crtInt (cop35pow (k + 1) (b0 + 1)) (repStep 3 1 k) (repStep 5 3 b0 + 2 * (5 : ℤ) ^ b0)
  | a, 0, e0 + 1 =>
    match a with
    | 0 => repStep 7 5 e0 + 6 * (7 : ℤ) ^ e0
    | k + 1 => crtInt (cop35_7pow (k + 1) 0 (e0 + 1)) (repStep 3 1 k) (repStep 7 5 e0 + 4 * (7 : ℤ) ^ e0)
  | a, b0 + 1, e0 + 1 =>
    let r35 : ℤ := match a with
      | 0 => repStep 5 3 b0
      | k + 1 => crtInt (cop35pow (k + 1) (b0 + 1)) (repStep 3 1 k) (repStep 5 3 b0 + (5 : ℤ) ^ b0)
    crtInt (cop35_7pow a (b0 + 1) (e0 + 1)) r35 (repStep 7 5 e0 + 3 * (7 : ℤ) ^ e0)

def divRes (A₁ A₂ A₃ A₄ : ℕ → ℤ) (d : ℕ)
    (h3 : Nat.Coprime 3 d) (h5 : Nat.Coprime 5 d) (h7 : Nat.Coprime 7 d)
    (a b e : ℕ) : ℤ :=
  let r357 : ℤ := match a, b, e with
    | 0, 0, 0 => A₁ d
    | k + 1, 0, 0 => repStep 3 1 k
    | 0, b0 + 1, 0 => repStep 5 3 b0
    | k + 1, b0 + 1, 0 => crtInt (cop35pow (k + 1) (b0 + 1)) (repStep 3 1 k) (repStep 5 3 b0 + (5 : ℤ) ^ b0)
    | 0, 0, e0 + 1 => repStep 7 5 e0
    | k + 1, 0, e0 + 1 => crtInt (cop35_7pow (k + 1) 0 (e0 + 1)) (repStep 3 1 k) (repStep 7 5 e0 + (7 : ℤ) ^ e0)
    | 0, b0 + 1, e0 + 1 => crtInt (cop35_7pow 0 (b0 + 1) (e0 + 1)) (repStep 5 3 b0) (repStep 7 5 e0 + 2 * (7 : ℤ) ^ e0)
    | k + 1, b0 + 1, e0 + 1 =>
      let r35 := crtInt (cop35pow (k + 1) (b0 + 1)) (repStep 3 1 k) (repStep 5 3 b0 + (5 : ℤ) ^ b0)
      crtInt (cop35_7pow (k + 1) (b0 + 1) (e0 + 1)) r35 (repStep 7 5 e0 + 2 * (7 : ℤ) ^ e0)
  let targetD : ℤ := match b, e with
    | 0, 0 => match a with | 0 => A₁ d | _ + 1 => A₂ d
    | _ + 1, 0 => A₃ d
    | _, _ + 1 => A₄ d
  if a = 0 ∧ b = 0 ∧ e = 0 then A₁ d
  else crtInt (cop357_d (a := a) (b := b) (e := e) h3 h5 h7) r357 targetD

def pureTripleFilter (t : ℕ × ℕ × ℕ) : Bool :=
  !(t.1 == 0 && t.2.1 == 0 && t.2.2 == 0)

def pureRows (C B E : ℕ) : List (ℕ × ℤ) :=
  ((allTriples (C + 2) (B + 1) (E + 1)).filter pureTripleFilter).map
    fun (a, b, e) => (3 ^ a * 5 ^ b * 7 ^ e, pureRes a b e)

def divLiftRows (A₁ A₂ A₃ A₄ : ℕ → ℤ) (d : ℕ)
    (h3 : Nat.Coprime 3 d) (h5 : Nat.Coprime 5 d) (h7 : Nat.Coprime 7 d)
    (C B E : ℕ) : List (ℕ × ℤ) :=
  (allTriples (C + 2) (B + 1) (E + 1)).map
    fun (a, b, e) => (3 ^ a * 5 ^ b * 7 ^ e * d, divRes A₁ A₂ A₃ A₄ d h3 h5 h7 a b e)

def branch1Rows (q₁ : ℕ) (hq₁3 : Nat.Coprime 3 q₁) : List (ℕ × ℤ) :=
  (List.range q₁).map fun j =>
    (3 ^ j * q₁, crtInt (hq₁3.pow_left j) (repStep 3 1 j) (j : ℤ))

def branch2Rows (q₂ : ℕ) (hq₂5 : Nat.Coprime 5 q₂) : List (ℕ × ℤ) :=
  (List.range q₂).map fun j =>
    (5 ^ j * q₂, crtInt (hq₂5.pow_left j) (repStep 5 3 j) (j : ℤ))

def branch3Rows (q₃ : ℕ) (hq₃7 : Nat.Coprime 7 q₃) : List (ℕ × ℤ) :=
  (List.range q₃).map fun j =>
    (7 ^ j * q₃, crtInt (hq₃7.pow_left j) (repStep 7 5 j) (j : ℤ))

def liftedSystem
    (A₁ A₂ A₃ A₄ : ℕ → ℤ)
    (Divs : List ℕ)
    (h3 : ∀ d ∈ Divs, Nat.Coprime 3 d)
    (h5 : ∀ d ∈ Divs, Nat.Coprime 5 d)
    (h7 : ∀ d ∈ Divs, Nat.Coprime 7 d)
    (q₁ q₂ q₃ : ℕ)
    (hq₁3 : Nat.Coprime 3 q₁) (hq₂5 : Nat.Coprime 5 q₂) (hq₃7 : Nat.Coprime 7 q₃) :
    List (ℕ × ℤ) :=
  let C := q₁ - 2
  let B := q₂ - 1
  let E := q₃ - 1
  pureRows C B E ++
    (Divs.attach.flatMap fun d => divLiftRows A₁ A₂ A₃ A₄ d.1 (h3 d.1 d.2) (h5 d.1 d.2) (h7 d.1 d.2) C B E) ++
    branch1Rows q₁ hq₁3 ++
    branch2Rows q₂ hq₂5 ++
    branch3Rows q₃ hq₃7

end Construction

-- ============================================================================
-- Section 4: Oddness and Moduli > 1
-- ============================================================================

section OddAndGtOne

private lemma odd_pow {p : ℕ} (hp : Odd p) (k : ℕ) : Odd (p ^ k) := hp.pow
private lemma odd_3 : Odd (3 : ℕ) := ⟨1, rfl⟩
private lemma odd_5 : Odd (5 : ℕ) := ⟨2, rfl⟩
private lemma odd_7 : Odd (7 : ℕ) := ⟨3, rfl⟩

private lemma pow357_pos (a b e : ℕ) : 0 < 3 ^ a * 5 ^ b * 7 ^ e :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

private lemma pow357_gt_one_of_ne {a b e : ℕ} (hne : ¬(a = 0 ∧ b = 0 ∧ e = 0)) :
    1 < 3 ^ a * 5 ^ b * 7 ^ e := by
  cases a with
  | zero =>
    cases b with
    | zero =>
      cases e with
      | zero => exact False.elim (hne ⟨rfl, rfl, rfl⟩)
      | succ e0 =>
        have h7 : 1 < 7 ^ (e0 + 1) := Nat.one_lt_pow (Nat.succ_ne_zero e0) (by decide)
        simp [h7]
    | succ b0 =>
      have h5 : 1 < 5 ^ (b0 + 1) := Nat.one_lt_pow (Nat.succ_ne_zero b0) (by decide)
      have h7 : 1 ≤ 7 ^ e := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
      calc 1 < 5 ^ (b0 + 1) := h5
        _ = 5 ^ (b0 + 1) * 1 := by ring
        _ ≤ 5 ^ (b0 + 1) * 7 ^ e := Nat.mul_le_mul_left _ h7
        _ = 3 ^ 0 * 5 ^ (b0 + 1) * 7 ^ e := by ring
  | succ a0 =>
    have h3 : 1 < 3 ^ (a0 + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a0) (by decide)
    have h57 : 1 ≤ 5 ^ b * 7 ^ e := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    calc 1 < 3 ^ (a0 + 1) := h3
      _ = 3 ^ (a0 + 1) * 1 := by ring
      _ ≤ 3 ^ (a0 + 1) * (5 ^ b * 7 ^ e) := Nat.mul_le_mul_left _ h57
      _ = 3 ^ (a0 + 1) * 5 ^ b * 7 ^ e := by ring

theorem liftedSystem_odd_and_gt_one
    (Divs : List ℕ)
    (h3 : ∀ d ∈ Divs, Nat.Coprime 3 d)
    (h5 : ∀ d ∈ Divs, Nat.Coprime 5 d)
    (h7 : ∀ d ∈ Divs, Nat.Coprime 7 d)
    (hDivs_odd : ∀ d ∈ Divs, Odd d)
    (hDivs_gt : ∀ d ∈ Divs, 1 < d)
    (A₁ A₂ A₃ A₄ : ℕ → ℤ)
    (q₁ q₂ q₃ : ℕ) (hq₁3 : Nat.Coprime 3 q₁) (hq₂5 : Nat.Coprime 5 q₂) (hq₃7 : Nat.Coprime 7 q₃)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₃_odd : Odd q₃)
    (hq₁_gt : 1 < q₁) (hq₂_gt : 1 < q₂) (hq₃_gt : 1 < q₃) :
    ∀ row ∈ liftedSystem A₁ A₂ A₃ A₄ Divs h3 h5 h7 q₁ q₂ q₃ hq₁3 hq₂5 hq₃7,
      Odd row.1 ∧ 1 < row.1 := by
  intro row hrow
  unfold liftedSystem at hrow
  simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hrow
  rcases hrow with (((hr | ⟨d, hd, hr⟩) | hr) | hr) | hr
  · unfold pureRows at hr
    simp only [List.mem_map, List.mem_filter] at hr
    rcases hr with ⟨t, ⟨_, hfilt⟩, rfl⟩
    rcases t with ⟨a, b, e⟩
    have hne : ¬(a = 0 ∧ b = 0 ∧ e = 0) := by
      intro ⟨ha, hb, he⟩
      subst ha; subst hb; subst he
      simp [pureTripleFilter] at hfilt
    refine ⟨((odd_pow odd_3 a).mul (odd_pow odd_5 b)).mul (odd_pow odd_7 e), pow357_gt_one_of_ne hne⟩
  · unfold divLiftRows at hr
    simp only [List.mem_map] at hr
    rcases hr with ⟨⟨a, b, e⟩, _, rfl⟩
    refine ⟨(((odd_pow odd_3 a).mul (odd_pow odd_5 b)).mul (odd_pow odd_7 e)).mul (hDivs_odd d hd), ?_⟩
    have h1 : 1 ≤ 3 ^ a * 5 ^ b * 7 ^ e := pow357_pos a b e
    have hd1 : 1 < d := hDivs_gt d hd
    calc 1 < d := hd1
      _ = 1 * d := by ring
      _ ≤ (3 ^ a * 5 ^ b * 7 ^ e) * d := Nat.mul_le_mul_right d h1
  · unfold branch1Rows at hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨j, _, rfl⟩
    refine ⟨(odd_pow odd_3 j).mul hq₁_odd, ?_⟩
    have h3pos : 1 ≤ 3 ^ j := Nat.pow_pos (by decide)
    calc 1 < q₁ := hq₁_gt
      _ = 1 * q₁ := by ring
      _ ≤ 3 ^ j * q₁ := Nat.mul_le_mul_right q₁ h3pos
  · unfold branch2Rows at hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨j, _, rfl⟩
    refine ⟨(odd_pow odd_5 j).mul hq₂_odd, ?_⟩
    have h5pos : 1 ≤ 5 ^ j := Nat.pow_pos (by decide)
    calc 1 < q₂ := hq₂_gt
      _ = 1 * q₂ := by ring
      _ ≤ 5 ^ j * q₂ := Nat.mul_le_mul_right q₂ h5pos
  · unfold branch3Rows at hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨j, _, rfl⟩
    refine ⟨(odd_pow odd_7 j).mul hq₃_odd, ?_⟩
    have h7pos : 1 ≤ 7 ^ j := Nat.pow_pos (by decide)
    calc 1 < q₃ := hq₃_gt
      _ = 1 * q₃ := by ring
      _ ≤ 7 ^ j * q₃ := Nat.mul_le_mul_right q₃ h7pos

end OddAndGtOne

-- ============================================================================
-- Section 5: Pairwise Distinctness (`Nodup`) of Moduli
-- ============================================================================

section ModuliNodup

private lemma coprime_dvd_false {q x : ℕ} (hq : 1 < q) (hcop : Nat.Coprime q x) (hdvd : q ∣ x) :
    False := by
  have hq1 : q ∣ Nat.gcd q x := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop.gcd_eq_one] at hq1
  have hle : q ≤ 1 := Nat.le_of_dvd (by decide) hq1
  omega

private lemma list_disjoint_append_left {α : Type*} {l₁ l₂ l₃ : List α}
    (h13 : List.Disjoint l₁ l₃) (h23 : List.Disjoint l₂ l₃) :
    List.Disjoint (l₁ ++ l₂) l₃ := by
  intro x hx hx3
  rcases List.mem_append.mp hx with hx1 | hx2
  · exact h13 hx1 hx3
  · exact h23 hx2 hx3

private lemma pureRows_fst_form {C B E m : ℕ}
    (hm : m ∈ (pureRows C B E).map Prod.fst) :
    ∃ a b e, ¬(a = 0 ∧ b = 0 ∧ e = 0) ∧ m = 3 ^ a * 5 ^ b * 7 ^ e := by
  unfold pureRows at hm
  simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_filter] at hm
  rcases hm with ⟨t, ⟨_, hfilt⟩, rfl⟩
  rcases t with ⟨a, b, e⟩
  have hne : ¬(a = 0 ∧ b = 0 ∧ e = 0) := by
    intro ⟨ha, hb, he⟩
    subst ha; subst hb; subst he
    simp [pureTripleFilter] at hfilt
  exact ⟨a, b, e, hne, rfl⟩

private lemma divLiftRows_fst_form {A₁ A₂ A₃ A₄ : ℕ → ℤ} {d : ℕ}
    {h3 : Nat.Coprime 3 d} {h5 : Nat.Coprime 5 d} {h7 : Nat.Coprime 7 d} {C B E m : ℕ}
    (hm : m ∈ (divLiftRows A₁ A₂ A₃ A₄ d h3 h5 h7 C B E).map Prod.fst) :
    ∃ a b e, m = 3 ^ a * 5 ^ b * 7 ^ e * d := by
  unfold divLiftRows at hm
  simp only [List.map_map, Function.comp_def, List.mem_map] at hm
  rcases hm with ⟨⟨a, b, e⟩, _, rfl⟩
  exact ⟨a, b, e, rfl⟩

private lemma branchPow_nodup {p q : ℕ} (hp : 1 < p) (hq : 0 < q) :
    ((List.range q).map fun j => p ^ j * q).Nodup := by
  refine (List.nodup_range).map ?_
  intro i j heq
  exact Nat.pow_right_injective hp (Nat.eq_of_mul_eq_mul_right hq heq)

theorem liftedSystem_nodup
    (Divs : List ℕ) (hDivs_nodup : Divs.Nodup)
    (h3 : ∀ d ∈ Divs, Nat.Coprime 3 d)
    (h5 : ∀ d ∈ Divs, Nat.Coprime 5 d)
    (h7 : ∀ d ∈ Divs, Nat.Coprime 7 d)
    (hDivs_gt : ∀ d ∈ Divs, 1 < d)
    (A₁ A₂ A₃ A₄ : ℕ → ℤ)
    (q₁ q₂ q₃ : ℕ)
    (hq₁3 : Nat.Coprime 3 q₁) (hq₁5 : Nat.Coprime 5 q₁) (hq₁7 : Nat.Coprime 7 q₁)
    (hq₂3 : Nat.Coprime 3 q₂) (hq₂5 : Nat.Coprime 5 q₂) (hq₂7 : Nat.Coprime 7 q₂)
    (hq₃3 : Nat.Coprime 3 q₃) (hq₃5 : Nat.Coprime 5 q₃) (hq₃7 : Nat.Coprime 7 q₃)
    (hq₁_gt : 1 < q₁) (hq₂_gt : 1 < q₂) (hq₃_gt : 1 < q₃)
    (hq₁₂ : Nat.Coprime q₁ q₂) (hq₁₃ : Nat.Coprime q₁ q₃) (hq₂₃ : Nat.Coprime q₂ q₃)
    (hDivs_q₁ : ∀ d ∈ Divs, Nat.Coprime q₁ d)
    (hDivs_q₂ : ∀ d ∈ Divs, Nat.Coprime q₂ d)
    (hDivs_q₃ : ∀ d ∈ Divs, Nat.Coprime q₃ d) :
    ((liftedSystem A₁ A₂ A₃ A₄ Divs h3 h5 h7 q₁ q₂ q₃ hq₁3 hq₂5 hq₃7).map Prod.fst).Nodup := by
  set C := q₁ - 2
  set B := q₂ - 1
  set E := q₃ - 1
  have hq₁_pos : 0 < q₁ := lt_trans (by decide) hq₁_gt
  have hq₂_pos : 0 < q₂ := lt_trans (by decide) hq₂_gt
  have hq₃_pos : 0 < q₃ := lt_trans (by decide) hq₃_gt
  have hpure_nd : ((pureRows C B E).map Prod.fst).Nodup := by
    unfold pureRows
    rw [List.map_map]
    refine (allTriples_nodup (C + 2) (B + 1) (E + 1)).filter pureTripleFilter |>.map ?_
    intro ⟨a₁, b₁, e₁⟩ ⟨a₂, b₂, e₂⟩ heq
    have h := three_five_seven_mul_inj (d₁ := 1) (d₂ := 1)
      (Nat.coprime_one_right 3) (Nat.coprime_one_right 5) (Nat.coprime_one_right 7)
      (Nat.coprime_one_right 3) (Nat.coprime_one_right 5) (Nat.coprime_one_right 7)
      (by simpa [Function.comp_def] using heq)
    rcases h with ⟨rfl, rfl, rfl, _⟩
    rfl
  have hdivs_nd : ((Divs.attach.flatMap fun d =>
      divLiftRows A₁ A₂ A₃ A₄ d.1 (h3 d.1 d.2) (h5 d.1 d.2) (h7 d.1 d.2) C B E).map Prod.fst).Nodup := by
    rw [List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨?_, ?_⟩
    · intro ⟨d, hd⟩ _
      unfold divLiftRows
      rw [List.map_map]
      refine (allTriples_nodup (C + 2) (B + 1) (E + 1)).map ?_
      intro ⟨a₁, b₁, e₁⟩ ⟨a₂, b₂, e₂⟩ heq
      have h := three_five_seven_mul_inj (h3 d hd) (h5 d hd) (h7 d hd) (h3 d hd) (h5 d hd) (h7 d hd)
        (by simpa [Function.comp_def] using heq)
      rcases h with ⟨rfl, rfl, rfl, _⟩
      rfl
    · refine List.Pairwise.imp (fun {d₁ d₂} hne m hm₁ hm₂ => ?_) (List.nodup_attach.mpr hDivs_nodup)
      rcases divLiftRows_fst_form hm₁ with ⟨a₁, b₁, e₁, rfl⟩
      rcases divLiftRows_fst_form hm₂ with ⟨a₂, b₂, e₂, heq⟩
      have h := three_five_seven_mul_inj (h3 d₁.1 d₁.2) (h5 d₁.1 d₁.2) (h7 d₁.1 d₁.2)
        (h3 d₂.1 d₂.2) (h5 d₂.1 d₂.2) (h7 d₂.1 d₂.2) heq
      rcases h with ⟨_, _, _, hd_eq⟩
      exact hne (Subtype.ext hd_eq)
  have hpure_divs_disj : List.Disjoint
      ((pureRows C B E).map Prod.fst)
      ((Divs.attach.flatMap fun d =>
        divLiftRows A₁ A₂ A₃ A₄ d.1 (h3 d.1 d.2) (h5 d.1 d.2) (h7 d.1 d.2) C B E).map Prod.fst) := by
    intro m hm₁ hm₂
    rcases pureRows_fst_form hm₁ with ⟨a₁, b₁, e₁, _, rfl⟩
    simp only [List.map_flatMap, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hm₂
    rcases hm₂ with ⟨d, hd, hm₂⟩
    rcases divLiftRows_fst_form hm₂ with ⟨a₂, b₂, e₂, heq⟩
    have heq' : 3 ^ a₁ * 5 ^ b₁ * 7 ^ e₁ * 1 = 3 ^ a₂ * 5 ^ b₂ * 7 ^ e₂ * d := by simpa using heq
    have h := three_five_seven_mul_inj
      (Nat.coprime_one_right 3) (Nat.coprime_one_right 5) (Nat.coprime_one_right 7)
      (h3 d hd) (h5 d hd) (h7 d hd) heq'
    rcases h with ⟨_, _, _, h1d⟩
    have hd1 : 1 < d := hDivs_gt d hd
    omega
  have hb1_nd : ((branch1Rows q₁ hq₁3).map Prod.fst).Nodup := by
    unfold branch1Rows; rw [List.map_map]; exact branchPow_nodup (by decide) hq₁_pos
  have hb2_nd : ((branch2Rows q₂ hq₂5).map Prod.fst).Nodup := by
    unfold branch2Rows; rw [List.map_map]; exact branchPow_nodup (by decide) hq₂_pos
  have hb3_nd : ((branch3Rows q₃ hq₃7).map Prod.fst).Nodup := by
    unfold branch3Rows; rw [List.map_map]; exact branchPow_nodup (by decide) hq₃_pos
  unfold liftedSystem
  simp only [List.map_append]
  refine ((hpure_nd.append hdivs_nd hpure_divs_disj).append hb1_nd ?_).append hb2_nd ?_ |>.append hb3_nd ?_
  · apply list_disjoint_append_left
    · intro m hm₁ hm₂
      rcases pureRows_fst_form hm₁ with ⟨a, b, e, _, rfl⟩
      unfold branch1Rows at hm₂
      simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₂
      rcases hm₂ with ⟨j, _, heq⟩
      have hcop : Nat.Coprime q₁ (3 ^ a * 5 ^ b * 7 ^ e) :=
        ((hq₁3.symm.pow_right a).mul_right (hq₁5.symm.pow_right b)).mul_right (hq₁7.symm.pow_right e)
      exact coprime_dvd_false hq₁_gt hcop ⟨3 ^ j, by rw [← heq, mul_comm]⟩
    · intro m hm₁ hm₂
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hm₁
      rcases hm₁ with ⟨d, hd, hm₁⟩
      rcases divLiftRows_fst_form hm₁ with ⟨a, b, e, rfl⟩
      unfold branch1Rows at hm₂
      simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₂
      rcases hm₂ with ⟨j, _, heq⟩
      have hcop : Nat.Coprime q₁ (3 ^ a * 5 ^ b * 7 ^ e * d) :=
        (((hq₁3.symm.pow_right a).mul_right (hq₁5.symm.pow_right b)).mul_right (hq₁7.symm.pow_right e)).mul_right (hDivs_q₁ d hd)
      exact coprime_dvd_false hq₁_gt hcop ⟨3 ^ j, by rw [← heq, mul_comm]⟩
  · apply list_disjoint_append_left
    · apply list_disjoint_append_left
      · intro m hm₁ hm₂
        rcases pureRows_fst_form hm₁ with ⟨a, b, e, _, rfl⟩
        unfold branch2Rows at hm₂
        simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₂
        rcases hm₂ with ⟨j, _, heq⟩
        have hcop : Nat.Coprime q₂ (3 ^ a * 5 ^ b * 7 ^ e) :=
          ((hq₂3.symm.pow_right a).mul_right (hq₂5.symm.pow_right b)).mul_right (hq₂7.symm.pow_right e)
        exact coprime_dvd_false hq₂_gt hcop ⟨5 ^ j, by rw [← heq, mul_comm]⟩
      · intro m hm₁ hm₂
        simp only [List.map_flatMap, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hm₁
        rcases hm₁ with ⟨d, hd, hm₁⟩
        rcases divLiftRows_fst_form hm₁ with ⟨a, b, e, rfl⟩
        unfold branch2Rows at hm₂
        simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₂
        rcases hm₂ with ⟨j, _, heq⟩
        have hcop : Nat.Coprime q₂ (3 ^ a * 5 ^ b * 7 ^ e * d) :=
          (((hq₂3.symm.pow_right a).mul_right (hq₂5.symm.pow_right b)).mul_right (hq₂7.symm.pow_right e)).mul_right (hDivs_q₂ d hd)
        exact coprime_dvd_false hq₂_gt hcop ⟨5 ^ j, by rw [← heq, mul_comm]⟩
    · intro m hm₁ hm₂
      unfold branch1Rows at hm₁; unfold branch2Rows at hm₂
      simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₁ hm₂
      rcases hm₁ with ⟨i, _, rfl⟩; rcases hm₂ with ⟨j, _, heq⟩
      have hcop : Nat.Coprime q₂ (3 ^ i * q₁) := (hq₂3.symm.pow_right i).mul_right hq₁₂.symm
      exact coprime_dvd_false hq₂_gt hcop ⟨5 ^ j, by rw [← heq, mul_comm]⟩
  · apply list_disjoint_append_left
    · apply list_disjoint_append_left
      · apply list_disjoint_append_left
        · intro m hm₁ hm₂
          rcases pureRows_fst_form hm₁ with ⟨a, b, e, _, rfl⟩
          unfold branch3Rows at hm₂
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₂
          rcases hm₂ with ⟨j, _, heq⟩
          have hcop : Nat.Coprime q₃ (3 ^ a * 5 ^ b * 7 ^ e) :=
            ((hq₃3.symm.pow_right a).mul_right (hq₃5.symm.pow_right b)).mul_right (hq₃7.symm.pow_right e)
          exact coprime_dvd_false hq₃_gt hcop ⟨7 ^ j, by rw [← heq, mul_comm]⟩
        · intro m hm₁ hm₂
          simp only [List.map_flatMap, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hm₁
          rcases hm₁ with ⟨d, hd, hm₁⟩
          rcases divLiftRows_fst_form hm₁ with ⟨a, b, e, rfl⟩
          unfold branch3Rows at hm₂
          simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₂
          rcases hm₂ with ⟨j, _, heq⟩
          have hcop : Nat.Coprime q₃ (3 ^ a * 5 ^ b * 7 ^ e * d) :=
            (((hq₃3.symm.pow_right a).mul_right (hq₃5.symm.pow_right b)).mul_right (hq₃7.symm.pow_right e)).mul_right (hDivs_q₃ d hd)
          exact coprime_dvd_false hq₃_gt hcop ⟨7 ^ j, by rw [← heq, mul_comm]⟩
      · intro m hm₁ hm₂
        unfold branch1Rows at hm₁; unfold branch3Rows at hm₂
        simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₁ hm₂
        rcases hm₁ with ⟨i, _, rfl⟩; rcases hm₂ with ⟨j, _, heq⟩
        have hcop : Nat.Coprime q₃ (3 ^ i * q₁) := (hq₃3.symm.pow_right i).mul_right hq₁₃.symm
        exact coprime_dvd_false hq₃_gt hcop ⟨7 ^ j, by rw [← heq, mul_comm]⟩
    · intro m hm₁ hm₂
      unfold branch2Rows at hm₁; unfold branch3Rows at hm₂
      simp only [List.map_map, Function.comp_def, List.mem_map, List.mem_range] at hm₁ hm₂
      rcases hm₁ with ⟨i, _, rfl⟩; rcases hm₂ with ⟨j, _, heq⟩
      have hcop : Nat.Coprime q₃ (5 ^ i * q₂) := (hq₃5.symm.pow_right i).mul_right hq₂₃.symm
      exact coprime_dvd_false hq₃_gt hcop ⟨7 ^ j, by rw [← heq, mul_comm]⟩

end ModuliNodup

-- ============================================================================
-- Section 6: Full Covering of `ℤ` (`S_4(M_0)` -> Erdős #7)
-- ============================================================================

section Coverage

private lemma modEq_of_modEq_pow_le {n a : ℤ} {p j m : ℕ} (hjm : j ≤ m)
    (h : n ≡ a [ZMOD ↑(p ^ m)]) : n ≡ a [ZMOD ↑(p ^ j)] :=
  h.of_dvd (by exact_mod_cast Nat.pow_dvd_pow p hjm)

private lemma natMod_lt_of_pos (n : ℤ) {q : ℕ} (hq : 0 < q) : n.natMod q < q := by
  unfold Int.natMod
  have hqz : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  exact (Int.toNat_lt (Int.emod_nonneg n (ne_of_gt hqz))).mpr (Int.emod_lt_of_pos n hqz)

private lemma mem_pureRows {C B E a b e : ℕ}
    (ha : a < C + 2) (hb : b < B + 1) (he : e < E + 1)
    (hne : ¬(a = 0 ∧ b = 0 ∧ e = 0)) :
    (3 ^ a * 5 ^ b * 7 ^ e, pureRes a b e) ∈ pureRows C B E := by
  unfold pureRows
  refine List.mem_map.2 ⟨(a, b, e), ?_, rfl⟩
  refine List.mem_filter.2 ⟨mem_allTriples.2 ⟨ha, hb, he⟩, ?_⟩
  rcases not_and_or.1 hne with ha0 | hbe
  · cases a with
    | zero => exact False.elim (ha0 rfl)
    | succ a0 => simp [pureTripleFilter]
  · rcases not_and_or.1 hbe with hb0 | he0
    · cases b with
      | zero => exact False.elim (hb0 rfl)
      | succ b0 => simp [pureTripleFilter]
    · cases e with
      | zero => exact False.elim (he0 rfl)
      | succ e0 => simp [pureTripleFilter]

private lemma mem_divLiftRows_in_lifted
    {A₁ A₂ A₃ A₄ : ℕ → ℤ} {Divs : List ℕ}
    {h3 : ∀ d ∈ Divs, Nat.Coprime 3 d}
    {h5 : ∀ d ∈ Divs, Nat.Coprime 5 d}
    {h7 : ∀ d ∈ Divs, Nat.Coprime 7 d}
    {q₁ q₂ q₃ : ℕ} {hq₁3 : Nat.Coprime 3 q₁} {hq₂5 : Nat.Coprime 5 q₂} {hq₃7 : Nat.Coprime 7 q₃}
    {d a b e : ℕ} (hd : d ∈ Divs)
    (ha : a < q₁ - 2 + 2) (hb : b < q₂ - 1 + 1) (he : e < q₃ - 1 + 1) :
    (3 ^ a * 5 ^ b * 7 ^ e * d, divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) a b e) ∈
      liftedSystem A₁ A₂ A₃ A₄ Divs h3 h5 h7 q₁ q₂ q₃ hq₁3 hq₂5 hq₃7 := by
  unfold liftedSystem divLiftRows
  simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  left; left; left; right
  refine ⟨d, hd, ?_⟩
  exact List.mem_map.2 ⟨(a, b, e), mem_allTriples.2 ⟨ha, hb, he⟩, rfl⟩

private lemma mem_pureRows_in_lifted
    {A₁ A₂ A₃ A₄ : ℕ → ℤ} {Divs : List ℕ}
    {h3 : ∀ d ∈ Divs, Nat.Coprime 3 d}
    {h5 : ∀ d ∈ Divs, Nat.Coprime 5 d}
    {h7 : ∀ d ∈ Divs, Nat.Coprime 7 d}
    {q₁ q₂ q₃ : ℕ} {hq₁3 : Nat.Coprime 3 q₁} {hq₂5 : Nat.Coprime 5 q₂} {hq₃7 : Nat.Coprime 7 q₃}
    {a b e : ℕ} (ha : a < q₁ - 2 + 2) (hb : b < q₂ - 1 + 1) (he : e < q₃ - 1 + 1)
    (hne : ¬(a = 0 ∧ b = 0 ∧ e = 0)) :
    (3 ^ a * 5 ^ b * 7 ^ e, pureRes a b e) ∈
      liftedSystem A₁ A₂ A₃ A₄ Divs h3 h5 h7 q₁ q₂ q₃ hq₁3 hq₂5 hq₃7 := by
  unfold liftedSystem
  simp only [List.mem_append]
  left; left; left; left
  exact mem_pureRows ha hb he hne

theorem liftedSystem_covers
    (Divs : List ℕ)
    (h3 : ∀ d ∈ Divs, Nat.Coprime 3 d)
    (h5 : ∀ d ∈ Divs, Nat.Coprime 5 d)
    (h7 : ∀ d ∈ Divs, Nat.Coprime 7 d)
    (hDivs_pos : ∀ d ∈ Divs, 0 < d)
    (A₁ A₂ A₃ A₄ : ℕ → ℤ)
    (hS4 : ∀ n : ℤ, ∃ d ∈ Divs,
      n ≡ A₁ d [ZMOD d] ∨ n ≡ A₂ d [ZMOD d] ∨ n ≡ A₃ d [ZMOD d] ∨ n ≡ A₄ d [ZMOD d])
    (q₁ q₂ q₃ : ℕ)
    (hq₁3 : Nat.Coprime 3 q₁) (hq₂5 : Nat.Coprime 5 q₂) (hq₃7 : Nat.Coprime 7 q₃)
    (hq₁_gt : 1 < q₁) (hq₂_gt : 1 < q₂) (hq₃_gt : 1 < q₃) :
    ∀ n : ℤ, ∃ row ∈ liftedSystem A₁ A₂ A₃ A₄ Divs h3 h5 h7 q₁ q₂ q₃ hq₁3 hq₂5 hq₃7,
      n ≡ row.2 [ZMOD row.1] := by
  intro n
  set C := q₁ - 2
  set B := q₂ - 1
  set E := q₃ - 1
  have hC1 : C + 1 = q₁ - 1 := by omega
  have hB0 : B + 1 = q₂ := by omega
  have hE0 : E + 1 = q₃ := by omega
  have hC2 : C + 2 = q₁ := by omega
  have hq₁_pos : 0 < q₁ := by omega
  have hq₂_pos : 0 < q₂ := by omega
  have hq₃_pos : 0 < q₃ := by omega
  have h3d := three_branch_dichotomy (C + 1) n
  rcases h3d with hn_term3 | ⟨c, hc, hn_pure3⟩ | ⟨k, hk, hn_k⟩
  · -- Terminal `3^(C+1)` -> `branch1Rows`
    set j := n.natMod q₁
    have hj : j < q₁ := natMod_lt_of_pos n hq₁_pos
    have hj_le : j ≤ C + 1 := by omega
    have hn_3j : n ≡ repStep 3 1 j [ZMOD ↑(3 ^ j)] :=
      (modEq_of_modEq_pow_le hj_le hn_term3).trans (repStep_modEq_of_le 3 1 hj_le)
    have hn_qj : n ≡ (j : ℤ) [ZMOD q₁] := (natMod_coe_modEq hq₁_pos n).symm
    have hn_crt := modEq_crtInt_of_modEq (hq₁3.pow_left j) (Nat.pow_pos (by decide)) hq₁_pos hn_3j hn_qj
    refine ⟨(3 ^ j * q₁, crtInt (hq₁3.pow_left j) (repStep 3 1 j) (j : ℤ)), ?_, hn_crt⟩
    unfold liftedSystem branch1Rows
    simp only [List.mem_append, List.mem_map, List.mem_range]
    left; left; right
    exact ⟨j, hj, rfl⟩
  · -- Pure `3^(c+1)` -> `pureRows (c+1, 0, 0)`
    refine ⟨(3 ^ (c + 1) * 5 ^ 0 * 7 ^ 0, pureRes (c + 1) 0 0), ?_, by simpa [pureRes] using hn_pure3⟩
    exact mem_pureRows_in_lifted (by omega) (Nat.succ_pos B) (Nat.succ_pos E) (by simp)
  · -- Surviving `3`-branch `k < C + 1`: `n ≡ repStep 3 1 k [ZMOD 3^(k+1)]`
    have h5d := five_branch_dichotomy B n
    rcases h5d with hn_term5 | ⟨b, hb, hn_pure5⟩ | ⟨b, hb, hn_5_d2⟩ | ⟨b, hb, hn_5_surv⟩
    · -- Terminal `5^B` -> `branch2Rows`
      set j := n.natMod q₂
      have hj : j < q₂ := natMod_lt_of_pos n hq₂_pos
      have hj_le : j ≤ B := by omega
      have hn_5j : n ≡ repStep 5 3 j [ZMOD ↑(5 ^ j)] :=
        (modEq_of_modEq_pow_le hj_le hn_term5).trans (repStep_modEq_of_le 5 3 hj_le)
      have hn_qj : n ≡ (j : ℤ) [ZMOD q₂] := (natMod_coe_modEq hq₂_pos n).symm
      have hn_crt := modEq_crtInt_of_modEq (hq₂5.pow_left j) (Nat.pow_pos (by decide)) hq₂_pos hn_5j hn_qj
      refine ⟨(5 ^ j * q₂, crtInt (hq₂5.pow_left j) (repStep 5 3 j) (j : ℤ)), ?_, hn_crt⟩
      unfold liftedSystem branch2Rows
      simp only [List.mem_append, List.mem_map, List.mem_range]
      left; right
      exact ⟨j, hj, rfl⟩
    · -- Pure `5^(b+1)` -> `pureRows (0, b+1, 0)`
      refine ⟨(3 ^ 0 * 5 ^ (b + 1) * 7 ^ 0, pureRes 0 (b + 1) 0), ?_, by simpa [pureRes] using hn_pure5⟩
      exact mem_pureRows_in_lifted (Nat.succ_pos (C + 1)) (by omega) (Nat.succ_pos E) (by simp)
    · -- `5`-digit 2 killed by `3`-branch `k` -> `pureRows (k+1, b+1, 0)`
      have hn_crt := modEq_crtInt_of_modEq (cop35pow (k + 1) (b + 1))
        (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hn_k hn_5_d2
      refine ⟨(3 ^ (k + 1) * 5 ^ (b + 1) * 7 ^ 0, pureRes (k + 1) (b + 1) 0), ?_, by simpa [pureRes] using hn_crt⟩
      exact mem_pureRows_in_lifted (by omega) (by omega) (Nat.succ_pos E) (by simp)
    · -- Surviving `{0, 1}` in `5`-branch (`b < B`): branch on `7`
      have h7d := seven_branch_dichotomy E n
      rcases h7d with hn_term7 | ⟨e, he, hn_pure7⟩ | ⟨e, he, hn_7_d4⟩ | ⟨e, he, hn_7_d3⟩ | ⟨e, he, hn_7_surv⟩
      · -- Terminal `7^E` -> `branch3Rows`
        set j := n.natMod q₃
        have hj : j < q₃ := natMod_lt_of_pos n hq₃_pos
        have hj_le : j ≤ E := by omega
        have hn_7j : n ≡ repStep 7 5 j [ZMOD ↑(7 ^ j)] :=
          (modEq_of_modEq_pow_le hj_le hn_term7).trans (repStep_modEq_of_le 7 5 hj_le)
        have hn_qj : n ≡ (j : ℤ) [ZMOD q₃] := (natMod_coe_modEq hq₃_pos n).symm
        have hn_crt := modEq_crtInt_of_modEq (hq₃7.pow_left j) (Nat.pow_pos (by decide)) hq₃_pos hn_7j hn_qj
        refine ⟨(7 ^ j * q₃, crtInt (hq₃7.pow_left j) (repStep 7 5 j) (j : ℤ)), ?_, hn_crt⟩
        unfold liftedSystem branch3Rows
        simp only [List.mem_append, List.mem_map, List.mem_range]
        right
        exact ⟨j, hj, rfl⟩
      · -- Pure `7^(e+1)` -> `pureRows (0, 0, e+1)`
        refine ⟨(3 ^ 0 * 5 ^ 0 * 7 ^ (e + 1), pureRes 0 0 (e + 1)), ?_, by simpa [pureRes] using hn_pure7⟩
        exact mem_pureRows_in_lifted (Nat.succ_pos (C + 1)) (Nat.succ_pos B) (by omega) (by simp)
      · -- `7`-digit 4 killed by `3`-branch `k` -> `pureRows (k+1, 0, e+1)`
        have hn_crt := modEq_crtInt_of_modEq (cop35_7pow (k + 1) 0 (e + 1))
          (Nat.mul_pos (Nat.pow_pos (a := 3) (by decide)) (Nat.pow_pos (a := 5) (by decide)))
          (Nat.pow_pos (a := 7) (by decide)) (by simpa using hn_k) hn_7_d4
        refine ⟨(3 ^ (k + 1) * 5 ^ 0 * 7 ^ (e + 1), pureRes (k + 1) 0 (e + 1)), ?_, by simpa [pureRes] using hn_crt⟩
        exact mem_pureRows_in_lifted (by omega) (Nat.succ_pos B) (by omega) (by simp)
      · -- `7`-digit 3 killed by `5`-branch `b` (digits 0 or 1) -> `pureRows (0 or k+1, b+1, e+1)`
        rcases hn_5_surv with hn_5d0 | hn_5d1
        · have hn_crt := modEq_crtInt_of_modEq (cop35_7pow 0 (b + 1) (e + 1))
            (Nat.mul_pos (Nat.pow_pos (a := 3) (by decide)) (Nat.pow_pos (a := 5) (by decide)))
            (Nat.pow_pos (a := 7) (by decide)) (by simpa using hn_5d0) hn_7_d3
          refine ⟨(3 ^ 0 * 5 ^ (b + 1) * 7 ^ (e + 1), pureRes 0 (b + 1) (e + 1)), ?_, by simpa [pureRes] using hn_crt⟩
          exact mem_pureRows_in_lifted (Nat.succ_pos (C + 1)) (by omega) (by omega) (by simp)
        · have hn_35 := modEq_crtInt_of_modEq (cop35pow (k + 1) (b + 1))
            (Nat.pow_pos (a := 3) (by decide)) (Nat.pow_pos (a := 5) (by decide)) hn_k hn_5d1
          have hn_crt := modEq_crtInt_of_modEq (cop35_7pow (k + 1) (b + 1) (e + 1))
            (Nat.mul_pos (Nat.pow_pos (a := 3) (by decide)) (Nat.pow_pos (a := 5) (by decide)))
            (Nat.pow_pos (a := 7) (by decide)) hn_35 hn_7_d3
          refine ⟨(3 ^ (k + 1) * 5 ^ (b + 1) * 7 ^ (e + 1), pureRes (k + 1) (b + 1) (e + 1)), ?_,
            by simpa [pureRes] using hn_crt⟩
          exact mem_pureRows_in_lifted (by omega) (by omega) (by omega) (by simp)
      · -- All `{3,5,7}` survivor cells (`(k, b, e)`): cover using `S₄(M₀)`!
        rcases hS4 n with ⟨d, hd, hS1 | hS2 | hS3 | hS4d⟩
        · -- `S₁`: `(0, 0, 0, d)`
          refine ⟨(3 ^ 0 * 5 ^ 0 * 7 ^ 0 * d, divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) 0 0 0),
            ?_, by simpa [divRes] using hS1⟩
          exact mem_divLiftRows_in_lifted hd (Nat.succ_pos (C + 1)) (Nat.succ_pos B) (Nat.succ_pos E)
        · -- `S₂`: `(k+1, 0, 0, d)`
          have hdpos : 0 < d := hDivs_pos d hd
          have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := k + 1) (b := 0) (e := 0) (h3 d hd) (h5 d hd) (h7 d hd))
            (pow357_pos (k + 1) 0 0) hdpos (by simpa using hn_k) hS2
          refine ⟨(3 ^ (k + 1) * 5 ^ 0 * 7 ^ 0 * d,
              divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) (k + 1) 0 0),
            ?_, by simpa [divRes] using hn_crt⟩
          exact mem_divLiftRows_in_lifted hd (by omega) (Nat.succ_pos B) (Nat.succ_pos E)
        · -- `S₃`: `5`-digit ∈ {0, 1}
          have hdpos : 0 < d := hDivs_pos d hd
          rcases hn_5_surv with hn_5d0 | hn_5d1
          · have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := 0) (b := b + 1) (e := 0) (h3 d hd) (h5 d hd) (h7 d hd))
              (pow357_pos 0 (b + 1) 0) hdpos (by simpa using hn_5d0) hS3
            refine ⟨(3 ^ 0 * 5 ^ (b + 1) * 7 ^ 0 * d,
                divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) 0 (b + 1) 0),
              ?_, by simpa [divRes] using hn_crt⟩
            exact mem_divLiftRows_in_lifted hd (Nat.succ_pos (C + 1)) (by omega) (Nat.succ_pos E)
          · have hn_35 := modEq_crtInt_of_modEq (cop35pow (k + 1) (b + 1))
              (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hn_k hn_5d1
            have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := k + 1) (b := b + 1) (e := 0) (h3 d hd) (h5 d hd) (h7 d hd))
              (pow357_pos (k + 1) (b + 1) 0) hdpos (by simpa using hn_35) hS3
            refine ⟨(3 ^ (k + 1) * 5 ^ (b + 1) * 7 ^ 0 * d,
                divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) (k + 1) (b + 1) 0),
              ?_, by simpa [divRes] using hn_crt⟩
            exact mem_divLiftRows_in_lifted hd (by omega) (by omega) (Nat.succ_pos E)
        · -- `S₄`: `7`-digit ∈ {0, 1, 2}
          have hdpos : 0 < d := hDivs_pos d hd
          rcases hn_7_surv with hn_7d0 | hn_7d1 | hn_7d2
          · -- `7`-digit 0 -> `(0, 0, e+1, d)`
            have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := 0) (b := 0) (e := e + 1) (h3 d hd) (h5 d hd) (h7 d hd))
              (pow357_pos 0 0 (e + 1)) hdpos (by simpa using hn_7d0) hS4d
            refine ⟨(3 ^ 0 * 5 ^ 0 * 7 ^ (e + 1) * d,
                divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) 0 0 (e + 1)),
              ?_, by simpa [divRes] using hn_crt⟩
            exact mem_divLiftRows_in_lifted hd (Nat.succ_pos (C + 1)) (Nat.succ_pos B) (by omega)
          · -- `7`-digit 1 -> `(k+1, 0, e+1, d)`
            have hn_37 := modEq_crtInt_of_modEq (cop35_7pow (k + 1) 0 (e + 1))
              (Nat.mul_pos (Nat.pow_pos (a := 3) (by decide)) (Nat.pow_pos (a := 5) (by decide)))
              (Nat.pow_pos (a := 7) (by decide)) (by simpa using hn_k) hn_7d1
            have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := k + 1) (b := 0) (e := e + 1) (h3 d hd) (h5 d hd) (h7 d hd))
              (pow357_pos (k + 1) 0 (e + 1)) hdpos (by simpa using hn_37) hS4d
            refine ⟨(3 ^ (k + 1) * 5 ^ 0 * 7 ^ (e + 1) * d,
                divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) (k + 1) 0 (e + 1)),
              ?_, by simpa [divRes] using hn_crt⟩
            exact mem_divLiftRows_in_lifted hd (by omega) (Nat.succ_pos B) (by omega)
          · -- `7`-digit 2 -> split on `5`-digit ∈ {0, 1}
            rcases hn_5_surv with hn_5d0 | hn_5d1
            · have hn_57 := modEq_crtInt_of_modEq (cop35_7pow 0 (b + 1) (e + 1))
                (Nat.mul_pos (Nat.pow_pos (a := 3) (by decide)) (Nat.pow_pos (a := 5) (by decide)))
                (Nat.pow_pos (a := 7) (by decide)) (by simpa using hn_5d0) hn_7d2
              have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := 0) (b := b + 1) (e := e + 1) (h3 d hd) (h5 d hd) (h7 d hd))
                (pow357_pos 0 (b + 1) (e + 1)) hdpos (by simpa using hn_57) hS4d
              refine ⟨(3 ^ 0 * 5 ^ (b + 1) * 7 ^ (e + 1) * d,
                  divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) 0 (b + 1) (e + 1)),
                ?_, by simpa [divRes] using hn_crt⟩
              exact mem_divLiftRows_in_lifted hd (Nat.succ_pos (C + 1)) (by omega) (by omega)
            · have hn_35 := modEq_crtInt_of_modEq (cop35pow (k + 1) (b + 1))
                (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hn_k hn_5d1
              have hn_357 := modEq_crtInt_of_modEq (cop35_7pow (k + 1) (b + 1) (e + 1))
                (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
                (Nat.pow_pos (by decide)) hn_35 hn_7d2
              have hn_crt := modEq_crtInt_of_modEq (cop357_d (a := k + 1) (b := b + 1) (e := e + 1) (h3 d hd) (h5 d hd) (h7 d hd))
                (pow357_pos (k + 1) (b + 1) (e + 1)) hdpos (by simpa using hn_357) hS4d
              refine ⟨(3 ^ (k + 1) * 5 ^ (b + 1) * 7 ^ (e + 1) * d,
                  divRes A₁ A₂ A₃ A₄ d (h3 d hd) (h5 d hd) (h7 d hd) (k + 1) (b + 1) (e + 1)),
                ?_, by simpa [divRes] using hn_crt⟩
              exact mem_divLiftRows_in_lifted hd (by omega) (by omega) (by omega)

theorem s4_of_M0_lifts_to_erdos7
    (M₀ : ℕ) (Divs : List ℕ)
    (hDivs_nodup : Divs.Nodup)
    (hDivs_dvd : ∀ d ∈ Divs, d ∣ M₀)
    (hDivs_gt : ∀ d ∈ Divs, 1 < d)
    (hM₀_odd : Odd M₀)
    (hM₀_3 : Nat.Coprime 3 M₀)
    (hM₀_5 : Nat.Coprime 5 M₀)
    (hM₀_7 : Nat.Coprime 7 M₀)
    (A₁ A₂ A₃ A₄ : ℕ → ℤ)
    (hS4 : ∀ n : ℤ, ∃ d ∈ Divs,
      n ≡ A₁ d [ZMOD d] ∨ n ≡ A₂ d [ZMOD d] ∨ n ≡ A₃ d [ZMOD d] ∨ n ≡ A₄ d [ZMOD d])
    (q₁ q₂ q₃ : ℕ)
    (hq₁_odd : Odd q₁) (hq₂_odd : Odd q₂) (hq₃_odd : Odd q₃)
    (hq₁_gt : 1 < q₁) (hq₂_gt : 1 < q₂) (hq₃_gt : 1 < q₃)
    (hq₁3 : Nat.Coprime 3 q₁) (hq₁5 : Nat.Coprime 5 q₁) (hq₁7 : Nat.Coprime 7 q₁)
    (hq₂3 : Nat.Coprime 3 q₂) (hq₂5 : Nat.Coprime 5 q₂) (hq₂7 : Nat.Coprime 7 q₂)
    (hq₃3 : Nat.Coprime 3 q₃) (hq₃5 : Nat.Coprime 5 q₃) (hq₃7 : Nat.Coprime 7 q₃)
    (hq₁₂ : Nat.Coprime q₁ q₂) (hq₁₃ : Nat.Coprime q₁ q₃) (hq₂₃ : Nat.Coprime q₂ q₃)
    (hq₁M : Nat.Coprime q₁ M₀) (hq₂M : Nat.Coprime q₂ M₀) (hq₃M : Nat.Coprime q₃ M₀) :
    ∃ sys : List (ℕ × ℤ),
      (∀ row ∈ sys, Odd row.1 ∧ 1 < row.1) ∧
      (sys.map Prod.fst).Nodup ∧
      (∀ n : ℤ, ∃ row ∈ sys, n ≡ row.2 [ZMOD row.1]) := by
  have h3 : ∀ d ∈ Divs, Nat.Coprime 3 d := fun d hd => hM₀_3.coprime_dvd_right (hDivs_dvd d hd)
  have h5 : ∀ d ∈ Divs, Nat.Coprime 5 d := fun d hd => hM₀_5.coprime_dvd_right (hDivs_dvd d hd)
  have h7 : ∀ d ∈ Divs, Nat.Coprime 7 d := fun d hd => hM₀_7.coprime_dvd_right (hDivs_dvd d hd)
  have hDivs_odd : ∀ d ∈ Divs, Odd d := by
    intro d hd
    rcases hM₀_odd with ⟨k, hk⟩
    rcases hDivs_dvd d hd with ⟨t, ht⟩
    refine ⟨d / 2, ?_⟩
    have hpar : d % 2 = 1 := by
      by_contra h0
      set q := d / 2
      have hd2 : d = 2 * q := by omega
      have ht' : M₀ = 2 * (q * t) := by rw [ht, hd2]; ring
      omega
    omega
  have hDivs_pos : ∀ d ∈ Divs, 0 < d := fun d hd => lt_trans (by decide) (hDivs_gt d hd)
  have hDivs_q₁ : ∀ d ∈ Divs, Nat.Coprime q₁ d := fun d hd => hq₁M.coprime_dvd_right (hDivs_dvd d hd)
  have hDivs_q₂ : ∀ d ∈ Divs, Nat.Coprime q₂ d := fun d hd => hq₂M.coprime_dvd_right (hDivs_dvd d hd)
  have hDivs_q₃ : ∀ d ∈ Divs, Nat.Coprime q₃ d := fun d hd => hq₃M.coprime_dvd_right (hDivs_dvd d hd)
  refine ⟨liftedSystem A₁ A₂ A₃ A₄ Divs h3 h5 h7 q₁ q₂ q₃ hq₁3 hq₂5 hq₃7, ?_, ?_, ?_⟩
  · exact liftedSystem_odd_and_gt_one Divs h3 h5 h7 hDivs_odd hDivs_gt A₁ A₂ A₃ A₄ q₁ q₂ q₃
      hq₁3 hq₂5 hq₃7 hq₁_odd hq₂_odd hq₃_odd hq₁_gt hq₂_gt hq₃_gt
  · exact liftedSystem_nodup Divs hDivs_nodup h3 h5 h7 hDivs_gt A₁ A₂ A₃ A₄ q₁ q₂ q₃
      hq₁3 hq₁5 hq₁7 hq₂3 hq₂5 hq₂7 hq₃3 hq₃5 hq₃7 hq₁_gt hq₂_gt hq₃_gt hq₁₂ hq₁₃ hq₂₃
      hDivs_q₁ hDivs_q₂ hDivs_q₃
  · exact liftedSystem_covers Divs h3 h5 h7 hDivs_pos A₁ A₂ A₃ A₄ hS4 q₁ q₂ q₃
      hq₁3 hq₂5 hq₃7 hq₁_gt hq₂_gt hq₃_gt

#print axioms liftedSystem_odd_and_gt_one
#print axioms liftedSystem_nodup
#print axioms liftedSystem_covers
#print axioms s4_of_M0_lifts_to_erdos7

end Coverage

end S4ToErdos7Lift
