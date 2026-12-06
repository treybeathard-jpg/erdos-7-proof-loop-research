import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace AffinePullback

/-! ## Section 1: Covering systems and affine pullback `x = r + p * k` -/

/-- A congruence row `(m, a)` hits `x : ℤ` iff `(m : ℤ) ∣ (x - a)`. -/
def hits (c : ℕ × ℤ) (x : ℤ) : Prop :=
  (c.1 : ℤ) ∣ (x - c.2)

/-- A finite congruence system `C` covers `ℤ`. -/
def covers (C : Finset (ℕ × ℤ)) : Prop :=
  ∀ x : ℤ, ∃ c ∈ C, hits c x

/-- Multiplicity of modulus `m` in `C`. -/
def mult (C : Finset (ℕ × ℤ)) (m : ℕ) : ℕ :=
  (C.filter (fun c => c.1 = m)).card

/-- Number of rows of modulus `m` in `C` that are active on `r mod p`
(i.e. satisfy `(p : ℤ) ∣ (r - c.2)`). -/
def activeAt (C : Finset (ℕ × ℤ)) (m p : ℕ) (r : ℤ) : ℕ :=
  (C.filter (fun c => c.1 = m ∧ (p : ℤ) ∣ (r - c.2))).card

/-- Pull back a single congruence row `c = (m, a)` along `x = r + p * k`:
- If `p ∣ m` and `(p : ℤ) ∣ (r - a)`: emit `(m / p, (a - r) / p)`.
- If `p ∣ m` and `¬ ((p : ℤ) ∣ (r - a))`: drop (`none`).
- If `¬ (p ∣ m)`: emit `(m, (a - r) * Nat.gcdA p m)`. -/
def pullbackRow (p : ℕ) (r : ℤ) (c : ℕ × ℤ) : Option (ℕ × ℤ) :=
  if p ∣ c.1 then
    if (p : ℤ) ∣ (r - c.2) then some (c.1 / p, (c.2 - r) / (p : ℤ))
    else none
  else
    some (c.1, (c.2 - r) * Nat.gcdA p c.1)

/-- Convert an optional row to a singleton or empty `Finset`. -/
def optionToFinset : Option (ℕ × ℤ) → Finset (ℕ × ℤ)
  | none => ∅
  | some c => {c}

/-- The pulled-back finite congruence system `pullback C p r` on `k : ℤ`. -/
def pullback (C : Finset (ℕ × ℤ)) (p : ℕ) (r : ℤ) : Finset (ℕ × ℤ) :=
  C.biUnion (fun c => optionToFinset (pullbackRow p r c))

theorem mem_pullback_iff {C : Finset (ℕ × ℤ)} {p : ℕ} {r : ℤ} {c' : ℕ × ℤ} :
    c' ∈ pullback C p r ↔ ∃ c ∈ C, pullbackRow p r c = some c' := by
  simp only [pullback, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hcC, hc'⟩
    cases hrow : pullbackRow p r c with
    | none => simp [optionToFinset, hrow] at hc'
    | some x =>
      simp only [optionToFinset, hrow, Finset.mem_singleton] at hc'
      subst hc'
      exact ⟨c, hcC, hrow⟩
  · rintro ⟨c, hcC, hrow⟩
    exact ⟨c, hcC, by simp [optionToFinset, hrow]⟩

/-! ## Section 2: Exact hit equivalence and cover preservation -/

private theorem pullbackRow_hits_iff_coprime {p m : ℕ} (hcop : Nat.Coprime p m)
    (a r k : ℤ) :
    hits (m, a) (r + (p : ℤ) * k) ↔ hits (m, (a - r) * Nat.gcdA p m) k := by
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m := by
    have h := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  unfold hits
  dsimp only
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q * Nat.gcdA p m + k * Nat.gcdB p m, ?_⟩
    have h1 : (r + (p : ℤ) * k - a) * Nat.gcdA p m = (m : ℤ) * q * Nat.gcdA p m :=
      congrArg (· * Nat.gcdA p m) hq
    have h2 : k - (a - r) * Nat.gcdA p m =
        (r + (p : ℤ) * k - a) * Nat.gcdA p m + (m : ℤ) * (k * Nat.gcdB p m) := by
      have hk : k = k * ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) := by
        rw [← hbez, mul_one]
      calc
        k - (a - r) * Nat.gcdA p m
            = k * ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) -
                (a - r) * Nat.gcdA p m := by rw [← hk]
        _ = (r + (p : ℤ) * k - a) * Nat.gcdA p m + (m : ℤ) * (k * Nat.gcdB p m) := by ring
    rw [h2, h1]
    ring
  · rintro ⟨q, hq⟩
    refine ⟨(p : ℤ) * q - (a - r) * Nat.gcdB p m, ?_⟩
    have h1 : (p : ℤ) * (k - (a - r) * Nat.gcdA p m) = (p : ℤ) * ((m : ℤ) * q) :=
      congrArg ((p : ℤ) * ·) hq
    have h2 : r + (p : ℤ) * k - a =
        (p : ℤ) * (k - (a - r) * Nat.gcdA p m) - (m : ℤ) * ((a - r) * Nat.gcdB p m) := by
      have har : a - r = (a - r) * ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) := by
        rw [← hbez, mul_one]
      calc
        r + (p : ℤ) * k - a = (p : ℤ) * k - (a - r) := by ring
        _ = (p : ℤ) * k - (a - r) * ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) := by
              rw [← har]
        _ = (p : ℤ) * (k - (a - r) * Nat.gcdA p m) - (m : ℤ) * ((a - r) * Nat.gcdB p m) := by
              ring
    rw [h2, h1]
    ring

private theorem pullbackRow_hits_iff_dvd {p m : ℕ} (hp : p ≠ 0) (hdvd : p ∣ m)
    {a r : ℤ} (hra : (p : ℤ) ∣ (r - a)) (k : ℤ) :
    hits (m, a) (r + (p : ℤ) * k) ↔ hits (m / p, (a - r) / (p : ℤ)) k := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hm : (m : ℤ) = (p : ℤ) * ((m / p : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have har : (p : ℤ) ∣ (a - r) := by
    rcases hra with ⟨t, ht⟩
    exact ⟨-t, by linarith⟩
  have hmul : a - r = (p : ℤ) * ((a - r) / (p : ℤ)) := (Int.mul_ediv_cancel' har).symm
  have hsub : r + (p : ℤ) * k - a = (p : ℤ) * (k - (a - r) / (p : ℤ)) := by
    calc
      r + (p : ℤ) * k - a = (p : ℤ) * k - (a - r) := by ring
      _ = (p : ℤ) * k - (p : ℤ) * ((a - r) / (p : ℤ)) := by rw [← hmul]
      _ = (p : ℤ) * (k - (a - r) / (p : ℤ)) := by ring
  unfold hits
  dsimp only
  rw [hm, hsub, mul_dvd_mul_iff_left hpz]

/-- **Exact hit equivalence**: `r + p * k` is hit by `C` iff `k` is hit by `pullback C p r`. -/
theorem pullback_hits_iff {C : Finset (ℕ × ℤ)} {p : ℕ} (hp : p.Prime) (r k : ℤ) :
    (∃ c ∈ C, hits c (r + (p : ℤ) * k)) ↔ (∃ c' ∈ pullback C p r, hits c' k) := by
  constructor
  · rintro ⟨⟨m, a⟩, hcC, hhit⟩
    by_cases hdvd : p ∣ m
    · have hra : (p : ℤ) ∣ (r - a) := by
        have hpm : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hdvd
        have h1 : (p : ℤ) ∣ (r + (p : ℤ) * k - a) := hpm.trans hhit
        rcases h1 with ⟨t, ht⟩
        exact ⟨t - k, by linarith⟩
      refine ⟨(m / p, (a - r) / (p : ℤ)), ?_, ?_⟩
      · exact mem_pullback_iff.mpr ⟨(m, a), hcC, by simp [pullbackRow, hdvd, hra]⟩
      · exact (pullbackRow_hits_iff_dvd hp.ne_zero hdvd hra k).mp hhit
    · have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hdvd
      refine ⟨(m, (a - r) * Nat.gcdA p m), ?_, ?_⟩
      · exact mem_pullback_iff.mpr ⟨(m, a), hcC, by simp [pullbackRow, hdvd]⟩
      · exact (pullbackRow_hits_iff_coprime hcop a r k).mp hhit
  · rintro ⟨c', hc', hhit'⟩
    rcases mem_pullback_iff.mp hc' with ⟨⟨m, a⟩, hcC, hrow⟩
    unfold pullbackRow at hrow
    dsimp only at hrow
    split_ifs at hrow with hdvd hra
    · injection hrow with hEq
      subst hEq
      exact ⟨(m, a), hcC, (pullbackRow_hits_iff_dvd hp.ne_zero hdvd hra k).mpr hhit'⟩
    · have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hdvd
      injection hrow with hEq
      subst hEq
      exact ⟨(m, a), hcC, (pullbackRow_hits_iff_coprime hcop a r k).mpr hhit'⟩

/-- **Cover preservation**: if `C` covers `ℤ` with all moduli `> 1` and `r` avoids every
bare-`p` class in `C`, then `pullback C p r` covers `ℤ` with all moduli `> 1`. -/
theorem pullback_covers {C : Finset (ℕ × ℤ)} {p : ℕ} (hp : p.Prime) (r : ℤ)
    (hcov : covers C)
    (hgt1 : ∀ c ∈ C, 1 < c.1)
    (hlive : ∀ c ∈ C, c.1 = p → ¬ ((p : ℤ) ∣ (r - c.2))) :
    covers (pullback C p r) ∧ ∀ c' ∈ pullback C p r, 1 < c'.1 := by
  refine ⟨?_, ?_⟩
  · intro k
    exact (pullback_hits_iff hp r k).mp (hcov (r + (p : ℤ) * k))
  · intro c' hc'
    rcases mem_pullback_iff.mp hc' with ⟨⟨m, a⟩, hcC, hrow⟩
    unfold pullbackRow at hrow
    dsimp only at hrow
    split_ifs at hrow with hdvd hra
    · injection hrow with hEq
      subst hEq
      dsimp only
      have hne : m ≠ p := fun heq => hlive (m, a) hcC heq hra
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
      have hpos : 0 < m / p :=
        Nat.div_pos (Nat.le_of_dvd (by have := hgt1 (m, a) hcC; omega) hdvd) hp.pos
      have hne1 : m / p ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hmul
        exact hne hmul.symm
      omega
    · injection hrow with hEq
      subst hEq
      exact hgt1 (m, a) hcC

/-! ## Section 3: Multiplicity merge bounds and coprimality preservation -/

/-- **Exact multiplicity for multiples of `p`**: for any `m : ℕ` with `p ∣ m`
(in particular `m = p`), `mult (pullback C p r) m = activeAt C (p * m) p r`. -/
theorem pullback_mult_dvd_eq {C : Finset (ℕ × ℤ)} {p m : ℕ} (hp : p.Prime)
    (hpm : p ∣ m) (r : ℤ) :
    mult (pullback C p r) m = activeAt C (p * m) p r := by
  unfold mult activeAt
  let S := C.filter (fun c => c.1 = p * m ∧ (p : ℤ) ∣ (r - c.2))
  have hImg : (pullback C p r).filter (fun c' => c'.1 = m) =
      S.image (fun c => (m, (c.2 - r) / (p : ℤ))) := by
    ext ⟨m', a'⟩
    simp only [Finset.mem_filter, mem_pullback_iff, Finset.mem_image, S]
    constructor
    · rintro ⟨⟨⟨m₀, a₀⟩, hcC, hrow⟩, rfl⟩
      unfold pullbackRow at hrow
      dsimp only at hrow
      split_ifs at hrow with hdvd hra
      · injection hrow with hEq
        have hm' : m₀ / p = m' := congrArg Prod.fst hEq
        have ha' : (a₀ - r) / (p : ℤ) = a' := congrArg Prod.snd hEq
        have hm0 : m₀ = p * m' := by
          rw [← hm', Nat.mul_div_cancel' hdvd]
        exact ⟨(m₀, a₀), ⟨hcC, hm0, hra⟩, Prod.ext rfl ha'⟩
      · injection hrow with hEq
        have hm0 : m₀ = m' := congrArg Prod.fst hEq
        exact absurd (hm0.symm ▸ hpm) hdvd
    · rintro ⟨⟨m₀, a₀⟩, ⟨hcC, hm0, hra⟩, hEq⟩
      dsimp only at hm0 hra hEq
      have hm' : m = m' := congrArg Prod.fst hEq
      have ha' : (a₀ - r) / (p : ℤ) = a' := congrArg Prod.snd hEq
      subst hm'
      refine ⟨⟨(m₀, a₀), hcC, ?_⟩, rfl⟩
      have hdvd : p ∣ m₀ := hm0 ▸ dvd_mul_right p m
      have hdiv : m₀ / p = m := by rw [hm0, Nat.mul_div_cancel_left m hp.pos]
      simp [pullbackRow, hdvd, hra, hdiv, ha']
  have hInj : Set.InjOn (fun c : ℕ × ℤ => (m, (c.2 - r) / (p : ℤ))) (S : Set (ℕ × ℤ)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    have h1 := (Finset.mem_filter.mp hc₁).2
    have h2 := (Finset.mem_filter.mp hc₂).2
    have hdiv : (c₁.2 - r) / (p : ℤ) = (c₂.2 - r) / (p : ℤ) := congrArg Prod.snd hEq
    have hd1 : (p : ℤ) ∣ (c₁.2 - r) := by
      rcases h1.2 with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
    have hd2 : (p : ℤ) ∣ (c₂.2 - r) := by
      rcases h2.2 with ⟨t, ht⟩; exact ⟨-t, by linarith⟩
    have ha : c₁.2 - r = c₂.2 - r := by
      rw [← Int.mul_ediv_cancel' hd1, ← Int.mul_ediv_cancel' hd2, hdiv]
    exact Prod.ext (h1.1.trans h2.1.symm) (by linarith)
  rw [hImg, Finset.card_image_of_injOn hInj]

/-- **Exact bare-`p` multiplicity (`b'_p = t_r`)**:
the number of induced bare-`p` rows in `pullback C p r` equals `activeAt C (p^2) p r`
(in particular, **zero** when `t_r = 0`). -/
theorem pullback_mult_prime_eq {C : Finset (ℕ × ℤ)} {p : ℕ} (hp : p.Prime) (r : ℤ) :
    mult (pullback C p r) p = activeAt C (p ^ 2) p r := by
  simpa [sq] using pullback_mult_dvd_eq hp (dvd_refl p) r

/-- **Multiplicity merge bound**: for every modulus `m : ℕ`,
`mult (pullback C p r) m ≤ mult C m + activeAt C (p * m) p r`. -/
theorem pullback_mult_le {C : Finset (ℕ × ℤ)} {p m : ℕ} (r : ℤ) :
    mult (pullback C p r) m ≤ mult C m + activeAt C (p * m) p r := by
  unfold mult activeAt
  let S1 := C.filter (fun c => c.1 = m)
  let S2 := C.filter (fun c => c.1 = p * m ∧ (p : ℤ) ∣ (r - c.2))
  have hSub : (pullback C p r).filter (fun c' => c'.1 = m) ⊆
      (S1 ∪ S2).biUnion (fun c => optionToFinset (pullbackRow p r c)) := by
    intro c' hc'
    rcases Finset.mem_filter.mp hc' with ⟨hcPull, hcm⟩
    rcases mem_pullback_iff.mp hcPull with ⟨c, hcC, hrow⟩
    refine Finset.mem_biUnion.mpr ⟨c, ?_, by simp [optionToFinset, hrow]⟩
    unfold pullbackRow at hrow
    split_ifs at hrow with hdvd hra
    · apply Finset.mem_union_right
      have hdiv : c.1 / p = m := by
        injection hrow with hEq
        exact (congrArg Prod.fst hEq).trans hcm
      have hcm' : c.1 = p * m := by
        rw [← hdiv, Nat.mul_div_cancel' hdvd]
      exact Finset.mem_filter.mpr ⟨hcC, hcm', hra⟩
    · apply Finset.mem_union_left
      have hcm' : c.1 = m := by
        injection hrow with hEq
        exact (congrArg Prod.fst hEq).trans hcm
      exact Finset.mem_filter.mpr ⟨hcC, hcm'⟩
  have hCard : ((pullback C p r).filter (fun c' => c'.1 = m)).card ≤
      ∑ c ∈ S1 ∪ S2, (optionToFinset (pullbackRow p r c)).card :=
    (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hEach : ∀ c ∈ S1 ∪ S2, (optionToFinset (pullbackRow p r c)).card ≤ 1 := by
    intro c _
    cases pullbackRow p r c with
    | none => simp [optionToFinset]
    | some _ => simp [optionToFinset]
  have hLeUnion : ((pullback C p r).filter (fun c' => c'.1 = m)).card ≤ (S1 ∪ S2).card :=
    hCard.trans ((Finset.sum_le_sum hEach).trans (by simp))
  exact hLeUnion.trans (Finset.card_union_le S1 S2)

/-- **Coprime-to-`N` preservation**: if every modulus in `C` is coprime to `N`,
then every modulus in `pullback C p r` is also coprime to `N`. -/
theorem pullback_coprime {C : Finset (ℕ × ℤ)} {p N : ℕ} (r : ℤ)
    (hcop : ∀ c ∈ C, Nat.Coprime c.1 N) :
    ∀ c' ∈ pullback C p r, Nat.Coprime c'.1 N := by
  intro c' hc'
  rcases mem_pullback_iff.mp hc' with ⟨⟨m, a⟩, hcC, hrow⟩
  have hm : Nat.Coprime m N := hcop (m, a) hcC
  unfold pullbackRow at hrow
  dsimp only at hrow
  split_ifs at hrow with hdvd hra
  · injection hrow with hEq
    subst hEq
    exact hm.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd)
  · injection hrow with hEq
    subst hEq
    exact hm

/-! ## Section 4: Overflow pigeonhole corollary -/

/-- **Overflow pigeonhole corollary**:
if `C` is a cap-`B` covering of `ℤ` coprime to `N` with all moduli `> 1`,
`r` is a live `p`-digit with `activeAt C (p^2) p r ≤ t_r`, and every covering coprime
to `N` with `b'_p ≤ t_r` must have some modulus `m > 1` of multiplicity `> B`,
then there exists `m > 1` with **`¬ (p ∣ m)`** and
`B + 1 ≤ mult C m + activeAt C (p * m) p r`. -/
theorem pullback_overflow_exists {C : Finset (ℕ × ℤ)} {p N B t_r : ℕ} (hp : p.Prime)
    (r : ℤ)
    (hcov : covers C)
    (hgt1 : ∀ c ∈ C, 1 < c.1)
    (hcop : ∀ c ∈ C, Nat.Coprime c.1 N)
    (hcap : ∀ m, mult C m ≤ B)
    (hlive : ∀ c ∈ C, c.1 = p → ¬ ((p : ℤ) ∣ (r - c.2)))
    (htr : activeAt C (p ^ 2) p r ≤ t_r)
    (hobs : ∀ C' : Finset (ℕ × ℤ),
      covers C' → (∀ c ∈ C', 1 < c.1) → (∀ c ∈ C', Nat.Coprime c.1 N) →
      mult C' p ≤ t_r → ∃ m, 1 < m ∧ B < mult C' m) :
    ∃ m, 1 < m ∧ ¬ (p ∣ m) ∧ B + 1 ≤ mult C m + activeAt C (p * m) p r := by
  obtain ⟨hcov', hgt1'⟩ := pullback_covers hp r hcov hgt1 hlive
  have hcop' := pullback_coprime (p := p) (N := N) r hcop
  have hbp' : mult (pullback C p r) p ≤ t_r := by
    rw [pullback_mult_prime_eq hp r]
    exact htr
  obtain ⟨m, hm1, hmB⟩ := hobs (pullback C p r) hcov' hgt1' hcop' hbp'
  have hndvd : ¬ (p ∣ m) := by
    intro hdvd
    rw [pullback_mult_dvd_eq hp hdvd r] at hmB
    have hle : activeAt C (p * m) p r ≤ mult C (p * m) := by
      unfold activeAt mult
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.1⟩
    have := hcap (p * m)
    omega
  have hmerge := pullback_mult_le (C := C) (p := p) (m := m) r
  exact ⟨m, hm1, hndvd, by omega⟩

#print axioms pullback_hits_iff
#print axioms pullback_covers
#print axioms pullback_mult_dvd_eq
#print axioms pullback_mult_prime_eq
#print axioms pullback_mult_le
#print axioms pullback_coprime
#print axioms pullback_overflow_exists

end AffinePullback
