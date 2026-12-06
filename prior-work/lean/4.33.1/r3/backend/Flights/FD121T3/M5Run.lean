module

public import Flights.FD121T3.M5Loop

/-!
# M5: soundness of the checker runs (internal helper lemmas)

If `runBlocks F1010 bs n st = some (n', st')` and the invariant holds at `n`, it holds at `n'`,
for any schedule that agrees with the block thresholds at the checked primes.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

/-- Upper limit of the primality test. -/
def Bnd : ℕ := 1011 * 1011

lemma isPrimeK_F (n : ℕ) (hn : n < Bnd) : isPrimeK F1010 n = true ↔ n.Prime :=
  isPrimeK_iff n hn

lemma succ_not_prime {n : ℕ} (ho : Odd n) (h5 : 5 ≤ n) : ¬ (n + 1).Prime := by
  intro hp
  have he : Even (n + 1) := ho.add_one
  have := (Nat.Prime.even_iff hp).1 he
  omega

lemma okPrime_of_primeE {n T c : ℕ} {st st' : St} (h : primeE n T c st = some st') :
    okPrime n T = true := by
  unfold primeE at h
  cases hok : okPrime n T
  · rw [hok] at h; simp at h
  · rfl

lemma okPrime_of_primeV {n T : ℕ} {L : V} {s s' : VS} (h : primeV n T L s = some s') :
    okPrime n T = true := by
  unfold primeV at h
  cases hok : okPrime n T
  · rw [hok] at h; simp at h
  · rfl

lemma runBlock_spec {b : Blk} {st st' : St} (h : runBlock F1010 b st = some st') :
    b.start % 2 = 1 ∧ b.stop % 2 = 1 ∧ b.start ≤ b.stop ∧ b.c ≤ Hnum := by
  unfold runBlock at h
  cases hc : (Nat.beq (b.start % 2) 1 && Nat.beq (b.stop % 2) 1 && Nat.ble b.start b.stop &&
      Nat.ble b.c Hnum)
  · rw [hc] at h; simp at h
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, ble_true h3, ble_true h4⟩

lemma runBlocks_le : ∀ (bs : List Blk) (n : ℕ) (st : St) (n' : ℕ) (st' : St),
    runBlocks F1010 bs n st = some (n', st') → n ≤ n' := by
  intro bs
  induction bs with
  | nil =>
    intro n st n' st' h
    have e : runBlocks F1010 [] n st = some (n, st) := rfl
    rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  | cons b bs ih =>
    intro n st n' st' h
    have e : runBlocks F1010 (b :: bs) n st =
        cond (Nat.beq b.start n)
          (Option.rec (motive := fun _ => Option (ℕ × St)) none
            (fun st'' => runBlocks F1010 bs b.stop st'') (runBlock F1010 b st)) none := rfl
    rw [e] at h
    cases hb : Nat.beq b.start n
    · rw [hb] at h; simp at h
    · rw [hb, cond_true] at h
      have hbn := Nat.eq_of_beq_eq_true hb
      cases hr : runBlock F1010 b st with
      | none => rw [hr] at h; simp at h
      | some st'' =>
        rw [hr] at h
        have := ih _ _ _ _ h
        have := (runBlock_spec hr).2.2.1
        omega

section

variable (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ)
include hδ

theorem runE_sound {T c : ℕ} (hc : 1 ≤ c) (hcH : c ≤ H) :
    ∀ (k n : ℕ) (st st' : St), Odd n → M3.firstBig fam ≤ n → n + 2 * k ≤ Bnd →
      (∀ p, n ≤ p → p < n + 2 * k → p.Prime → okPrime p T = true → SchedAt δ p T) →
      Inv fam δ H n st → runE F1010 T c k n st = some st' → Inv fam δ H (n + 2 * k) st' := by
  intro k
  induction k with
  | zero =>
    intro n st st' _ _ _ _ hI h
    have e : runE F1010 T c 0 n st = some st := rfl
    rw [e] at h
    simp only [Option.some.injEq] at h
    subst h
    simpa using hI
  | succ k ih =>
    intro n st st' ho hfb hb hsch hI h
    have h5 := firstBig_ge fam
    have e : runE F1010 T c (k + 1) n st =
        cond (isPrimeK F1010 n)
          (Option.rec (motive := fun _ => Option St) none (fun st'' => runE F1010 T c k (n + 2) st'')
            (primeE n T c st))
          (runE F1010 T c k (n + 2) st) := rfl
    rw [e] at h
    have hn1 := succ_not_prime ho (by omega)
    have ho2 : Odd (n + 2) := by
      obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩
    have hsch' : ∀ p, n + 2 ≤ p → p < n + 2 + 2 * k → p.Prime → okPrime p T = true →
        SchedAt δ p T := fun p h1 h2 => hsch p (by omega) (by omega)
    have harith : n + 2 + 2 * k = n + 2 * (k + 1) := by ring
    cases hp : isPrimeK F1010 n
    · rw [hp, cond_false] at h
      have hnp : ¬ n.Prime := fun hq => by
        rw [← isPrimeK_F n (by omega)] at hq; rw [hp] at hq; simp at hq
      have hI2 := nonprime_step fam δ H hn1 (by omega)
        (nonprime_step fam δ H hnp hfb hI)
      rw [← harith]
      exact ih (n + 2) st st' ho2 (by omega) (by omega) hsch' hI2 h
    · rw [hp, cond_true] at h
      have hnp : n.Prime := (isPrimeK_F n (by omega)).1 hp
      cases hq : primeE n T c st with
      | none => rw [hq] at h; simp at h
      | some st'' =>
        rw [hq] at h
        have hok := okPrime_of_primeE hq
        have d : PrimeData fam δ n T :=
          ⟨hnp, hfb, hok, hsch n le_rfl (by omega) hnp hok⟩
        have hI1 := exact_prime_step fam δ H hδ d hc hcH hI hq
        have hI2 := nonprime_step fam δ H hn1 (by omega) hI1
        rw [← harith]
        exact ih (n + 2) st'' st' ho2 (by omega) (by omega) hsch' hI2 h

theorem runV_sound (hH : 2 ≤ H) {s T : ℕ} {ν : Meas} (hs : M3.firstBig fam ≤ s) :
    ∀ (k n : ℕ) (vs vs' : VS), Odd n → s ≤ n → n + 2 * k ≤ Bnd →
      (∀ p, n ≤ p → p < n + 2 * k → p.Prime → okPrime p T = true → SchedAt δ p T) →
      VInv fam δ H s n ν vs → runV F1010 T (Lvec ν T) k n vs = some vs' →
        VInv fam δ H s (n + 2 * k) ν vs' := by
  intro k
  induction k with
  | zero =>
    intro n vs vs' _ _ _ _ hI h
    have e : runV F1010 T (Lvec ν T) 0 n vs = some vs := rfl
    rw [e] at h
    simp only [Option.some.injEq] at h
    subst h
    simpa using hI
  | succ k ih =>
    intro n vs vs' ho hsn hb hsch hI h
    have h5 := firstBig_ge fam
    have e : runV F1010 T (Lvec ν T) (k + 1) n vs =
        cond (isPrimeK F1010 n)
          (Option.rec (motive := fun _ => Option VS) none
            (fun s' => runV F1010 T (Lvec ν T) k (n + 2) s') (primeV n T (Lvec ν T) vs))
          (runV F1010 T (Lvec ν T) k (n + 2) vs) := rfl
    rw [e] at h
    have hn1 := succ_not_prime ho (by omega)
    have ho2 : Odd (n + 2) := by
      obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩
    have hsch' : ∀ p, n + 2 ≤ p → p < n + 2 + 2 * k → p.Prime → okPrime p T = true →
        SchedAt δ p T := fun p h1 h2 => hsch p (by omega) (by omega)
    have harith : n + 2 + 2 * k = n + 2 * (k + 1) := by ring
    cases hp : isPrimeK F1010 n
    · rw [hp, cond_false] at h
      have hnp : ¬ n.Prime := fun hq => by
        rw [← isPrimeK_F n (by omega)] at hq; rw [hp] at hq; simp at hq
      have hI2 := vector_nonprime_step fam δ H hs (by omega) hn1
        (vector_nonprime_step fam δ H hs hsn hnp hI)
      rw [← harith]
      exact ih (n + 2) vs vs' ho2 (by omega) (by omega) hsch' hI2 h
    · rw [hp, cond_true] at h
      have hnp : n.Prime := (isPrimeK_F n (by omega)).1 hp
      cases hq : primeV n T (Lvec ν T) vs with
      | none => rw [hq] at h; simp at h
      | some vs'' =>
        rw [hq] at h
        have hok := okPrime_of_primeV hq
        have d : PrimeData fam δ n T :=
          ⟨hnp, le_trans hs hsn, hok, hsch n le_rfl (by omega) hnp hok⟩
        have hI1 := vector_prime_step fam δ H hδ hH hs hsn d hI hq
        have hI2 := vector_nonprime_step fam δ H hs (by omega) hn1 hI1
        rw [← harith]
        exact ih (n + 2) vs'' vs' ho2 (by omega) (by omega) hsch' hI2 h

theorem runBlock_sound (hH : Hnum ≤ H) {b : Blk} {st st' : St}
    (hs : M3.firstBig fam ≤ b.start) (hb : b.stop ≤ Bnd)
    (hsch : ∀ p, b.start ≤ p → p < b.stop → p.Prime → okPrime p b.T = true → SchedAt δ p b.T)
    (hI : Inv fam δ H b.start st) (h : runBlock F1010 b st = some st') :
    Inv fam δ H b.stop st' := by
  obtain ⟨h1, h2, h3, h4⟩ := runBlock_spec h
  have ho : Odd b.start := Nat.odd_iff.2 h1
  have hstop : b.start + 2 * ((b.stop - b.start) / 2) = b.stop := by omega
  have hsch' : ∀ p, b.start ≤ p → p < b.start + 2 * ((b.stop - b.start) / 2) → p.Prime →
      okPrime p b.T = true → SchedAt δ p b.T := by
    rw [hstop]; exact hsch
  unfold runBlock at h
  have hc : (Nat.beq (b.start % 2) 1 && Nat.beq (b.stop % 2) 1 && Nat.ble b.start b.stop &&
      Nat.ble b.c Hnum) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [hc, cond_true] at h
  have hHn : 2 ≤ H := le_trans (by decide) hH
  cases hc0 : Nat.beq b.c 0
  · rw [hc0, cond_false] at h
    have hc1 : 1 ≤ b.c := by
      have := Nat.ne_of_beq_eq_false hc0; omega
    rw [← hstop]
    exact runE_sound fam δ H hδ hc1 (le_trans h4 hH) _ _ _ _ ho hs (by omega) hsch' hI h
  · rw [hc0, cond_true] at h
    cases hr : runV F1010 b.T (Lvec st.ν b.T) ((b.stop - b.start) / 2) b.start
        ⟨V.unit, st.M1, st.M3, st.acc⟩ with
    | none => rw [hr] at h; simp at h
    | some s =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      have hV := runV_sound fam δ H hδ hHn hs _ _ _ _ ho le_rfl (by omega) hsch'
        (vector_start fam δ H hI) hr
      rw [hstop] at hV
      exact vector_end fam δ H hδ hs (by omega) hV

theorem runBlocks_sound (hH : Hnum ≤ H) : ∀ (bs : List Blk) (n : ℕ) (st : St) (n' : ℕ) (st' : St),
    Odd n → M3.firstBig fam ≤ n → n' ≤ Bnd →
    (∀ p, n ≤ p → p < n' → p.Prime → okPrime p (Tof bs p) = true → SchedAt δ p (Tof bs p)) →
    Inv fam δ H n st → runBlocks F1010 bs n st = some (n', st') → Inv fam δ H n' st' := by
  intro bs
  induction bs with
  | nil =>
    intro n st n' st' _ _ _ _ hI h
    have e : runBlocks F1010 [] n st = some (n, st) := rfl
    rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hI
  | cons b bs ih =>
    intro n st n' st' ho hfb hb hsch hI h
    have e : runBlocks F1010 (b :: bs) n st =
        cond (Nat.beq b.start n)
          (Option.rec (motive := fun _ => Option (ℕ × St)) none
            (fun st'' => runBlocks F1010 bs b.stop st'') (runBlock F1010 b st)) none := rfl
    rw [e] at h
    cases hbs : Nat.beq b.start n
    · rw [hbs] at h; simp at h
    · rw [hbs, cond_true] at h
      have hbn := Nat.eq_of_beq_eq_true hbs
      cases hr : runBlock F1010 b st with
      | none => rw [hr] at h; simp at h
      | some st'' =>
        rw [hr] at h
        have hle := runBlocks_le bs _ _ _ _ h
        obtain ⟨h1, h2, h3, _⟩ := runBlock_spec hr
        subst hbn
        have hI' := runBlock_sound fam δ H hδ hH hfb (by omega)
          (fun p hp1 hp2 hp hok => by
            have := hsch p hp1 (by omega) hp
            simp only [Tof, hp1, hp2, and_self, if_true] at this
            exact this hok) hI hr
        refine ih b.stop st'' n' st' (Nat.odd_iff.2 h2) (by omega) hb (fun p hp1 hp2 hp hok => ?_)
          hI' h
        have := hsch p (by omega) hp2 hp
        have hnot : ¬ (b.start ≤ p ∧ p < b.stop) := fun hh => by omega
        simp only [Tof, hnot, if_false] at this
        exact this hok

end

end M5

end SchroederCovering
