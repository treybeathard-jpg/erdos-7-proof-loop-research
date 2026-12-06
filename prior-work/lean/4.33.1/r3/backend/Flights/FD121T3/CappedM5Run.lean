module
public import Flights.FD121T3.CappedM5Vector
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5
lemma okPrimeC_of_primeEC {n T : ℕ} {st st' : St} (h : primeEC n T st = some st') :
    okPrimeC n T = true := by
  unfold primeEC at h
  cases hok : okPrimeC n T
  · rw [hok] at h; simp at h
  · rfl

lemma okPrimeC_of_primeVC {n T : ℕ} {L : V} {s s' : VS} (h : primeVC n T L s = some s') :
    okPrimeC n T = true := by
  unfold primeVC at h
  cases hok : okPrimeC n T
  · rw [hok] at h; simp at h
  · rfl

lemma runBlockC_spec {b : Blk} {st st' : St} (h : runBlockC F1010 b st = some st') :
    b.start % 2 = 1 ∧ b.stop % 2 = 1 ∧ b.start ≤ b.stop ∧ b.c ≤ 1 := by
  unfold runBlockC at h
  cases hc : (Nat.beq (b.start % 2) 1 && Nat.beq (b.stop % 2) 1 && Nat.ble b.start b.stop &&
      Nat.ble b.c 1)
  · rw [hc] at h; simp at h
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, ble_true h3, ble_true h4⟩

lemma runBlocksC_le : ∀ (bs : List Blk) (n : ℕ) (st : St) (n' : ℕ) (st' : St),
    runBlocksC F1010 bs n st = some (n', st') → n ≤ n' := by
  intro bs
  induction bs with
  | nil =>
    intro n st n' st' h
    have e : runBlocksC F1010 [] n st = some (n, st) := rfl
    rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  | cons b bs ih =>
    intro n st n' st' h
    have e : runBlocksC F1010 (b :: bs) n st =
        cond (Nat.beq b.start n)
          (Option.rec (motive := fun _ => Option (ℕ × St)) none
            (fun st'' => runBlocksC F1010 bs b.stop st'') (runBlockC F1010 b st)) none := rfl
    rw [e] at h
    cases hb : Nat.beq b.start n
    · rw [hb] at h; simp at h
    · rw [hb, cond_true] at h
      have hbn := Nat.eq_of_beq_eq_true hb
      cases hr : runBlockC F1010 b st with
      | none => rw [hr] at h; simp at h
      | some st'' =>
        rw [hr] at h
        have := ih _ _ _ _ h
        have := (runBlockC_spec hr).2.2.1
        omega

section

variable (prof : ℕ → ℕ) (hh : CapOneFromFive prof) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ)
include hδ hh

theorem runEC_sound (hH1 : 1 ≤ H) {T : ℕ} :
    ∀ (k n : ℕ) (st st' : St), Odd n → 5 ≤ n → n + 2 * k ≤ Bnd →
      (∀ p, n ≤ p → p < n + 2 * k → p.Prime → okPrimeC p T = true → SchedAt δ p T) →
      InvC prof δ H n st → runEC F1010 T k n st = some st' → InvC prof δ H (n + 2 * k) st' := by
  intro k
  induction k with
  | zero =>
    intro n st st' _ _ _ _ hI h
    have e : runEC F1010 T 0 n st = some st := rfl
    rw [e] at h
    simp only [Option.some.injEq] at h
    subst h
    simpa using hI
  | succ k ih =>
    intro n st st' ho hfb hb hsch hI h
    have e : runEC F1010 T (k + 1) n st =
        cond (isPrimeK F1010 n)
          (Option.rec (motive := fun _ => Option St) none (fun st'' => runEC F1010 T k (n + 2) st'')
            (primeEC n T st))
          (runEC F1010 T k (n + 2) st) := rfl
    rw [e] at h
    have hn1 := succ_not_prime ho (by omega)
    have ho2 : Odd (n + 2) := by
      obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩
    have hsch' : ∀ p, n + 2 ≤ p → p < n + 2 + 2 * k → p.Prime → okPrimeC p T = true →
        SchedAt δ p T := fun p h1 h2 => hsch p (by omega) (by omega)
    have harith : n + 2 + 2 * k = n + 2 * (k + 1) := by ring
    cases hp : isPrimeK F1010 n
    · rw [hp, cond_false] at h
      have hnp : ¬ n.Prime := fun hq => by
        rw [← isPrimeK_F n (by omega)] at hq; rw [hp] at hq; simp at hq
      have hI2 := nonprime_step prof hh δ H hn1 (by omega)
        (nonprime_step prof hh δ H hnp hfb hI)
      rw [← harith]
      exact ih (n + 2) st st' ho2 (by omega) (by omega) hsch' hI2 h
    · rw [hp, cond_true] at h
      have hnp : n.Prime := (isPrimeK_F n (by omega)).1 hp
      cases hq : primeEC n T st with
      | none => rw [hq] at h; simp at h
      | some st'' =>
        rw [hq] at h
        have hok := okPrimeC_of_primeEC hq
        have d : PrimeData prof δ n T :=
          ⟨hh, hnp, hfb, hok, hsch n le_rfl (by omega) hnp hok⟩
        have hI1 := exact_prime_step prof δ H hδ d hH1 hI hq
        have hI2 := nonprime_step prof hh δ H hn1 (by omega) hI1
        rw [← harith]
        exact ih (n + 2) st'' st' ho2 (by omega) (by omega) hsch' hI2 h

theorem runVC_sound (hH : 1 ≤ H) {s T : ℕ} {ν : Meas} (hs : 5 ≤ s) :
    ∀ (k n : ℕ) (vs vs' : VS), Odd n → s ≤ n → n + 2 * k ≤ Bnd →
      (∀ p, n ≤ p → p < n + 2 * k → p.Prime → okPrimeC p T = true → SchedAt δ p T) →
      VInvC prof δ H s n ν vs → runVC F1010 T (Lvec ν T) k n vs = some vs' →
        VInvC prof δ H s (n + 2 * k) ν vs' := by
  intro k
  induction k with
  | zero =>
    intro n vs vs' _ _ _ _ hI h
    have e : runVC F1010 T (Lvec ν T) 0 n vs = some vs := rfl
    rw [e] at h
    simp only [Option.some.injEq] at h
    subst h
    simpa using hI
  | succ k ih =>
    intro n vs vs' ho hsn hb hsch hI h
    have e : runVC F1010 T (Lvec ν T) (k + 1) n vs =
        cond (isPrimeK F1010 n)
          (Option.rec (motive := fun _ => Option VS) none
            (fun s' => runVC F1010 T (Lvec ν T) k (n + 2) s') (primeVC n T (Lvec ν T) vs))
          (runVC F1010 T (Lvec ν T) k (n + 2) vs) := rfl
    rw [e] at h
    have hn1 := succ_not_prime ho (by omega)
    have ho2 : Odd (n + 2) := by
      obtain ⟨j, hj⟩ := ho; exact ⟨j + 1, by omega⟩
    have hsch' : ∀ p, n + 2 ≤ p → p < n + 2 + 2 * k → p.Prime → okPrimeC p T = true →
        SchedAt δ p T := fun p h1 h2 => hsch p (by omega) (by omega)
    have harith : n + 2 + 2 * k = n + 2 * (k + 1) := by ring
    cases hp : isPrimeK F1010 n
    · rw [hp, cond_false] at h
      have hnp : ¬ n.Prime := fun hq => by
        rw [← isPrimeK_F n (by omega)] at hq; rw [hp] at hq; simp at hq
      have hI2 := vector_nonprime_step prof hh δ H hs (by omega) hn1
        (vector_nonprime_step prof hh δ H hs hsn hnp hI)
      rw [← harith]
      exact ih (n + 2) vs vs' ho2 (by omega) (by omega) hsch' hI2 h
    · rw [hp, cond_true] at h
      have hnp : n.Prime := (isPrimeK_F n (by omega)).1 hp
      cases hq : primeVC n T (Lvec ν T) vs with
      | none => rw [hq] at h; simp at h
      | some vs'' =>
        rw [hq] at h
        have hok := okPrimeC_of_primeVC hq
        have d : PrimeData prof δ n T :=
          ⟨hh, hnp, le_trans hs hsn, hok, hsch n le_rfl (by omega) hnp hok⟩
        have hI1 := vector_prime_step prof δ H hδ hH hs hsn d hI hq
        have hI2 := vector_nonprime_step prof hh δ H hs (by omega) hn1 hI1
        rw [← harith]
        exact ih (n + 2) vs'' vs' ho2 (by omega) (by omega) hsch' hI2 h

theorem runBlockC_sound (hH : Hnum ≤ H) {b : Blk} {st st' : St}
    (hs : 5 ≤ b.start) (hb : b.stop ≤ Bnd)
    (hsch : ∀ p, b.start ≤ p → p < b.stop → p.Prime → okPrimeC p b.T = true → SchedAt δ p b.T)
    (hI : InvC prof δ H b.start st) (h : runBlockC F1010 b st = some st') :
    InvC prof δ H b.stop st' := by
  obtain ⟨h1, h2, h3, h4⟩ := runBlockC_spec h
  have ho : Odd b.start := Nat.odd_iff.2 h1
  have hstop : b.start + 2 * ((b.stop - b.start) / 2) = b.stop := by omega
  have hsch' : ∀ p, b.start ≤ p → p < b.start + 2 * ((b.stop - b.start) / 2) → p.Prime →
      okPrimeC p b.T = true → SchedAt δ p b.T := by
    rw [hstop]; exact hsch
  unfold runBlockC at h
  have hc : (Nat.beq (b.start % 2) 1 && Nat.beq (b.stop % 2) 1 && Nat.ble b.start b.stop &&
      Nat.ble b.c 1) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [hc, cond_true] at h
  have hHn : 1 ≤ H := le_trans (by decide) hH
  cases hc0 : Nat.beq b.c 0
  · rw [hc0, cond_false] at h
    have hc1 : 1 ≤ b.c := by
      have := Nat.ne_of_beq_eq_false hc0; omega
    rw [← hstop]
    exact runEC_sound prof hh δ H hδ (le_trans (by decide : 1 ≤ Hnum) hH) _ _ _ _ ho hs (by omega) hsch' hI h
  · rw [hc0, cond_true] at h
    cases hr : runVC F1010 b.T (Lvec st.ν b.T) ((b.stop - b.start) / 2) b.start
        ⟨V.unit, st.M1, st.M3, st.acc⟩ with
    | none => rw [hr] at h; simp at h
    | some s =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      have hV := runVC_sound prof hh δ H hδ hHn hs _ _ _ _ ho le_rfl (by omega) hsch'
        (vector_start prof δ H hI) hr
      rw [hstop] at hV
      exact vector_end prof hh δ H hδ hs (by omega) hV

theorem runBlocksC_sound (hH : Hnum ≤ H) : ∀ (bs : List Blk) (n : ℕ) (st : St) (n' : ℕ) (st' : St),
    Odd n → 5 ≤ n → n' ≤ Bnd →
    (∀ p, n ≤ p → p < n' → p.Prime → okPrimeC p (Tof bs p) = true → SchedAt δ p (Tof bs p)) →
    InvC prof δ H n st → runBlocksC F1010 bs n st = some (n', st') → InvC prof δ H n' st' := by
  intro bs
  induction bs with
  | nil =>
    intro n st n' st' _ _ _ _ hI h
    have e : runBlocksC F1010 [] n st = some (n, st) := rfl
    rw [e] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hI
  | cons b bs ih =>
    intro n st n' st' ho hfb hb hsch hI h
    have e : runBlocksC F1010 (b :: bs) n st =
        cond (Nat.beq b.start n)
          (Option.rec (motive := fun _ => Option (ℕ × St)) none
            (fun st'' => runBlocksC F1010 bs b.stop st'') (runBlockC F1010 b st)) none := rfl
    rw [e] at h
    cases hbs : Nat.beq b.start n
    · rw [hbs] at h; simp at h
    · rw [hbs, cond_true] at h
      have hbn := Nat.eq_of_beq_eq_true hbs
      cases hr : runBlockC F1010 b st with
      | none => rw [hr] at h; simp at h
      | some st'' =>
        rw [hr] at h
        have hle := runBlocksC_le bs _ _ _ _ h
        obtain ⟨h1, h2, h3, _⟩ := runBlockC_spec hr
        subst hbn
        have hI' := runBlockC_sound prof hh δ H hδ hH hfb (by omega)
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

end SchroederCovering.Capped.M5C
