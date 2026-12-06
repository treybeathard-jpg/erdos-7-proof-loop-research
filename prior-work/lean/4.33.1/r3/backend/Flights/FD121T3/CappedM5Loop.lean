module
public import Flights.FD121T3.CappedM5Inv
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5
lemma stage_succ_prime (prof : ℕ → ℕ) (hh : CapOneFromFive prof) {n : ℕ} (hn : n.Prime) (hfb : 5 ≤ n)
    (b : ℕ → ℝ) :
    ∑ q ∈ capStagePrimes prof (n + 1 - 1), b q = ∑ q ∈ capStagePrimes prof (n - 1), b q + b n := by
  have e : capStagePrimes prof (n + 1 - 1) = insert n (capStagePrimes prof (n - 1)) := by
    ext q
    simp only [capStagePrimes, mem_insert, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hq : q = n
      · exact Or.inl hq
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, hn, by omega, by rw [hh q hfb]⟩
      · exact ⟨by omega, h2⟩
  have hnot : n ∉ capStagePrimes prof (n - 1) := by
    simp only [capStagePrimes, mem_filter, mem_range]; omega
  rw [e, sum_insert hnot, add_comm]

lemma stage_succ_nonprime (prof : ℕ → ℕ) {n : ℕ} (hn : ¬ n.Prime) (h1 : 1 ≤ n) :
    capStagePrimes prof (n + 1 - 1) = capStagePrimes prof (n - 1) := by
  ext q
  simp only [capStagePrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show q < n + 1 by omega) with h | h
    · omega
    · subst h; exact absurd h2.1 hn
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩


lemma mean_factor (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hH : 1 ≤ H)
    {n T : ℕ} (d : PrimeData prof δ n T) (M : ℕ) :
    (M : ℝ) / S * ∑ a ∈ range (H + 1), mu prof δ H n a *
      (1 + ((min a 1 : ℕ) : ℝ)) ^ 1 ≤ (m1StepC M (n - 1 - T) : ℝ) / S := by
  have hS := S_pos
  have hn : (n : ℝ) ≠ 0 := by have := d.n5; exact_mod_cast (by omega : n ≠ 0)
  have hd : ((n - 1 - T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.Cd_pos.ne'
  simp only [pow_one, mu]
  rw [capOne_mean d.C1 d.Cn (by have := d.n5; omega) hH, d.cap]
  have he : (1 + ((n : ℝ) / (n - 1 - T : ℕ)) / n) =
      1 + (1 : ℝ) / (n - 1 - T : ℕ) := by field_simp
  rw [he]
  have hr := moment_round M (n - 1 - T) 1 d.Cd_pos
  exact (by
    convert div_le_div_of_nonneg_right hr hS.le using 1 <;>
      first | rfl | (simp only [m1StepC, m3StepC, Nat.cast_one, Nat.cast_ofNat] <;> ring))

lemma cube_factor (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hH : 1 ≤ H)
    {n T : ℕ} (d : PrimeData prof δ n T) (M : ℕ) :
    (M : ℝ) / S * ∑ a ∈ range (H + 1), mu prof δ H n a *
      (1 + ((min a 1 : ℕ) : ℝ)) ^ 3 ≤ (m3StepC M (n - 1 - T) : ℝ) / S := by
  have hS := S_pos
  have hn : (n : ℝ) ≠ 0 := by have := d.n5; exact_mod_cast (by omega : n ≠ 0)
  have hd : ((n - 1 - T : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.Cd_pos.ne'
  simp only [mu]
  rw [capOne_cube d.C1 d.Cn (by have := d.n5; omega) hH, d.cap]
  have he : (1 + 7 * ((n : ℝ) / (n - 1 - T : ℕ)) / n) =
      1 + (7 : ℝ) / (n - 1 - T : ℕ) := by field_simp
  rw [he]
  have hr := moment_round M (n - 1 - T) 7 d.Cd_pos
  exact (by
    convert div_le_div_of_nonneg_right hr hS.le using 1 <;>
      first | rfl | (simp only [m1StepC, m3StepC, Nat.cast_one, Nat.cast_ofNat] <;> ring))
lemma moments_and_acc (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) (hH : 1 ≤ H) {n T : ℕ}
    (d : PrimeData prof δ n T) {M1 M3 acc low ch : ℕ}
    (h1 : capHeightExpect prof δ H n (fun K => (capCount prof n K : ℝ) ^ 1) ≤ M1 / S)
    (h3 : capHeightExpect prof δ H n (fun K => (capCount prof n K : ℝ) ^ 3) ≤ M3 / S)
    (hacc : ∑ q ∈ capStagePrimes prof (n - 1), capStageBound prof δ H q ≤ acc / S)
    (hlow : capHeightExpect prof δ H n (fun K => fT T (capCount prof n K)) ≤ low / (S * S))
    (hch : chargeOf M1 low T (n - 1 - T) = some ch) :
    capHeightExpect prof δ H (n + 1) (fun K => (capCount prof (n + 1) K : ℝ) ^ 1) ≤
        (m1StepC M1 (n - 1 - T) : ℝ) / S ∧
    capHeightExpect prof δ H (n + 1) (fun K => (capCount prof (n + 1) K : ℝ) ^ 3) ≤
        (m3StepC M3 (n - 1 - T) : ℝ) / S ∧
    ∑ q ∈ capStagePrimes prof (n + 1 - 1), capStageBound prof δ H q ≤ ((acc + ch : ℕ) : ℝ) / S := by
  have hS := S_pos
  have hM1 : 0 ≤ (M1 : ℝ) / S := by positivity
  have hM3 : 0 ≤ (M3 : ℝ) / S := by positivity
  refine ⟨(moment_step prof δ H hδ d 1 _ h1).trans (mean_factor prof δ H hH d M1),
    (moment_step prof δ H hδ d 3 _ h3).trans (cube_factor prof δ H hH d M3), ?_⟩
  rw [stage_succ_prime prof d.capOne d.prime d.ge]
  have hb := charge_bound prof δ H hδ d (M1 := M1) (by simpa using h1) hlow hch
  push_cast
  rw [add_div]
  exact add_le_add hacc hb

/-! ## Exact-mode steps -/

lemma exact_prime_step (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T : ℕ}
    (d : PrimeData prof δ n T) (hH : 1 ≤ H) {st st' : St}
    (hI : InvC prof δ H n st) (h : primeEC n T st = some st') : InvC prof δ H (n + 1) st' := by
  unfold primeEC at h
  rw [d.ok, cond_true] at h
  cases hch : chargeOf st.M1 (S * Lval st.ν T 1) T (n - 1 - T) with
  | none => rw [hch] at h; simp at h
  | some ch =>
    rw [hch] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hA, h1, h3, hacc⟩ := hI
    have hS := S_pos
    have hlow : capHeightExpect prof δ H n (fun K => fT T (capCount prof n K)) ≤
        ((S * Lval st.ν T 1 : ℕ) : ℝ) / (S * S) := by
      refine (hA _ (fT_dec d.hTN)).trans (le_of_eq ?_)
      rw [Nat.cast_mul, Lval_eq]
      field_simp
      unfold fT
      simp
    obtain ⟨m1, m3, ac⟩ := moments_and_acc prof δ H hδ hH d h1 h3 hacc hlow hch
    refine ⟨?_, m1, m3, ac⟩
    intro f hf
    rw [step_decomp prof δ H d.capOne d.prime d.ge f]
    set G : ℕ → ℝ := fun a => ev (fun k => f ((1 + a) * k)) st.ν with hG
    have hGa : AntiNN G := antiNN_ev1 hf.antiNN st.ν
    have hterm : ∀ a : Fin (H + 1), mu prof δ H n a * capHeightExpect prof δ H n
        (fun K => f (capCount prof n K * (1 + min (a : ℕ) 1))) ≤ mu prof δ H n a * (G (min a 1) / S) := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (mu_nonneg prof δ H hδ (by have := d.n5; omega) a)
      have := hA _ (dec_mul hf (M := 1 + min (a : ℕ) 1) (by omega))
      rw [show (fun K => f (capCount prof n K * (1 + min (a : ℕ) 1))) =
          (fun K => f ((1 + min (a : ℕ) 1) * capCount prof n K)) from
        funext fun K => by rw [mul_comm]]
      exact this
    refine (sum_le_sum fun a _ => hterm a).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun a => mu prof δ H n a * (G (min a 1) / S)) (H + 1)]
    have hh := capOne_heights_ev (H := H) d.Cd_pos d.Cd_le d.hCp (by have := d.n5; omega) hH hGa
    rw [← d.cap] at hh
    have he := expand_ev hf st.ν (heights n n (n - 1 - T) 1)
    have e : ∑ a ∈ range (H + 1), mu prof δ H n a * (G (min a 1) / S) =
        (S * ∑ a ∈ range (H + 1), truncHeightMass (capConstC prof δ n) n H a * G (min a 1)) / (S * S) := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hS]
    have := hh.trans he
    nlinarith

lemma nonprime_step (prof : ℕ → ℕ) (hh : CapOneFromFive prof) (δ : ℕ → ℝ) (H : ℕ) {n : ℕ} (hn : ¬ n.Prime)
    (hfb : 5 ≤ n) {st : St} (hI : InvC prof δ H n st) : InvC prof δ H (n + 1) st := by
  obtain ⟨hA, h1, h3, hacc⟩ := hI
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [nonprime_decomp prof δ H hh hn hfb f]; exact hA f hf
  · rw [nonprime_decomp prof δ H hh hn hfb (fun k => (k : ℝ) ^ 1)]; exact h1
  · rw [nonprime_decomp prof δ H hh hn hfb (fun k => (k : ℝ) ^ 3)]; exact h3
  · rw [stage_succ_nonprime prof hn (by omega)]; exact hacc

end SchroederCovering.Capped.M5C
