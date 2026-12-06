module
public import Flights.FD121T3.CappedM5Atoms
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5
section
variable (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ)
def VInvC (s m : ℕ) (ν : Meas) (vs : VS) : Prop :=
  (∀ f, Dec f → capHeightExpect prof δ H s (fun K => f (capCount prof s K)) ≤ ev f ν / S) ∧
  (∀ φ, AntiNN φ → Ex.pexp H (mu prof δ H) (Jset s m) (fun K => φ (MJ (Jset s m) K)) ≤
    evV vs.v φ / S) ∧
  capHeightExpect prof δ H m (fun K => (capCount prof m K : ℝ) ^ 1) ≤ vs.M1 / S ∧
  capHeightExpect prof δ H m (fun K => (capCount prof m K : ℝ) ^ 3) ≤ vs.M3 / S ∧
  ∑ q ∈ capStagePrimes prof (m - 1), capStageBound prof δ H q ≤ vs.acc / S

end
lemma vec_dec_bound (prof : ℕ → ℕ) (hh : CapOneFromFive prof) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {s m : ℕ}
    (hs : 5 ≤ s) (hsm : s ≤ m) {ν : Meas} {vs : VS} (hV : VInvC prof δ H s m ν vs)
    {f : ℕ → ℝ} (hf : Dec f) :
    capHeightExpect prof δ H m (fun K => f (capCount prof m K)) ≤
      evV vs.v (fun M => ev (fun k => f (M * k)) ν) / (S * S) := by
  obtain ⟨hA, hW, -⟩ := hV
  have hS := S_pos
  rw [block_decomp prof δ H hh hs hsm f]
  have hin : ∀ K1 : ℕ → ℕ, capHeightExpect prof δ H s
      (fun K2 => f (capCount prof s K2 * MJ (Jset s m) K1)) ≤
      (fun M => ev (fun k => f (M * k)) ν / S) (MJ (Jset s m) K1) := by
    intro K1
    have := hA _ (dec_mul hf (MJ_pos (Jset s m) K1))
    rw [show (fun K2 => f (capCount prof s K2 * MJ (Jset s m) K1)) =
        (fun K2 => f (MJ (Jset s m) K1 * capCount prof s K2)) from
      funext fun K => by rw [mul_comm]]
    exact this
  refine (Ex.pexp_mono _ _ _ (mu_nonneg_J prof δ H hδ (by omega)) hin).trans ?_
  have hφ : AntiNN (fun M => ev (fun k => f (M * k)) ν / S) := by
    have := antiNN_ev hf.antiNN ν
    exact ⟨fun a b hab => div_le_div_of_nonneg_right (this.1 hab) hS.le,
      fun M => div_nonneg (this.2 M) hS.le⟩
  refine (hW _ hφ).trans (le_of_eq ?_)
  have : evV vs.v (fun M => ev (fun k => f (M * k)) ν / S) =
      evV vs.v (fun M => ev (fun k => f (M * k)) ν) / S := by
    unfold evV; ring
  rw [this]; field_simp

lemma vector_prime_step (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) (hH : 1 ≤ H)
    {s n T : ℕ} (hs : 5 ≤ s) (hsn : s ≤ n) (d : PrimeData prof δ n T)
    {ν : Meas} {vs vs' : VS} (hV : VInvC prof δ H s n ν vs)
    (h : primeVC n T (Lvec ν T) vs = some vs') : VInvC prof δ H s (n + 1) ν vs' := by
  unfold primeVC at h
  rw [d.ok, cond_true] at h
  cases hch : chargeOf vs.M1 (V.dot vs.v (Lvec ν T)) T (n - 1 - T) with
  | none => rw [hch] at h; simp at h
  | some ch =>
    rw [hch] at h
    simp only [Option.some.injEq] at h
    subst h
    have hS := S_pos
    have hlow : capHeightExpect prof δ H n (fun K => fT T (capCount prof n K)) ≤
        (V.dot vs.v (Lvec ν T) : ℝ) / (S * S) := by
      refine (vec_dec_bound prof d.capOne δ H hδ hs hsn hV (fT_dec d.hTN)).trans (le_of_eq ?_)
      rw [dot_Lvec]
      congr 2
      funext M
      rw [Lval_eq]
      rfl
    obtain ⟨hA, hW, h1, h3, hacc⟩ := hV
    obtain ⟨m1, m3, ac⟩ := moments_and_acc prof δ H hδ hH d h1 h3 hacc hlow hch
    refine ⟨hA, ?_, m1, m3, ac⟩
    intro φ hφ
    rw [Jset_succ_prime hsn d.prime, pexp_MJ_insert H _ (not_mem_Jset_self s n)]
    set G : ℕ → ℝ := fun a => evV vs.v (fun M => φ (M * (1 + a))) with hG
    have hGa : AntiNN G := antiNN_evV hφ vs.v
    have hterm : ∀ a : Fin (H + 1), mu prof δ H n a * Ex.pexp H (mu prof δ H) (Jset s n)
        (fun K => φ (MJ (Jset s n) K * (1 + min (a : ℕ) 1))) ≤ mu prof δ H n a * (G (min a 1) / S) := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (mu_nonneg prof δ H hδ (by have := d.n5; omega) a)
      exact hW _ (antiNN_mul hφ (1 + min (a : ℕ) 1))
    refine (sum_le_sum fun a _ => hterm a).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun a => mu prof δ H n a * (G (min a 1) / S)) (H + 1)]
    have hh := vector_atoms d hH hGa
    have hstep := V_step_ev hφ (cdiv (S * (n - 2 - T)) (n - 1 - T))
      (cdiv S (n - 1 - T)) 0 vs.v
    have g0 : G 0 = evV vs.v φ := by simp [hG]
    have g1 : G 1 = evV vs.v (fun M => φ (2 * M)) := by
      simp only [hG]; congr 1; funext M; rw [mul_comm]
    rw [g0, g1] at hh
    simp only [Nat.cast_zero, zero_mul, add_zero] at hstep
    have e : ∑ a ∈ range (H + 1), mu prof δ H n a * (G (min a 1) / S) =
        (S * ∑ a ∈ range (H + 1), truncHeightMass (capConstC prof δ n) n H a * G (min a 1)) / (S * S) := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hS]
    simp only at hstep ⊢
    nlinarith

lemma vector_nonprime_step (prof : ℕ → ℕ) (hh : CapOneFromFive prof) (δ : ℕ → ℝ) (H : ℕ) {s n : ℕ}
    (hs : 5 ≤ s) (hsn : s ≤ n) (hn : ¬ n.Prime) {ν : Meas} {vs : VS}
    (hV : VInvC prof δ H s n ν vs) : VInvC prof δ H s (n + 1) ν vs := by
  obtain ⟨hA, hW, h1, h3, hacc⟩ := hV
  have hfb : 5 ≤ n := le_trans hs hsn
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · rw [Jset_succ_nonprime hn]; exact hW
  · rw [nonprime_decomp prof δ H hh hn hfb (fun k => (k : ℝ) ^ 1)]; exact h1
  · rw [nonprime_decomp prof δ H hh hn hfb (fun k => (k : ℝ) ^ 3)]; exact h3
  · rw [stage_succ_nonprime prof hn (by omega)]; exact hacc

lemma vector_start (prof : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) {s : ℕ} {st : St}
    (hI : InvC prof δ H s st) : VInvC prof δ H s s st.ν ⟨V.unit, st.M1, st.M3, st.acc⟩ := by
  obtain ⟨hA, h1, h3, hacc⟩ := hI
  refine ⟨hA, fun φ _ => ?_, h1, h3, hacc⟩
  rw [Jset_self, Ex.pexp_empty, MJ_empty, evV_unit]
  have hS := S_pos
  rw [mul_div_cancel_left₀ _ hS.ne']

lemma vector_end (prof : ℕ → ℕ) (hh : CapOneFromFive prof) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {s m : ℕ}
    (hs : 5 ≤ s) (hsm : s ≤ m) {ν : Meas} {vs : VS}
    (hV : VInvC prof δ H s m ν vs) : InvC prof δ H m ⟨materializeV ν vs.v, vs.M1, vs.M3, vs.acc⟩ := by
  refine ⟨fun f hf => ?_, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2⟩
  refine (vec_dec_bound prof hh δ H hδ hs hsm hV hf).trans ?_
  have := materializeV_ev hf ν vs.v
  have hS := S_pos
  rw [div_le_div_iff₀ (by positivity) hS]
  simp only
  nlinarith

end SchroederCovering.Capped.M5C
