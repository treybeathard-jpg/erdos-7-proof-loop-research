module

public import Flights.FD121T3.M5Inv

/-!
# M5: preservation of the invariant by the checker loops (internal helper lemmas)
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

section

variable (fam : Family) (δ : ℕ → ℝ) (H : ℕ)

/-- Invariant at a block boundary `n`. -/
def Inv (n : ℕ) (st : St) : Prop :=
  (∀ f, Dec f → heightExpect fam δ H n (fun K => f (cofactorCount fam n K)) ≤ ev f st.ν / S) ∧
  heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) ^ 1) ≤ st.M1 / S ∧
  heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) ^ 3) ≤ st.M3 / S ∧
  ∑ q ∈ stagePrimes fam (n - 1), stageBound fam δ H q ≤ st.acc / S

/-- Invariant inside a vector block started at `s`, at the current point `m`. -/
def VInv (s m : ℕ) (ν : Meas) (vs : VS) : Prop :=
  (∀ f, Dec f → heightExpect fam δ H s (fun K => f (cofactorCount fam s K)) ≤ ev f ν / S) ∧
  (∀ φ, AntiNN φ → Ex.pexp H (mu fam δ H) (Jset s m) (fun K => φ (MJ (Jset s m) K)) ≤
    evV vs.v φ / S) ∧
  heightExpect fam δ H m (fun K => (cofactorCount fam m K : ℝ) ^ 1) ≤ vs.M1 / S ∧
  heightExpect fam δ H m (fun K => (cofactorCount fam m K : ℝ) ^ 3) ≤ vs.M3 / S ∧
  ∑ q ∈ stagePrimes fam (m - 1), stageBound fam δ H q ≤ vs.acc / S

end

/-! ## Stage sets -/

lemma stage_succ_prime (fam : Family) {n : ℕ} (hn : n.Prime) (hfb : M3.firstBig fam ≤ n)
    (b : ℕ → ℝ) :
    ∑ q ∈ stagePrimes fam (n + 1 - 1), b q = ∑ q ∈ stagePrimes fam (n - 1), b q + b n := by
  have h5 := firstBig_ge fam
  have h7 : fam = .T2 → 7 ≤ n := fun h => by rw [firstBig_T2 h] at hfb; exact hfb
  have e : stagePrimes fam (n + 1 - 1) = insert n (stagePrimes fam (n - 1)) := by
    ext q
    simp only [stagePrimes, mem_insert, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hq : q = n
      · exact Or.inl hq
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, hn, by omega, fun hf => by have := h7 hf; omega⟩
      · exact ⟨by omega, h2⟩
  have hnot : n ∉ stagePrimes fam (n - 1) := by
    simp only [stagePrimes, mem_filter, mem_range]; omega
  rw [e, sum_insert hnot, add_comm]

lemma stage_succ_nonprime (fam : Family) {n : ℕ} (hn : ¬ n.Prime) (h1 : 1 ≤ n) :
    stagePrimes fam (n + 1 - 1) = stagePrimes fam (n - 1) := by
  ext q
  simp only [stagePrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show q < n + 1 by omega) with h | h
    · omega
    · subst h; exact absurd h2.1 hn
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-! ## Test functions -/

lemma dec_mul {f : ℕ → ℝ} (hf : Dec f) {M : ℕ} (hM : 1 ≤ M) : Dec (fun k => f (M * k)) := by
  refine ⟨fun a b hab => hf.1 (Nat.mul_le_mul_left M hab), fun k => hf.2.1 _, fun k hk => ?_⟩
  exact hf.2.2 _ (lt_of_lt_of_le hk (Nat.le_mul_of_pos_left k hM))

lemma antiNN_mul {φ : ℕ → ℝ} (hφ : AntiNN φ) (c : ℕ) : AntiNN (fun M => φ (M * c)) :=
  ⟨fun a b hab => hφ.1 (Nat.mul_le_mul_right c hab), fun _ => hφ.2 _⟩

lemma antiNN_ev {f : ℕ → ℝ} (hf : AntiNN f) (ν : Meas) :
    AntiNN (fun M => ev (fun k => f (M * k)) ν) :=
  ⟨fun a b hab => ev_mono (fun k => hf.1 (Nat.mul_le_mul_right k hab)) ν,
    fun _ => ev_nonneg (fun k => hf.2 _) ν⟩

lemma antiNN_ev1 {f : ℕ → ℝ} (hf : AntiNN f) (ν : Meas) :
    AntiNN (fun a => ev (fun k => f ((1 + a) * k)) ν) :=
  ⟨fun a b hab => ev_mono (fun k => hf.1 (Nat.mul_le_mul_right k (by omega))) ν,
    fun _ => ev_nonneg (fun k => hf.2 _) ν⟩

lemma antiNN_evV {φ : ℕ → ℝ} (hφ : AntiNN φ) (v : V) :
    AntiNN (fun a => evV v (fun M => φ (M * (1 + a)))) :=
  ⟨fun a b hab => evV_mono v (fun M => hφ.1 (Nat.mul_le_mul_left M (by omega))),
    fun _ => evV_nonneg v (fun M => hφ.2 _)⟩

/-! ## Mean and cube factors -/

lemma mean_factor (fam : Family) (δ : ℕ → ℝ) (H : ℕ) {n T : ℕ} (d : PrimeData fam δ n T)
    (M1 : ℕ) (hM : 0 ≤ (M1 : ℝ) / S) :
    (M1 : ℝ) / S * ∑ a ∈ range (H + 1), mu fam δ H n a * (1 + (a : ℝ)) ^ 1 ≤
      (m1Step M1 n (n - 1) (n - 2 - T) : ℝ) / S := by
  simp only [pow_one]
  have hm := mean_le d.C1 d.Cn (by have := d.n5; omega) H
  have hstep := m1Step_ge M1 n (n - 1) (n - 2 - T) d.Cd_pos (by have := d.n5; omega)
  rw [← d.cap] at hstep
  have hS := S_pos
  calc (M1 : ℝ) / S * ∑ a ∈ range (H + 1), mu fam δ H n a * (1 + (a : ℝ))
      ≤ (M1 : ℝ) / S * (1 + capConst fam δ n / ((n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hm hM
    _ = ((M1 : ℝ) * (1 + capConst fam δ n / ((n : ℝ) - 1))) / S := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hstep hS.le

lemma cube_factor (fam : Family) (δ : ℕ → ℝ) (H : ℕ) {n T : ℕ} (d : PrimeData fam δ n T)
    (M3 : ℕ) (hM : 0 ≤ (M3 : ℝ) / S) :
    (M3 : ℝ) / S * ∑ a ∈ range (H + 1), mu fam δ H n a * (1 + (a : ℝ)) ^ 3 ≤
      (m3Step M3 n (n - 1) (n - 2 - T) : ℝ) / S := by
  have hm := cubic_le d.C1 d.Cn (by have := d.n5; omega) H
  have hstep := m3Step_ge M3 n (n - 1) (n - 2 - T) d.Cd_pos (by have := d.n5; omega)
  rw [← d.cap] at hstep
  have hS := S_pos
  calc (M3 : ℝ) / S * ∑ a ∈ range (H + 1), mu fam δ H n a * (1 + (a : ℝ)) ^ 3
      ≤ (M3 : ℝ) / S * (1 + capConst fam δ n *
          ((7 * (n : ℝ) ^ 2 - 2 * n + 1) / ((n : ℝ) - 1) ^ 3)) :=
        mul_le_mul_of_nonneg_left hm hM
    _ = ((M3 : ℝ) * (1 + capConst fam δ n *
          ((7 * (n : ℝ) ^ 2 - 2 * n + 1) / ((n : ℝ) - 1) ^ 3))) / S := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hstep hS.le

lemma moments_and_acc (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T : ℕ}
    (d : PrimeData fam δ n T) {M1 M3 acc low ch : ℕ}
    (h1 : heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) ^ 1) ≤ M1 / S)
    (h3 : heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) ^ 3) ≤ M3 / S)
    (hacc : ∑ q ∈ stagePrimes fam (n - 1), stageBound fam δ H q ≤ acc / S)
    (hlow : heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K)) ≤ low / (S * S))
    (hch : chargeOf M1 low T (n - 2 - T) = some ch) :
    heightExpect fam δ H (n + 1) (fun K => (cofactorCount fam (n + 1) K : ℝ) ^ 1) ≤
        (m1Step M1 n (n - 1) (n - 2 - T) : ℝ) / S ∧
    heightExpect fam δ H (n + 1) (fun K => (cofactorCount fam (n + 1) K : ℝ) ^ 3) ≤
        (m3Step M3 n (n - 1) (n - 2 - T) : ℝ) / S ∧
    ∑ q ∈ stagePrimes fam (n + 1 - 1), stageBound fam δ H q ≤ ((acc + ch : ℕ) : ℝ) / S := by
  have hS := S_pos
  have hM1 : 0 ≤ (M1 : ℝ) / S := by positivity
  have hM3 : 0 ≤ (M3 : ℝ) / S := by positivity
  refine ⟨(moment_step fam δ H hδ d 1 _ h1).trans (mean_factor fam δ H d M1 hM1),
    (moment_step fam δ H hδ d 3 _ h3).trans (cube_factor fam δ H d M3 hM3), ?_⟩
  rw [stage_succ_prime fam d.prime d.ge]
  have hb := charge_bound fam δ H hδ d (M1 := M1) (by simpa using h1) hlow hch
  push_cast
  rw [add_div]
  exact add_le_add hacc hb

/-! ## Exact-mode steps -/

lemma exact_prime_step (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T c : ℕ}
    (d : PrimeData fam δ n T) (hc : 1 ≤ c) (hcH : c ≤ H) {st st' : St}
    (hI : Inv fam δ H n st) (h : primeE n T c st = some st') : Inv fam δ H (n + 1) st' := by
  unfold primeE at h
  rw [d.ok, cond_true] at h
  cases hch : chargeOf st.M1 (S * Lval st.ν T 1) T (n - 2 - T) with
  | none => rw [hch] at h; simp at h
  | some ch =>
    rw [hch] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hA, h1, h3, hacc⟩ := hI
    have hS := S_pos
    have hlow : heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K)) ≤
        ((S * Lval st.ν T 1 : ℕ) : ℝ) / (S * S) := by
      refine (hA _ (fT_dec d.hTN)).trans (le_of_eq ?_)
      rw [Nat.cast_mul, Lval_eq]
      field_simp
      unfold fT
      simp
    obtain ⟨m1, m3, ac⟩ := moments_and_acc fam δ H hδ d h1 h3 hacc hlow hch
    refine ⟨?_, m1, m3, ac⟩
    intro f hf
    rw [step_decomp fam δ H d.prime d.ge f]
    set G : ℕ → ℝ := fun a => ev (fun k => f ((1 + a) * k)) st.ν with hG
    have hGa : AntiNN G := antiNN_ev1 hf.antiNN st.ν
    have hterm : ∀ a : Fin (H + 1), mu fam δ H n a * heightExpect fam δ H n
        (fun K => f (cofactorCount fam n K * (1 + (a : ℕ)))) ≤ mu fam δ H n a * (G a / S) := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (mu_nonneg fam δ H hδ (by have := d.n5; omega) a)
      have := hA _ (dec_mul hf (M := 1 + (a : ℕ)) (by omega))
      rw [show (fun K => f (cofactorCount fam n K * (1 + (a : ℕ)))) =
          (fun K => f ((1 + (a : ℕ)) * cofactorCount fam n K)) from
        funext fun K => by rw [mul_comm]]
      exact this
    refine (sum_le_sum fun a _ => hterm a).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun a => mu fam δ H n a * (G a / S)) (H + 1)]
    have hh := heights_ev (H := H) d.Cd_pos d.Cd_le d.hCp (by have := d.n5; omega) hc hcH hGa
    rw [← d.cap] at hh
    have he := expand_ev hf st.ν (heights n (n - 1) (n - 2 - T) c)
    have e : ∑ a ∈ range (H + 1), mu fam δ H n a * (G a / S) =
        (S * ∑ a ∈ range (H + 1), truncHeightMass (capConst fam δ n) n H a * G a) / (S * S) := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hS]
    have := hh.trans he
    nlinarith

lemma nonprime_step (fam : Family) (δ : ℕ → ℝ) (H : ℕ) {n : ℕ} (hn : ¬ n.Prime)
    (hfb : M3.firstBig fam ≤ n) {st : St} (hI : Inv fam δ H n st) : Inv fam δ H (n + 1) st := by
  obtain ⟨hA, h1, h3, hacc⟩ := hI
  have h5 := firstBig_ge fam
  refine ⟨fun f hf => ?_, ?_, ?_, ?_⟩
  · rw [nonprime_decomp fam δ H hn hfb f]; exact hA f hf
  · rw [nonprime_decomp fam δ H hn hfb (fun k => (k : ℝ) ^ 1)]; exact h1
  · rw [nonprime_decomp fam δ H hn hfb (fun k => (k : ℝ) ^ 3)]; exact h3
  · rw [stage_succ_nonprime fam hn (by omega)]; exact hacc

/-! ## Vector-mode steps -/

lemma vec_dec_bound (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {s m : ℕ}
    (hs : M3.firstBig fam ≤ s) (hsm : s ≤ m) {ν : Meas} {vs : VS} (hV : VInv fam δ H s m ν vs)
    {f : ℕ → ℝ} (hf : Dec f) :
    heightExpect fam δ H m (fun K => f (cofactorCount fam m K)) ≤
      evV vs.v (fun M => ev (fun k => f (M * k)) ν) / (S * S) := by
  obtain ⟨hA, hW, -⟩ := hV
  have hS := S_pos
  rw [block_decomp fam δ H hs hsm f]
  have h5 := firstBig_ge fam
  have hin : ∀ K1 : ℕ → ℕ, heightExpect fam δ H s
      (fun K2 => f (cofactorCount fam s K2 * MJ (Jset s m) K1)) ≤
      (fun M => ev (fun k => f (M * k)) ν / S) (MJ (Jset s m) K1) := by
    intro K1
    have := hA _ (dec_mul hf (MJ_pos (Jset s m) K1))
    rw [show (fun K2 => f (cofactorCount fam s K2 * MJ (Jset s m) K1)) =
        (fun K2 => f (MJ (Jset s m) K1 * cofactorCount fam s K2)) from
      funext fun K => by rw [mul_comm]]
    exact this
  refine (Ex.pexp_mono _ _ _ (mu_nonneg_J fam δ H hδ (by omega)) hin).trans ?_
  have hφ : AntiNN (fun M => ev (fun k => f (M * k)) ν / S) := by
    have := antiNN_ev hf.antiNN ν
    exact ⟨fun a b hab => div_le_div_of_nonneg_right (this.1 hab) hS.le,
      fun M => div_nonneg (this.2 M) hS.le⟩
  refine (hW _ hφ).trans (le_of_eq ?_)
  have : evV vs.v (fun M => ev (fun k => f (M * k)) ν / S) =
      evV vs.v (fun M => ev (fun k => f (M * k)) ν) / S := by
    unfold evV; ring
  rw [this]; field_simp

lemma vector_prime_step (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) (hH : 2 ≤ H)
    {s n T : ℕ} (hs : M3.firstBig fam ≤ s) (hsn : s ≤ n) (d : PrimeData fam δ n T)
    {ν : Meas} {vs vs' : VS} (hV : VInv fam δ H s n ν vs)
    (h : primeV n T (Lvec ν T) vs = some vs') : VInv fam δ H s (n + 1) ν vs' := by
  unfold primeV at h
  rw [d.ok, cond_true] at h
  cases hch : chargeOf vs.M1 (V.dot vs.v (Lvec ν T)) T (n - 2 - T) with
  | none => rw [hch] at h; simp at h
  | some ch =>
    rw [hch] at h
    simp only [Option.some.injEq] at h
    subst h
    have hS := S_pos
    have hlow : heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K)) ≤
        (V.dot vs.v (Lvec ν T) : ℝ) / (S * S) := by
      refine (vec_dec_bound fam δ H hδ hs hsn hV (fT_dec d.hTN)).trans (le_of_eq ?_)
      rw [dot_Lvec]
      congr 2
      funext M
      rw [Lval_eq]
      rfl
    obtain ⟨hA, hW, h1, h3, hacc⟩ := hV
    obtain ⟨m1, m3, ac⟩ := moments_and_acc fam δ H hδ d h1 h3 hacc hlow hch
    refine ⟨hA, ?_, m1, m3, ac⟩
    intro φ hφ
    have h5 := firstBig_ge fam
    rw [Jset_succ_prime hsn d.prime, pexp_MJ_insert H _ (not_mem_Jset_self s n)]
    set G : ℕ → ℝ := fun a => evV vs.v (fun M => φ (M * (1 + a))) with hG
    have hGa : AntiNN G := antiNN_evV hφ vs.v
    have hterm : ∀ a : Fin (H + 1), mu fam δ H n a * Ex.pexp H (mu fam δ H) (Jset s n)
        (fun K => φ (MJ (Jset s n) K * (1 + (a : ℕ)))) ≤ mu fam δ H n a * (G a / S) := by
      intro a
      refine mul_le_mul_of_nonneg_left ?_ (mu_nonneg fam δ H hδ (by have := d.n5; omega) a)
      exact hW _ (antiNN_mul hφ (1 + (a : ℕ)))
    refine (sum_le_sum fun a _ => hterm a).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun a => mu fam δ H n a * (G a / S)) (H + 1)]
    have hh := heights_ev (H := H) d.Cd_pos d.Cd_le d.hCp (by have := d.n5; omega)
      (by norm_num : 1 ≤ 2) hH hGa
    rw [← d.cap] at hh
    have hev : ev G (heights n (n - 1) (n - 2 - T) 2) =
        (cdiv (S * (n * (n - 2 - T) - (n - 1))) (n * (n - 2 - T)) : ℝ) * G 0 +
        (cdiv (S * (n - 1) * (n - 1)) ((n - 2 - T) * n ^ 2) : ℝ) * G 1 +
        (cdiv (S * (n - 1)) ((n - 2 - T) * n ^ 2) : ℝ) * G 2 := by
      show ev G [(0, _), (1, _), (2, _)] = _
      simp only [ev_cons, ev_nil]
      ring
    rw [hev] at hh
    have hstep := V_step_ev hφ (cdiv (S * (n * (n - 2 - T) - (n - 1))) (n * (n - 2 - T)))
      (cdiv (S * (n - 1) * (n - 1)) ((n - 2 - T) * n ^ 2))
      (cdiv (S * (n - 1)) ((n - 2 - T) * n ^ 2)) vs.v
    have g0 : G 0 = evV vs.v φ := by simp [hG]
    have g1 : G 1 = evV vs.v (fun M => φ (2 * M)) := by
      simp only [hG]; congr 1; funext M; rw [mul_comm]
    have g2 : G 2 = evV vs.v (fun M => φ (3 * M)) := by
      simp only [hG]; congr 1; funext M; rw [mul_comm]
    rw [g0, g1, g2] at hh
    have e : ∑ a ∈ range (H + 1), mu fam δ H n a * (G a / S) =
        (S * ∑ a ∈ range (H + 1), truncHeightMass (capConst fam δ n) n H a * G a) / (S * S) := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun a _ => ?_
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hS]
    simp only at hstep ⊢
    nlinarith

lemma vector_nonprime_step (fam : Family) (δ : ℕ → ℝ) (H : ℕ) {s n : ℕ}
    (hs : M3.firstBig fam ≤ s) (hsn : s ≤ n) (hn : ¬ n.Prime) {ν : Meas} {vs : VS}
    (hV : VInv fam δ H s n ν vs) : VInv fam δ H s (n + 1) ν vs := by
  obtain ⟨hA, hW, h1, h3, hacc⟩ := hV
  have h5 := firstBig_ge fam
  have hfb : M3.firstBig fam ≤ n := le_trans hs hsn
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · rw [Jset_succ_nonprime hn]; exact hW
  · rw [nonprime_decomp fam δ H hn hfb (fun k => (k : ℝ) ^ 1)]; exact h1
  · rw [nonprime_decomp fam δ H hn hfb (fun k => (k : ℝ) ^ 3)]; exact h3
  · rw [stage_succ_nonprime fam hn (by omega)]; exact hacc

lemma vector_start (fam : Family) (δ : ℕ → ℝ) (H : ℕ) {s : ℕ} {st : St}
    (hI : Inv fam δ H s st) : VInv fam δ H s s st.ν ⟨V.unit, st.M1, st.M3, st.acc⟩ := by
  obtain ⟨hA, h1, h3, hacc⟩ := hI
  refine ⟨hA, fun φ _ => ?_, h1, h3, hacc⟩
  rw [Jset_self, Ex.pexp_empty, MJ_empty, evV_unit]
  have hS := S_pos
  rw [mul_div_cancel_left₀ _ hS.ne']

lemma vector_end (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {s m : ℕ}
    (hs : M3.firstBig fam ≤ s) (hsm : s ≤ m) {ν : Meas} {vs : VS}
    (hV : VInv fam δ H s m ν vs) : Inv fam δ H m ⟨materializeV ν vs.v, vs.M1, vs.M3, vs.acc⟩ := by
  refine ⟨fun f hf => ?_, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2⟩
  refine (vec_dec_bound fam δ H hδ hs hsm hV hf).trans ?_
  have := materializeV_ev hf ν vs.v
  have hS := S_pos
  rw [div_le_div_iff₀ (by positivity) hS]
  simp only
  nlinarith

end M5

end SchroederCovering
