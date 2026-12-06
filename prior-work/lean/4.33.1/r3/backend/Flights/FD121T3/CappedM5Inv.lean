module
public import Flights.FD121T3.CappedM5Struct
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5
section

variable (h : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ)

/-- Height masses at truncation `H`. -/
noncomputable abbrev mu (p a : ℕ) : ℝ := truncHeightMass (capConstC h δ p) p H a

/-! ## Decompositions of `capHeightExpect` -/

lemma block_decomp (hh : CapOneFromFive h) {s m : ℕ} (hs : 5 ≤ s) (hsm : s ≤ m) (G : ℕ → ℝ) :
    capHeightExpect h δ H m (fun K => G (capCount h m K)) =
      Ex.pexp H (mu h δ H) (Jset s m) (fun K1 =>
        capHeightExpect h δ H s (fun K2 => G (capCount h s K2 * MJ (Jset s m) K1))) := by
  rw [heightExpect_eq, processed_split h hh hs hsm,
    Ex.pexp_union _ _ _ _ (processed_disj h s m)]
  refine Ex.pexp_congr _ _ _ fun K1 hK1 _ => ?_
  rw [heightExpect_eq]
  refine Ex.pexp_congr _ _ _ fun K2 hK2 _ => ?_
  rw [count_split h hh hs hsm]
  congr 2
  · apply count_congr h s
    intro p hp
    have : p ∉ Jset s m := Finset.disjoint_right.1 (processed_disj h s m) hp
    simp [hK1 p this]
  · unfold MJ
    refine prod_congr rfl fun x hx => ?_
    have : x ∉ capProcessed h s := Finset.disjoint_left.1 (processed_disj h s m) hx
    simp [hK2 x this]

lemma Jset_succ_self {n : ℕ} (hn : n.Prime) : Jset n (n + 1) = {n} := by
  rw [Jset_succ_prime le_rfl hn, Jset_self]; rfl

lemma step_decomp (hh : CapOneFromFive h) {n : ℕ} (hn : n.Prime) (hfb : 5 ≤ n) (G : ℕ → ℝ) :
    capHeightExpect h δ H (n + 1) (fun K => G (capCount h (n + 1) K)) =
      ∑ a : Fin (H + 1), mu h δ H n a *
        capHeightExpect h δ H n (fun K => G (capCount h n K * (1 + min (a : ℕ) 1))) := by
  rw [block_decomp h δ H hh hfb (Nat.le_succ n), Jset_succ_self hn, Ex.pexp_singleton]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [MJ]

lemma nonprime_decomp (hh : CapOneFromFive h) {n : ℕ} (hn : ¬ n.Prime) (hfb : 5 ≤ n) (G : ℕ → ℝ) :
    capHeightExpect h δ H (n + 1) (fun K => G (capCount h (n + 1) K)) =
      capHeightExpect h δ H n (fun K => G (capCount h n K)) := by
  rw [heightExpect_eq, heightExpect_eq, processed_split h hh hfb (Nat.le_succ n),
    Jset_succ_nonprime hn, Jset_self, empty_union]
  congr 1
  funext K
  rw [count_split h hh hfb (Nat.le_succ n), Jset_succ_nonprime hn, Jset_self, MJ_empty, mul_one]

lemma mu_nonneg (hδ : ValidSchedule δ) {p : ℕ} (hp : 3 ≤ p) (a : ℕ) : 0 ≤ mu h δ H p a :=
  M3.truncHeightMass_nonneg (by linarith [capConst_ge_one h δ hδ p hp]) (by omega) _ _

lemma mu_nonneg_J (hδ : ValidSchedule δ) {s m : ℕ} (hs : 3 ≤ s) :
    ∀ p ∈ Jset s m, ∀ a, 0 ≤ mu h δ H p a := by
  intro p hp a
  simp only [Jset, mem_filter, mem_Ico] at hp
  exact mu_nonneg h δ H hδ (by omega) a

lemma mu_nonneg_P (hδ : ValidSchedule δ) (q : ℕ) :
    ∀ p ∈ capProcessed h q, ∀ a, 0 ≤ mu h δ H p a :=
  fun p hp a => mu_nonneg h δ H hδ ((mem_filter.1 hp).2.2.1) a

lemma capHeightExpect_mono' (hδ : ValidSchedule δ) (q : ℕ) {g g' : (ℕ → ℕ) → ℝ}
    (hg : ∀ K, g K ≤ g' K) : capHeightExpect h δ H q g ≤ capHeightExpect h δ H q g' :=
  Ex.pexp_mono _ _ _ (mu_nonneg_P h δ H hδ q) hg

lemma capHeightExpect_one (hδ : ValidSchedule δ) (q : ℕ) :
    capHeightExpect h δ H q (fun _ => 1) = 1 := by
  rw [heightExpect_eq]
  exact Ex.pexp_one _ _ _ fun p hp =>
    M3.truncHeightMass_sum_fin (capConst_ge_one h δ hδ p ((mem_filter.1 hp).2.2.1)) p H

end

/-! ## Per-prime parameters -/

lemma okPrimeC_spec {n T : ℕ} (hok : okPrimeC n T = true) :
    T + 2 ≤ n ∧ T ≤ Nmax := by
  simpa only [okPrimeC, Bool.and_eq_true, Nat.ble_eq] using hok

/-- The schedule value at a prime of a block with threshold `T`. -/
def SchedAt (δ : ℕ → ℝ) (n T : ℕ) : Prop := δ n = (T : ℝ) / ((n : ℝ) - 1)

lemma cast_Cd {n T : ℕ} (hT : T + 2 ≤ n) : ((n - 1 - T : ℕ) : ℝ) = (n : ℝ) - 1 - T := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp

lemma capConstC_eq (h : ℕ → ℕ) (hh : CapOneFromFive h) (δ : ℕ → ℝ) {n T : ℕ} (hn5 : 5 ≤ n) (hT : T + 2 ≤ n)
    (hs : SchedAt δ n T) :
    capConstC h δ n = (n : ℝ) / ((n - 1 - T : ℕ) : ℝ) := by
  unfold capConstC
  rw [capBase_of_one h (by omega) (hh n hn5) (by omega), hs, cast_Cd hT]
  have hn : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hT' : (T : ℝ) + 2 ≤ n := by exact_mod_cast hT
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 1 - T ≠ 0 := by linarith
  field_simp

lemma den_eq (δ : ℕ → ℝ) {n T : ℕ} (hT : T + 2 ≤ n) (hs : SchedAt δ n T) :
    ((n : ℝ) - 1) * (1 - δ n) = ((n - 1 - T : ℕ) : ℝ) ∧ δ n * ((n : ℝ) - 1) = T := by
  rw [hs, cast_Cd hT]
  have hT' : (T : ℝ) + 2 ≤ n := by exact_mod_cast hT
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  constructor <;> field_simp

/-- Real-number facts at a checker prime. -/
structure PrimeData (h : ℕ → ℕ) (δ : ℕ → ℝ) (n T : ℕ) : Prop where
  capOne : CapOneFromFive h
  prime : n.Prime
  ge : 5 ≤ n
  ok : okPrimeC n T = true
  sched : SchedAt δ n T

namespace PrimeData

variable {h : ℕ → ℕ} {δ : ℕ → ℝ} {n T : ℕ} (d : PrimeData h δ n T)
include d

lemma n5 : 5 ≤ n := d.ge
lemma hT : T + 2 ≤ n := (okPrimeC_spec d.ok).1
lemma hCp : n ≤ n * (n - 1 - T) := by
  have ht := d.hT
  exact Nat.le_mul_of_pos_right n (by omega)
lemma hTN : T ≤ Nmax := (okPrimeC_spec d.ok).2
lemma Cd_pos : 0 < n - 1 - T := by have := d.hT; omega
lemma Cd_le : n - 1 - T ≤ n := by omega
lemma cap : capConstC h δ n = (n : ℝ) / ((n - 1 - T : ℕ) : ℝ) :=
  capConstC_eq h d.capOne δ d.n5 d.hT d.sched
lemma C1 : 1 ≤ capConstC h δ n := by
  rw [d.cap, le_div_iff₀ (by exact_mod_cast d.Cd_pos), one_mul]; exact_mod_cast d.Cd_le
lemma Cn : capConstC h δ n ≤ n := by
  rw [d.cap, div_le_iff₀ (by exact_mod_cast d.Cd_pos)]; exact_mod_cast d.hCp

end PrimeData

lemma charge_bound (h : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T : ℕ}
    (d : PrimeData h δ n T) {M1 low ch : ℕ}
    (hM1 : capHeightExpect h δ H n (fun K => (capCount h n K : ℝ)) ≤ M1 / S)
    (hlow : capHeightExpect h δ H n (fun K => fT T (capCount h n K)) ≤ low / (S * S))
    (hch : chargeOf M1 low T (n - 1 - T) = some ch) :
    capStageBound h δ H n ≤ ch / S := by
  obtain ⟨hden, hdn⟩ := den_eq δ d.hT d.sched
  unfold capStageBound
  rw [capD_of_one h (by have := d.n5; omega) (d.capOne n d.n5) (by have := d.n5; omega)]
  rw [hden, hdn]
  have hS := S_pos
  have hCd : (0 : ℝ) < ((n - 1 - T : ℕ) : ℝ) := by exact_mod_cast d.Cd_pos
  have e : capHeightExpect h δ H n
      (fun K => max 0 ((capCount h n K : ℝ) - 1 - T)) =
      capHeightExpect h δ H n (fun K => (capCount h n K : ℝ)) - (1 + T) +
        capHeightExpect h δ H n (fun K => fT T (capCount h n K)) := by
    simp_rw [hinge_split]
    have e1 : capHeightExpect h δ H n
        (fun K => ((capCount h n K : ℝ) - (1 + T)) + fT T (capCount h n K)) =
        capHeightExpect h δ H n (fun K => (capCount h n K : ℝ) + (-(1 + T : ℝ)) * 1) +
          capHeightExpect h δ H n (fun K => fT T (capCount h n K)) := by
      rw [heightExpect_eq, heightExpect_eq, heightExpect_eq, ← Ex.pexp_add]
      congr 1; funext K; ring
    have e2 : capHeightExpect h δ H n (fun K => (capCount h n K : ℝ) + (-(1 + T : ℝ)) * 1) =
        capHeightExpect h δ H n (fun K => (capCount h n K : ℝ)) +
          (-(1 + T : ℝ)) * capHeightExpect h δ H n (fun _ => 1) := by
      rw [heightExpect_eq, heightExpect_eq, heightExpect_eq, Ex.pexp_add,
        Ex.pexp_const_mul]
    rw [e1, e2, capHeightExpect_one h δ H hδ]
    ring
  rw [e]
  have hc := chargeOf_spec d.Cd_pos hch
  set s : ℝ := (S : ℝ) with hsdef
  set E1 := capHeightExpect h δ H n (fun K => (capCount h n K : ℝ))
  set E2 := capHeightExpect h δ H n (fun K => fT T (capCount h n K))
  rw [div_le_div_iff₀ hCd hS]
  have hc' : (M1 : ℝ) * s + low - (1 + T) * s * s ≤ ch * (s * ((n - 1 - T : ℕ) : ℝ)) :=
    (div_le_iff₀ (by positivity)).1 hc
  have h1 : E1 * s ≤ M1 := by
    have := mul_le_mul_of_nonneg_right hM1 hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at this
  have h2 : E2 * (s * s) ≤ low := by
    have := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ s * s)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have h1' := mul_le_mul_of_nonneg_right h1 hS.le
  refine le_of_mul_le_mul_right ?_ hS
  nlinarith

/-! ## Moments -/

lemma moment_step (h : ℕ → ℕ) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T : ℕ}
    (d : PrimeData h δ n T) (r : ℕ) (Mr : ℝ)
    (hM : capHeightExpect h δ H n (fun K => (capCount h n K : ℝ) ^ r) ≤ Mr) :
    capHeightExpect h δ H (n + 1) (fun K => (capCount h (n + 1) K : ℝ) ^ r) ≤
      Mr * ∑ a ∈ range (H + 1), mu h δ H n a * (1 + ((min a 1 : ℕ) : ℝ)) ^ r := by
  rw [step_decomp h δ H d.capOne d.prime d.ge (fun k => (k : ℝ) ^ r)]
  have e : ∀ a : Fin (H + 1), mu h δ H n a * capHeightExpect h δ H n
      (fun K => ((capCount h n K * (1 + min (a : ℕ) 1) : ℕ) : ℝ) ^ r) =
      capHeightExpect h δ H n (fun K => (capCount h n K : ℝ) ^ r) *
        (mu h δ H n a * (1 + ((min (a : ℕ) 1 : ℕ) : ℝ)) ^ r) := by
    intro a
    rw [heightExpect_eq, heightExpect_eq]
    have : (fun K => ((capCount h n K * (1 + min (a : ℕ) 1) : ℕ) : ℝ) ^ r) =
        fun K => (1 + ((min (a : ℕ) 1 : ℕ) : ℝ)) ^ r * (capCount h n K : ℝ) ^ r := by
      funext K; rw [Nat.cast_mul, mul_pow]; push_cast; ring
    rw [this, Ex.pexp_const_mul]
    ring
  rw [Finset.sum_congr rfl (fun a _ => e a), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun a => mu h δ H n a * (1 + ((min a 1 : ℕ) : ℝ)) ^ r)]
  refine mul_le_mul_of_nonneg_right hM (sum_nonneg fun a _ => ?_)
  exact mul_nonneg (mu_nonneg h δ H hδ (by have := d.n5; omega) a) (by positivity)

end SchroederCovering.Capped.M5C
