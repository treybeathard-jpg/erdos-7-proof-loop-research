module

public import Flights.FD121T3.M5Struct
public import Flights.FD121T3.M5Prime

/-!
# M5: the checker's loop invariant (internal helper lemmas)

Fix a family, a valid schedule `δ` and a truncation level `H ≥ Hnum`. At a block boundary `n`
the checker state `st` satisfies `Inv n st`:
* the stored law `st.ν` dominates the law of `N_n` against every test in `Dec`;
* `st.M1 / S ≥ E N_n`, `st.M3 / S ≥ E N_n^3`;
* `st.acc / S ≥ ∑_{q < n} b_q`.
Every checker step preserves the invariant.
-/

@[expose] public section

namespace SchroederCovering

namespace M5

open Finset

section

variable (fam : Family) (δ : ℕ → ℝ) (H : ℕ)

/-- Height masses at truncation `H`. -/
noncomputable abbrev mu (p a : ℕ) : ℝ := truncHeightMass (capConst fam δ p) p H a

/-! ## Decompositions of `heightExpect` -/

lemma block_decomp {s m : ℕ} (hs : M3.firstBig fam ≤ s) (hsm : s ≤ m) (G : ℕ → ℝ) :
    heightExpect fam δ H m (fun K => G (cofactorCount fam m K)) =
      Ex.pexp H (mu fam δ H) (Jset s m) (fun K1 =>
        heightExpect fam δ H s (fun K2 => G (cofactorCount fam s K2 * MJ (Jset s m) K1))) := by
  have ht := threshold_lt_firstBig fam
  rw [Ex.heightExpect_eq_pexp, processed_split' fam hs hsm,
    Ex.pexp_union _ _ _ _ (processed_disj fam s m)]
  refine Ex.pexp_congr _ _ _ fun K1 hK1 _ => ?_
  rw [Ex.heightExpect_eq_pexp]
  refine Ex.pexp_congr _ _ _ fun K2 hK2 _ => ?_
  rw [cofactor_split' fam hs hsm]
  congr 2
  · apply M4.cofactor_congr fam s (by omega)
    intro p hp
    have : p ∉ Jset s m := Finset.disjoint_right.1 (processed_disj fam s m) hp
    simp [hK1 p this]
  · unfold MJ
    refine prod_congr rfl fun x hx => ?_
    have : x ∉ processedPrimes fam s := Finset.disjoint_left.1 (processed_disj fam s m) hx
    simp [hK2 x this]

lemma Jset_succ_self {n : ℕ} (hn : n.Prime) : Jset n (n + 1) = {n} := by
  rw [Jset_succ_prime le_rfl hn, Jset_self]; rfl

lemma step_decomp {n : ℕ} (hn : n.Prime) (hfb : M3.firstBig fam ≤ n) (G : ℕ → ℝ) :
    heightExpect fam δ H (n + 1) (fun K => G (cofactorCount fam (n + 1) K)) =
      ∑ a : Fin (H + 1), mu fam δ H n a *
        heightExpect fam δ H n (fun K => G (cofactorCount fam n K * (1 + (a : ℕ)))) := by
  rw [block_decomp fam δ H hfb (Nat.le_succ n), Jset_succ_self hn, Ex.pexp_singleton]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [MJ]

lemma nonprime_decomp {n : ℕ} (hn : ¬ n.Prime) (hfb : M3.firstBig fam ≤ n) (G : ℕ → ℝ) :
    heightExpect fam δ H (n + 1) (fun K => G (cofactorCount fam (n + 1) K)) =
      heightExpect fam δ H n (fun K => G (cofactorCount fam n K)) := by
  rw [Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp, processed_split' fam hfb (Nat.le_succ n),
    Jset_succ_nonprime hn, Jset_self, empty_union]
  congr 1
  funext K
  rw [cofactor_split' fam hfb (Nat.le_succ n), Jset_succ_nonprime hn, Jset_self, MJ_empty, mul_one]

lemma mu_nonneg (hδ : ValidSchedule δ) {p : ℕ} (hp : 3 ≤ p) (a : ℕ) : 0 ≤ mu fam δ H p a :=
  M3.truncHeightMass_nonneg (by linarith [M3.capConst_ge_one fam δ hδ p hp]) (by omega) _ _

lemma mu_nonneg_J (hδ : ValidSchedule δ) {s m : ℕ} (hs : 3 ≤ s) :
    ∀ p ∈ Jset s m, ∀ a, 0 ≤ mu fam δ H p a := by
  intro p hp a
  simp only [Jset, mem_filter, mem_Ico] at hp
  exact mu_nonneg fam δ H hδ (by omega) a

lemma mu_nonneg_P (hδ : ValidSchedule δ) (q : ℕ) :
    ∀ p ∈ processedPrimes fam q, ∀ a, 0 ≤ mu fam δ H p a :=
  fun p hp a => mu_nonneg fam δ H hδ (M3.mem_processed_ge_three hp) a

lemma heightExpect_mono' (hδ : ValidSchedule δ) (q : ℕ) {g g' : (ℕ → ℕ) → ℝ}
    (h : ∀ K, g K ≤ g' K) : heightExpect fam δ H q g ≤ heightExpect fam δ H q g' :=
  Ex.pexp_mono _ _ _ (mu_nonneg_P fam δ H hδ q) h

lemma heightExpect_one (hδ : ValidSchedule δ) (q : ℕ) :
    heightExpect fam δ H q (fun _ => 1) = 1 := by
  rw [Ex.heightExpect_eq_pexp]
  exact Ex.pexp_one _ _ _ fun p hp =>
    M3.truncHeightMass_sum_fin (M3.capConst_ge_one fam δ hδ p (M3.mem_processed_ge_three hp)) p H

end

/-! ## Per-prime parameters -/

lemma okPrime_spec {n T : ℕ} (h : okPrime n T = true) :
    T + 3 ≤ n ∧ n - 1 ≤ n * (n - 2 - T) ∧ T ≤ Nmax := by
  unfold okPrime at h
  simp only [Bool.and_eq_true] at h
  exact ⟨ble_true h.1.1, ble_true h.1.2, ble_true h.2⟩

/-- The schedule value at a prime of a block with threshold `T`. -/
def SchedAt (δ : ℕ → ℝ) (n T : ℕ) : Prop := δ n = (T : ℝ) / ((n : ℝ) - 2)

lemma cast_Cd {n T : ℕ} (hT : T + 3 ≤ n) : ((n - 2 - T : ℕ) : ℝ) = (n : ℝ) - 2 - T := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp

lemma capConst_eq (fam : Family) (δ : ℕ → ℝ) {n T : ℕ} (hn5 : 5 ≤ n) (hT : T + 3 ≤ n)
    (hs : SchedAt δ n T) :
    capConst fam δ n = ((n - 1 : ℕ) : ℝ) / ((n - 2 - T : ℕ) : ℝ) := by
  unfold capConst
  rw [M1.baseCap_generic fam n (fun h => by omega), hs, cast_Cd hT, cast_sub_one (by omega)]
  have hn : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hT' : (T : ℝ) + 3 ≤ n := by exact_mod_cast hT
  have h1 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 - T ≠ 0 := by linarith
  field_simp

lemma den_eq (δ : ℕ → ℝ) {n T : ℕ} (hT : T + 3 ≤ n) (hs : SchedAt δ n T) :
    ((n : ℝ) - 2) * (1 - δ n) = ((n - 2 - T : ℕ) : ℝ) ∧ δ n * ((n : ℝ) - 2) = T := by
  rw [hs, cast_Cd hT]
  have hT' : (T : ℝ) + 3 ≤ n := by exact_mod_cast hT
  have h1 : (n : ℝ) - 2 ≠ 0 := by linarith
  constructor <;> field_simp

/-- Real-number facts at a checker prime. -/
structure PrimeData (fam : Family) (δ : ℕ → ℝ) (n T : ℕ) : Prop where
  prime : n.Prime
  ge : M3.firstBig fam ≤ n
  ok : okPrime n T = true
  sched : SchedAt δ n T

namespace PrimeData

variable {fam : Family} {δ : ℕ → ℝ} {n T : ℕ} (d : PrimeData fam δ n T)
include d

lemma n5 : 5 ≤ n := le_trans (firstBig_ge fam) d.ge
lemma hT : T + 3 ≤ n := (okPrime_spec d.ok).1
lemma hCp : n - 1 ≤ n * (n - 2 - T) := (okPrime_spec d.ok).2.1
lemma hTN : T ≤ Nmax := (okPrime_spec d.ok).2.2
lemma Cd_pos : 0 < n - 2 - T := by have := d.hT; omega
lemma Cd_le : n - 2 - T ≤ n - 1 := by omega
lemma cap : capConst fam δ n = ((n - 1 : ℕ) : ℝ) / ((n - 2 - T : ℕ) : ℝ) :=
  capConst_eq fam δ d.n5 d.hT d.sched
lemma C1 : 1 ≤ capConst fam δ n := by
  rw [d.cap, le_div_iff₀ (by exact_mod_cast d.Cd_pos), one_mul]; exact_mod_cast d.Cd_le
lemma Cn : capConst fam δ n ≤ n := by
  rw [d.cap, div_le_iff₀ (by exact_mod_cast d.Cd_pos)]; exact_mod_cast d.hCp

end PrimeData

/-! ## Stage charge -/

/-- The decreasing test of the charge, `k ↦ (T + 1 - k)_+`. -/
noncomputable def fT (T : ℕ) (k : ℕ) : ℝ := ((T + 1 - k : ℕ) : ℝ)

lemma fT_dec {T : ℕ} (hT : T ≤ Nmax) : Dec (fT T) := by
  refine ⟨fun a b hab => ?_, fun n => Nat.cast_nonneg _, fun n hn => ?_⟩
  · unfold fT; exact_mod_cast (by omega : T + 1 - b ≤ T + 1 - a)
  · unfold fT; rw [show T + 1 - n = 0 by omega]; simp

lemma hinge_split (T k : ℕ) :
    max 0 ((k : ℝ) - 1 - T) = (k : ℝ) - (1 + T) + fT T k := by
  unfold fT
  rcases le_or_gt k (T + 1) with h | h
  · have h' : (k : ℝ) ≤ T + 1 := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (by linarith)]
    push_cast; ring
  · have h' : (T : ℝ) + 1 < k := by exact_mod_cast h
    rw [show T + 1 - k = 0 by omega, max_eq_right (by linarith)]
    push_cast; ring

lemma chargeOf_spec {M1 low T Cd ch : ℕ} (hCd : 0 < Cd) (h : chargeOf M1 low T Cd = some ch) :
    ((M1 : ℝ) * S + low - (1 + T) * S * S) / (S * Cd) ≤ ch := by
  unfold chargeOf at h
  cases hb : Nat.ble ((1 + T) * S * S) (M1 * S + low)
  · rw [hb] at h; simp at h
  · rw [hb] at h
    simp only [cond_true, Option.some.injEq] at h
    subst h
    have hle := ble_true hb
    have := div_le_cdiv (M1 * S + low - (1 + T) * S * S) (S * Cd) (Nat.mul_pos S_pos' hCd)
    rw [Nat.cast_sub hle] at this
    push_cast at this
    exact this

lemma charge_bound (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T : ℕ}
    (d : PrimeData fam δ n T) {M1 low ch : ℕ}
    (hM1 : heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ)) ≤ M1 / S)
    (hlow : heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K)) ≤ low / (S * S))
    (hch : chargeOf M1 low T (n - 2 - T) = some ch) :
    stageBound fam δ H n ≤ ch / S := by
  obtain ⟨hden, hdn⟩ := den_eq δ d.hT d.sched
  unfold stageBound
  rw [hden, hdn]
  have hS := S_pos
  have hCd : (0 : ℝ) < ((n - 2 - T : ℕ) : ℝ) := by exact_mod_cast d.Cd_pos
  have e : heightExpect fam δ H n
      (fun K => max 0 ((cofactorCount fam n K : ℝ) - 1 - T)) =
      heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ)) - (1 + T) +
        heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K)) := by
    simp_rw [hinge_split]
    have e1 : heightExpect fam δ H n
        (fun K => ((cofactorCount fam n K : ℝ) - (1 + T)) + fT T (cofactorCount fam n K)) =
        heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) + (-(1 + T : ℝ)) * 1) +
          heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K)) := by
      rw [Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp, ← Ex.pexp_add]
      congr 1; funext K; ring
    have e2 : heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) + (-(1 + T : ℝ)) * 1) =
        heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ)) +
          (-(1 + T : ℝ)) * heightExpect fam δ H n (fun _ => 1) := by
      rw [Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp, Ex.pexp_add,
        Ex.pexp_const_mul]
    rw [e1, e2, heightExpect_one fam δ H hδ]
    ring
  rw [e]
  have hc := chargeOf_spec d.Cd_pos hch
  set s : ℝ := (S : ℝ) with hsdef
  set E1 := heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ))
  set E2 := heightExpect fam δ H n (fun K => fT T (cofactorCount fam n K))
  rw [div_le_div_iff₀ hCd hS]
  have hc' : (M1 : ℝ) * s + low - (1 + T) * s * s ≤ ch * (s * ((n - 2 - T : ℕ) : ℝ)) :=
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

lemma moment_step (fam : Family) (δ : ℕ → ℝ) (H : ℕ) (hδ : ValidSchedule δ) {n T : ℕ}
    (d : PrimeData fam δ n T) (r : ℕ) (Mr : ℝ)
    (hM : heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) ^ r) ≤ Mr) :
    heightExpect fam δ H (n + 1) (fun K => (cofactorCount fam (n + 1) K : ℝ) ^ r) ≤
      Mr * ∑ a ∈ range (H + 1), mu fam δ H n a * (1 + (a : ℝ)) ^ r := by
  rw [step_decomp fam δ H d.prime d.ge (fun k => (k : ℝ) ^ r)]
  have e : ∀ a : Fin (H + 1), mu fam δ H n a * heightExpect fam δ H n
      (fun K => ((cofactorCount fam n K * (1 + (a : ℕ)) : ℕ) : ℝ) ^ r) =
      heightExpect fam δ H n (fun K => (cofactorCount fam n K : ℝ) ^ r) *
        (mu fam δ H n a * (1 + ((a : ℕ) : ℝ)) ^ r) := by
    intro a
    rw [Ex.heightExpect_eq_pexp, Ex.heightExpect_eq_pexp]
    have : (fun K => ((cofactorCount fam n K * (1 + (a : ℕ)) : ℕ) : ℝ) ^ r) =
        fun K => (1 + ((a : ℕ) : ℝ)) ^ r * (cofactorCount fam n K : ℝ) ^ r := by
      funext K; rw [Nat.cast_mul, mul_pow]; push_cast; ring
    rw [this, Ex.pexp_const_mul]
    ring
  rw [Finset.sum_congr rfl (fun a _ => e a), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun a => mu fam δ H n a * (1 + (a : ℝ)) ^ r)]
  refine mul_le_mul_of_nonneg_right hM (sum_nonneg fun a _ => ?_)
  exact mul_nonneg (mu_nonneg fam δ H hδ (by have := d.n5; omega) a) (by positivity)

end M5

end SchroederCovering
