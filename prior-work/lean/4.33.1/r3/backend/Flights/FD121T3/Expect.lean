module

public import Flights.FD121T3.SupportProof

/-!
# Expectations over finitely many independent truncated coordinates

`pexp H m S g` is the expectation of `g` under independent coordinates `K_p ∈ {0,…,H}`,
`p ∈ S`, where coordinate `p` has (not necessarily normalised) masses `m p a`. Coordinates
outside `S` are read as `0`. The accepted `heightExpect` is the special case
`m p a = truncHeightMass (capConst F δ p) p H a`, `S = processedPrimes F q` (definitionally).

Internal helper infrastructure for the M4/M5 proofs; no accepted statement is changed.
-/

@[expose] public section

namespace SchroederCovering

namespace Ex

open Finset

variable (H : ℕ) (m : ℕ → ℕ → ℝ)

/-- Extension by zero of a coordinate vector on `S`. -/
def ext {S : Finset ℕ} (K : S → Fin (H + 1)) : ℕ → ℕ :=
  fun p => if hp : p ∈ S then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0

/-- Expectation over independent coordinates indexed by `S`. -/
noncomputable def pexp (S : Finset ℕ) (g : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ K : S → Fin (H + 1), (∏ p : S, m p.1 (K p)) * g (ext H K)

lemma heightExpect_eq_pexp (F : Family) (δ : ℕ → ℝ) (q : ℕ) (g : (ℕ → ℕ) → ℝ) :
    heightExpect F δ H q g =
      pexp H (fun p a => truncHeightMass (capConst F δ p) p H a) (processedPrimes F q) g := rfl

lemma ext_of_not_mem {S : Finset ℕ} (K : S → Fin (H + 1)) {p : ℕ} (hp : p ∉ S) :
    ext H K p = 0 := by
  simp [ext, hp]

lemma ext_le {S : Finset ℕ} (K : S → Fin (H + 1)) (p : ℕ) : ext H K p ≤ H := by
  unfold ext; split_ifs
  · exact Nat.lt_succ_iff.1 (Fin.is_lt _)
  · exact Nat.zero_le _

/-- **Splitting a disjoint union** (independence). -/
theorem pexp_union (S T : Finset ℕ) (hST : Disjoint S T) (g : (ℕ → ℕ) → ℝ) :
    pexp H m (S ∪ T) g = pexp H m S (fun K1 => pexp H m T (fun K2 => g (K1 + K2))) := by
  classical
  let e := Equiv.Finset.union S T hST
  let E : ((S ∪ T : Finset ℕ) → Fin (H + 1)) ≃ (S → Fin (H + 1)) × (T → Fin (H + 1)) :=
    (e.arrowCongr (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  unfold pexp
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun K1 _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun K2 _ => ?_)
  have hE : ∀ u : (S ∪ T : Finset ℕ), E.symm (K1, K2) u = Sum.elim K1 K2 (e.symm u) := by
    intro u; rfl
  have hprod : ∏ u : (S ∪ T : Finset ℕ), m u.1 (E.symm (K1, K2) u) =
      (∏ p : S, m p.1 (K1 p)) * ∏ p : T, m p.1 (K2 p) := by
    simp_rw [hE]
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine prod_congr rfl (fun s _ => ?_)
      simp [e, Equiv.Finset.union_inl]
    · refine prod_congr rfl (fun s _ => ?_)
      simp [e, Equiv.Finset.union_inr]
  have hext : ext H (E.symm (K1, K2)) = ext H K1 + ext H K2 := by
    funext p
    simp only [Pi.add_apply]
    by_cases hS : p ∈ S
    · have hT : p ∉ T := Finset.disjoint_left.1 hST hS
      have hU : p ∈ S ∪ T := mem_union_left _ hS
      rw [ext_of_not_mem H K2 hT, add_zero]
      simp only [ext, dif_pos hU, dif_pos hS, hE]
      rw [Equiv.Finset.union_symm_left hST hS hU]
      rfl
    · by_cases hT : p ∈ T
      · have hU : p ∈ S ∪ T := mem_union_right _ hT
        rw [ext_of_not_mem H K1 hS, zero_add]
        simp only [ext, dif_pos hU, dif_pos hT, hE]
        rw [Equiv.Finset.union_symm_right hST hT hU]
        rfl
      · have hU : p ∉ S ∪ T := by simp [hS, hT]
        rw [ext_of_not_mem H K1 hS, ext_of_not_mem H K2 hT, ext_of_not_mem H _ hU]
  rw [hprod, hext]
  ring

/-- Expectation over the empty set. -/
lemma pexp_empty (g : (ℕ → ℕ) → ℝ) : pexp H m ∅ g = g 0 := by
  unfold pexp
  rw [Fintype.sum_eq_single (fun p => absurd p.2 (Finset.notMem_empty _))]
  · simp only [univ_eq_empty, prod_empty, one_mul]
    congr 1
  · intro K hK
    exact absurd (funext fun p => absurd p.2 (Finset.notMem_empty _)) hK

/-- Expectation over a single coordinate. -/
lemma pexp_singleton (p : ℕ) (g : (ℕ → ℕ) → ℝ) :
    pexp H m {p} g = ∑ a : Fin (H + 1), m p a * g (fun x => if x = p then (a : ℕ) else 0) := by
  classical
  let e : (({p} : Finset ℕ) → Fin (H + 1)) ≃ Fin (H + 1) :=
    Equiv.funUnique ({p} : Finset ℕ) (Fin (H + 1))
  unfold pexp
  rw [← e.symm.sum_comp]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Fintype.prod_unique]
  congr 1
  refine congrArg g (funext fun x => ?_)
  by_cases hx : x = p
  · subst hx; simp [ext, e]
  · simp [ext, hx]

/-- `pexp` is linear-monotone: pointwise comparison on the reachable vectors. -/
lemma pexp_mono (S : Finset ℕ) (hm : ∀ p ∈ S, ∀ a, 0 ≤ m p a) {g g' : (ℕ → ℕ) → ℝ}
    (h : ∀ K, g K ≤ g' K) : pexp H m S g ≤ pexp H m S g' := by
  unfold pexp
  exact sum_le_sum fun K _ =>
    mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun p _ => hm p.1 p.2 _)

lemma pexp_nonneg (S : Finset ℕ) (hm : ∀ p ∈ S, ∀ a, 0 ≤ m p a) {g : (ℕ → ℕ) → ℝ}
    (h : ∀ K, 0 ≤ g K) : 0 ≤ pexp H m S g := by
  unfold pexp
  exact sum_nonneg fun K _ => mul_nonneg (prod_nonneg fun p _ => hm p.1 p.2 _) (h _)

lemma pexp_const_mul (S : Finset ℕ) (c : ℝ) (g : (ℕ → ℕ) → ℝ) :
    pexp H m S (fun K => c * g K) = c * pexp H m S g := by
  unfold pexp
  rw [mul_sum]
  exact sum_congr rfl fun K _ => by ring

lemma pexp_add (S : Finset ℕ) (g g' : (ℕ → ℕ) → ℝ) :
    pexp H m S (fun K => g K + g' K) = pexp H m S g + pexp H m S g' := by
  unfold pexp
  rw [← sum_add_distrib]
  exact sum_congr rfl fun K _ => by ring

/-- `pexp` only depends on `g` through vectors supported in `S` and bounded by `H`. -/
lemma pexp_congr (S : Finset ℕ) {g g' : (ℕ → ℕ) → ℝ}
    (h : ∀ K : ℕ → ℕ, (∀ p, p ∉ S → K p = 0) → (∀ p, K p ≤ H) → g K = g' K) :
    pexp H m S g = pexp H m S g' := by
  unfold pexp
  refine sum_congr rfl fun K _ => ?_
  rw [h _ (fun p hp => ext_of_not_mem H K hp) (ext_le H K)]

/-- Total mass. -/
lemma pexp_one (S : Finset ℕ) (hm : ∀ p ∈ S, ∑ a : Fin (H + 1), m p a = 1) :
    pexp H m S (fun _ => 1) = 1 := by
  classical
  unfold pexp
  simp only [mul_one]
  rw [← Fintype.prod_sum (fun (p : S) (a : Fin (H + 1)) => m p.1 a)]
  exact prod_eq_one fun p _ => hm p.1 p.2

/-- **Product rule.** A product of single-coordinate functions over `T` factorises. -/
theorem pexp_prod (T : Finset ℕ) (φ : ℕ → ℕ → ℝ) :
    pexp H m T (fun K => ∏ p ∈ T, φ p (K p)) =
      ∏ p ∈ T, ∑ a : Fin (H + 1), m p a * φ p a := by
  classical
  unfold pexp
  have : ∀ K : T → Fin (H + 1), (∏ p : T, m p.1 (K p)) * ∏ p ∈ T, φ p (ext H K p) =
      ∏ p : T, (m p.1 (K p) * φ p.1 (K p)) := by
    intro K
    rw [prod_mul_distrib]
    congr 1
    rw [← prod_coe_sort T]
    refine prod_congr rfl fun p _ => ?_
    simp [ext, p.2]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun (p : T) (a : Fin (H + 1)) => m p.1 a * φ p.1 a)]
  exact prod_coe_sort T (fun p => ∑ a : Fin (H + 1), m p a * φ p a)

/-- **Factorisation.** If `A` reads only coordinates in `S` and `Bf` only those in `T`
(disjoint), then `E[A · Bf] = E_S[A] · E_T[Bf]`. -/
theorem pexp_union_mul (S T : Finset ℕ) (hST : Disjoint S T) (A Bf : (ℕ → ℕ) → ℝ)
    (hA : ∀ K K' : ℕ → ℕ, (∀ p ∈ S, K p = K' p) → A K = A K')
    (hB : ∀ K K' : ℕ → ℕ, (∀ p ∈ T, K p = K' p) → Bf K = Bf K') :
    pexp H m (S ∪ T) (fun K => A K * Bf K) = pexp H m S A * pexp H m T Bf := by
  rw [pexp_union H m S T hST]
  unfold pexp
  rw [sum_mul]
  refine sum_congr rfl fun K1 _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun K2 _ => ?_
  have h1 : A (ext H K1 + ext H K2) = A (ext H K1) := by
    apply hA
    intro p hp
    simp [ext_of_not_mem H K2 (Finset.disjoint_left.1 hST hp)]
  have h2 : Bf (ext H K1 + ext H K2) = Bf (ext H K2) := by
    apply hB
    intro p hp
    simp [ext_of_not_mem H K1 (Finset.disjoint_right.1 hST hp)]
  rw [h1, h2]
  ring

end Ex

end SchroederCovering
