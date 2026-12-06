module

public import Flights.FD121T3.Statements

/-!
# Sequential (prefix-dependent) kernels on a finite product

Generic helper facts used by the M1 proofs. A family of stage factors `f j ω x` that depends on
`ω` only through the complete prefix `ω_{<j}` and sums to `1` in `x` defines a probability law
`∏_j f j ω (ω j)`, whose complete-prefix marginals are the partial products.
-/

@[expose] public section

namespace SchroederCovering

namespace SeqKernel

open Finset

variable {n : ℕ} {X : Fin n → Type*}

/-- `ω` agrees with `y` at all coordinates of index `< k`. -/
def AgreeLt (k : ℕ) (y ω : ∀ j, X j) : Prop := ∀ j : Fin n, j.val < k → ω j = y j

/-- Partial product over coordinates of index `< k`. -/
noncomputable def partProd (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (k : ℕ) (ω : ∀ i, X i) : ℝ :=
  ∏ i ∈ univ.filter (fun i : Fin n => i.val < k), f i ω (ω i)

/-- Prefix dependence of the stage factors. -/
def PrefixDep (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) : Prop :=
  ∀ j ω ω' x, AgreeBefore j ω ω' → f j ω x = f j ω' x

lemma agreeLt_succ_update (j : Fin n) (y ω : ∀ j, X j) (x : X j) :
    AgreeLt (j.val + 1) (Function.update y j x) ω ↔ AgreeLt j.val y ω ∧ ω j = x := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have hne : i ≠ j := fun h' => by subst h'; simp at hi
      rw [h i (by omega), Function.update_of_ne hne]
    · rw [h j (by simp)]; simp
  · rintro ⟨h1, h2⟩ i hi
    by_cases hij : i = j
    · subst hij; simp [h2]
    · have : i.val ≠ j.val := fun h' => hij (Fin.ext h')
      rw [Function.update_of_ne hij, h1 i (by omega)]

lemma partProd_succ (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (j : Fin n)
    (ω : ∀ i, X i) :
    partProd f (j.val + 1) ω = partProd f j.val ω * f j ω (ω j) := by
  unfold partProd
  have : univ.filter (fun i : Fin n => i.val < j.val + 1) =
      insert j (univ.filter (fun i : Fin n => i.val < j.val)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (h | h)
      · subst h; simp
      · omega
  rw [this, prod_insert (by simp), mul_comm]

lemma partProd_congr (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f) (k : ℕ)
    (ω ω' : ∀ i, X i) (h : AgreeLt k ω ω') : partProd f k ω = partProd f k ω' := by
  unfold partProd
  refine prod_congr rfl (fun i hi => ?_)
  have hi' : i.val < k := (mem_filter.1 hi).2
  rw [h i hi']
  exact hf i ω ω' _ (fun j hj => h j (lt_trans hj hi'))

lemma agreeLt_update (j : Fin n) (y : ∀ j, X j) (x : X j) :
    AgreeLt j.val y (Function.update y j x) := by
  intro i hi
  have hne : i ≠ j := fun h' => by subst h'; simp at hi
  rw [Function.update_of_ne hne]

/-- **Prefix-sum lemma.** The mass of the complete prefix atom of `y` through coordinate `k`
is the partial product at `y`. -/
lemma prefix_sum [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f)
    (hnorm : ∀ j ω, ∑ x, f j ω x = 1) :
    ∀ m k, k + m = n → ∀ y : ∀ i, X i,
      ∑ ω, (open Classical in if AgreeLt k y ω then partProd f n ω else 0) = partProd f k y := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk y
    simp only [Nat.add_zero] at hk
    subst hk
    rw [Finset.sum_eq_single y]
    · simp [AgreeLt]
    · intro ω _ hω
      rw [if_neg]
      intro h
      exact hω (funext fun j => h j j.2)
    · simp
  | succ m ih =>
    intro k hk y
    have hkn : k < n := by omega
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.val = k := ⟨⟨k, hkn⟩, rfl⟩
    have step : ∀ ω : ∀ i, X i, (if AgreeLt j.val y ω then partProd f n ω else 0) =
        ∑ x : X j, if AgreeLt (j.val + 1) (Function.update y j x) ω then partProd f n ω else 0 := by
      intro ω
      simp_rw [agreeLt_succ_update j y ω]
      by_cases hω : AgreeLt j.val y ω
      · rw [if_pos hω, Finset.sum_eq_single (ω j)]
        · simp [hω]
        · intro x _ hx; rw [if_neg]; rintro ⟨_, h⟩; exact hx h.symm
        · simp
      · rw [if_neg hω]; symm; apply Finset.sum_eq_zero; intro x _; rw [if_neg]; tauto
    simp_rw [step]
    rw [Finset.sum_comm]
    simp_rw [ih (j.val + 1) (by omega)]
    simp_rw [partProd_succ f j]
    have h1 : ∀ x : X j, partProd f j.val (Function.update y j x) = partProd f j.val y :=
      fun x => (partProd_congr f hf j.val _ _ (agreeLt_update j y x)).symm
    have h2 : ∀ x : X j, f j (Function.update y j x) (Function.update y j x j) = f j y x := by
      intro x
      rw [Function.update_self]
      exact (hf j y _ x (fun i hi => agreeLt_update j y x i (Fin.lt_def.1 hi))).symm
    simp_rw [h1, h2, ← Finset.mul_sum, hnorm, mul_one]

/-- The full product law is normalised. -/
lemma total_sum [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f)
    (hnorm : ∀ j ω, ∑ x, f j ω x = 1) (y : ∀ i, X i) :
    ∑ ω, partProd f n ω = 1 := by
  have := prefix_sum f hf hnorm n 0 (by simp) y
  simp only [AgreeLt, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, if_true] at this
  rw [this]; simp [partProd]

/-- Complete prefix atom of `y` before coordinate `j`. -/
lemma prefix_atom [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f)
    (hnorm : ∀ j ω, ∑ x, f j ω x = 1) (j : Fin n) (y : ∀ i, X i) :
    ∑ ω, (open Classical in if AgreeLt j.val y ω then partProd f n ω else 0) =
      partProd f j.val y :=
  prefix_sum f hf hnorm (n - j.val) j.val (by omega) y

/-- One-step extension of the prefix atom by an event `B` at coordinate `j`. -/
lemma prefix_event [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f)
    (hnorm : ∀ j ω, ∑ x, f j ω x = 1) (j : Fin n) (y : ∀ i, X i) (B : Finset (X j)) :
    ∑ ω, (open Classical in if AgreeLt j.val y ω ∧ ω j ∈ B then partProd f n ω else 0) =
      partProd f j.val y * ∑ x ∈ B, f j y x := by
  classical
  have step : ∀ ω : ∀ i, X i, (if AgreeLt j.val y ω ∧ ω j ∈ B then partProd f n ω else 0) =
      ∑ x ∈ B, if AgreeLt (j.val + 1) (Function.update y j x) ω then partProd f n ω else 0 := by
    intro ω
    simp_rw [agreeLt_succ_update j y ω]
    by_cases hω : AgreeLt j.val y ω ∧ ω j ∈ B
    · rw [if_pos hω, Finset.sum_eq_single (ω j)]
      · simp [hω.1]
      · intro x _ hx; rw [if_neg]; rintro ⟨_, h⟩; exact hx h.symm
      · intro h; exact absurd hω.2 h
    · rw [if_neg hω]; symm; apply Finset.sum_eq_zero; intro x hx; rw [if_neg]
      rintro ⟨h1, h2⟩; exact hω ⟨h1, h2 ▸ hx⟩
  simp_rw [step]
  rw [Finset.sum_comm]
  simp_rw [prefix_sum f hf hnorm (n - (j.val + 1)) (j.val + 1) (by omega)]
  simp_rw [partProd_succ f j]
  have h1 : ∀ x : X j, partProd f j.val (Function.update y j x) = partProd f j.val y :=
    fun x => (partProd_congr f hf j.val _ _ (agreeLt_update j y x)).symm
  have h2 : ∀ x : X j, f j (Function.update y j x) (Function.update y j x j) = f j y x := by
    intro x
    rw [Function.update_self]
    exact (hf j y _ x (fun i hi => agreeLt_update j y x i (Fin.lt_def.1 hi))).symm
  simp_rw [h1, h2, ← Finset.mul_sum]

/-- Averaging over the value of coordinate `j`. -/
lemma sum_update_sum [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (j : Fin n) (G : (∀ i, X i) → ℝ) :
    ∑ ω : (∀ i, X i), ∑ x : X j, G (Function.update ω j x) =
      (Fintype.card (X j) : ℝ) * ∑ ω, G ω := by
  classical
  let e := Equiv.piSplitAt j X
  have hupd : ∀ (ω : ∀ i, X i) (x : X j),
      Function.update ω j x = e.symm (x, (e ω).2) := by
    intro ω x
    funext i
    by_cases hi : i = j
    · subst hi; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hi]
  simp_rw [hupd]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_comm]

/-- **One-step integration.** If `Ψ` ignores coordinate `j`, then integrating the stage-`j`
factor against `Ψ` and a test function `G` amounts to a uniform average over coordinate `j`. -/
lemma one_step [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f) (j : Fin n)
    (Ψ G : (∀ i, X i) → ℝ) (hΨ : ∀ ω x, Ψ (Function.update ω j x) = Ψ ω) :
    (∑ ω, Ψ ω * f j ω (ω j) * G ω) * (Fintype.card (X j) : ℝ) =
      ∑ ω, Ψ ω * ∑ x, f j ω x * G (Function.update ω j x) := by
  classical
  rw [mul_comm, ← sum_update_sum j (fun ω => Ψ ω * f j ω (ω j) * G ω)]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hΨ, Function.update_self]
  have : f j (Function.update ω j x) x = f j ω x := by
    refine (hf j ω _ x (fun i hi => ?_)).symm
    exact Function.update_of_ne (ne_of_lt hi) _ _
  rw [this]; ring

/-- Product of the coordinate cardinalities at indices `≥ k`. -/
noncomputable def cardFrom (X : Fin n → Type*) [∀ i, Fintype (X i)] (k : ℕ) : ℝ :=
  ∏ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), (Fintype.card (X i) : ℝ)

lemma cardFrom_succ [∀ i, Fintype (X i)] (j : Fin n) :
    cardFrom X j.val = (Fintype.card (X j) : ℝ) * cardFrom X (j.val + 1) := by
  unfold cardFrom
  have : univ.filter (fun i : Fin n => j.val ≤ i.val) =
      insert j (univ.filter (fun i : Fin n => j.val + 1 ≤ i.val)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h; rcases Nat.lt_or_eq_of_le h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h.symm)
    · rintro (h | h)
      · subst h; simp
      · omega
  rw [this, prod_insert (by simp)]

/-- **Tower property.** For a test function depending only on coordinates `< k`, the full law
and the partial product give the same average, up to the constant `cardFrom k`. -/
lemma tower [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : ∀ j : Fin n, (∀ i, X i) → X j → ℝ) (hf : PrefixDep f)
    (hnorm : ∀ j ω, ∑ x, f j ω x = 1) :
    ∀ m k, k + m = n → ∀ Φ : (∀ i, X i) → ℝ, (∀ ω ω', AgreeLt k ω ω' → Φ ω = Φ ω') →
      (∑ ω, partProd f n ω * Φ ω) * cardFrom X k = ∑ ω, partProd f k ω * Φ ω := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk Φ _
    simp only [Nat.add_zero] at hk
    subst hk
    have : cardFrom X k = 1 := by
      unfold cardFrom
      apply Finset.prod_eq_one
      intro i hi
      have := (mem_filter.1 hi).2
      omega
    rw [this, mul_one]
  | succ m ih =>
    intro k hk Φ hΦ
    have hkn : k < n := by omega
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.val = k := ⟨⟨k, hkn⟩, rfl⟩
    have hΦ' : ∀ ω ω', AgreeLt (j.val + 1) ω ω' → Φ ω = Φ ω' :=
      fun ω ω' h => hΦ ω ω' (fun i hi => h i (by omega))
    rw [cardFrom_succ j, mul_comm (Fintype.card _ : ℝ), ← mul_assoc,
      ih (j.val + 1) (by omega) Φ hΦ']
    simp_rw [partProd_succ f j]
    have hΨ : ∀ ω x, partProd f j.val (Function.update ω j x) = partProd f j.val ω := by
      intro ω x
      rw [partProd_congr f hf j.val ω (Function.update ω j x) (agreeLt_update j ω x)]
    have := one_step f hf j (fun ω => partProd f j.val ω) Φ hΨ
    rw [this]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hc : ∀ x : X j, Φ (Function.update ω j x) = Φ ω := fun x =>
      (hΦ ω _ (agreeLt_update j ω x)).symm
    simp_rw [hc, ← Finset.sum_mul, hnorm, one_mul]

lemma cardFrom_pos [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (k : ℕ) : 0 < cardFrom X k := by
  unfold cardFrom
  apply Finset.prod_pos
  intro i _
  exact_mod_cast Fintype.card_pos

end SeqKernel

end SchroederCovering
