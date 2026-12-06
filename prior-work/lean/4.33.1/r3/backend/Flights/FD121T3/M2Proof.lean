module

public import Flights.FD121T3.Statements

/-!
# Proof of the finite M2 comparison (Stage 2)

This file proves `M2FiniteStatement` exactly as stated in `RequestProject/Statements.lean`.
That file is the accepted Stage 1 file, unchanged, SHA-256 `535b49cb…dba7`.

Proof outline:
* `hybridExpectation k` uses the original coordinates `i < k` and the aligned level variables
  for `i ≥ k`. Its value at `k = n` is the original expectation (`hybrid_top`). Its value at
  `k = 0` is `alignedExpectationFinite` (`hybrid_zero`).
* `hybrid_succ_le` replaces coordinate `k` by its level variable. Resampling that coordinate of
  the product level weight (`resample`) reduces the step to `core_step`, with the other level
  values fixed.
* `core_step`: sort the labels by decreasing cap. The convexity telescoping bound
  (`tele_bound`, from `convex_increment_mono`) bounds `h(load)` by `h 0` plus a sum of
  nonnegative increments that depend only on the earlier prefix. On the aligned side, with a
  shared level variable, the active labels form an initial segment, so the same telescoping is
  an equality. The cumulative level masses then give exactly the caps (`levelMass_cumsum`).
  The original side uses only the complete-prefix caps, through `capMul`. That lemma applies
  them with a nonnegative prefix-measurable multiplier and needs no conditional laws.
  Independence of the original coordinates is never used.
-/

public section

namespace SchroederCovering

open Finset

open Classical in
/-- Level masses are nonnegative at nonnegative levels. -/
lemma levelMass_nonneg' {T : Finset ℝ} {s : ℝ} (hs0 : 0 ≤ s) : 0 ≤ levelMass T s := by
  unfold levelMass
  rw [sub_nonneg]
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hs0
  · exact (Finset.mem_filter.1 hy).2.le

open Classical in
lemma levelMass_cumsum_base (T : Finset ℝ) (t : ℝ) (ht : t ∈ T)
    (hE : T.filter (· < t) = ∅) :
    ∑ s ∈ T, (if s ≤ t then levelMass T s else 0) = t := by
  rw [Finset.sum_eq_single t]
  · simp [levelMass, hE]
  · intro b hb hbt
    have hnb : ¬ b < t := fun h => by
      have : b ∈ T.filter (· < t) := Finset.mem_filter.2 ⟨hb, h⟩
      simp [hE] at this
    rw [if_neg]
    intro hle
    exact hnb (lt_of_le_of_ne hle hbt)
  · intro h; exact absurd ht h

open Classical in
/-- Cumulative level masses telescope: `∑_{s ∈ T, s ≤ t} levelMass T s = t` for `t ∈ T`. -/
lemma levelMass_cumsum (T : Finset ℝ) (hT : ∀ t ∈ T, 0 ≤ t) :
    ∀ t ∈ T, ∑ s ∈ T, (if s ≤ t then levelMass T s else 0) = t := by
  suffices H : ∀ N : ℕ, ∀ t ∈ T, (T.filter (· < t)).card ≤ N →
      ∑ s ∈ T, (if s ≤ t then levelMass T s else 0) = t by
    intro t ht; exact H _ t ht le_rfl
  intro N
  induction N with
  | zero =>
    intro t ht hc
    exact levelMass_cumsum_base T t ht (Finset.card_eq_zero.1 (Nat.le_zero.1 hc))
  | succ N ih =>
    intro t ht hc
    by_cases hE : T.filter (· < t) = ∅
    · exact levelMass_cumsum_base T t ht hE
    · have hne : (T.filter (· < t)).Nonempty := Finset.nonempty_iff_ne_empty.2 hE
      set p := (T.filter (· < t)).max' hne with hp
      have hpmem : p ∈ T.filter (· < t) := Finset.max'_mem _ _
      have hpT : p ∈ T := (Finset.mem_filter.1 hpmem).1
      have hpt : p < t := (Finset.mem_filter.1 hpmem).2
      have hp0 : 0 ≤ p := hT p hpT
      have hlm : levelMass T t = t - p := by
        unfold levelMass
        rw [Finset.max'_insert 0 _ hne, ← hp, max_eq_right hp0]
      have hsplit : ∀ s ∈ T, (if s ≤ t then levelMass T s else 0) =
          (if t = s then levelMass T s else 0) + (if s ≤ p then levelMass T s else 0) := by
        intro s hs
        by_cases hst : t = s
        · subst hst
          simp [not_le.2 hpt]
        · by_cases hsp : s ≤ p
          · simp [hst, hsp, hsp.trans hpt.le]
          · have : ¬ s ≤ t := by
              intro hle
              have hlt : s < t := lt_of_le_of_ne hle (Ne.symm hst)
              exact hsp (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hs, hlt⟩))
            simp [hst, hsp, this]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos ht, hlm]
      have hcard : (T.filter (· < p)).card ≤ N := by
        have hss : T.filter (· < p) ⊂ T.filter (· < t) := by
          refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨p, hpmem, ?_⟩
          · intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.trans hpt⟩
          · simp
        have := Finset.card_lt_card hss
        omega
      rw [ih p hpT hcard]
      ring

/-- Increments of a convex function increase along the interval. -/
lemma convex_increment_mono {W : ℝ} {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Icc 0 W) h)
    {x y d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) (hyd : y + d ≤ W) :
    h (x + d) - h x ≤ h (y + d) - h y := by
  rcases hd.lt_or_eq with hd | hd
  · rcases hxy.lt_or_eq with hxy | hxy
    · have hxs : x ∈ Set.Icc 0 W := ⟨hx, by linarith⟩
      have hys : y ∈ Set.Icc 0 W := ⟨by linarith, by linarith⟩
      have hxds : x + d ∈ Set.Icc 0 W := ⟨by linarith, by linarith⟩
      have hyds : y + d ∈ Set.Icc 0 W := ⟨by linarith, by linarith⟩
      have h1 := hconv.secant_mono (a := x) (x := x + d) (y := y + d) hxs hxds hyds
        (by linarith) (by linarith) (by linarith)
      have h2 := hconv.secant_mono (a := y + d) (x := x) (y := y) hyds hxs hys
        (by linarith) (by linarith) hxy.le
      have e1 : x + d - x = d := by ring
      have e2 : y - (y + d) = -d := by ring
      rw [e1] at h1
      rw [e2] at h2
      have e3 : (h x - h (y + d)) / (x - (y + d)) = (h (y + d) - h x) / (y + d - x) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [e3] at h2
      have h3 : (h (x + d) - h x) / d ≤ (h y - h (y + d)) / -d := h1.trans h2
      rw [div_neg, ← neg_div, neg_sub] at h3
      exact (div_le_div_iff_of_pos_right hd).1 h3
    · subst hxy; exact le_rfl
  · subst hd; simp

/-- Load of the labels strictly before `c` in the `key` order. -/
noncomputable def preLoad {L α : Type*} [Fintype L] [LinearOrder α] (key : L → α) (a : L → ℝ)
    (c : L) : ℝ :=
  ∑ d ∈ univ.filter (fun d => key d < key c), a d

/-- Increment of `h` when label `c` is added on top of all earlier labels. -/
noncomputable def teleIncr {L α : Type*} [Fintype L] [LinearOrder α] (key : L → α) (a : L → ℝ)
    (h : ℝ → ℝ) (c : L) : ℝ :=
  h (preLoad key a c + a c) - h (preLoad key a c)

/-- Telescoping bound (equality on initial segments of the order). -/
lemma tele_bound {L α : Type*} [Fintype L] [DecidableEq L] [LinearOrder α] (key : L → α)
    (hkey : Function.Injective key) (a : L → ℝ) (ha : ∀ c, 0 ≤ a c) (W : ℝ)
    (hW : ∑ c, a c ≤ W) (h : ℝ → ℝ) (hconv : ConvexOn ℝ (Set.Icc 0 W) h) (S : Finset L) :
    h (∑ c ∈ S, a c) ≤ h 0 + ∑ c ∈ S, teleIncr key a h c ∧
    ((∀ c ∈ S, ∀ d, key d < key c → d ∈ S) →
      h (∑ c ∈ S, a c) = h 0 + ∑ c ∈ S, teleIncr key a h c) := by
  induction S using Finset.induction_on_max_value key with
  | empty => simp
  | insert a0 s ha0 hmax ih =>
    have hsub : s ⊆ univ.filter (fun d => key d < key a0) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine lt_of_le_of_ne (hmax x hx) ?_
      intro hk
      exact ha0 (hkey hk ▸ hx)
    have hsum_le : ∑ c ∈ s, a c ≤ preLoad key a a0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ha i)
    have hnot : a0 ∉ univ.filter (fun d => key d < key a0) := by simp
    have htop : preLoad key a a0 + a a0 ≤ W := by
      have : ∑ d ∈ insert a0 (univ.filter (fun d => key d < key a0)), a d ≤ ∑ c, a c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ha i)
      rw [Finset.sum_insert hnot] at this
      unfold preLoad
      linarith
    have hs0 : 0 ≤ ∑ c ∈ s, a c := Finset.sum_nonneg (fun i _ => ha i)
    rw [Finset.sum_insert ha0, Finset.sum_insert ha0]
    refine ⟨?_, ?_⟩
    · have hinc := convex_increment_mono hconv hs0 hsum_le (ha a0) htop
      have := ih.1
      have e : teleIncr key a h a0 = h (preLoad key a a0 + a a0) - h (preLoad key a a0) := rfl
      rw [e, add_comm (a a0) (∑ x ∈ s, a x)]
      linarith
    · intro hdc
      have hdc' : ∀ c ∈ s, ∀ d, key d < key c → d ∈ s := by
        intro c hc d hd
        have hd' := hdc c (Finset.mem_insert_of_mem hc) d hd
        rcases Finset.mem_insert.1 hd' with rfl | hd'
        · exact absurd (lt_of_lt_of_le hd (hmax c hc)) (lt_irrefl _)
        · exact hd'
      have heq : s = univ.filter (fun d => key d < key a0) := by
        refine Finset.Subset.antisymm hsub ?_
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have := hdc a0 (Finset.mem_insert_self _ _) x hx
        rcases Finset.mem_insert.1 this with rfl | h'
        · exact absurd hx (lt_irrefl _)
        · exact h'
      have hpre : ∑ c ∈ s, a c = preLoad key a a0 := by rw [heq]; rfl
      have e : teleIncr key a h a0 = h (preLoad key a a0 + a a0) - h (preLoad key a a0) := rfl
      have := ih.2 hdc'
      rw [e, ← hpre, add_comm (a a0) (∑ x ∈ s, a x)]
      linarith

open Classical in
/-- **Conditional caps with a prefix-measurable nonnegative multiplier.** -/
lemma capMul {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : (∀ i, X i) → ℝ) (k : Fin n) (B : Finset (X k)) (ρ : ℝ)
    (hcap : ∀ y, prefixEventMass μ k y B ≤ ρ * prefixMass μ k y)
    (g : (∀ i, X i) → ℝ) (hg : ∀ ω, 0 ≤ g ω)
    (hgp : ∀ ω ω', AgreeBefore k ω ω' → g ω = g ω') :
    ∑ ω, μ ω * (if ω k ∈ B then g ω else 0) ≤ ρ * ∑ ω, μ ω * g ω := by
  set N : (∀ i, X i) → ℝ := fun ω => ((univ.filter (fun y => AgreeBefore k y ω)).card : ℝ)
    with hN
  have hNpos : ∀ ω, 0 < N ω := by
    intro ω
    simp only [hN, Nat.cast_pos, Finset.card_pos]
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have hNp : ∀ ω ω', AgreeBefore k ω ω' → N ω = N ω' := by
    intro ω ω' hω
    have hsets : univ.filter (fun y => AgreeBefore k y ω) =
        univ.filter (fun y => AgreeBefore k y ω') := by
      apply Finset.filter_congr
      intro y _
      constructor
      · intro hy j hj; exact (hω j hj).trans (hy j hj)
      · intro hy j hj; exact (hω j hj).symm.trans (hy j hj)
    simp only [hN, hsets]
  set g' : (∀ i, X i) → ℝ := fun ω => g ω / N ω with hg'
  have hg'nn : ∀ ω, 0 ≤ g' ω := fun ω => div_nonneg (hg ω) (hNpos ω).le
  have hrec : ∀ ω, ∑ y, (if AgreeBefore k y ω then g' y else 0) = g ω := by
    intro ω
    have : ∀ y, (if AgreeBefore k y ω then g' y else 0) =
        (if AgreeBefore k y ω then g' ω else 0) := by
      intro y
      split_ifs with hy
      · simp only [hg']
        rw [hgp y ω hy, hNp y ω hy]
      · rfl
    rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    show N ω * (g ω / N ω) = g ω
    rw [mul_div_cancel₀ _ (hNpos ω).ne']
  have key : ∑ y, g' y * prefixEventMass μ k y B ≤ ∑ y, g' y * (ρ * prefixMass μ k y) :=
    Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hcap y) (hg'nn y))
  have lhs : ∑ y, g' y * prefixEventMass μ k y B = ∑ ω, μ ω * (if ω k ∈ B then g ω else 0) := by
    simp only [prefixEventMass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [← hrec ω]
    by_cases hB : ω k ∈ B
    · simp only [hB, and_true, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs <;> ring
    · simp [hB]
  have rhs : ∑ y, g' y * (ρ * prefixMass μ k y) = ρ * ∑ ω, μ ω * g ω := by
    simp only [prefixMass, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [← hrec ω, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  rw [lhs, rhs] at key
  exact key

/-- Resampling one coordinate of a product weight. -/
lemma resample {n : ℕ} {β : Fin n → Type*} [∀ i, Fintype (β i)] (m : ∀ i, β i → ℝ) (k : Fin n)
    (hk : ∑ s, m k s = 1) (F : (∀ i, β i) → ℝ) :
    ∑ v, (∏ i, m i (v i)) * F v =
      ∑ v, (∏ i, m i (v i)) * ∑ s, m k s * F (Function.update v k s) := by
  classical
  have hkey : ∀ (v : ∀ i, β i) (s : β k), (∏ i, m i (v i)) * m k s =
      (∏ i, m i (Function.update v k s i)) * m k (v k) := by
    intro v s
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k)
        (fun i => m i (Function.update v k s i))]
    simp only [Function.update_self]
    have : ∏ x ∈ univ \ {k}, m x (Function.update v k s x) = ∏ x ∈ univ \ {k}, m x (v x) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have : i ≠ k := by simpa using hi
      rw [Function.update_of_ne this]
    rw [this]; ring
  let e : Equiv.Perm ((∀ i, β i) × β k) := Function.Involutive.toPerm
      (fun p => (Function.update p.1 k p.2, p.1 k)) (by intro p; simp)
  calc ∑ v, (∏ i, m i (v i)) * F v
      = ∑ p : (∀ i, β i) × β k, (∏ i, m i (p.1 i)) * m k p.2 * F p.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only
        rw [← Finset.sum_mul, ← Finset.mul_sum, hk, mul_one]
    _ = ∑ p : (∀ i, β i) × β k,
          (fun q : (∀ i, β i) × β k => (∏ i, m i (q.1 i)) * m k q.2 * F q.1) (e p) :=
        (Equiv.sum_comp e _).symm
    _ = ∑ v, (∏ i, m i (v i)) * ∑ s, m k s * F (Function.update v k s) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        change (∏ i, m i (Function.update v k s i)) * m k (v k) *
          F (Function.update v k s) = _
        rw [← hkey]; ring

open Classical in
/-- **One-coordinate replacement step.** Replacing coordinate `k` (whose events `B c` have
conditional caps `ρ c` given the complete prefix) by a shared level variable with
cumulative law `ρ ↦ ∑_{s ≤ ρ} m s` does not decrease `E h(load)`. -/
lemma core_step {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {L : Type*} [Fintype L]
    (μ : (∀ i, X i) → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (k : Fin n)
    (B : L → Finset (X k)) (ρ : L → ℝ)
    (hcap : ∀ c y, prefixEventMass μ k y (B c) ≤ ρ c * prefixMass μ k y)
    (T : Finset ℝ) (m : ℝ → ℝ) (hm1 : ∑ s ∈ T, m s = 1)
    (hmρ : ∀ c, ∑ s ∈ T, (if s ≤ ρ c then m s else 0) = ρ c)
    (a : L → (∀ i, X i) → ℝ) (ha : ∀ c ω, 0 ≤ a c ω)
    (hap : ∀ c ω ω', AgreeBefore k ω ω' → a c ω = a c ω')
    (W : ℝ) (haW : ∀ ω, ∑ c, a c ω ≤ W) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Icc 0 W)) (hconv : ConvexOn ℝ (Set.Icc 0 W) h) :
    ∑ ω, μ ω * h (∑ c, a c ω * (if ω k ∈ B c then 1 else 0)) ≤
      ∑ s ∈ T, m s * ∑ ω, μ ω * h (∑ c, a c ω * (if s ≤ ρ c then 1 else 0)) := by
  let key : L → Lex (ℝ × Fin (Fintype.card L)) := fun c => toLex (-(ρ c), Fintype.equivFin L c)
  have hkey : Function.Injective key := by
    intro c d hcd
    have := congrArg (fun z => (ofLex z).2) hcd
    exact (Fintype.equivFin L).injective this
  have hkey_le : ∀ c d, key d < key c → ρ c ≤ ρ d := by
    intro c d hdc
    rcases Prod.Lex.lt_iff.1 hdc with h1 | ⟨h1, _⟩
    · simp only [key, ofLex_toLex] at h1; linarith
    · simp only [key, ofLex_toLex] at h1; linarith
  -- increments
  let D : L → (∀ i, X i) → ℝ := fun c ω => teleIncr key (fun d => a d ω) h c
  have hD0 : ∀ c ω, 0 ≤ D c ω := by
    intro c ω
    simp only [D, teleIncr, sub_nonneg]
    have hpre0 : 0 ≤ preLoad key (fun d => a d ω) c :=
      Finset.sum_nonneg (fun i _ => ha i ω)
    have hnot : c ∉ univ.filter (fun d => key d < key c) := by simp
    have htop : preLoad key (fun d => a d ω) c + a c ω ≤ W := by
      have : ∑ d ∈ insert c (univ.filter (fun d => key d < key c)), a d ω ≤ ∑ d, a d ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ha i ω)
      rw [Finset.sum_insert hnot] at this
      have := haW ω
      unfold preLoad
      linarith
    exact hmono ⟨hpre0, by linarith [ha c ω]⟩ ⟨by linarith [ha c ω], htop⟩ (by linarith [ha c ω])
  have hDp : ∀ c ω ω', AgreeBefore k ω ω' → D c ω = D c ω' := by
    intro c ω ω' hω
    have : (fun d => a d ω) = (fun d => a d ω') := funext fun d => hap d ω ω' hω
    simp only [D, this]
  -- pointwise bound for the original coordinate
  have hpt : ∀ ω, h (∑ c, a c ω * (if ω k ∈ B c then 1 else 0)) ≤
      h 0 + ∑ c, (if ω k ∈ B c then D c ω else 0) := by
    intro ω
    have e1 : ∑ c, a c ω * (if ω k ∈ B c then 1 else 0) =
        ∑ c ∈ univ.filter (fun c => ω k ∈ B c), a c ω := by
      rw [Finset.sum_filter]; simp
    have e2 : ∑ c, (if ω k ∈ B c then D c ω else 0) =
        ∑ c ∈ univ.filter (fun c => ω k ∈ B c), D c ω := by
      rw [Finset.sum_filter]
    rw [e1, e2]
    exact (tele_bound key hkey (fun d => a d ω) (fun d => ha d ω) W (haW ω) h hconv _).1
  -- pointwise identity for the aligned coordinate
  have hal : ∀ ω, ∑ s ∈ T, m s * h (∑ c, a c ω * (if s ≤ ρ c then 1 else 0)) =
      h 0 + ∑ c, ρ c * D c ω := by
    intro ω
    have hs : ∀ s, h (∑ c, a c ω * (if s ≤ ρ c then 1 else 0)) =
        h 0 + ∑ c, (if s ≤ ρ c then D c ω else 0) := by
      intro s
      have e1 : ∑ c, a c ω * (if s ≤ ρ c then 1 else 0) =
          ∑ c ∈ univ.filter (fun c => s ≤ ρ c), a c ω := by
        rw [Finset.sum_filter]; simp
      have e2 : ∑ c, (if s ≤ ρ c then D c ω else 0) =
          ∑ c ∈ univ.filter (fun c => s ≤ ρ c), D c ω := by
        rw [Finset.sum_filter]
      rw [e1, e2]
      refine (tele_bound key hkey (fun d => a d ω) (fun d => ha d ω) W (haW ω) h hconv _).2 ?_
      intro c hc d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.trans (hkey_le c d hd)
    simp_rw [hs, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, hm1, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun c _ => ?_)
    calc _ = (∑ s ∈ T, if s ≤ ρ c then m s else 0) * D c ω := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          split_ifs <;> ring
      _ = ρ c * D c ω := by rw [hmρ c]
  calc ∑ ω, μ ω * h (∑ c, a c ω * (if ω k ∈ B c then 1 else 0))
      ≤ ∑ ω, μ ω * (h 0 + ∑ c, (if ω k ∈ B c then D c ω else 0)) :=
        Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ ω))
    _ = (∑ ω, μ ω) * h 0 + ∑ c, ∑ ω, μ ω * (if ω k ∈ B c then D c ω else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_mul, Finset.sum_comm (f := fun ω c => μ ω * _)]
    _ ≤ (∑ ω, μ ω) * h 0 + ∑ c, ρ c * ∑ ω, μ ω * D c ω := by
        gcongr with c
        exact capMul μ k (B c) (ρ c) (hcap c) (D c) (hD0 c) (hDp c)
    _ = ∑ ω, μ ω * (h 0 + ∑ c, ρ c * D c ω) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_mul, Finset.sum_comm (f := fun ω c => μ ω * _)]
        congr 1
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun ω _ => ?_))
        ring
    _ = ∑ s ∈ T, m s * ∑ ω, μ ω * h (∑ c, a c ω * (if s ≤ ρ c then 1 else 0)) := by
        simp_rw [← hal, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ω _ => Finset.sum_congr rfl (fun s _ => ?_))
        ring

section Hybrid

variable {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {L : Type*} [Fintype L]

lemma cap_mem_levelSet (r : L → Fin n → ℝ) (c : L) (i : Fin n) : r c i ∈ levelSet r i := by
  classical
  unfold levelSet
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩)

lemma levelSet_bounds (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) (i : Fin n) :
    ∀ t ∈ levelSet r i, 0 ≤ t ∧ t ≤ 1 := by
  classical
  intro t ht
  unfold levelSet at ht
  rcases Finset.mem_insert.1 ht with rfl | ht
  · norm_num
  · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 ht
    exact hr c i

lemma levelMass_cap (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) (i : Fin n)
    (t : ℝ) (ht : t ∈ levelSet r i) :
    ∑ s ∈ levelSet r i, (if s ≤ t then levelMass (levelSet r i) s else 0) = t :=
  levelMass_cumsum _ (fun t ht => (levelSet_bounds r hr i t ht).1) t ht

lemma levelMass_total (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) (i : Fin n) :
    ∑ s ∈ levelSet r i, levelMass (levelSet r i) s = 1 := by
  classical
  have h1 : (1 : ℝ) ∈ levelSet r i := by unfold levelSet; exact Finset.mem_insert_self _ _
  rw [← levelMass_cap r hr i 1 h1]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  rw [if_pos (levelSet_bounds r hr i s hs).2]

lemma levelMass_total_coe (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) (i : Fin n) :
    ∑ s : (levelSet r i : Set ℝ), levelMass (levelSet r i) s = 1 := by
  rw [Finset.sum_finset_coe (fun s => levelMass (levelSet r i) s), levelMass_total r hr i]

lemma levelWeight_nonneg (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1)
    (v : ∀ i, (levelSet r i : Set ℝ)) : 0 ≤ ∏ i, levelMass (levelSet r i) (v i) :=
  Finset.prod_nonneg (fun i _ => levelMass_nonneg' (levelSet_bounds r hr i _ (v i).2).1)

lemma levelWeight_total (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) :
    ∑ v : (∀ i, (levelSet r i : Set ℝ)), ∏ i, levelMass (levelSet r i) (v i) = 1 := by
  classical
  rw [← Fintype.prod_sum (fun i (s : (levelSet r i : Set ℝ)) => levelMass (levelSet r i) s)]
  exact Finset.prod_eq_one (fun i _ => levelMass_total_coe r hr i)

open Classical in
/-- Hybrid expectation: coordinates `i < k` original, coordinates `i ≥ k` aligned. -/
noncomputable def hybridExpectation (μ : (∀ i, X i) → ℝ) (A : L → ∀ i, Finset (X i))
    (r : L → Fin n → ℝ) (w : L → ℝ) (h : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ ω, μ ω * ∑ v : (∀ i, (levelSet r i : Set ℝ)), (∏ i, levelMass (levelSet r i) (v i)) *
    h (∑ c, w c * if (∀ i : Fin n, (i.val < k → ω i ∈ A c i) ∧
      (k ≤ i.val → ((v i : ℝ)) ≤ r c i)) then 1 else 0)

lemma hybrid_zero (μ : (∀ i, X i) → ℝ) (hμ : IsPMF μ) (A : L → ∀ i, Finset (X i))
    (r : L → Fin n → ℝ) (w : L → ℝ) (h : ℝ → ℝ) :
    hybridExpectation μ A r w h 0 = alignedExpectationFinite h w r := by
  classical
  unfold hybridExpectation alignedExpectationFinite
  simp only [Nat.not_lt_zero, false_imp_iff, true_and, zero_le, forall_const]
  rw [← Finset.sum_mul, hμ.2, one_mul]

lemma hybrid_top (μ : (∀ i, X i) → ℝ) (A : L → ∀ i, Finset (X i))
    (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1) (w : L → ℝ) (h : ℝ → ℝ) :
    hybridExpectation μ A r w h n = originalExpectation μ h w A := by
  classical
  unfold hybridExpectation originalExpectation originalLoad
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  congr 1
  have hc : ∀ v : (∀ i, (levelSet r i : Set ℝ)),
      (∑ c, w c * if (∀ i : Fin n, (i.val < n → ω i ∈ A c i) ∧
        (n ≤ i.val → ((v i : ℝ)) ≤ r c i)) then 1 else 0) =
      ∑ c, w c * if ∀ i, ω i ∈ A c i then 1 else 0 := by
    intro v
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    apply if_congr _ rfl rfl
    constructor
    · intro H i; exact (H i).1 i.isLt
    · intro H i; exact ⟨fun _ => H i, fun hi => absurd i.isLt (not_lt.2 hi)⟩
  simp_rw [hc]
  rw [← Finset.sum_mul, levelWeight_total r hr, one_mul]

lemma hybrid_succ_le (μ : (∀ i, X i) → ℝ) (hμ : IsPMF μ) (A : L → ∀ i, Finset (X i))
    (r : L → Fin n → ℝ) (hr : ∀ c i, 0 ≤ r c i ∧ r c i ≤ 1)
    (hcap : ConditionalPrefixCaps μ A r) (w : L → ℝ) (hw : ∀ c, 0 ≤ w c) (h : ℝ → ℝ)
    (hmono : MonotoneOn h (Set.Icc (0 : ℝ) (∑ c, w c)))
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (∑ c, w c)) h) (k : ℕ) (hk : k < n) :
    hybridExpectation μ A r w h (k + 1) ≤ hybridExpectation μ A r w h k := by
  classical
  let i₀ : Fin n := ⟨k, hk⟩
  let load : ℕ → (∀ i, X i) → (∀ i, (levelSet r i : Set ℝ)) → ℝ := fun j ω v =>
    ∑ c, w c * if (∀ i : Fin n, (i.val < j → ω i ∈ A c i) ∧
      (j ≤ i.val → ((v i : ℝ)) ≤ r c i)) then 1 else 0
  have swap : ∀ j, hybridExpectation μ A r w h j =
      ∑ v, (∏ i, levelMass (levelSet r i) (v i)) * ∑ ω, μ ω * h (load j ω v) := by
    intro j
    unfold hybridExpectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun ω _ => ?_))
    simp only [load]
    ring
  rw [swap, swap, resample (β := fun i => (levelSet r i : Set ℝ))
    (fun i (s : (levelSet r i : Set ℝ)) => levelMass (levelSet r i) s) i₀
    (levelMass_total_coe r hr i₀) (fun v => ∑ ω, μ ω * h (load k ω v))]
  refine Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_ (levelWeight_nonneg r hr v))
  let a : L → (∀ i, X i) → ℝ := fun c ω =>
    if (∀ i : Fin n, i.val < k → ω i ∈ A c i) ∧ (∀ i : Fin n, k < i.val → ((v i : ℝ)) ≤ r c i)
    then w c else 0
  have hi₀ : ∀ i : Fin n, i.val = k ↔ i = i₀ := fun i => by
    constructor
    · intro hi; exact Fin.ext hi
    · intro hi; rw [hi]
  have e1 : ∀ ω, load (k + 1) ω v = ∑ c, a c ω * (if ω i₀ ∈ A c i₀ then 1 else 0) := by
    intro ω
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hiff : (∀ i : Fin n, (i.val < k + 1 → ω i ∈ A c i) ∧
        (k + 1 ≤ i.val → ((v i : ℝ)) ≤ r c i)) ↔
        ((∀ i : Fin n, i.val < k → ω i ∈ A c i) ∧
          (∀ i : Fin n, k < i.val → ((v i : ℝ)) ≤ r c i)) ∧ ω i₀ ∈ A c i₀ := by
      constructor
      · intro H
        exact ⟨⟨fun i hi => (H i).1 (by omega), fun i hi => (H i).2 (by omega)⟩,
          (H i₀).1 (by simp [i₀])⟩
      · rintro ⟨⟨H1, H2⟩, H3⟩ i
        refine ⟨fun hi => ?_, fun hi => H2 i (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact H1 i hi
        · rw [(hi₀ i).1 hi]; exact H3
    by_cases hc : (∀ i : Fin n, (i.val < k + 1 → ω i ∈ A c i) ∧
        (k + 1 ≤ i.val → ((v i : ℝ)) ≤ r c i))
    · have H := hiff.1 hc
      rw [if_pos hc, if_pos H.2]
      simp only [a, if_pos H.1]
    · rw [if_neg hc]
      by_cases h1 : (∀ i : Fin n, i.val < k → ω i ∈ A c i) ∧
          (∀ i : Fin n, k < i.val → ((v i : ℝ)) ≤ r c i)
      · have h2 : ω i₀ ∉ A c i₀ := fun h2 => hc (hiff.2 ⟨h1, h2⟩)
        simp only [a, if_pos h1, if_neg h2, mul_zero]
      · simp only [a, if_neg h1]; ring
  have e2 : ∀ ω (s : (levelSet r i₀ : Set ℝ)), load k ω (Function.update v i₀ s) =
      ∑ c, a c ω * (if (s : ℝ) ≤ r c i₀ then 1 else 0) := by
    intro ω s
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hupd : ∀ i : Fin n, i ≠ i₀ →
        ((Function.update v i₀ s i : (levelSet r i : Set ℝ)) : ℝ) = (v i : ℝ) := by
      intro i hi; rw [Function.update_of_ne hi]
    have hiff : (∀ i : Fin n, (i.val < k → ω i ∈ A c i) ∧
        (k ≤ i.val → ((Function.update v i₀ s i : (levelSet r i : Set ℝ)) : ℝ) ≤ r c i)) ↔
        ((∀ i : Fin n, i.val < k → ω i ∈ A c i) ∧
          (∀ i : Fin n, k < i.val → ((v i : ℝ)) ≤ r c i)) ∧ (s : ℝ) ≤ r c i₀ := by
      constructor
      · intro H
        refine ⟨⟨fun i hi => (H i).1 hi, fun i hi => ?_⟩, ?_⟩
        · have hne : i ≠ i₀ := fun he => by rw [← hi₀] at he; omega
          rw [← hupd i hne]; exact (H i).2 hi.le
        · have := (H i₀).2 (by simp [i₀])
          rwa [Function.update_self] at this
      · rintro ⟨⟨H1, H2⟩, H3⟩ i
        refine ⟨fun hi => H1 i hi, fun hi => ?_⟩
        rcases hi.lt_or_eq with hi | hi
        · have hne : i ≠ i₀ := fun he => by rw [← hi₀] at he; omega
          rw [hupd i hne]; exact H2 i hi
        · have he : i = i₀ := (hi₀ i).1 hi.symm
          subst he
          rw [Function.update_self]; exact H3
    by_cases hc : (∀ i : Fin n, (i.val < k → ω i ∈ A c i) ∧
        (k ≤ i.val → ((Function.update v i₀ s i : (levelSet r i : Set ℝ)) : ℝ) ≤ r c i))
    · have H := hiff.1 hc
      rw [if_pos hc, if_pos H.2]
      simp only [a, if_pos H.1]
    · rw [if_neg hc]
      by_cases h1 : (∀ i : Fin n, i.val < k → ω i ∈ A c i) ∧
          (∀ i : Fin n, k < i.val → ((v i : ℝ)) ≤ r c i)
      · have h2 : ¬ (s : ℝ) ≤ r c i₀ := fun h2 => hc (hiff.2 ⟨h1, h2⟩)
        simp only [a, if_pos h1, if_neg h2, mul_zero]
      · simp only [a, if_neg h1]; ring
  simp_rw [e1, e2]
  rw [Finset.sum_finset_coe (fun s => levelMass (levelSet r i₀) s *
    ∑ ω, μ ω * h (∑ c, a c ω * (if s ≤ r c i₀ then 1 else 0))) (levelSet r i₀)]
  have ha : ∀ c ω, 0 ≤ a c ω := by
    intro c ω; simp only [a]; split_ifs
    · exact hw c
    · exact le_rfl
  have hap : ∀ c ω ω', AgreeBefore i₀ ω ω' → a c ω = a c ω' := by
    intro c ω ω' hω
    have hiff : (∀ i : Fin n, i.val < k → ω i ∈ A c i) ↔ (∀ i : Fin n, i.val < k → ω' i ∈ A c i) := by
      constructor
      · intro H i hi; rw [hω i (by simp [Fin.lt_def, i₀, hi])]; exact H i hi
      · intro H i hi; rw [← hω i (by simp [Fin.lt_def, i₀, hi])]; exact H i hi
    simp only [a, hiff]
  have haW : ∀ ω, ∑ c, a c ω ≤ ∑ c, w c := by
    intro ω
    refine Finset.sum_le_sum (fun c _ => ?_)
    simp only [a]; split_ifs
    · exact le_rfl
    · exact hw c
  exact core_step μ hμ.1 i₀ (fun c => A c i₀) (fun c => r c i₀) (fun c y => hcap c i₀ y)
    (levelSet r i₀) (levelMass (levelSet r i₀)) (levelMass_total r hr i₀)
    (fun c => levelMass_cap r hr i₀ _ (cap_mem_levelSet r c i₀)) a ha hap (∑ c, w c)
    haW h hmono hconv

end Hybrid

/-- **M2, finite-level form: PROVED.** This is exactly the accepted Stage 1 statement
`M2FiniteStatement`, with all of its hypotheses and its conclusion unchanged. -/
theorem m2FiniteStatement_holds : M2FiniteStatement := by
  intro n X _ _ L _ μ A r w h hμ hr hcap hw _ hmono hconv
  have H : ∀ k, k ≤ n → hybridExpectation μ A r w h k ≤ hybridExpectation μ A r w h 0 := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (hybrid_succ_le μ hμ A r hr hcap w hw h hmono hconv k (by omega)).trans
        (ih (by omega))
  rw [← hybrid_top μ A r hr w h, ← hybrid_zero μ hμ A r w h]
  exact H n le_rfl

end SchroederCovering
