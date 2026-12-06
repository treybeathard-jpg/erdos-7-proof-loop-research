import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Rational allocation on the three pieces of a single missing-7 fibre.
The input inequalities concern the original Haar masses. A covering system
and the later prime stages are outside this statement. -/
namespace MissingSevenMass

private theorem realizeMass (area mass : ℚ) (ha : 0 ≤ area)
    (hm : 0 ≤ mass) (hcap : mass ≤ (3/2) * area) :
    ∃ density : ℚ, 0 ≤ density ∧ density ≤ 3/2 ∧ density * area = mass := by
  rcases eq_or_lt_of_le ha with h | h
  · subst area
    have hz : mass = 0 := by linarith
    exact ⟨0, by norm_num, by norm_num, by simp [hz]⟩
  · exact ⟨mass / area, div_nonneg hm ha, (div_le_iff₀ h).2 hcap,
      div_mul_cancel₀ _ (ne_of_gt h)⟩

/-- Assign constant densities to good and deleted-but-allowed points and zero
to forbidden points. The same normalized law attains minimum deletion loss
and satisfies the surviving-mass bound. -/
theorem allocate (u g d R : ℚ) (s : ℕ)
    (hg : 0 ≤ g) (hd : 0 ≤ d) (hpartition : u + g + d = 1)
    (hforbidden : u ≤ 1/42)
    (hgoodLower : 1 - 1/42 - (s : ℚ)/7 - R/6 ≤ g)
    (hgoodUpper : g ≤ 1 - (s : ℚ)/7) :
    ∃ a b : ℚ, (0 ≤ a ∧ a ≤ 3/2) ∧ (0 ≤ b ∧ b ≤ 3/2) ∧
      a*g + b*d = 1 ∧
      b*d = max 0 (1 - (3/2)*g) ∧
      b*d ≤ max 0 ((R + 6*(s : ℚ)/7 - 13/7)/4) ∧
      a*g ≤ min 1 (3*(7 - (s : ℚ))/14) ∧
      (∀ x y : ℚ, x ≤ 3/2 → 0 ≤ y → x*g + y*d = 1 → b*d ≤ y*d) := by
  let kept := min 1 ((3/2 : ℚ)*g)
  have keptNonneg : 0 ≤ kept := le_min (by norm_num) (mul_nonneg (by norm_num) hg)
  have keptOne : kept ≤ 1 := min_le_left _ _
  have keptCap : kept ≤ (3/2)*g := min_le_right _ _
  have lostNonneg : 0 ≤ 1 - kept := by linarith
  have lostEq : 1 - kept = max 0 (1 - (3/2)*g) := by
    rcases le_total 1 ((3/2 : ℚ)*g) with h | h
    · simp [kept, min_eq_left h, max_eq_left (by linarith : 1 - (3/2)*g ≤ 0)]
    · simp [kept, min_eq_right h, max_eq_right (by linarith : 0 ≤ 1 - (3/2)*g)]
  have lostCap : 1 - kept ≤ (3/2)*d := by
    rw [lostEq]
    exact max_le (mul_nonneg (by norm_num) hd) (by linarith)
  obtain ⟨a, ha₀, ha₁, ha⟩ := realizeMass g kept hg keptNonneg keptCap
  obtain ⟨b, hb₀, hb₁, hb⟩ := realizeMass d (1-kept) hd lostNonneg lostCap
  refine ⟨a, b, ⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩, by linarith [ha, hb],
    hb.trans lostEq, ?_, ?_, ?_⟩
  · rw [hb, lostEq]
    exact max_le_max_left _ (by linarith)
  · rw [ha]
    exact le_min keptOne (by linarith)
  · intro x y hx hy hn
    rw [hb, lostEq]
    have hxg := mul_le_mul_of_nonneg_right hx hg
    exact max_le (mul_nonneg hy hd) (by linarith)

def zeroAtom (s : ℕ) : ℚ := min 1 (3*(7-(s : ℚ))/14) - 3/14

inductive Piece where
  | forbidden | good | deleted
  deriving DecidableEq

def mass {ι : Type*} [Fintype ι] (w : ι → ℚ) (part : ι → Piece) (p : Piece) : ℚ :=
  ∑ i, if part i = p then w i else 0

/-- The three rational masses can come from the actual atoms of a finite
fibre. Return one density on those same atoms for both inequalities. -/
theorem finiteFibre {ι : Type*} [Fintype ι] (w : ι → ℚ) (part : ι → Piece)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1) (s : ℕ) (R : ℚ)
    (hu : mass w part .forbidden ≤ 1/42)
    (hl : 1 - 1/42 - (s : ℚ)/7 - R/6 ≤ mass w part .good)
    (hh : mass w part .good ≤ 1 - (s : ℚ)/7) :
    ∃ k : ι → ℚ, (∀ i, 0 ≤ k i ∧ k i ≤ 3/2) ∧
      (∀ i, part i = .forbidden → k i = 0) ∧ (∑ i, k i * w i) = 1 ∧
      mass (fun i => k i * w i) part .deleted ≤ max 0 ((R + 6*(s : ℚ)/7 - 13/7)/4) ∧
      mass (fun i => k i * w i) part .good ≤ min 1 (3*(7-(s : ℚ))/14) := by
  have nonneg (p : Piece) : 0 ≤ mass w part p := by
    unfold mass
    exact Finset.sum_nonneg fun i _ => by split <;> simp [hw]
  have partition (v : ι → ℚ) :
      mass v part .forbidden + mass v part .good + mass v part .deleted = ∑ i, v i := by
    simp only [mass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases part i <;> simp
  obtain ⟨a,b,ha,hb,hab,_,hdel,hgood,_⟩ :=
    allocate _ _ _ R s (nonneg _) (nonneg _) ((partition w).trans hnorm) hu hl hh
  let factor : Piece → ℚ
    | .forbidden => 0
    | .good => a
    | .deleted => b
  let k := fun i => factor (part i)
  have scaled (p : Piece) : mass (fun i => k i * w i) part p = factor p * mass w part p := by
    simp only [mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : part i = p <;> simp [k, h]
  refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases h : part i <;> norm_num [k, h, factor, ha, hb]
  · intro i hi
    simp [k, hi, factor]
  · rw [← partition (fun i => k i * w i), scaled, scaled, scaled]
    simpa [factor] using hab
  · simpa only [scaled, factor] using hdel
  · simpa only [scaled, factor] using hgood

/-- The unused geometric tail is included even when there are no deep rows. -/
theorem pureTail (n : ℕ) :
    (∑ j ∈ Finset.range n, (1/7 : ℚ)^(j+2)) + (1/7 : ℚ)^n / 42 = 1/42 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have step : (1/7 : ℚ)^(n+2) + (1/7 : ℚ)^(n+1)/42 = (1/7 : ℚ)^n/42 := by
      rw [pow_add, pow_succ]
      ring
    simpa only [step] using ih

def eventMass {ι : Type*} [Fintype ι] (w : ι → ℚ) (event : ι → Bool) : ℚ :=
  ∑ i, if event i then w i else 0

/-- One pure cylinder at most per depth, with overlaps permitted. Missing
depths may be empty. Each depth budget is supplied by its Haar cylinder size. -/
theorem pureUnion {ι : Type*} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (n : ℕ) (row : ℕ → ι → Bool)
    (hrow : ∀ j < n, eventMass w (row j) ≤ (1/7 : ℚ)^(j+2)) :
    eventMass w (fun i => (List.range n).any (fun j => row j i)) ≤ 1/42 := by
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.range n, if row j i then w i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split
      next hit =>
        obtain ⟨j, hj, hij⟩ := List.any_eq_true.mp hit
        have hm : j ∈ Finset.range n := Finset.mem_range.mpr (List.mem_range.mp hj)
        calc
          w i = (if row j i then w i else 0) := by simp [hij]
          _ ≤ _ := Finset.single_le_sum (f := fun j => if row j i then w i else (0:ℚ))
            (fun j _ => by split <;> simp [hw]) hm
      next => exact Finset.sum_nonneg fun j _ => by split <;> simp [hw]
    _ = ∑ j ∈ Finset.range n, eventMass w (row j) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range n, (1/7 : ℚ)^(j+2) :=
      Finset.sum_le_sum fun j hj => hrow j (Finset.mem_range.mp hj)
    _ ≤ 1/42 := by
      have h := pureTail n
      have ht : (0:ℚ) ≤ (1/7:ℚ)^n / 42 := div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
      linarith

def classify (u padded other : Bool) : Piece :=
  if u then .forbidden else if padded || other then .deleted else .good

/-- Conditional on the actual cylinder-size bounds and the chosen padded
digits, one law works for the actual union, even if the events intersect. -/
theorem missingSevenFibre {ι : Type*} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (n s : ℕ) (R : ℚ)
    (row : ℕ → ι → Bool) (padded other : ι → Bool)
    (hrow : ∀ j < n, eventMass w (row j) ≤ (1/7 : ℚ)^(j+2))
    (hp : eventMass w padded = (s : ℚ)/7) (hb : eventMass w other ≤ R/6) :
    let forbidden := fun i => (List.range n).any (fun j => row j i)
    let part := fun i => classify (forbidden i) (padded i) (other i)
    ∃ k : ι → ℚ, (∀ i, 0 ≤ k i ∧ k i ≤ 3/2) ∧
      (∀ i, part i = .forbidden → k i = 0) ∧ (∑ i, k i * w i) = 1 ∧
      mass (fun i => k i * w i) part .deleted ≤ max 0 ((R + 6*(s : ℚ)/7 - 13/7)/4) ∧
      mass (fun i => k i * w i) part .good ≤ min 1 (3*(7-(s : ℚ))/14) := by
  intro u part
  have hue : eventMass w u ≤ 1/42 := pureUnion w hw n row hrow
  have he : mass w part .forbidden = eventMass w u := by
    apply Finset.sum_congr rfl
    intro i _
    change (if classify (u i) (padded i) (other i) = .forbidden then w i else 0) = _
    cases u i <;> cases padded i <;> cases other i <;> rfl
  have unionBound : 1 ≤ mass w part .good + eventMass w u + eventMass w padded + eventMass w other := by
    rw [← hnorm]
    simp only [mass, eventMass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change w i ≤ (if classify (u i) (padded i) (other i) = .good then w i else 0) + _ + _ + _
    have := hw i
    cases u i <;> cases padded i <;> cases other i <;> simp [classify] <;> linarith
  have disjoint : mass w part .good + eventMass w padded ≤ 1 := by
    rw [← hnorm]
    simp only [mass, eventMass, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change (if classify (u i) (padded i) (other i) = .good then w i else 0) + _ ≤ w i
    cases u i <;> cases padded i <;> cases other i <;> simp [classify, hw]
  apply finiteFibre w part hw hnorm s R (he.trans_le hue)
  · linarith
  · linarith

/-- At the first five counts, subtract the first nested tail from the total
mass envelope to obtain its artificial zero-depth atom. -/
theorem zeroAtomTable :
    (zeroAtom 0, zeroAtom 1, zeroAtom 2, zeroAtom 3, zeroAtom 4) =
    ((11/14 : ℚ), 11/14, 11/14, 9/14, 6/14) := by
  norm_num [zeroAtom, min_def]

end MissingSevenMass

#print axioms MissingSevenMass.allocate
#print axioms MissingSevenMass.finiteFibre
#print axioms MissingSevenMass.missingSevenFibre
#print axioms MissingSevenMass.zeroAtomTable
