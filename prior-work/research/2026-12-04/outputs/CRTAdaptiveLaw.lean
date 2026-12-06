import CRTStageTopology
import PhysicalDistortion

namespace PhysicalCRT

open PhysicalDistortion
open scoped BigOperators

variable {M : ℕ}

abbrev AxisKernels (M : ℕ) := (q : M.primeFactors) → EarlierAxes M q.val → Axis q → ℚ

def KernelsNonnegative (K : AxisKernels M) : Prop := ∀ q v x, 0 ≤ K q v x
def KernelsNormalized (K : AxisKernels M) : Prop := ∀ q v, ∑ x, K q v x = 1

noncomputable def stageWeight (K : AxisKernels M) : (i : ℕ) → EarlierAxes M i → ℚ
  | 0 => fun _ => 1
  | i + 1 => fun z =>
      if hi : i ∈ M.primeFactors then
        let q : M.primeFactors := ⟨i, hi⟩
        extend (stageWeight K i) (K q) (splitPrimeStage q z)
      else stageWeight K i (skipPrimeStage i hi z)

noncomputable def adaptiveLaw (K : AxisKernels M) (z : Axes M) : ℚ :=
  stageWeight K (M + 1) (prefixAxes (M + 1) z)

theorem mass_comap_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (w : Y → ℚ) (A : Y → Bool) :
    mass (fun x => w (e x)) (fun x => A (e x)) = mass w A :=
  e.sum_comp (fun y => if A y then w y else 0)

theorem stageWeight_nonneg (K : AxisKernels M) (hK : KernelsNonnegative K)
    (i : ℕ) (z : EarlierAxes M i) : 0 ≤ stageWeight K i z := by
  induction i with
  | zero => simp [stageWeight]
  | succ i ih =>
    unfold stageWeight
    split
    · exact mul_nonneg (ih _) (hK _ _ _)
    · exact ih _

/-- A normalized next kernel preserves the mass of every prior event,
whether or not the cutoff adds a prime. -/
theorem stageWeight_preserve_step (K : AxisKernels M) (hK : KernelsNormalized K)
    (i : ℕ) (A : EarlierAxes M i → Bool) :
    mass (stageWeight K (i+1)) (fun z => A (restrictEarlier (Nat.le_succ i) z)) =
      mass (stageWeight K i) A := by
  classical
  by_cases hi : i ∈ M.primeFactors
  · let q : M.primeFactors := ⟨i, hi⟩
    let : NeZero (q.val ^ M.factorization q.val) := coordinate_neZero q
    have hpush := mass_comap_equiv (splitPrimeStage q)
      (extend (stageWeight K i) (K q)) (fun v => A v.1)
    have h1 : stageWeight K (i+1) = fun z => extend (stageWeight K i) (K q) (splitPrimeStage q z) := by
      funext z
      simp only [stageWeight, dite_eq_left hi, q]
    rw [h1]
    exact hpush.trans (preserve_prefix _ _ _ (hK q))
  · have h1 : stageWeight K (i+1) = fun z => stageWeight K i (skipPrimeStage i hi z) := by
      funext z
      simp only [stageWeight, dite_eq_right hi]
    rw [h1]
    exact mass_comap_equiv (skipPrimeStage i hi) _ A

theorem stageWeight_preserve (K : AxisKernels M) (hK : KernelsNormalized K)
    {i j : ℕ} (hij : i ≤ j) (A : EarlierAxes M i → Bool) :
    mass (stageWeight K j) (fun z => A (restrictEarlier hij z)) = mass (stageWeight K i) A := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (stageWeight_preserve_step K hK k (fun z => A (restrictEarlier hk z))).trans ih

theorem stageWeight_normalized (K : AxisKernels M) (hK : KernelsNormalized K)
    (i : ℕ) : (∑ z, stageWeight K i z) = 1 := by
  have hp := stageWeight_preserve K hK (Nat.zero_le i) (fun _ => true)
  have hb : mass (stageWeight K 0) (fun _ => true) = 1 := by
    have h := mass_comap_equiv (initialEarlierAxes M) (fun _ : PUnit.{1} => (1 : ℚ)) (fun _ => true)
    simpa [stageWeight, mass] using h
  simpa [mass] using hp.trans hb

theorem adaptiveLaw_preserve (K : AxisKernels M) (hK : KernelsNormalized K)
    (i : ℕ) (hi : i ≤ M + 1) (A : EarlierAxes M i → Bool) :
    mass (adaptiveLaw K) (fun z => A (prefixAxes i z)) = mass (stageWeight K i) A :=
  (mass_comap_equiv (terminalEarlierAxes M).symm _ (fun y => A (restrictEarlier hi y))).trans
    (stageWeight_preserve K hK hi A)

theorem adaptiveLaw_normalized (K : AxisKernels M) (hK : KernelsNormalized K) :
    (∑ z, adaptiveLaw K z) = 1 := by
  exact ((terminalEarlierAxes M).symm.sum_comp (stageWeight K (M+1))).trans
    (stageWeight_normalized K hK (M+1))

theorem adaptiveLaw_nonneg (K : AxisKernels M) (hK : KernelsNonnegative K)
    (z : Axes M) : 0 ≤ adaptiveLaw K z := stageWeight_nonneg K hK _ _

/-- The exact local rectangle in the final law uses the selected kernel,
with the same earlier weight after any number of later stages. -/
theorem adaptiveLaw_rectangle (K : AxisKernels M) (hK : KernelsNormalized K)
    (q : M.primeFactors) (A : EarlierAxes M q.val → Bool)
    (B : EarlierAxes M q.val → Axis q → Bool) :
    mass (adaptiveLaw K) (fun z => A (prefixAxes q.val z) && B (prefixAxes q.val z) (z q)) =
      ∑ v, if A v then stageWeight K q.val v * mass (K q v) (B v) else 0 := by
  classical
  let E := fun v : EarlierAxes M (q.val+1) =>
    A (splitPrimeStage q v).1 && B (splitPrimeStage q v).1 (splitPrimeStage q v).2
  have hi : q.val+1 ≤ M+1 := Nat.succ_le_succ (Nat.le_of_mem_primeFactors q.property)
  have he : (fun z : Axes M => A (prefixAxes q.val z) && B (prefixAxes q.val z) (z q)) =
      (fun z => E (prefixAxes (q.val+1) z)) := by
    funext z
    simp only [E, splitPrimeStage_prefixAxes]
  have h1 : stageWeight K (q.val+1) = fun z =>
      extend (stageWeight K q.val) (K q) (splitPrimeStage q z) := by
    funext z
    simp only [stageWeight, dite_eq_left q.property]
  rw [he, adaptiveLaw_preserve K hK _ hi, h1]
  exact (mass_comap_equiv (splitPrimeStage q) _ (fun v => A v.1 && B v.1 v.2)).trans
    (rectangle _ _ _ _)

theorem adaptiveLaw_history_cell_cap (K : AxisKernels M) (hn : KernelsNormalized K)
    (hk : KernelsNonnegative K) (q : M.primeFactors) (v : EarlierAxes M q.val)
    (B : Axis q → Bool) (c : ℚ) (hc : mass (K q v) B ≤ c) :
    mass (adaptiveLaw K) (fun z => decide (prefixAxes q.val z = v) && B (z q)) ≤
      c * mass (adaptiveLaw K) (fun z => decide (prefixAxes q.val z = v)) := by
  classical
  rw [adaptiveLaw_rectangle K hn q (fun u => decide (u = v)) (fun _ => B),
    adaptiveLaw_preserve K hn q.val
      ((Nat.le_of_mem_primeFactors q.property).trans (Nat.le_succ _))
        (fun u => decide (u = v))]
  change (∑ u, if (decide (u = v)) = true then stageWeight K q.val u * mass (K q u) B else 0) ≤
    c * ∑ u, if (decide (u = v)) = true then stageWeight K q.val u else 0
  simp only [decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left hc (stageWeight_nonneg K hk _ _)

theorem stageWeight_zero_lift (K : AxisKernels M) {i j : ℕ} (hij : i ≤ j) :
    ∀ z : EarlierAxes M j, stageWeight K i (restrictEarlier hij z) = 0 → stageWeight K j z = 0 := by
  induction j, hij using Nat.le_induction with
  | base => intro z hz; exact hz
  | succ j hj ih =>
    intro z hz
    have hprev : stageWeight K j (restrictEarlier (Nat.le_succ j) z) = 0 := ih _ hz
    by_cases hm : j ∈ M.primeFactors
    · simp only [stageWeight, dite_eq_left hm, extend]
      change stageWeight K j (restrictEarlier (Nat.le_succ j) z) * _ = 0
      simp [hprev]
    · simp only [stageWeight, dite_eq_right hm]
      exact hprev

theorem adaptiveLaw_pure_zero (K : AxisKernels M) (q : M.primeFactors)
    (pure : Axis q → Bool) (hzero : ∀ v x, pure x = true → K q v x = 0)
    (z : Axes M) (hz : pure (z q) = true) : adaptiveLaw K z = 0 := by
  have hP : stageWeight K (q.val+1) (prefixAxes (q.val+1) z) = 0 := by
    simp only [stageWeight, dite_eq_left q.property]
    change extend (stageWeight K q.val) (K q) (splitPrimeStage q (prefixAxes (q.val+1) z)) = 0
    simp only [splitPrimeStage_prefixAxes, extend, hzero _ _ hz, mul_zero]
  exact stageWeight_zero_lift K (Nat.succ_le_succ (Nat.le_of_mem_primeFactors q.property))
    (prefixAxes (M+1) z) hP

#print axioms stageWeight_preserve
#print axioms adaptiveLaw_normalized
#print axioms adaptiveLaw_rectangle
#print axioms adaptiveLaw_history_cell_cap
#print axioms adaptiveLaw_pure_zero

end PhysicalCRT

