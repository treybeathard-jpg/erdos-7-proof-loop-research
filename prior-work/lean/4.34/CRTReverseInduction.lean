import CRTStageScoreBridge
import Mathlib.Data.List.Sort

open scoped BigOperators

namespace CRTReverseInduction

open CoverCRTProjection PhysicalDistortion PhysicalCRT CRTPureCapBridge CRTMixedStageBridge
open CRTStageScoreBridge PhysicalConvex

/-! ## Section 1: Concrete Nested Rational Product Space up to cutoff `i` -/

/-- Single auxiliary coordinate space at index `i`: `Fin (D ⟨i, hi⟩)` if `i ∈ M.primeFactors`,
otherwise `PUnit`. -/
def AuxAxis (M : ℕ) (D : M.primeFactors → ℕ) (i : ℕ) : Type :=
  if hi : i ∈ M.primeFactors then Fin (D ⟨i, hi⟩) else PUnit

def auxAxisEquivPos {M : ℕ} {D : M.primeFactors → ℕ} {i : ℕ} (hi : i ∈ M.primeFactors) :
    AuxAxis M D i ≃ Fin (D ⟨i, hi⟩) :=
  Equiv.cast (by simp [AuxAxis, hi])

def auxAxisEquivNeg {M : ℕ} {D : M.primeFactors → ℕ} {i : ℕ} (hi : i ∉ M.primeFactors) :
    AuxAxis M D i ≃ PUnit :=
  Equiv.cast (by simp [AuxAxis, hi])

instance instFintypeAuxAxis (M : ℕ) (D : M.primeFactors → ℕ) (i : ℕ) :
    Fintype (AuxAxis M D i) :=
  if hi : i ∈ M.primeFactors then
    Fintype.ofEquiv (Fin (D ⟨i, hi⟩)) (auxAxisEquivPos hi).symm
  else
    Fintype.ofEquiv PUnit (auxAxisEquivNeg hi).symm

/-- Recursive product of concrete finite spaces `AuxAxis M D j` for `j < i`. -/
def AuxPrefix (M : ℕ) (D : M.primeFactors → ℕ) : ℕ → Type
  | 0 => PUnit
  | i + 1 => AuxPrefix M D i × AuxAxis M D i

instance instFintypeAuxPrefix (M : ℕ) (D : M.primeFactors → ℕ) :
    ∀ i, Fintype (AuxPrefix M D i)
  | 0 => inferInstanceAs (Fintype PUnit)
  | i + 1 =>
      letI := instFintypeAuxPrefix M D i
      inferInstanceAs (Fintype (AuxPrefix M D i × AuxAxis M D i))

/-- Single-axis uniform rational weight on `AuxAxis M D i`. -/
def auxAxisWeight (M : ℕ) (D : M.primeFactors → ℕ) (i : ℕ) : AuxAxis M D i → ℚ :=
  if hi : i ∈ M.primeFactors then
    fun a => uniformD (D ⟨i, hi⟩) (auxAxisEquivPos hi a)
  else fun _ => 1

/-- Single-axis nested prefix event on `AuxAxis M D i`. -/
def auxAxisEvent {τ : Type*} (M : ℕ) (D : M.primeFactors → ℕ)
    (num : M.primeFactors → τ → ℕ) (i : ℕ) (p : τ) : AuxAxis M D i → Bool :=
  if hi : i ∈ M.primeFactors then
    fun a => prefixEvent (D ⟨i, hi⟩) (num ⟨i, hi⟩) p (auxAxisEquivPos hi a)
  else fun _ => true

/-- Independent product of uniform rational measures `auxAxisWeight M D j` for `j < i`. -/
def auxWeight (M : ℕ) (D : M.primeFactors → ℕ) : (i : ℕ) → AuxPrefix M D i → ℚ
  | 0 => fun _ => 1
  | i + 1 => fun z => auxWeight M D i z.1 * auxAxisWeight M D i z.2

/-- Product of nested prefix events `auxAxisEvent M D num j` for `j < i`. -/
def auxEvent {τ : Type*} (M : ℕ) (D : M.primeFactors → ℕ)
    (num : M.primeFactors → τ → ℕ) : (i : ℕ) → τ → AuxPrefix M D i → Bool
  | 0 => fun _ _ => true
  | i + 1 => fun p z => auxEvent M D num i p z.1 && auxAxisEvent M D num i p z.2

/-- Recursive product of physical axis events `f r` on `EarlierAxes M i`. -/
def physEvent {M : ℕ} {τ : Type*}
    (f : (r : M.primeFactors) → τ → Axis r → Bool) :
    (i : ℕ) → τ → EarlierAxes M i → Bool
  | 0 => fun _ _ => true
  | i + 1 =>
      if hi : i ∈ M.primeFactors then
        let r : M.primeFactors := ⟨i, hi⟩
        fun p z => physEvent f i p (splitPrimeStage r z).1 && f r p (splitPrimeStage r z).2
      else fun p z => physEvent f i p (skipPrimeStage i hi z)

theorem auxAxisWeight_nonneg (M : ℕ) (D : M.primeFactors → ℕ) (i : ℕ) (a : AuxAxis M D i) :
    0 ≤ auxAxisWeight M D i a := by
  unfold auxAxisWeight
  split_ifs with hi
  · exact uniformD_nonneg _ _
  · exact zero_le_one

theorem auxAxisWeight_sum_one (M : ℕ) (D : M.primeFactors → ℕ) (hD : ∀ r, 0 < D r) (i : ℕ) :
    ∑ a : AuxAxis M D i, auxAxisWeight M D i a = 1 := by
  by_cases hi : i ∈ M.primeFactors
  · have h1 : auxAxisWeight M D i = fun a => uniformD (D ⟨i, hi⟩) (auxAxisEquivPos hi a) := by
      funext a; simp only [auxAxisWeight, dite_eq_left hi]
    rw [h1, (auxAxisEquivPos hi).sum_comp (uniformD (D ⟨i, hi⟩))]
    exact uniformD_sum_one (hD ⟨i, hi⟩)
  · have h1 : auxAxisWeight M D i = fun _ => (1 : ℚ) := by
      funext a; simp only [auxAxisWeight, dite_eq_right hi]
    rw [h1, (auxAxisEquivNeg hi).sum_comp (fun _ : PUnit => (1 : ℚ))]
    simp

theorem auxWeight_nonneg (M : ℕ) (D : M.primeFactors → ℕ) :
    ∀ (i : ℕ) (y : AuxPrefix M D i), 0 ≤ auxWeight M D i y
  | 0, _ => by simp [auxWeight]
  | i + 1, z => mul_nonneg (auxWeight_nonneg M D i z.1) (auxAxisWeight_nonneg M D i z.2)

theorem auxWeight_sum_one (M : ℕ) (D : M.primeFactors → ℕ) (hD : ∀ r, 0 < D r) :
    ∀ i : ℕ, ∑ y : AuxPrefix M D i, auxWeight M D i y = 1
  | 0 => by
      change ∑ _ : PUnit, (1 : ℚ) = 1
      simp
  | i + 1 => by
      change ∑ z : AuxPrefix M D i × AuxAxis M D i,
        auxWeight M D i z.1 * auxAxisWeight M D i z.2 = 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, auxAxisWeight_sum_one M D hD i, mul_one]
      exact auxWeight_sum_one M D hD i

/-! ## Section 2: Helper identities for `expect` and `score` -/

private theorem expect_comap_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (w : Y → ℚ) (F : Y → ℚ) :
    expect (fun x => w (e x)) (fun x => F (e x)) = expect w F :=
  e.sum_comp (fun y => w y * F y)

private theorem score_comp {τ X Y : Type*} (w : τ → ℚ) (f : τ → Y → Bool) (e : X → Y)
    (rows : List τ) (x : X) :
    score w (fun p z => f p (e z)) rows x = score w f rows (e x) := by
  induction rows with
  | nil => rfl
  | cons i tail ih => simp only [score, ih]

private theorem score_const_true {τ X Y : Type*} (w : τ → ℚ) (rows : List τ) (x : X) (y : Y) :
    score w (fun _ (_ : X) => true) rows x = score w (fun _ (_ : Y) => true) rows y := by
  induction rows with
  | nil => rfl
  | cons i tail ih => simp only [score, ih]

private theorem score_and_gate {τ X Y : Type*} (w : τ → ℚ)
    (f : τ → X → Bool) (g : τ → Y → Bool) (rows : List τ) (x : X) (y : Y) :
    score w (fun p (z : X × Y) => f p z.1 && g p z.2) rows (x, y) =
      score (gate w (fun p => f p x)) g rows y := by
  induction rows with
  | nil => rfl
  | cons i tail ih =>
    cases hf : f i x <;> cases hg : g i y <;> simp [score, gate, hf, hg, ih]

private theorem expect_extend {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℚ) (k : X → Y → ℚ) (F : X × Y → ℚ) :
    expect (extend μ k) F = expect μ (fun x => expect (k x) (fun y => F (x, y))) := by
  unfold expect extend
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-! ## Section 3: General `i`-axis reverse-peeling induction along `CRTStageTopology` -/

/-- **General `i`-Axis Reverse-Peeling Induction Theorem**:
for any adaptive kernel family `K` on `Axes M` whose conditional kernels satisfy the
uniform rational marginal caps `prob (K r u) (f r p) ≤ (num r p : ℚ) / D r` on every
active prime `r < i`, the expected hinge-score under `stageWeight K i` is bounded above
by the independent product expectation over the concrete nested rational spaces
`(AuxPrefix M D i, auxWeight M D i, auxEvent M D num i)`. -/
theorem reverse_peeling_induction {M : ℕ} {τ : Type*}
    (K : AxisKernels M) (hk : KernelsNonnegative K) (hn : KernelsNormalized K)
    (f : (r : M.primeFactors) → τ → Axis r → Bool)
    (D : M.primeFactors → ℕ) (hD : ∀ r, 0 < D r)
    (num : M.primeFactors → τ → ℕ)
    (d s : ℚ) (rows : List τ)
    (hnum_le : ∀ r, ∀ p ∈ rows, num r p ≤ D r)
    (hmarg : ∀ (r : M.primeFactors) (u : EarlierAxes M r.val), ∀ p ∈ rows,
      prob (K r u) (f r p) ≤ (num r p : ℚ) / (D r : ℚ)) :
    ∀ (i : ℕ) (w : τ → ℚ), (∀ p, 0 ≤ w p) →
      expect (stageWeight K i) (fun v => hinge d (s + score w (physEvent f i) rows v)) ≤
        expect (auxWeight M D i) (fun y => hinge d (s + score w (auxEvent M D num i) rows y)) := by
  intro i
  induction i with
  | zero =>
    intro w _
    have he := expect_comap_equiv (initialEarlierAxes M)
      (fun _ : PUnit.{1} => (1 : ℚ))
      (fun _ : PUnit.{1} => hinge d (s + score w (fun _ _ => true) rows PUnit.unit))
    have hL : expect (stageWeight K 0) (fun v => hinge d (s + score w (physEvent f 0) rows v)) =
        expect (fun _ : PUnit.{1} => (1 : ℚ))
          (fun _ : PUnit.{1} => hinge d (s + score w (fun _ _ => true) rows PUnit.unit)) := by
      rw [← he]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [stageWeight, physEvent]
      rw [score_const_true w rows v PUnit.unit]
    have hR : expect (auxWeight M D 0) (fun y => hinge d (s + score w (auxEvent M D num 0) rows y)) =
        expect (fun _ : PUnit.{1} => (1 : ℚ))
          (fun _ : PUnit.{1} => hinge d (s + score w (fun _ _ => true) rows PUnit.unit)) := by
      rfl
    rw [hL, hR]
  | succ i ih =>
    intro w hw
    by_cases hi : i ∈ M.primeFactors
    · let r : M.primeFactors := ⟨i, hi⟩
      let : NeZero (r.val ^ M.factorization r.val) := coordinate_neZero r
      let sorted : List τ := rows.mergeSort (fun a b => decide (num r b ≤ num r a))
      have hperm : rows.Perm sorted := (List.mergeSort_perm rows _).symm
      have hsort : sorted.Pairwise (fun a b => num r b ≤ num r a) := by
        have hp := List.pairwise_mergeSort
          (le := fun a b => decide (num r b ≤ num r a))
          (by
            intro a b c hab hbc
            exact decide_eq_true (le_trans (decide_eq_true_eq.mp hbc) (decide_eq_true_eq.mp hab)))
          (by intro a b; rcases le_total (num r b) (num r a) with h | h <;> simp [h])
          rows
        exact hp.imp (fun h => decide_eq_true_eq.mp h)
      have hstep_lhs :
          expect (stageWeight K (i + 1))
            (fun z => hinge d (s + score w (physEvent f (i + 1)) rows z)) =
          expect (stageWeight K i) (fun u =>
            expect (K r u) (fun x =>
              hinge d (s + score (gate w (fun p => physEvent f i p u)) (f r) sorted x))) := by
        have h1 : stageWeight K (i + 1) =
            fun z => extend (stageWeight K i) (K r) (splitPrimeStage r z) := by
          funext z; simp only [stageWeight, dite_eq_left hi, r]
        have h2 : (fun z => hinge d (s + score w (physEvent f (i + 1)) rows z)) =
            fun z => hinge d (s + score w
              (fun p (q : EarlierAxes M i × Axis r) => physEvent f i p q.1 && f r p q.2)
              rows (splitPrimeStage r z)) := by
          funext z
          simp only [physEvent, dite_eq_left hi, r]
          rw [score_comp w (fun p (q : EarlierAxes M i × Axis r) =>
            physEvent f i p q.1 && f r p q.2) (splitPrimeStage r) rows z]
        rw [h1, h2]
        have hc := expect_comap_equiv (splitPrimeStage r)
          (extend (stageWeight K i) (K r))
          (fun q : EarlierAxes M i × Axis r =>
            hinge d (s + score w
              (fun p (q' : EarlierAxes M i × Axis r) => physEvent f i p q'.1 && f r p q'.2)
              rows q))
        rw [hc, expect_extend]
        apply congrArg (expect (stageWeight K i))
        funext u
        apply congrArg (expect (K r u))
        funext x
        rw [score_and_gate, score_perm _ _ _ hperm]
      have hinner : ∀ u : EarlierAxes M i,
          expect (K r u) (fun x =>
            hinge d (s + score (gate w (fun p => physEvent f i p u)) (f r) sorted x)) ≤
          expect (uniformD (D r)) (fun a =>
            hinge d (s + score (gate w (fun p => physEvent f i p u))
              (prefixEvent (D r) (num r)) sorted a)) := by
        intro u
        apply replace_axis_with_nestedRational (K r u) (hk r u) (hn r u) d s
          (gate w (fun p => physEvent f i p u)) (gate_nonneg w hw _)
          (f r) (D r) (hD r) (num r) sorted
          (fun p hp => hnum_le r p (hperm.mem_iff.mpr hp))
          (fun p hp => hmarg r u p (hperm.mem_iff.mpr hp))
          hsort
      have hmid1 :
          expect (stageWeight K i) (fun u =>
            expect (K r u) (fun x =>
              hinge d (s + score (gate w (fun p => physEvent f i p u)) (f r) sorted x))) ≤
          expect (stageWeight K i) (fun u =>
            expect (uniformD (D r)) (fun a =>
              hinge d (s + score (gate w (fun p => physEvent f i p u))
                (prefixEvent (D r) (num r)) sorted a))) :=
        expect_mono (stageWeight K i) (stageWeight_nonneg K hk i) hinner
      have hswap1 :
          expect (stageWeight K i) (fun u =>
            expect (uniformD (D r)) (fun a =>
              hinge d (s + score (gate w (fun p => physEvent f i p u))
                (prefixEvent (D r) (num r)) sorted a))) =
          expect (uniformD (D r)) (fun a =>
            expect (stageWeight K i) (fun u =>
              hinge d (s + score (gate w (fun p => prefixEvent (D r) (num r) p a))
                (physEvent f i) rows u))) := by
        rw [swap_expect (stageWeight K i) (uniformD (D r))]
        apply congrArg (expect (uniformD (D r)))
        funext a
        apply congrArg (expect (stageWeight K i))
        funext u
        rw [← score_perm _ _ _ hperm, gate_swap]
      have hmid2 :
          expect (uniformD (D r)) (fun a =>
            expect (stageWeight K i) (fun u =>
              hinge d (s + score (gate w (fun p => prefixEvent (D r) (num r) p a))
                (physEvent f i) rows u))) ≤
          expect (uniformD (D r)) (fun a =>
            expect (auxWeight M D i) (fun y =>
              hinge d (s + score (gate w (fun p => prefixEvent (D r) (num r) p a))
                (auxEvent M D num i) rows y))) :=
        expect_mono (uniformD (D r)) (uniformD_nonneg (D r)) (fun a =>
          ih (gate w (fun p => prefixEvent (D r) (num r) p a)) (gate_nonneg w hw _))
      have hstep_rhs :
          expect (uniformD (D r)) (fun a =>
            expect (auxWeight M D i) (fun y =>
              hinge d (s + score (gate w (fun p => prefixEvent (D r) (num r) p a))
                (auxEvent M D num i) rows y))) =
          expect (auxWeight M D (i + 1))
            (fun z => hinge d (s + score w (auxEvent M D num (i + 1)) rows z)) := by
        rw [swap_expect (uniformD (D r)) (auxWeight M D i)]
        have hProd : expect (auxWeight M D (i + 1))
            (fun z => hinge d (s + score w (auxEvent M D num (i + 1)) rows z)) =
          expect (auxWeight M D i) (fun y =>
            expect (auxAxisWeight M D i) (fun a =>
              hinge d (s + score (gate w (fun p => auxEvent M D num i p y))
                (auxAxisEvent M D num i) rows a))) := by
          change expect (extend (auxWeight M D i) (fun _ => auxAxisWeight M D i))
            (fun z : AuxPrefix M D i × AuxAxis M D i =>
              hinge d (s + score w (auxEvent M D num (i + 1)) rows z)) = _
          rw [expect_extend]
          apply congrArg (expect (auxWeight M D i))
          funext y
          apply congrArg (expect (auxAxisWeight M D i))
          funext a
          rw [show score w (auxEvent M D num (i + 1)) rows (y, a) =
            score (gate w (fun p => auxEvent M D num i p y)) (auxAxisEvent M D num i) rows a from
              score_and_gate w (auxEvent M D num i) (auxAxisEvent M D num i) rows y a]
        rw [hProd]
        apply congrArg (expect (auxWeight M D i))
        funext y
        have hEqW : auxAxisWeight M D i = fun a => uniformD (D r) (auxAxisEquivPos hi a) := by
          funext a; simp only [auxAxisWeight, dite_eq_left hi, r]
        have hEqF : (fun a => hinge d (s + score (gate w (fun p => auxEvent M D num i p y))
            (auxAxisEvent M D num i) rows a)) =
          fun a => hinge d (s + score (gate w (fun p => auxEvent M D num i p y))
            (prefixEvent (D r) (num r)) rows (auxAxisEquivPos hi a)) := by
          funext a
          have hEv : auxAxisEvent M D num i =
              fun p z => prefixEvent (D r) (num r) p (auxAxisEquivPos hi z) := by
            funext p z; simp only [auxAxisEvent, dite_eq_left hi, r]
          rw [hEv, score_comp]
        have hc2 := expect_comap_equiv (auxAxisEquivPos hi) (uniformD (D r))
          (fun a => hinge d (s + score (gate w (fun p => auxEvent M D num i p y))
            (prefixEvent (D r) (num r)) rows a))
        rw [hEqW, hEqF, hc2]
        apply congrArg (expect (uniformD (D r)))
        funext a
        rw [gate_swap]
      calc
        expect (stageWeight K (i + 1))
            (fun z => hinge d (s + score w (physEvent f (i + 1)) rows z))
            = _ := hstep_lhs
        _ ≤ _ := hmid1
        _ = _ := hswap1
        _ ≤ _ := hmid2
        _ = _ := hstep_rhs
    · have h1 : stageWeight K (i + 1) =
          fun z => stageWeight K i (skipPrimeStage i hi z) := by
        funext z; simp only [stageWeight, dite_eq_right hi]
      have h2 : (fun z => hinge d (s + score w (physEvent f (i + 1)) rows z)) =
          fun z => hinge d (s + score w (physEvent f i) rows (skipPrimeStage i hi z)) := by
        funext z
        simp only [physEvent, dite_eq_right hi]
        rw [score_comp w (physEvent f i) (skipPrimeStage i hi) rows z]
      have hc3 := expect_comap_equiv (skipPrimeStage i hi) (stageWeight K i)
        (fun u => hinge d (s + score w (physEvent f i) rows u))
      rw [h1, h2, hc3]
      have hR : expect (auxWeight M D (i + 1))
          (fun y => hinge d (s + score w (auxEvent M D num (i + 1)) rows y)) =
        expect (auxWeight M D i)
          (fun y => hinge d (s + score w (auxEvent M D num i) rows y)) := by
        change expect (extend (auxWeight M D i) (fun _ => auxAxisWeight M D i))
          (fun z : AuxPrefix M D i × AuxAxis M D i =>
            hinge d (s + score w (auxEvent M D num (i + 1)) rows z)) = _
        rw [expect_extend]
        apply congrArg (expect (auxWeight M D i))
        funext y
        have hEqW : auxAxisWeight M D i = fun _ => (1 : ℚ) := by
          funext a; simp only [auxAxisWeight, dite_eq_right hi]
        have hEqE : ∀ a : AuxAxis M D i,
            score w (auxEvent M D num (i + 1)) rows (y, a) =
              score w (auxEvent M D num i) rows y := by
          intro a
          have hEv : auxAxisEvent M D num i = fun _ _ => true := by
            funext p z; simp only [auxAxisEvent, dite_eq_right hi]
          change score w (fun p (z : AuxPrefix M D i × AuxAxis M D i) =>
            auxEvent M D num i p z.1 && auxAxisEvent M D num i p z.2) rows (y, a) = _
          simp only [hEv, Bool.and_true]
          exact score_comp w (auxEvent M D num i) Prod.fst rows (y, a)
        have hInner : expect (auxAxisWeight M D i)
            (fun a => hinge d (s + score w (auxEvent M D num (i + 1)) rows (y, a))) =
          expect (fun _ : AuxAxis M D i => (1 : ℚ))
            (fun _ => hinge d (s + score w (auxEvent M D num i) rows y)) := by
          rw [hEqW]
          apply congrArg (expect (fun _ : AuxAxis M D i => (1 : ℚ)))
          funext a
          rw [hEqE a]
        have hc4 := expect_comap_equiv (auxAxisEquivNeg (D := D) hi)
          (fun _ : PUnit => (1 : ℚ))
          (fun _ : PUnit => hinge d (s + score w (auxEvent M D num i) rows y))
        rw [hInner, hc4]
        simp [expect]
      rw [hR]
      exact ih w hw

/-! ## Section 4: Bridging `CRTMixedStageBridge.earlyEvent` to `physEvent` -/

/-- For every prime `r` dividing `M`, the physical axis indicator `axisEvent hM r p`
is `true` iff `p` is hit on `Axis r` (when `r ∣ p.1`) or vacuously `true` when `r ∤ p.1`
(since `p.1.factorization r = 0` makes `ZMod (r^0) = ZMod 1` trivial!). -/
theorem physEvent_axisEvent_iff {M : ℕ} (hM : M ≠ 0) (p : Phase)
    (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M) :
    ∀ (i : ℕ) (v : EarlierAxes M i),
      physEvent (axisEvent hM) i p v = true ↔
        ∀ (r : p.1.primeFactors) (hlt : r.val < i),
          ZMod.castHom (axis_dvd hp0 hM hdM r) (ZMod (r.val ^ p.1.factorization r.val))
            (v ⟨liftPrime hM hdM r, hlt⟩) = (p.2 : ZMod (r.val ^ p.1.factorization r.val)) := by
  classical
  intro i
  induction i with
  | zero =>
    intro v
    simp [physEvent]
  | succ i ih =>
    intro v
    by_cases hi : i ∈ M.primeFactors
    · let r0 : M.primeFactors := ⟨i, hi⟩
      have hphys : physEvent (axisEvent hM) (i + 1) p v =
          (physEvent (axisEvent hM) i p (splitPrimeStage r0 v).1 &&
            axisEvent hM r0 p (splitPrimeStage r0 v).2) := by
        simp only [physEvent, dite_eq_left hi, r0]
      rw [hphys, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hprev, hcur⟩ r hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact hprev r hlt'
        · unfold axisEvent at hcur
          rcases decide_eq_true_eq.mp hcur with ⟨_, _, hq⟩
          cases r with
          | mk rv hrv =>
            dsimp only at heq
            subst heq
            simpa [qCoordHit, splitPrimeStage, liftPrime, r0] using hq
      · intro hall
        refine ⟨fun r hlt => hall r (Nat.lt_succ_of_lt hlt), ?_⟩
        unfold axisEvent
        rw [decide_eq_true_eq]
        refine ⟨hp0, hdM, ?_⟩
        by_cases hrp : i ∈ p.1.primeFactors
        · simpa [qCoordHit, splitPrimeStage, liftPrime, r0] using hall ⟨i, hrp⟩ (Nat.lt_succ_self i)
        · have hfac0 : p.1.factorization i = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hrp (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hi, hd, hp0⟩))
          unfold qCoordHit
          have hsub : Subsingleton (ZMod (r0.val ^ p.1.factorization r0.val)) := by
            change Subsingleton (ZMod (i ^ p.1.factorization i))
            rw [hfac0, pow_zero]
            infer_instance
          exact hsub.elim _ _
    · have hphys : physEvent (axisEvent hM) (i + 1) p v =
          physEvent (axisEvent hM) i p (skipPrimeStage i hi v) := by
        simp only [physEvent, dite_eq_right hi]
      rw [hphys, ih]
      constructor
      · intro hprev r hlt
        have hne : r.val ≠ i := fun heq => hi (heq ▸ (liftPrime hM hdM r).property)
        have hlt' : r.val < i := by omega
        exact hprev r hlt'
      · intro hall r hlt
        exact hall r (Nat.lt_succ_of_lt hlt)

/-- On every phase `p ∈ stagePhaseList q S` (with `p.1 ≠ 0` and `p.1 ∣ M`),
`CRTStageScoreBridge.earlyEvent hM q p` coincides identically with
`physEvent (axisEvent hM) q.val p`! -/
theorem earlyEvent_eq_physEvent {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M) (hmax : hasMaxPrime q p.1)
    (v : EarlierAxes M q.val) :
    earlyEvent hM q p v = physEvent (axisEvent hM) q.val p v := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [physEvent_axisEvent_iff hM p hp0 hdM q.val v]
  unfold earlyEvent
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, _, hearly⟩
    exact hearly
  · intro hearly
    exact ⟨hp0, hdM, hmax, hearly⟩

/-- **Capstone Theorem — Reverse-Peeling Bound for Stage `q` of `CRTStageScoreBridge`**:
bounds `expect (stageWeight K q.val) (fun v => hinge δ (score w (earlyEvent hM q) (stagePhaseList q S) v))`
directly by the independent product expectation over the concrete nested rational spaces
`(AuxPrefix M D q.val, auxWeight M D q.val, auxEvent M D num q.val)`! -/
theorem stage_score_hinge_le_nested_product {M : ℕ} (hM : M ≠ 0) (S : Finset Phase)
    (hS : ∀ p ∈ S, p.1 ≠ 0 ∧ p.1 ∣ M)
    (q : M.primeFactors)
    (K : AxisKernels M) (hk : KernelsNonnegative K) (hn : KernelsNormalized K)
    (D : M.primeFactors → ℕ) (hD : ∀ r, 0 < D r)
    (num : M.primeFactors → Phase → ℕ)
    (δ : ℚ) (w : Phase → ℚ) (hw : ∀ p, 0 ≤ w p)
    (hnum_le : ∀ r, ∀ p ∈ stagePhaseList q S, num r p ≤ D r)
    (hmarg : ∀ (r : M.primeFactors) (u : EarlierAxes M r.val), ∀ p ∈ stagePhaseList q S,
      prob (K r u) (axisEvent hM r p) ≤ (num r p : ℚ) / (D r : ℚ)) :
    expect (stageWeight K q.val) (fun v =>
      hinge δ (score w (earlyEvent hM q) (stagePhaseList q S) v)) ≤
    expect (auxWeight M D q.val) (fun y =>
      hinge δ (score w (auxEvent M D num q.val) (stagePhaseList q S) y)) := by
  classical
  have hscore_eq : ∀ v : EarlierAxes M q.val,
      score w (earlyEvent hM q) (stagePhaseList q S) v =
        score w (physEvent (axisEvent hM) q.val) (stagePhaseList q S) v := by
    intro v
    have hcongr : ∀ (l : List Phase),
        (∀ p ∈ l, p.1 ≠ 0 ∧ p.1 ∣ M ∧ hasMaxPrime q p.1) →
        score w (earlyEvent hM q) l v = score w (physEvent (axisEvent hM) q.val) l v := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p tail ih =>
        obtain ⟨hp0, hdM, hmax⟩ := hl p List.mem_cons_self
        have heq := earlyEvent_eq_physEvent hM q p hp0 hdM hmax v
        have htail := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [score, heq, htail]
    apply hcongr
    intro p hp
    unfold stagePhaseList at hp
    have hmem := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    obtain ⟨hp0, hdM⟩ := hS p hmem.1
    exact ⟨hp0, hdM, hmem.2⟩
  have hL :
      expect (stageWeight K q.val) (fun v =>
        hinge δ (score w (earlyEvent hM q) (stagePhaseList q S) v)) =
      expect (stageWeight K q.val) (fun v =>
        hinge δ (0 + score w (physEvent (axisEvent hM) q.val) (stagePhaseList q S) v)) := by
    apply Finset.sum_congr rfl
    intro v _
    dsimp only
    rw [hscore_eq v, zero_add]
  have hR :
      expect (auxWeight M D q.val) (fun y =>
        hinge δ (score w (auxEvent M D num q.val) (stagePhaseList q S) y)) =
      expect (auxWeight M D q.val) (fun y =>
        hinge δ (0 + score w (auxEvent M D num q.val) (stagePhaseList q S) y)) := by
    apply Finset.sum_congr rfl
    intro y _
    dsimp only
    rw [zero_add]
  rw [hL, hR]
  exact reverse_peeling_induction K hk hn (axisEvent hM) D hD num δ 0
    (stagePhaseList q S) hnum_le hmarg q.val w hw

#print axioms auxWeight_nonneg
#print axioms auxWeight_sum_one
#print axioms reverse_peeling_induction
#print axioms physEvent_axisEvent_iff
#print axioms earlyEvent_eq_physEvent
#print axioms stage_score_hinge_le_nested_product

end CRTReverseInduction
