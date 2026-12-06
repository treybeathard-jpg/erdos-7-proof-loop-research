import PhysicalConvex
import PhysicalDistortion

namespace PhysicalStageUnion

open PhysicalConvex PhysicalDistortion

variable {τ ι η : Type*} [Fintype ι] [Fintype η]

def bad (rows : List τ) (f : τ → ι → Bool) (g : τ → η → Bool) (x : ι) (y : η) : Bool :=
  rows.any fun i => f i x && g i y

theorem mass_or (w : η → ℚ) (hw : ∀ z, 0 ≤ w z) (a b : η → Bool) :
    mass w (fun z => a z || b z) ≤ mass w a + mass w b := by
  simp only [mass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases ha : a y = true <;> by_cases hb : b y = true <;> simp_all

omit [Fintype ι] in
theorem mass_bad_le_score (rows : List τ) (f : τ → ι → Bool) (g : τ → η → Bool)
    (x : ι) (w : η → ℚ) (hw : ∀ z, 0 ≤ w z) (u : τ → ℚ)
    (hc : ∀ i ∈ rows, mass w (g i) ≤ u i) :
    mass w (bad rows f g x) ≤ score u f rows x := by
  induction rows with
  | nil => simp [bad,mass,score]
  | cons i tail ih =>
    have ht := ih (fun j hj => hc j (List.mem_cons_of_mem _ hj))
    have consbad : bad (i::tail) f g x = fun y => (f i x && g i y) || bad tail f g x y := by
      funext y
      simp [bad]
    rw [consbad]
    cases hi : f i x with
    | false => simpa [score,hi] using ht
    | true =>
      have h := (mass_or w hw (g i) (bad tail f g x)).trans
        (add_le_add (hc i List.mem_cons_self) ht)
      simpa [bad,score,hi] using h

omit [Fintype ι] [Fintype η] in
theorem extend_nonneg (w : ι → ℚ) (k : ι → η → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hk : ∀ x y, 0 ≤ k x y) (z : ι × η) :
    0 ≤ extend w k z := mul_nonneg (hw _) (hk _ _)

theorem extend_normalized (w : ι → ℚ) (k : ι → η → ℚ)
    (hw : ∑ x, w x = 1) (hk : ∀ x, ∑ y, k x y = 1) :
    ∑ z, extend w k z = 1 := by
  simpa [mass,hw] using preserve_prefix w k (fun _ => true) hk

/-- All rows and cylinders are charged under one selected joint law. -/
theorem joint_stage (rows : List τ) (f : τ → ι → Bool) (g : τ → η → Bool)
    (μ : ι → ℚ) (H : η → ℚ) (pure : η → Bool) (S δ : ℚ) (u : τ → ℚ)
    (hμ : ∀ x, 0 ≤ μ x) (total : (∑ x, μ x) = 1)
    (hH : ∀ y, 0 ≤ H y) (hS : 0 < S) (hs : S ≤ mass H (fun y => !(pure y)))
    (hδ : 0 ≤ δ) (hδ' : δ < 1) (hc : ∀ i ∈ rows, (1/S)*mass H (g i) ≤ u i) :
    ∃ k : ι → η → ℚ,
      (∀ z, 0 ≤ extend μ k z) ∧ (∑ z, extend μ k z) = 1 ∧
      (∀ x y, pure y = true → k x y = 0) ∧
      (∀ a : ι → Bool, mass (extend μ k) (fun z => a z.1) = mass μ a) ∧
      (∀ x (c : η → Bool), mass (k x) c ≤ mass H c / (S*(1-δ))) ∧
      mass (extend μ k) (fun z => bad rows f g z.1 z.2) ≤
        expect μ (fun x => hinge δ (score u f rows x) / (1-δ)) := by
  classical
  let ν := conditionAway H pure (mass H (fun y => !(pure y)))
  obtain ⟨hν,_,_,dom⟩ := condition_spec H pure S hH hS hs
  have hcap (i : τ) (hi : i ∈ rows) : mass ν (g i) ≤ u i :=
    (mass_of_domination H ν _ dom (g i)).trans (hc i hi)
  have each (x : ι) := stage H pure (bad rows f g x) S δ hH hS hs hδ hδ'
  choose k hk hn hp hb hrow using each
  refine ⟨k,extend_nonneg μ k hμ hk,extend_normalized μ k total hn,hp,
    fun a => preserve_prefix μ k a hn,hrow,?_⟩
  have rect := rectangle μ k (fun _ => true) (bad rows f g)
  simp only [Bool.true_and,ite_true] at rect
  rw [rect]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  rw [hb x]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hδ').le
  exact max_le_max_left 0 (sub_le_sub_right (mass_bad_le_score rows f g x ν hν u hcap) _)

end PhysicalStageUnion

#print axioms PhysicalStageUnion.joint_stage
