import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PhysicalDistortion

variable {ι : Type*} [Fintype ι]

def mass (w : ι → ℚ) (a : ι → Bool) : ℚ := ∑ i, if a i then w i else 0

theorem mass_nonneg (w : ι → ℚ) (h : ∀ i, 0 ≤ w i) (a : ι → Bool) :
    0 ≤ mass w a :=
  Finset.sum_nonneg fun i _ => by split <;> simp [h]

theorem partition (w : ι → ℚ) (a : ι → Bool) :
    mass w a + mass w (fun i => !(a i)) = ∑ i, w i := by
  simp only [mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = true <;> simp_all

theorem mass_of_domination (w v : ι → ℚ) (c : ℚ) (h : ∀ i, v i ≤ c * w i) (a : ι → Bool) :
    mass v a ≤ c * mass w a := by
  simp only [mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split <;> simp_all

private theorem realize (a m c : ℚ) (ha : 0 ≤ a) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (hm' : m ≤ c * a) : ∃ k : ℚ, 0 ≤ k ∧ k ≤ c ∧ k*a = m := by
  rcases eq_or_lt_of_le ha with h | h
  · subst a
    have hzero : m = 0 := by simpa using le_antisymm (by simpa using hm') hm
    exact ⟨0, le_rfl, hc, by simp [hzero]⟩
  · exact ⟨m / a, div_nonneg hm ha, (div_le_iff₀ h).2 hm', div_mul_cancel₀ _ (ne_of_gt h)⟩

def conditionAway (w : ι → ℚ) (p : ι → Bool) (s : ℚ) (i : ι) : ℚ :=
  if p i then 0 else w i / s

/-- The conditioned measure has an explicit pointwise comparison even on
zero-weight atoms. Its denominator is the actual surviving mass. -/
theorem condition_spec (w : ι → ℚ) (p : ι → Bool) (S : ℚ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < S) (hs : S ≤ mass w (fun i => !(p i))) :
    let ν := conditionAway w p (mass w (fun i => !(p i)))
    (∀ i, 0 ≤ ν i) ∧ (∑ i, ν i) = 1 ∧ (∀ i, p i = true → ν i = 0) ∧
      (∀ i, ν i ≤ (1/S) * w i) := by
  let s := mass w (fun i => !(p i))
  have hs' : 0 < s := hS.trans_le hs
  intro ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ if p i then 0 else w i / s
    split <;> first | exact le_rfl | exact div_nonneg (hw i) hs'.le
  · have hsum : (∑ i, ν i) * s = s := by
      rw [Finset.sum_mul]
      change (∑ i, ν i * s) = mass w (fun i => !(p i))
      apply Finset.sum_congr rfl
      intro i _
      change (if p i then 0 else w i / s) * s = _
      by_cases h : p i = true <;> simp_all [ne_of_gt hs']
    exact (mul_left_inj' (ne_of_gt hs')).mp (by simpa using hsum : (∑ i, ν i) * s = 1 * s)
  · intro i hi
    simp [ν, conditionAway, hi]
  · intro i
    change (if p i then 0 else w i / s) ≤ (1/S) * w i
    split
    · exact mul_nonneg (div_nonneg (by norm_num) hS.le) (hw i)
    · rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (hw i) hS hs

/-- The two multipliers realize the exact hinge at every prefix, even
when the bad set or its complement has zero reference mass. -/
theorem distort (ν : ι → ℚ) (b : ι → Bool) (δ : ℚ) (hν : ∀ i, 0 ≤ ν i)
    (ht : ∑ i, ν i = 1) (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    ∃ k : ι → ℚ, (∀ i, 0 ≤ k i) ∧ (∑ i, k i) = 1 ∧
      (∀ i, k i ≤ (1 / (1-δ)) * ν i) ∧
      mass k b = max 0 (mass ν b - δ) / (1-δ) := by
  let a := mass ν b
  let g := mass ν (fun i => !(b i))
  let c := 1/(1-δ)
  let l := c * max 0 (a-δ)
  have hden : 0 < 1-δ := sub_pos.mpr hδ'
  have hc : 0 ≤ c := div_nonneg (by norm_num) hden.le
  have hcone : c*(1-δ) = 1 := div_mul_cancel₀ _ (ne_of_gt hden)
  have ha : 0 ≤ a := mass_nonneg ν hν b
  have hg : 0 ≤ g := mass_nonneg ν hν _
  have hag : a+g = 1 := (partition ν b).trans ht
  have hl : 0 ≤ l := mul_nonneg hc (le_max_left _ _)
  have hlBad : l ≤ c*a := mul_le_mul_of_nonneg_left (max_le ha (by linarith)) hc
  have hlOne : l ≤ 1 := by
    rw [← hcone]
    exact mul_le_mul_of_nonneg_left (max_le hden.le (by linarith)) hc
  have hlMin : c*(a-δ) ≤ l := mul_le_mul_of_nonneg_left (le_max_right _ _) hc
  have remaining : 1-l ≤ c*g := by
    have hcg : c*g = c*(1-a) := congrArg (fun x : ℚ => c*x) (by linarith)
    rw [hcg]
    nlinarith only [hcone, hlMin]
  obtain ⟨x,hx,hxc,hxa⟩ := realize a l c ha hl hc hlBad
  obtain ⟨y,hy,hyc,hyg⟩ := realize g (1-l) c hg (by linarith) hc remaining
  let k := fun i => (if b i then x else y)*ν i
  have badPart : mass k b = x*a := by
    change mass k b = x * mass ν b
    simp only [mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b i = true <;> simp_all [k]
  have goodPart : mass k (fun i => !(b i)) = y*g := by
    change _ = y * mass ν (fun i => !(b i))
    simp only [mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : b i = true <;> simp_all [k]
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mul_nonneg (by split <;> assumption) (hν i)
  · rw [← partition k b, badPart, goodPart, hxa, hyg]
    ring
  · intro i
    apply mul_le_mul_of_nonneg_right _ (hν i)
    split <;> assumption
  · rw [badPart,hxa]
    change (1/(1-δ)) * max 0 (a-δ) = max 0 (a-δ)/(1-δ)
    ring

/-- Pure avoidance, mixed loss and every cylinder estimate hold for a
single law chosen after the physical prefix, without any auxiliary samples. -/
theorem stage (w : ι → ℚ) (pure bad : ι → Bool) (S δ : ℚ)
    (hw : ∀ i, 0 ≤ w i) (hS : 0 < S) (hs : S ≤ mass w (fun i => !(pure i)))
    (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    let ν := conditionAway w pure (mass w (fun i => !(pure i)))
    ∃ k : ι → ℚ, (∀ i, 0 ≤ k i) ∧ (∑ i, k i) = 1 ∧
      (∀ i, pure i = true → k i = 0) ∧
      mass k bad = max 0 (mass ν bad - δ) / (1-δ) ∧
      (∀ a : ι → Bool, mass k a ≤ mass w a / (S*(1-δ))) := by
  intro ν
  obtain ⟨hν,ht,hp,hdom⟩ := condition_spec w pure S hw hS hs
  obtain ⟨k,hk,hkt,hkv,hkb⟩ := distort ν bad δ hν ht hδ hδ'
  have hc : 0 ≤ 1 / (1-δ) := div_nonneg (by norm_num) (sub_pos.mpr hδ').le
  refine ⟨k,hk,hkt,?_,hkb,?_⟩
  · intro i hi
    have hz : ν i = 0 := hp i hi
    exact le_antisymm (by simpa only [hz, mul_zero] using hkv i) (hk i)
  · intro a
    have hd (i : ι) : k i ≤ ((1/(1-δ)) * (1/S)) * w i := by
      rw [mul_assoc]
      exact (hkv i).trans (mul_le_mul_of_nonneg_left (hdom i) hc)
    calc
      mass k a ≤ _ := mass_of_domination w k _ hd a
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

variable {η : Type*} [Fintype η]

def extend (w : ι → ℚ) (k : ι → η → ℚ) (z : ι × η) : ℚ := w z.1 * k z.1 z.2

theorem rectangle (w : ι → ℚ) (k : ι → η → ℚ) (a : ι → Bool) (b : ι → η → Bool) :
    mass (extend w k) (fun z => a z.1 && b z.1 z.2) =
      ∑ i, if a i then w i * mass (k i) (b i) else 0 := by
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = true
  · simp [hi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : b i j = true <;> simp [extend, hj]
  · simp [Bool.eq_false_iff.mpr hi]

/-- A later normalized stage leaves arbitrary earlier events unchanged. -/
theorem preserve_prefix (w : ι → ℚ) (k : ι → η → ℚ) (a : ι → Bool)
    (normalized : ∀ i, ∑ j, k i j = 1) :
    mass (extend w k) (fun z => a z.1) = mass w a := by
  simpa [mass, normalized] using rectangle w k a (fun _ _ => true)

/-- Each extension multiplies the prefix bound by a uniform *conditional*
cap, including kernels that depend on the entire preceding history. -/
theorem extend_cap (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i) (k : ι → η → ℚ)
    (a : ι → Bool) (b : ι → η → Bool) (c : ℚ)
    (hb : ∀ i, a i = true → mass (k i) (b i) ≤ c) :
    mass (extend w k) (fun z => a z.1 && b z.1 z.2) ≤ c * mass w a := by
  rw [rectangle]
  simp only [mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : a i = true
  · simp only [hi, ite_true]
    rw [mul_comm c]
    simpa only [mass, Finset.mul_sum] using mul_le_mul_of_nonneg_left (hb i hi) (hw i)
  · simp [hi]

end PhysicalDistortion

#print axioms PhysicalDistortion.stage
#print axioms PhysicalDistortion.preserve_prefix
#print axioms PhysicalDistortion.extend_cap
