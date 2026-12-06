import CRTLeafScore
import CRTFinalReduction

open scoped BigOperators
open CoverCRTProjection PhysicalDistortion PhysicalCRT PhysicalConvex CRTPureCapBridge
open CRTStageScoreBridge CRTLeafOccupancy

namespace CRTLeafRational

noncomputable def firstAt (P : Finset Phase) (p : ℕ) : ℚ :=
  depthCapAt p (retainedBare P p) 1

theorem firstAt_nonneg_le_one (P : Finset Phase) {p : ℕ}
    (hfive : 5 ≤ p) (hpr : p.Prime) : 0 ≤ firstAt P p ∧ firstAt P p ≤ 1 := by
  let b := retainedBare P p
  have hb : b ≤ MixedCapSchedule.bareCap p := by
    dsimp only [b]
    rw [retainedBare_eq_min P hpr]
    exact min_le_right _ _
  have hprat : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpr.pos
  have hpos := survivorAt_pos hpr hfive hb
  have hfixed := MixedCapSchedule.scheduled_prime_bounds p hfive hpr
  have hδ : 0 < 1-MixedCapSchedule.threshold p := sub_pos.mpr hfixed.2.2.1
  have hbet : MixedCapSchedule.survivor p ≤ survivorAt p b := by
    unfold MixedCapSchedule.survivor survivorAt
    have hquo : (b : ℚ)/(p : ℚ) ≤ (MixedCapSchedule.bareCap p : ℚ)/(p : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb) hprat.le
    linarith
  have hle : firstAt P p ≤ MixedCapSchedule.firstCap p := by
    change (1 / (p : ℚ)^1) / (survivorAt p b * (1-MixedCapSchedule.threshold p)) ≤ _
    unfold MixedCapSchedule.firstCap
    rw [pow_one, div_div, mul_assoc]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hprat (mul_pos hfixed.1 hδ))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbet hδ.le) hprat.le
  refine ⟨?_, hle.trans (hfixed.2.2.2.1.trans (by norm_num))⟩
  change 0 ≤ (1 / (p : ℚ)^1) / (survivorAt p b * (1-MixedCapSchedule.threshold p))
  exact div_nonneg (div_pos one_pos (pow_pos hprat _)).le (mul_pos hpos hδ).le

theorem depthCapAt_eq_firstAt_div_pow (P : Finset Phase) (p e : ℕ) (he : 0 < e) :
    depthCapAt p (retainedBare P p) e = firstAt P p / (p : ℚ)^(e-1) := by
  have hp : (p : ℚ)^e = (p : ℚ)^(e-1)*(p : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt he)]
  unfold firstAt depthCapAt
  simp only [pow_one, div_div]
  rw [hp]
  congr 1
  ring

noncomputable def leafDenom (P : Finset Phase) {M : ℕ} (r : M.primeFactors) : ℕ :=
  (firstAt P r.val).den * r.val ^ (M.factorization r.val - 1)

noncomputable def leafNum (P : Finset Phase) {M : ℕ} (r : M.primeFactors) (p : Phase) : ℕ :=
  if p.1.factorization r.val = 0 then leafDenom P r
  else (firstAt P r.val).num.toNat * r.val ^ (M.factorization r.val - p.1.factorization r.val)

theorem leafDenom_pos (P : Finset Phase) {M : ℕ} (r : M.primeFactors) : 0 < leafDenom P r := by
  unfold leafDenom
  exact mul_pos (firstAt P r.val).pos (pow_pos (Nat.prime_of_mem_primeFactors r.property).pos _)

private theorem numerator_div_den {x : ℚ} (hx : 0 ≤ x) :
    (x.num.toNat : ℚ) / (x.den : ℚ) = x := by
  have h := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
  rw [← Int.cast_natCast, h, Rat.num_div_den]

theorem leafNum_le_leafDenom (P : Finset Phase) {M : ℕ}
    (r : M.primeFactors) (hfive : 5 ≤ r.val) (p : Phase) : leafNum P r p ≤ leafDenom P r := by
  unfold leafNum
  split_ifs with h0
  · exact le_rfl
  · unfold leafDenom
    let A := firstAt P r.val
    have hpr := Nat.prime_of_mem_primeFactors r.property
    obtain ⟨hA0,hA1⟩ := firstAt_nonneg_le_one P hfive hpr
    have hden : (0 : ℚ) < (A.den : ℚ) := by exact_mod_cast A.pos
    have hnum : A.num.toNat ≤ A.den := by
      exact_mod_cast (div_le_one hden).mp ((numerator_div_den hA0).trans_le hA1)
    exact Nat.mul_le_mul hnum (Nat.pow_le_pow_right hpr.pos (by omega))

theorem leafNum_ratio (P : Finset Phase) {M : ℕ} (r : M.primeFactors) (hfive : 5 ≤ r.val)
    (p : Phase) (hpos : 0 < p.1.factorization r.val)
    (hle : p.1.factorization r.val ≤ M.factorization r.val) :
    (leafNum P r p : ℚ) / (leafDenom P r : ℚ) = depthCapAt r.val (retainedBare P r.val) (p.1.factorization r.val) := by
  let A := firstAt P r.val
  let k := p.1.factorization r.val
  let total := M.factorization r.val
  have hpr := Nat.prime_of_mem_primeFactors r.property
  have hA0 := (firstAt_nonneg_le_one P hfive hpr).1
  have hden : (A.den : ℚ) ≠ 0 := by exact_mod_cast A.pos.ne'
  have hr : (r.val : ℚ) ≠ 0 := by exact_mod_cast hpr.pos.ne'
  have hpower : (r.val : ℚ)^(total-1) = (r.val : ℚ)^(total-k)*(r.val : ℚ)^(k-1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [leafNum, ite_eq_right hpos.ne', leafDenom, depthCapAt_eq_firstAt_div_pow P r.val _ hpos]
  push_cast
  change (A.num.toNat : ℚ) * (r.val : ℚ)^(total-k) /
      ((A.den : ℚ) * (r.val : ℚ)^(total-1)) = A / (r.val : ℚ)^(k-1)
  calc
    _ = ((A.num.toNat : ℚ) / (A.den : ℚ)) / (r.val : ℚ)^(k-1) := by
      rw [hpower]
      field_simp [hden, pow_ne_zero (total-k) hr, pow_ne_zero (k-1) hr]
    _ = _ := by rw [numerator_div_den hA0]

theorem actualKernel_axisEvent_cap_leaf {ι : Type*} [Fintype ι]
    (rows : ι → Row) {M : ℕ} (hM : M ≠ 0)
    (bad : ℕ → (q : M.primeFactors) → EarlierAxes M q.val → Axis q → Bool)
    (t : ℕ) (K : ActualScheduledKernels (scheduledUniformStage rows bad t))
    (r : M.primeFactors) (hfive : 5 ≤ r.val) (u : EarlierAxes M r.val)
    (p : Phase) (hp0 : p.1 ≠ 0) (hdM : p.1 ∣ M) :
    prob (K.weight r u) (axisEvent hM r p) ≤
      (leafNum (phasesAt rows t) r p : ℚ) / (leafDenom (phasesAt rows t) r : ℚ) := by
  classical
  have hle := (Nat.factorization_le_iff_dvd hp0 hM).mpr hdM r.val
  by_cases h0 : p.1.factorization r.val = 0
  · have hratio : (leafNum (phasesAt rows t) r p : ℚ) / (leafDenom (phasesAt rows t) r : ℚ) = 1 := by
      unfold leafNum
      rw [ite_eq_left h0]
      exact div_self (by exact_mod_cast (leafDenom_pos (phasesAt rows t) r).ne')
    rw [hratio]
    unfold prob
    calc
      (∑ x : Axis r, if axisEvent hM r p x = true then K.weight r u x else 0) ≤ ∑ x, K.weight r u x := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · exact le_rfl
        · exact K.nonneg r u x
      _ = 1 := K.normalized r u
  · have hpos := Nat.pos_of_ne_zero h0
    rw [leafNum_ratio (phasesAt rows t) r hfive p hpos hle]
    have heq : axisEvent hM r p = depthEvent r (p.1.factorization r.val) hle p.2 := by
      funext y
      apply Bool.eq_iff_iff.mpr
      unfold axisEvent depthEvent
      rw [decide_eq_true_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hq⟩
        exact hq
      · intro hq
        exact ⟨hp0, hdM, hq⟩
    rw [heq]
    exact actualKernel_depth_cap_at_observed_bare rows bad t K r hfive u _ hle p.2 hpos

#print axioms firstAt_nonneg_le_one
#print axioms depthCapAt_eq_firstAt_div_pow
#print axioms leafNum_le_leafDenom
#print axioms leafNum_ratio
#print axioms actualKernel_axisEvent_cap_leaf

end CRTLeafRational
