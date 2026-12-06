import PhysicalCRT
import PhysicalHistoryCaps

namespace PhysicalCRT

open CoverCRTProjection

variable {M d : ℕ}

abbrev EarlierPrime (M i : ℕ) := {p : M.primeFactors // p.val < i}

abbrev EarlierAxes (M i : ℕ) :=
  (p : EarlierPrime M i) → ZMod (p.val.val ^ M.factorization p.val.val)

def prefixAxes (i : ℕ) (z : Axes M) : EarlierAxes M i := fun p => z p.val

/-- The ambient integer-indexed history and the strictly earlier prime
coordinates have the same fibres. Nonprime indices have exponent zero. -/
theorem primePrefixHistory_eq_iff_prefix (hM : M ≠ 0) (i : ℕ) (x z : Fin M) :
    primePrefixHistory M i x = primePrefixHistory M i z ↔
      prefixAxes i (coords hM x) = prefixAxes i (coords hM z) := by
  constructor
  · intro h
    funext p
    have he := congrArg (fun f : Fin i → Fin M => (f ⟨p.val.val, p.property⟩).val) h
    change coords hM x p.val = coords hM z p.val
    rw [coords_apply, coords_apply, ZMod.natCast_eq_natCast_iff']
    exact he
  · intro h
    funext j
    apply Fin.ext
    by_cases hj : j.val ∈ M.primeFactors
    · let p : EarlierPrime M i := ⟨⟨j.val, hj⟩, j.isLt⟩
      have he := congrFun h p
      change coords hM x p.val = coords hM z p.val at he
      rw [coords_apply, coords_apply, ZMod.natCast_eq_natCast_iff'] at he
      exact he
    · have he : M.factorization j.val = 0 := by
        simpa only [← Nat.support_factorization M, Finsupp.mem_support_iff, not_not] using hj
      simp [primePrefixHistory, he, Nat.mod_one]

noncomputable def component (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M)
    (a : ℤ) (q : d.primeFactors) (z : Axes M) : Prop :=
  ZMod.castHom (axis_dvd hd hM hdM q) (ZMod (q.val ^ d.factorization q.val))
    (z (liftPrime hM hdM q)) = (a : ZMod (q.val ^ d.factorization q.val))

theorem component_apply_iff (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M)
    (a : ℤ) (q : d.primeFactors) (x : Fin M) :
    component hd hM hdM a q (coords hM x) ↔
      ((x.val : ℤ) ≡ a [ZMOD ((q.val ^ d.factorization q.val : ℕ) : ℤ)]) := by
  unfold component
  have hc : ZMod.castHom (axis_dvd hd hM hdM q) (ZMod (q.val ^ d.factorization q.val))
      (coords hM x (liftPrime hM hdM q)) =
      (x.val : ZMod (q.val ^ d.factorization q.val)) := by
    simp [coords_apply, liftPrime]
  rw [hc, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff]

noncomputable def axisMass (w : Axes M → ℚ) (A : Axes M → Prop) : ℚ := by
  classical
  exact ∑ z, if A z then w z else 0

theorem pull_axisMass (hM : M ≠ 0) (w : Axes M → ℚ) (A : Axes M → Prop) :
    eventMass (pull hM w) (fun x => A (coords hM x)) = axisMass w A := by
  classical
  exact pull_mass hM w A

/-- A local mass bound on the earlier CRT axes transfers to the exact
history cell used in the physical exceptional charge theorem. Unreachable
encoded history values contribute zero. -/
theorem pull_history_component_cap (hd : d ≠ 0) (hM : M ≠ 0) (hdM : d ∣ M)
    (a : ℤ) (q : d.primeFactors) (w : Axes M → ℚ) (c : ℚ)
    (hcap : ∀ v : EarlierAxes M q.val,
      axisMass w (fun z => prefixAxes q.val z = v ∧ component hd hM hdM a q z) ≤
        c * axisMass w (fun z => prefixAxes q.val z = v)) :
    ∀ y : Fin q.val → Fin M,
    eventMass (pull hM w) (fun x => primePrefixHistory M q.val x = y ∧
      (x.val : ℤ) ≡ a [ZMOD ((q.val ^ d.factorization q.val : ℕ) : ℤ)]) ≤
      c * eventMass (pull hM w) (fun x => primePrefixHistory M q.val x = y) := by
  classical
  intro y
  by_cases h : ∃ x, primePrefixHistory M q.val x = y
  · obtain ⟨x₀, hx₀⟩ := h
    let v := prefixAxes q.val (coords hM x₀)
    have hcell (x) : primePrefixHistory M q.val x = y ↔
        prefixAxes q.val (coords hM x) = v := by
      rw [← hx₀]
      exact primePrefixHistory_eq_iff_prefix hM q.val x x₀
    have hbase : (fun x => primePrefixHistory M q.val x = y) =
        (fun x => prefixAxes q.val (coords hM x) = v) := funext (fun x => propext (hcell x))
    have hall : (fun x => primePrefixHistory M q.val x = y ∧
        (x.val : ℤ) ≡ a [ZMOD ((q.val ^ d.factorization q.val : ℕ) : ℤ)]) =
        (fun x => prefixAxes q.val (coords hM x) = v ∧
          component hd hM hdM a q (coords hM x)) := by
      funext x
      exact propext (and_congr (hcell x) (component_apply_iff hd hM hdM a q x).symm)
    rw [hall, hbase,
      pull_axisMass hM w (fun z => prefixAxes q.val z = v ∧ component hd hM hdM a q z),
      pull_axisMass hM w (fun z => prefixAxes q.val z = v)]
    exact hcap v
  · have hc (x) : primePrefixHistory M q.val x ≠ y := fun hx => h ⟨x, hx⟩
    simp [eventMass, hc]

/-- The exceptional charge on the physical exterior period is bounded by
2/35 from local caps on the actual CRT coordinate-prefix cells. -/
theorem lcm_exceptional_charge_of_axes_history_caps {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (a : ι → ℤ) (hm : ∀ j, 1 < m j) (hodd : ∀ j, Odd (m j))
    (hinj : Function.Injective m) :
    let Q := Finset.univ.lcm m
    let h := Q.factorization 3
    let M := ordCompl[3] Q
    let rows := fun j => Row.ofCongruence (m j) (a j)
    ∀ (hM : M ≠ 0) (w : Fin (3 ^ h) → Axes M → ℚ), (∀ t z, 0 ≤ w t z) →
    (∀ t ∈ liveFibres rows h, ∑ z, w t z = 1) →
    (∀ d e, RepeatsMixed rows h d → RepeatsMixed rows h e → d = e) →
    (∀ t ∈ liveFibres rows h, ∀ p ∈ mixedDiscarded rows t.val,
      ∀ (hd : p.1 ≠ 0) (hdM : p.1 ∣ M) (q : p.1.primeFactors)
        (v : EarlierAxes M q.val),
      axisMass (w t) (fun z => prefixAxes q.val z = v ∧ component hd hM hdM p.2 q z) ≤
        MixedCapSchedule.depthCap q.val (p.1.factorization q.val) *
          axisMass (w t) (fun z => prefixAxes q.val z = v)) →
    meanOn (liveFibres rows h)
      (fun t => eventMass (pull hM (w t)) (UnionHit (mixedDiscarded rows t.val))) ≤
        2 / 35 := by
  classical
  dsimp only
  intro hM w hw hnorm hex hcaps
  apply lcm_exceptional_charge_of_history_caps m a hm hodd hinj
    (fun t => pull hM (w t)) (fun t x => hw t (coords hM x))
    (fun t ht => pull_normalized hM (w t) (hnorm t ht)) hex
  intro t ht p hp q hq y
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  obtain ⟨ha, _, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨j, _, _, he⟩ := (mem_phasesAt _ _ p).mp ha
  have hp1 : p.1 = ordCompl[3] (m j) := (congrArg Prod.fst he).symm
  have hd : p.1 ≠ 0 := by
    rw [hp1]
    exact (Nat.ordCompl_pos 3 (hm0 j)).ne'
  obtain ⟨_, _, hdiv⟩ := lcm_split_data m a hm0
  have hdM : p.1 ∣ ordCompl[3] (Finset.univ.lcm m) := by
    rw [hp1]
    exact hdiv j
  exact pull_history_component_cap hd hM hdM p.2 ⟨q, hq⟩
    (w t) _ (hcaps t ht p hp hd hdM ⟨q, hq⟩) y

#print axioms primePrefixHistory_eq_iff_prefix
#print axioms component_apply_iff
#print axioms pull_history_component_cap
#print axioms lcm_exceptional_charge_of_axes_history_caps

end PhysicalCRT

