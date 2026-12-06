module

public import RequestProject.M3Height

/-!
# M3: original labels at a stage and the pointwise charge bound

At stage `j` (prime `q = p_j`), every class mixed at `j` is a label. Its coordinate events are
the depth events of its actual exponents at the earlier coordinates (depth `0`, the whole
coordinate, at `j` and later). The weight is `(q-1)/q^{b_i}` with `b_i = v_q(m_i)`.
-/

@[expose] public section

namespace SchroederCovering

namespace M3

open Finset M1

variable (F : CongruenceFamily)

/-- Label depth at coordinate `k`: the actual exponent before `j`, `0` from `j` on. -/
def labDepth (j : Fin (numCoords F)) (i : Fin F.size) (k : Fin (numCoords F)) : ℕ :=
  if k < j then (F.m i).factorization (coordPrime F k) else 0

lemma res_lt (i : Fin F.size) (k : Fin (numCoords F)) :
    (F.a i % ((coordPrime F k ^ coordExp F k : ℕ) : ℤ)).toNat < coordPrime F k ^ coordExp F k := by
  have hpos : (0 : ℤ) < ((coordPrime F k ^ coordExp F k : ℕ) : ℤ) := by
    exact_mod_cast coordPow_pos F k
  have h1 := Int.emod_nonneg (F.a i) hpos.ne'
  have h2 := Int.emod_lt_of_pos (F.a i) hpos
  omega

/-- Residue of `a_i` at coordinate `k`. -/
def labRes (i : Fin F.size) (k : Fin (numCoords F)) : Coord F k :=
  ⟨(F.a i % ((coordPrime F k ^ coordExp F k : ℕ) : ℤ)).toNat, res_lt F i k⟩

/-- Label coordinate events. -/
def labEvent (j : Fin (numCoords F)) (i : Fin F.size) (k : Fin (numCoords F)) :
    Finset (Coord F k) :=
  depthEvent F k (labDepth F j i k) (labRes F i k)

/-- Label caps `min(1, C_{p_k} p_k^{-depth})`. -/
noncomputable def labCap (fam : Family) (δ : ℕ → ℝ) (j : Fin (numCoords F)) (i : Fin F.size)
    (k : Fin (numCoords F)) : ℝ :=
  min 1 (capConst fam δ (coordPrime F k) / (coordPrime F k : ℝ) ^ labDepth F j i k)

open Classical in
/-- Label weights `(q-1)/q^{b_i}` on classes mixed at `j`. -/
noncomputable def labWeight (j : Fin (numCoords F)) (i : Fin F.size) : ℝ :=
  if IsMixedAt F i j then ((coordPrime F j : ℝ) - 1) / (coordPrime F j : ℝ) ^
    (F.m i).factorization (coordPrime F j) else 0

/-- The convex hinge applied at stage `q`. -/
noncomputable def hinge (δ : ℕ → ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  max 0 (s - δ q * ((q : ℝ) - 2)) / (((q : ℝ) - 2) * (1 - δ q))

lemma labDepth_le (j : Fin (numCoords F)) (i : Fin F.size) (k : Fin (numCoords F)) :
    labDepth F j i k ≤ coordExp F k := by
  unfold labDepth; split_ifs
  · exact fact_le_coordExp F k i
  · exact Nat.zero_le _

lemma mem_depthEvent_zero (k : Fin (numCoords F)) (t z : Coord F k) : z ∈ depthEvent F k 0 t := by
  unfold depthEvent; simp [Nat.mod_one]

/-- Depth-event membership is the integer congruence. -/
lemma mem_depthEvent_iff (k : Fin (numCoords F)) (i : Fin F.size) (v : ℕ)
    (hv : v ≤ coordExp F k) (z : Coord F k) :
    z ∈ depthEvent F k v (labRes F i k) ↔
      ((z : ℕ) : ℤ) ≡ F.a i [ZMOD ((coordPrime F k ^ v : ℕ) : ℤ)] := by
  unfold depthEvent labRes
  simp only [mem_filter, mem_univ, true_and]
  set N : ℕ := coordPrime F k ^ v
  set M : ℕ := coordPrime F k ^ coordExp F k
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast coordPow_pos F k
  have hNM : (N : ℤ) ∣ (M : ℤ) := by exact_mod_cast pow_dvd_pow _ hv
  have htn : (((F.a i % (M : ℤ)).toNat : ℕ) : ℤ) = F.a i % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM.ne')
  unfold Int.ModEq
  constructor
  · intro h
    have h' : (((z : ℕ) % N : ℕ) : ℤ) = ((((F.a i % (M : ℤ)).toNat) % N : ℕ) : ℤ) := by
      rw [h]
    push_cast at h'
    rw [htn, Int.emod_emod_of_dvd _ hNM] at h'
    exact h'
  · intro h
    have : (((z : ℕ) % N : ℕ) : ℤ) = ((((F.a i % (M : ℤ)).toNat) % N : ℕ) : ℤ) := by
      push_cast
      rw [htn, Int.emod_emod_of_dvd _ hNM]
      exact h
    exact_mod_cast this

/-- Class membership after updating coordinate `j`, for a class mixed at `j`. -/
lemma classMem_update_iff {j : Fin (numCoords F)} {i : Fin F.size} (hm : IsMixedAt F i j)
    (ω : CRTSpace F) (y : Coord F j) :
    ClassMem F i (Function.update ω j y) ↔
      (∀ k, ω k ∈ labEvent F j i k) ∧
        y ∈ depthEvent F j ((F.m i).factorization (coordPrime F j)) (labRes F i j) := by
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · unfold labEvent labDepth
      split_ifs with hk
      · rw [mem_depthEvent_iff F k i _ (fact_le_coordExp F k i)]
        have := h k
        rwa [Function.update_of_ne hk.ne] at this
      · exact mem_depthEvent_zero F k _ _
    · rw [mem_depthEvent_iff F j i _ (fact_le_coordExp F j i)]
      have := h j
      rwa [Function.update_self] at this
  · rintro ⟨h1, h2⟩ k
    rcases lt_trichotomy k j with hk | rfl | hk
    · rw [Function.update_of_ne hk.ne]
      have := h1 k
      unfold labEvent labDepth at this
      rw [if_pos hk, mem_depthEvent_iff F k i _ (fact_le_coordExp F k i)] at this
      exact this
    · rw [Function.update_self]
      exact (mem_depthEvent_iff F k i _ (fact_le_coordExp F k i) y).1 h2
    · rw [mixed_fact_later F hm hk, pow_zero]
      exact Int.modEq_one

/-- The family restriction holds for every modulus. -/
lemma restr_of_hyp {fam : Family} (hF : FamilyHyp fam F) (i : Fin F.size) :
    Restr fam (F.m i) := by
  obtain ⟨_, hres⟩ := hF
  cases fam
  · exact hres i
  · exact hres i
  · exact hres i

/-- `stageCharge ≤ hinge(original load)` pointwise, on the charged range. -/
lemma charge_le_hinge (fam : Family) (hF : FamilyHyp fam F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (hq3 : coordPrime F j ≠ 3) (ω : CRTSpace F) :
    stageCharge F δ j ω ≤
      hinge δ (coordPrime F j) (originalLoad (labWeight F j) (labEvent F j) ω) := by
  classical
  have hOD : OddDistinct F := hF.1
  have h5n : 5 ≤ coordPrime F j := by
    have h3 := three_le_coordPrime F hOD.2.2 j
    have hp := coordPrime_prime F j
    by_contra hlt
    have : coordPrime F j = 3 ∨ coordPrime F j = 4 := by omega
    rcases this with h | h
    · exact hq3 h
    · rw [h] at hp; exact absurd hp (by norm_num)
  set q := coordPrime F j with hqdef
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast h5n
  obtain ⟨hd0, hd1⟩ := hδ q
  have hcap : baseCap fam q = ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
    baseCap_generic fam q (fun h => hq3 h.1)
  -- the mixed load is at most `S/(q-2)`
  have hload : mixedLoad F j ω ≤
      originalLoad (labWeight F j) (labEvent F j) ω / ((q : ℝ) - 2) := by
    unfold mixedLoad originalLoad
    calc ∑ y, baseLaw F j y * (if MixedCovered F j (Function.update ω j y) then 1 else 0)
        ≤ ∑ y, baseLaw F j y * ∑ i,
            (if IsMixedAt F i j ∧ ClassMem F i (Function.update ω j y) then (1 : ℝ) else 0) := by
          refine sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (baseLaw_nonneg F hOD j y))
          split_ifs with hc
          · obtain ⟨i, hi⟩ := hc
            exact single_le_sum (f := fun i => if IsMixedAt F i j ∧
              ClassMem F i (Function.update ω j y) then (1 : ℝ) else 0)
              (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ i) |>.trans' (by simp [hi])
          · exact sum_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl)
      _ = ∑ i, ∑ y, baseLaw F j y *
            (if IsMixedAt F i j ∧ ClassMem F i (Function.update ω j y) then (1 : ℝ) else 0) := by
          simp_rw [mul_sum]; rw [sum_comm]
      _ ≤ ∑ i, (labWeight F j i * if ∀ k, ω k ∈ labEvent F j i k then 1 else 0) /
            ((q : ℝ) - 2) := by
          refine sum_le_sum (fun i _ => ?_)
          by_cases hm : IsMixedAt F i j
          · simp_rw [hm, true_and, classMem_update_iff F hm ω]
            unfold labWeight
            rw [if_pos hm]
            by_cases hall : ∀ k, ω k ∈ labEvent F j i k
            · simp only [hall, implies_true, true_and, if_true, mul_one, mul_ite, mul_zero]
              rw [← sum_filter]
              have hfil : univ.filter (fun y => y ∈ depthEvent F j
                  ((F.m i).factorization q) (labRes F i j)) =
                  depthEvent F j ((F.m i).factorization q) (labRes F i j) := by
                ext y; simp
              rw [hfil]
              have := m1_baseLawDepthCap fam F hF j _ (labRes F i j) (fact_le_coordExp F j i)
              rw [hcap] at this
              refine this.trans (le_of_eq ?_)
              have : (q : ℝ) - 2 ≠ 0 := by linarith
              field_simp
              rfl
            · simp only [hall, false_and, if_false, mul_zero, sum_const_zero, zero_div,
                le_refl]
          · simp only [hm, false_and, if_false, mul_zero, sum_const_zero]
            unfold labWeight; rw [if_neg hm]; simp
      _ = _ := by rw [sum_div]
  unfold stageCharge hinge
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hpos : 0 < 1 - δ q := by linarith
  rw [div_le_div_iff₀ hpos (mul_pos hq2 hpos)]
  have : max 0 (mixedLoad F j ω - δ q) * ((q : ℝ) - 2) ≤
      max 0 (originalLoad (labWeight F j) (labEvent F j) ω - δ q * ((q : ℝ) - 2)) := by
    rw [le_div_iff₀ hq2] at hload
    rcases le_total (mixedLoad F j ω - δ q) 0 with h | h
    · rw [max_eq_left h, zero_mul]; exact le_max_left _ _
    · rw [max_eq_right h]
      exact le_max_of_le_right (by nlinarith)
  nlinarith [le_max_left 0 (originalLoad (labWeight F j) (labEvent F j) ω - δ q * ((q : ℝ) - 2))]

/-! ## Stages with no mixed classes -/

lemma no_mixed_small (fam : Family) (hF : FamilyHyp fam F) (j : Fin (numCoords F))
    (hq : coordPrime F j ≤ threshold fam) (i : Fin F.size) : ¬ IsMixedAt F i j := by
  have hOD : OddDistinct F := hF.1
  have h3 := three_le_coordPrime F hOD.2.2 j
  have hp := coordPrime_prime F j
  intro hm
  have hne : F.m i ≠ 0 := m_ne_zero F j i
  have hodd := hOD.2.2 i
  -- prime factors of `m i` are `3` or `5`, and `≤ q`
  have hpf : ∀ r, r.Prime → r ∣ F.m i → r = 3 ∨ r = 5 := by
    intro r hr hrd
    have hle := hm.2.1 r hr hrd
    have hr2 : r ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hrd)
    have hthr : threshold fam ≤ 5 := by cases fam <;> simp [threshold]
    have := hr.two_le
    have hr5 : r ≤ 5 := by omega
    interval_cases r <;> first | omega | (exact absurd hr (by norm_num))
  -- if every prime factor is `q`, the class is pure
  have pure_of : (∀ s, s.Prime → s ∣ F.m i → s = coordPrime F j) → IsPureAt F i j := by
    intro hall
    have he := Nat.eq_prime_pow_of_unique_prime_dvd hne (fun {d} hd hdd => hall d hd hdd)
    refine ⟨(F.m i).primeFactorsList.length, ?_, he⟩
    by_contra h0
    have : (F.m i).primeFactorsList.length = 0 := by omega
    rw [this, pow_zero] at he
    have := hOD.1 i
    omega
  by_cases hq3 : coordPrime F j = 3
  · apply hm.2.2
    apply pure_of
    intro s hs hsd
    have := hm.2.1 s hs hsd
    rcases hpf s hs hsd with h | h <;> omega
  · have hq5 : coordPrime F j = 5 := by
      have hthr : threshold fam ≤ 5 := by cases fam <;> simp [threshold]
      have hq5' : coordPrime F j ≤ 5 := by omega
      interval_cases h : coordPrime F j <;> first | omega | (exact absurd hp (by norm_num))
    have hfam : fam = .T3 := by
      cases fam <;> simp [threshold] at hq <;> first | omega | rfl
    subst hfam
    by_cases h3 : 3 ∣ F.m i
    · have h5 : 5 ∣ F.m i := hq5 ▸ hm.1
      exact (restr_of_hyp F hF i).1
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5 : 3 * 5 ∣ F.m i)
    · apply hm.2.2
      apply pure_of
      intro s hs hsd
      rcases hpf s hs hsd with h | h
      · exact absurd (h ▸ hsd) h3
      · omega

open Classical in
/-- With no mixed classes, the stage charge vanishes. -/
lemma charge_zero_small (fam : Family) (hF : FamilyHyp fam F) (δ : ℕ → ℝ) (hδ : ValidSchedule δ)
    (j : Fin (numCoords F)) (hq : coordPrime F j ≤ threshold fam) (ω : CRTSpace F) :
    stageCharge F δ j ω = 0 := by
  have h0 : mixedLoad F j ω = 0 := by
    unfold mixedLoad
    apply sum_eq_zero
    intro y _
    rw [if_neg, mul_zero]
    rintro ⟨i, hi, _⟩
    exact no_mixed_small F fam hF j hq i hi
  unfold stageCharge
  rw [h0, max_eq_left (by linarith [(hδ (coordPrime F j)).1]), zero_div]

end M3

end SchroederCovering
