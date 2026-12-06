module

public import Flights.FD121T3.M3Height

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

/- FORK: the T-family lemmas restr_of_hyp, charge_le_hinge, no_mixed_small, charge_zero_small are removed. -/

end M3

end SchroederCovering
