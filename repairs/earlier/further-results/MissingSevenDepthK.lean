import MissingSevenBridge

/-!
# Missing-7 Milestone 3: General Depth-`k` (`7^k`), Single-Fibre `T_22` Counterexample,
and Live-Fibre Averaged `T_22` Positive Bound

Companion module to `MissingSevenFibre` and `MissingSevenBridge` (both unmodified).
Answers the Milestone 3 research fork (`#94`):
1. **General depth-`k` (`Fin (7^k)`, `k ≥ 1`, `C_7 = 3/2`)**:
   - Exact zero-loss phase transition `|S| ≥ (2 * 7^k + 1) / 3`.
   - Exact zero-weight nonnegativity boundary `0 ≤ w_0 ↔ 7^(k-1) ≤ |S|`.
   - Chord lower bound `|S| / 7^k ≤ fibreMass (7^k) (optDensity (7^k) C7 S)`.
   - Uniform all-depths positive floors for `T_schroeder` (`w_0 > 1/4` for all `k ≥ 1`,
     and `w_0 ≥ 87/343` at depth 3) and `T_box21` (`w_0 > 0` for all `k ≥ 1`,
     and `w_0 ≥ 3/686` at depth 3).
2. **Single-fibre `T_22` counterexample (`T_22 = {1,3,5,9,15,25,45,75,225}`)**:
   - Explicit 15-modulus distinct odd family omitting `7` where `x = 0` avoids all 8
     pure `{3,5}`-moduli dividing `225`, yet 7 depth-1 moduli `{21,35,63,105,175,315,525}`
     cover all of `Fin 7`, forcing `|S(0)| = 0` and `fibreMass = 0`.
3. **Averaged `T_22` rescue over live `{3,5}`-fibres `L ⊆ Fin 225`**:
   - Proves `71 ≤ L.card` for any choice of one residue class per modulus in
     `{3, 9, 5, 25, 15, 45, 75, 225}`.
   - Proves strictly positive averaged surviving mass and zero weight over any
     `L ⊆ Fin 225` with `71 ≤ L.card`:
     - Depth 2 (`Fin 49`): `avg M* ≥ 1984 / 3479`, `avg w_0 ≥ 2477 / 6958 > 0`.
     - All finite depths `k ≥ 1` (`Fin (7^k)`): `avg M_k* ≥ 555 / 994`,
       `avg w_0 ≥ 171 / 497 > 0`.
-/

namespace MissingSevenDepthK

open scoped BigOperators
open MissingSevenFibre MissingSevenBridge

/-! ### Part 1: General Depth-`k` (`Fin (7^k)`, `C_7 = 3/2`) -/

lemma seven_pow_pos (k : ℕ) : 0 < 7 ^ k := Nat.pow_pos (by decide)

lemma seven_pow_mod_three (k : ℕ) : 7 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => omega

lemma six_dvd_seven_pow_sub_one (n : ℕ) : 6 ∣ (7 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 7 ^ n := Nat.one_le_pow n 7 (by decide)
    have hmul : 7 ^ (n + 1) - 1 = 7 * (7 ^ n - 1) + 6 := by
      have : 7 ^ (n + 1) = 7 * 7 ^ n := by ring
      omega
    rw [hmul]
    exact dvd_add (dvd_mul_of_dvd_right ih 7) (dvd_refl 6)

/-- Exact depth-`k` phase transition on `Fin (7^k)` with cap `C_7 = 3/2`:
`M* = 1` iff `|S| ≥ (2 * 7^k + 1) / 3`. -/
theorem depthK_phase_transition (k : ℕ) (S : Finset (Fin (7 ^ k))) :
    ((2 * 7 ^ k + 1) / 3 ≤ S.card → fibreMass (7 ^ k) (optDensity (7 ^ k) C7 S) = 1) ∧
    (S.card < (2 * 7 ^ k + 1) / 3 →
      fibreMass (7 ^ k) (optDensity (7 ^ k) C7 S) = 3 * (S.card : ℚ) / (2 * (7 ^ k : ℚ))) := by
  rw [fibreMass_optDensity (seven_pow_pos k) C7 S]
  unfold C7
  push_cast
  have hmod := seven_pow_mod_three k
  have hpos : (0 : ℚ) < (7 ^ k : ℚ) := by exact_mod_cast seven_pow_pos k
  constructor
  · intro h
    have hnat : 2 * 7 ^ k ≤ 3 * S.card := by omega
    have hq : 2 * (7 ^ k : ℚ) ≤ 3 * (S.card : ℚ) := by exact_mod_cast hnat
    apply min_eq_left
    rw [le_div_iff₀ hpos]
    linarith
  · intro h
    have hnat : 3 * S.card ≤ 2 * 7 ^ k := by omega
    have hq : 3 * (S.card : ℚ) ≤ 2 * (7 ^ k : ℚ) := by exact_mod_cast hnat
    have hle : (3 : ℚ) / 2 * (S.card : ℚ) / (7 ^ k : ℚ) ≤ 1 := by
      rw [div_le_iff₀ hpos]
      linarith
    rw [min_eq_right hle]
    ring

/-- Exact depth-`k` zero-weight nonnegativity boundary (`k ≥ 1`):
`0 ≤ zeroWeight M*` iff `7^(k - 1) ≤ |S|`. -/
theorem depthK_zeroWeight_nonneg_iff (k : ℕ) (hk : 1 ≤ k) (S : Finset (Fin (7 ^ k))) :
    0 ≤ zeroWeight (fibreMass (7 ^ k) (optDensity (7 ^ k) C7 S)) ↔ 7 ^ (k - 1) ≤ S.card := by
  unfold zeroWeight level1Cap
  rw [fibreMass_optDensity (seven_pow_pos k) C7 S]
  unfold C7
  push_cast
  have hpow : 7 ^ k = 7 * 7 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    ring
  have hpowq : (7 ^ k : ℚ) = 7 * (7 ^ (k - 1) : ℚ) := by exact_mod_cast hpow
  have hpos : (0 : ℚ) < (7 ^ (k - 1) : ℚ) := by exact_mod_cast seven_pow_pos (k - 1)
  have hposk : (0 : ℚ) < (7 ^ k : ℚ) := by exact_mod_cast seven_pow_pos k
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hmin : min (1 : ℚ) (3 / 2 * (S.card : ℚ) / (7 ^ k : ℚ)) ≤
        3 / 2 * (S.card : ℚ) / (7 ^ k : ℚ) := min_le_right _ _
    have h1 : (3 : ℚ) / 14 ≤ 3 / 2 * (S.card : ℚ) / (7 ^ k : ℚ) := by linarith
    rw [le_div_iff₀ hposk] at h1
    have hltq : (S.card : ℚ) < (7 ^ (k - 1) : ℚ) := by exact_mod_cast hlt
    rw [hpowq] at h1
    nlinarith
  · intro h
    have hq : (7 ^ (k - 1) : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
    have h1 : (3 : ℚ) / 14 ≤ 1 := by norm_num
    have h2 : (3 : ℚ) / 14 ≤ 3 / 2 * (S.card : ℚ) / (7 ^ k : ℚ) := by
      rw [le_div_iff₀ hposk, hpowq]
      nlinarith
    have hmin := le_min h1 h2
    linarith

/-- Chord lower bound on `Fin (7^k)`: `|S| / 7^k ≤ fibreMass (7^k) (optDensity (7^k) C7 S)`. -/
theorem depthK_chord_lower (k : ℕ) (S : Finset (Fin (7 ^ k))) :
    (S.card : ℚ) / (7 ^ k : ℚ) ≤ fibreMass (7 ^ k) (optDensity (7 ^ k) C7 S) := by
  rw [fibreMass_optDensity (seven_pow_pos k) C7 S]
  unfold C7
  push_cast
  have hpos : (0 : ℚ) < (7 ^ k : ℚ) := by exact_mod_cast seven_pow_pos k
  have hle : (S.card : ℚ) ≤ (7 ^ k : ℚ) := by
    have : S.card ≤ 7 ^ k := by
      have := Finset.card_le_univ S
      simpa [Fintype.card_fin] using this
    exact_mod_cast this
  apply le_min
  · exact (div_le_one hpos).mpr hle
  · apply div_le_div_of_nonneg_right _ hpos.le
    have hnonneg : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg S.card
    linarith

/-- Uniform all-depths positive floors (`k ≥ 1`) for `T_schroeder` (`w_0 > 1/4`)
and `T_box21` (`w_0 > 0`). -/
theorem depthK_schroeder_and_box21_uniform_floors (k : ℕ) (hk : 1 ≤ k)
    (S : Finset (Fin (7 ^ k))) :
    (7 ^ k - S.card ≤ 4 * 7 ^ (k - 1) + 5 * ((7 ^ (k - 1) - 1) / 6) →
      (1 : ℚ) / 4 < zeroWeight (fibreMass (7 ^ k) (optDensity (7 ^ k) C7 S))) ∧
    (7 ^ k - S.card ≤ 5 * 7 ^ (k - 1) + 6 * ((7 ^ (k - 1) - 1) / 6) →
      0 < zeroWeight (fibreMass (7 ^ k) (optDensity (7 ^ k) C7 S))) := by
  have hpow : 7 ^ k = 7 * 7 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    ring
  have hdvd := six_dvd_seven_pow_sub_one (k - 1)
  have h6 : 6 * ((7 ^ (k - 1) - 1) / 6) = 7 ^ (k - 1) - 1 := Nat.mul_div_cancel' hdvd
  have h1le : 1 ≤ 7 ^ (k - 1) := Nat.one_le_pow (k - 1) 7 (by decide)
  have hposk : (0 : ℚ) < (7 ^ k : ℚ) := by exact_mod_cast seven_pow_pos k
  have hpowq : (7 ^ k : ℚ) = 7 * (7 ^ (k - 1) : ℚ) := by exact_mod_cast hpow
  unfold zeroWeight level1Cap
  rw [fibreMass_optDensity (seven_pow_pos k) C7 S]
  unfold C7
  push_cast
  constructor
  · intro hcov
    have hnat : 6 * (7 ^ k - S.card) ≤ 29 * 7 ^ (k - 1) - 5 := by omega
    have hS : 13 * 7 ^ (k - 1) + 5 ≤ 6 * S.card := by omega
    have hSq : 13 * (7 ^ (k - 1) : ℚ) + 5 ≤ 6 * (S.card : ℚ) := by exact_mod_cast hS
    have h1 : (1 : ℚ) / 4 + 3 / 14 < 1 := by norm_num
    have h2 : (1 : ℚ) / 4 + 3 / 14 < 3 / 2 * (S.card : ℚ) / (7 ^ k : ℚ) := by
      rw [lt_div_iff₀ hposk, hpowq]
      nlinarith
    have hmin := lt_min h1 h2
    linarith
  · intro hcov
    have hnat : 7 ^ k - S.card ≤ 6 * 7 ^ (k - 1) - 1 := by omega
    have hS : 7 ^ (k - 1) + 1 ≤ S.card := by omega
    have hSq : (7 ^ (k - 1) : ℚ) + 1 ≤ (S.card : ℚ) := by exact_mod_cast hS
    have h1 : (3 : ℚ) / 14 < 1 := by norm_num
    have h2 : (3 : ℚ) / 14 < 3 / 2 * (S.card : ℚ) / (7 ^ k : ℚ) := by
      rw [lt_div_iff₀ hposk, hpowq]
      nlinarith
    have hmin := lt_min h1 h2
    linarith

/-- Explicit depth-3 (`Fin 343`) bounds for `T_schroeder` (`|S| ≥ 107`) and `T_box21` (`|S| ≥ 50`). -/
theorem depth3_schroeder_and_box21 (S : Finset (Fin 343)) :
    (107 ≤ S.card → 321 / 686 ≤ fibreMass 343 (optDensity 343 C7 S) ∧
      87 / 343 ≤ zeroWeight (fibreMass 343 (optDensity 343 C7 S))) ∧
    (50 ≤ S.card → 75 / 343 ≤ fibreMass 343 (optDensity 343 C7 S) ∧
      3 / 686 ≤ zeroWeight (fibreMass 343 (optDensity 343 C7 S))) := by
  rw [fibreMass_optDensity (by decide) C7 S]
  unfold zeroWeight level1Cap C7
  constructor
  · intro h
    have hq : (107 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
    have h1 : (321 : ℚ) / 686 ≤ min 1 (3 / 2 * (S.card : ℚ) / 343) := by
      apply le_min <;> linarith
    exact ⟨h1, by linarith⟩
  · intro h
    have hq : (50 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast h
    have h1 : (75 : ℚ) / 343 ≤ min 1 (3 / 2 * (S.card : ℚ) / 343) := by
      apply le_min <;> linarith
    exact ⟨h1, by linarith⟩

/-! ### Part 2: Explicit Single-Fibre `T_22` Counterexample (`|S(0)| = 0`, `7 ∉ M`) -/

/-- The `{3,5}`-cofactor set `T_22 = {1, 3, 5, 9, 15, 25, 45, 75, 225}`. -/
def T_22 : Finset ℕ := {1, 3, 5, 9, 15, 25, 45, 75, 225}

/-- Explicit 15-row distinct odd family omitting modulus `7`:
- Indices `0..7`: pure `{3,5}`-moduli `{3,5,9,15,25,45,75,225}` with residue `1` (so `x = 0` is live).
- Indices `8..14`: depth-1 moduli `{21,35,63,105,175,315,525}` hitting `x = 0` and covering `0..6 mod 7`. -/
def counterexampleRows : Fin 15 → CongruenceRow
  | ⟨0, _⟩  => ⟨3,   1,   by decide⟩
  | ⟨1, _⟩  => ⟨5,   1,   by decide⟩
  | ⟨2, _⟩  => ⟨9,   1,   by decide⟩
  | ⟨3, _⟩  => ⟨15,  1,   by decide⟩
  | ⟨4, _⟩  => ⟨25,  1,   by decide⟩
  | ⟨5, _⟩  => ⟨45,  1,   by decide⟩
  | ⟨6, _⟩  => ⟨75,  1,   by decide⟩
  | ⟨7, _⟩  => ⟨225, 1,   by decide⟩
  | ⟨8, _⟩  => ⟨21,  0,   by decide⟩   -- 0 mod 3,  0 mod 7
  | ⟨9, _⟩  => ⟨35,  15,  by decide⟩   -- 0 mod 5,  1 mod 7
  | ⟨10, _⟩ => ⟨63,  9,   by decide⟩   -- 0 mod 9,  2 mod 7
  | ⟨11, _⟩ => ⟨105, 45,  by decide⟩   -- 0 mod 15, 3 mod 7
  | ⟨12, _⟩ => ⟨175, 25,  by decide⟩   -- 0 mod 25, 4 mod 7
  | ⟨13, _⟩ => ⟨315, 180, by decide⟩   -- 0 mod 45, 5 mod 7
  | ⟨14, _⟩ => ⟨525, 300, by decide⟩   -- 0 mod 75, 6 mod 7

/-- Decisive refutation of single-fibre worst-case `T_22`:
there exists a finite distinct odd family omitting modulus `7` such that `x = 0` avoids
every pure `{3,5}`-modulus dividing `225`, yet `activeDepth1` covers all of `Fin 7` and
leaves `survivingSet = ∅` (`|S(0)| = 0`, `fibreMass = 0`). -/
theorem T22_single_fibre_counterexample :
    Function.Injective (fun j : Fin 15 => (counterexampleRows j).modulus) ∧
    (∀ j : Fin 15, Odd (counterexampleRows j).modulus ∧ 1 < (counterexampleRows j).modulus ∧
      (counterexampleRows j).modulus ≠ 7) ∧
    (∀ j : Fin 15, j.val < 8 → ¬ (counterexampleRows j).hits 0) ∧
    activeDepth1 counterexampleRows T_22 0 = Finset.univ ∧
    survivingSet (activeDepth1 counterexampleRows T_22 0) ∅ = ∅ ∧
    fibreMass 49 (optDensity 49 C7 (survivingSet (activeDepth1 counterexampleRows T_22 0) ∅)) = 0 := by
  have hinj : Function.Injective (fun j : Fin 15 => (counterexampleRows j).modulus) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [counterexampleRows] at hab ⊢
  have hodd : ∀ j : Fin 15, Odd (counterexampleRows j).modulus ∧ 1 < (counterexampleRows j).modulus ∧
      (counterexampleRows j).modulus ≠ 7 := by
    intro j
    fin_cases j <;> decide
  have hlive : ∀ j : Fin 15, j.val < 8 → ¬ (counterexampleRows j).hits 0 := by
    intro j hj
    fin_cases j <;> simp [counterexampleRows, CongruenceRow.hits, Int.ModEq] at hj ⊢
  have hA1 : activeDepth1 counterexampleRows T_22 0 = Finset.univ := by
    ext r
    simp only [Finset.mem_univ, iff_true]
    fin_cases r
    · exact Finset.mem_image.mpr ⟨⟨8, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨3, by decide, rfl, by decide⟩⟩, by decide⟩
    · exact Finset.mem_image.mpr ⟨⟨9, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨5, by decide, rfl, by decide⟩⟩, by decide⟩
    · exact Finset.mem_image.mpr ⟨⟨10, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨9, by decide, rfl, by decide⟩⟩, by decide⟩
    · exact Finset.mem_image.mpr ⟨⟨11, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨15, by decide, rfl, by decide⟩⟩, by decide⟩
    · exact Finset.mem_image.mpr ⟨⟨12, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨25, by decide, rfl, by decide⟩⟩, by decide⟩
    · exact Finset.mem_image.mpr ⟨⟨13, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨45, by decide, rfl, by decide⟩⟩, by decide⟩
    · exact Finset.mem_image.mpr ⟨⟨14, by decide⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨75, by decide, rfl, by decide⟩⟩, by decide⟩
  have hS : survivingSet (activeDepth1 counterexampleRows T_22 0) ∅ = ∅ := by
    rw [hA1]
    unfold survivingSet coveredSet
    ext x
    simp
  have hM : fibreMass 49 (optDensity 49 C7 (survivingSet (activeDepth1 counterexampleRows T_22 0) ∅)) = 0 := by
    rw [hS, fibreMass_optDensity (by decide) C7 ∅]
    norm_num
  exact ⟨hinj, hodd, hlive, hA1, hS, hM⟩

/-! ### Part 3: Live `{3,5}`-Fibre Count (`|L| ≥ 71`) & Averaged `T_22` Positive Bounds -/

lemma card_hits_mod_M (M d : ℕ) (hM : 0 < M) (hd : d ∣ M) (r : ℤ) :
    (Finset.univ.filter (fun x : Fin M => (x.val : ℤ) ≡ r [ZMOD (d : ℤ)])).card = M / d := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hM
  let r0 : ℕ := (r % (d : ℤ)).toNat
  have hr0lt : r0 < d := by
    have h1 : 0 ≤ r % (d : ℤ) := Int.emod_nonneg r (by exact_mod_cast hdpos.ne')
    have h2 : r % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos r (by exact_mod_cast hdpos)
    omega
  have hr0eq : (r0 : ℤ) = r % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r (by exact_mod_cast hdpos.ne'))
  have hmul : M / d * d = M := Nat.div_mul_cancel hd
  symm
  rw [← Fintype.card_fin (M / d), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (q : Fin (M / d)) _ =>
      (⟨q.val * d + r0, by
        have hq1 : q.val + 1 ≤ M / d := q.isLt
        have h1 : (q.val + 1) * d ≤ M / d * d := Nat.mul_le_mul_right d hq1
        have h2 : (q.val + 1) * d = q.val * d + d := by ring
        omega⟩ : Fin M)) ?_ ?_ ?_
  · intro q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (((q.val * d + r0 : ℕ) : ℤ) % (d : ℤ)) = r % (d : ℤ)
    push_cast
    rw [Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod, hr0eq, Int.emod_emod]
  · intro q1 _ q2 _ heq
    have hval : q1.val * d + r0 = q2.val * d + r0 := congrArg Fin.val heq
    have hmul_eq : q1.val * d = q2.val * d := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hdpos hmul_eq)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hmod_int : (x.val : ℤ) % (d : ℤ) = (r0 : ℤ) := by
      rw [hr0eq]; exact hx
    have hmod_nat : x.val % d = r0 := by
      have : ((x.val % d : ℕ) : ℤ) = (r0 : ℤ) := by
        rw [Int.natCast_emod]; exact hmod_int
      exact_mod_cast this
    have hqlt : x.val / d < M / d := by
      have h1 : x.val < M / d * d := by rw [hmul]; exact x.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    refine ⟨⟨x.val / d, hqlt⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    have hdiv := Nat.div_add_mod x.val d
    rw [mul_comm, hmod_nat] at hdiv
    exact hdiv

/-- CRT bijection `Fin 225 → Fin 9 × Fin 25` is injective (hence `|S_35| ≥ 5 * 19 = 95`). -/
lemma crt_9_25_inj : Function.Injective
    (fun x : Fin 225 =>
      ((⟨x.val % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9),
       (⟨x.val % 25, Nat.mod_lt _ (by decide)⟩ : Fin 25))) := by
  intro x y h
  have h9 : x.val % 9 = y.val % 9 := congrArg (fun p => p.1.val) h
  have h25 : x.val % 25 = y.val % 25 := congrArg (fun p => p.2.val) h
  have hmod9 : x.val ≡ y.val [MOD 9] := h9
  have hmod25 : x.val ≡ y.val [MOD 25] := h25
  have hmod225 : x.val ≡ y.val [MOD 225] := by
    have hcop : Nat.Coprime 9 25 := by decide
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod9, hmod25⟩
    simpa using this
  have hlt1 : x.val < 225 := x.isLt
  have hlt2 : y.val < 225 := y.isLt
  have : x.val % 225 = y.val % 225 := hmod225
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
  exact Fin.ext this

/-- Exact live `{3,5}`-fibre lower bound in `Fin 225`: avoiding any 8 residue classes
for `{3, 9, 5, 25, 15, 45, 75, 225}` leaves at least `71` live fibres. -/
theorem live_fibres_225_lower (r3 r9 r5 r25 r15 r45 r75 r225 : ℤ) :
    71 ≤ (Finset.univ.filter (fun x : Fin 225 =>
      ¬ ((x.val : ℤ) ≡ r3 [ZMOD 3]) ∧
      ¬ ((x.val : ℤ) ≡ r9 [ZMOD 9]) ∧
      ¬ ((x.val : ℤ) ≡ r5 [ZMOD 5]) ∧
      ¬ ((x.val : ℤ) ≡ r25 [ZMOD 25]) ∧
      ¬ ((x.val : ℤ) ≡ r15 [ZMOD 15]) ∧
      ¬ ((x.val : ℤ) ≡ r45 [ZMOD 45]) ∧
      ¬ ((x.val : ℤ) ≡ r75 [ZMOD 75]) ∧
      ¬ ((x.val : ℤ) ≡ r225 [ZMOD 225]))).card := by
  -- Step 1: pure-3 survivors mod 9 (≥ 5) and pure-5 survivors mod 25 (≥ 19)
  let S9 : Finset (Fin 9) := Finset.univ.filter (fun a : Fin 9 =>
    ¬ ((a.val : ℤ) ≡ r3 [ZMOD 3]) ∧ ¬ ((a.val : ℤ) ≡ r9 [ZMOD 9]))
  let S25 : Finset (Fin 25) := Finset.univ.filter (fun b : Fin 25 =>
    ¬ ((b.val : ℤ) ≡ r5 [ZMOD 5]) ∧ ¬ ((b.val : ℤ) ≡ r25 [ZMOD 25]))
  have hS9 : 5 ≤ S9.card := by
    let B3 := Finset.univ.filter (fun a : Fin 9 => (a.val : ℤ) ≡ r3 [ZMOD 3])
    let B9 := Finset.univ.filter (fun a : Fin 9 => (a.val : ℤ) ≡ r9 [ZMOD 9])
    have hB3 : B3.card = 3 := card_hits_mod_M 9 3 (by decide) (by decide) r3
    have hB9 : B9.card = 1 := card_hits_mod_M 9 9 (by decide) (by decide) r9
    have heq : S9 = (B3 ∪ B9)ᶜ := by ext a; simp [S9, B3, B9]
    have hu : (B3 ∪ B9).card ≤ 4 := by
      have := Finset.card_union_le B3 B9; omega
    have hcompl : (B3 ∪ B9)ᶜ.card + (B3 ∪ B9).card = 9 := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    rw [heq]; omega
  have hS25 : 19 ≤ S25.card := by
    let B5 := Finset.univ.filter (fun b : Fin 25 => (b.val : ℤ) ≡ r5 [ZMOD 5])
    let B25 := Finset.univ.filter (fun b : Fin 25 => (b.val : ℤ) ≡ r25 [ZMOD 25])
    have hB5 : B5.card = 5 := card_hits_mod_M 25 5 (by decide) (by decide) r5
    have hB25 : B25.card = 1 := card_hits_mod_M 25 25 (by decide) (by decide) r25
    have heq : S25 = (B5 ∪ B25)ᶜ := by ext b; simp [S25, B5, B25]
    have hu : (B5 ∪ B25).card ≤ 6 := by
      have := Finset.card_union_le B5 B25; omega
    have hcompl : (B5 ∪ B25)ᶜ.card + (B5 ∪ B25).card = 25 := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    rw [heq]; omega
  -- Step 2: CRT product S35 ⊆ Fin 225 has card = S9.card * S25.card ≥ 95
  let crt : Fin 225 → Fin 9 × Fin 25 := fun x =>
    (⟨x.val % 9, Nat.mod_lt _ (by decide)⟩, ⟨x.val % 25, Nat.mod_lt _ (by decide)⟩)
  have hbij : Function.Bijective crt :=
    (Fintype.bijective_iff_injective_and_card crt).mpr
      ⟨crt_9_25_inj, by simp [Fintype.card_prod, Fintype.card_fin]⟩
  let S35 : Finset (Fin 225) := Finset.univ.filter (fun x : Fin 225 =>
    ¬ ((x.val : ℤ) ≡ r3 [ZMOD 3]) ∧ ¬ ((x.val : ℤ) ≡ r9 [ZMOD 9]) ∧
    ¬ ((x.val : ℤ) ≡ r5 [ZMOD 5]) ∧ ¬ ((x.val : ℤ) ≡ r25 [ZMOD 25]))
  have hS35_eq : S35.image crt = S9 ×ˢ S25 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_product, S35, S9, S25,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨h3, h9, h5, h25⟩, hxy⟩
      have ha : x.val % 9 = a.val := congrArg (fun p => p.1.val) hxy
      have hb : x.val % 25 = b.val := congrArg (fun p => p.2.val) hxy
      have hm9 : (a.val : ℤ) ≡ (x.val : ℤ) [ZMOD 9] := by
        rw [← ha]; change ((x.val % 9 : ℕ) : ℤ) % 9 = (x.val : ℤ) % 9
        rw [Int.natCast_emod]; omega
      have hm3 : (a.val : ℤ) ≡ (x.val : ℤ) [ZMOD 3] := hm9.of_dvd (by decide)
      have hm25 : (b.val : ℤ) ≡ (x.val : ℤ) [ZMOD 25] := by
        rw [← hb]; change ((x.val % 25 : ℕ) : ℤ) % 25 = (x.val : ℤ) % 25
        rw [Int.natCast_emod]; omega
      have hm5 : (b.val : ℤ) ≡ (x.val : ℤ) [ZMOD 5] := hm25.of_dvd (by decide)
      exact ⟨⟨fun h => h3 (hm3.symm.trans h), fun h => h9 (hm9.symm.trans h)⟩,
             ⟨fun h => h5 (hm5.symm.trans h), fun h => h25 (hm25.symm.trans h)⟩⟩
    · rintro ⟨⟨h3, h9⟩, ⟨h5, h25⟩⟩
      rcases hbij.2 (a, b) with ⟨x, hx⟩
      have ha : x.val % 9 = a.val := congrArg (fun p => p.1.val) hx
      have hb : x.val % 25 = b.val := congrArg (fun p => p.2.val) hx
      have hm9 : (a.val : ℤ) ≡ (x.val : ℤ) [ZMOD 9] := by
        rw [← ha]; change ((x.val % 9 : ℕ) : ℤ) % 9 = (x.val : ℤ) % 9
        rw [Int.natCast_emod]; omega
      have hm3 : (a.val : ℤ) ≡ (x.val : ℤ) [ZMOD 3] := hm9.of_dvd (by decide)
      have hm25 : (b.val : ℤ) ≡ (x.val : ℤ) [ZMOD 25] := by
        rw [← hb]; change ((x.val % 25 : ℕ) : ℤ) % 25 = (x.val : ℤ) % 25
        rw [Int.natCast_emod]; omega
      have hm5 : (b.val : ℤ) ≡ (x.val : ℤ) [ZMOD 5] := hm25.of_dvd (by decide)
      exact ⟨x, ⟨fun h => h3 (hm3.trans h), fun h => h9 (hm9.trans h),
                 fun h => h5 (hm5.trans h), fun h => h25 (hm25.trans h)⟩, hx⟩
  have hS35 : 95 ≤ S35.card := by
    have hc : S35.card = (S9 ×ˢ S25).card := by
      rw [← hS35_eq, Finset.card_image_of_injective S35 hbij.1]
    rw [hc, Finset.card_product]
    nlinarith
  -- Step 3: subtract at most 15 + 5 + 3 + 1 = 24 mixed classes
  let M15 := Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ r15 [ZMOD 15])
  let M45 := Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ r45 [ZMOD 45])
  let M75 := Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ r75 [ZMOD 75])
  let M225 := Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ r225 [ZMOD 225])
  have hM15 : M15.card = 15 := card_hits_mod_M 225 15 (by decide) (by decide) r15
  have hM45 : M45.card = 5 := card_hits_mod_M 225 45 (by decide) (by decide) r45
  have hM75 : M75.card = 3 := card_hits_mod_M 225 75 (by decide) (by decide) r75
  have hM225 : M225.card = 1 := card_hits_mod_M 225 225 (by decide) (by decide) r225
  let M := M15 ∪ M45 ∪ M75 ∪ M225
  have hM : M.card ≤ 24 := by
    change (M15 ∪ M45 ∪ M75 ∪ M225).card ≤ 24
    have h1 := Finset.card_union_le (M15 ∪ M45 ∪ M75) M225
    have h2 := Finset.card_union_le (M15 ∪ M45) M75
    have h3 := Finset.card_union_le M15 M45
    omega
  have hsub : S35 \ M ⊆ Finset.univ.filter (fun x : Fin 225 =>
      ¬ ((x.val : ℤ) ≡ r3 [ZMOD 3]) ∧ ¬ ((x.val : ℤ) ≡ r9 [ZMOD 9]) ∧
      ¬ ((x.val : ℤ) ≡ r5 [ZMOD 5]) ∧ ¬ ((x.val : ℤ) ≡ r25 [ZMOD 25]) ∧
      ¬ ((x.val : ℤ) ≡ r15 [ZMOD 15]) ∧ ¬ ((x.val : ℤ) ≡ r45 [ZMOD 45]) ∧
      ¬ ((x.val : ℤ) ≡ r75 [ZMOD 75]) ∧ ¬ ((x.val : ℤ) ≡ r225 [ZMOD 225])) := by
    intro x hx
    simp only [Finset.mem_sdiff, S35, M, M15, M45, M75, M225,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    tauto
  have hsdiff : S35.card - M.card ≤ (S35 \ M).card := Finset.le_card_sdiff M S35
  have hcard_le := Finset.card_le_card hsub
  omega

/-- Sum of active depth-1 `T_22` counts over any `L ⊆ Fin 225` is at most `178` under `7 ∉ M`. -/
lemma sum_activeDepth1_T22_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (hno7 : ∀ j : ι, (rows j).modulus ≠ 7) (L : Finset (Fin 225)) :
    ∑ x ∈ L, (activeDepth1 rows T_22 (x.val : ℤ)).card ≤ 178 := by
  let J1 : Finset ι := Finset.univ.filter (fun j : ι => ∃ d ∈ T_22.erase 1, (rows j).modulus = 7 * d)
  have hstep : ∀ x ∈ L, (activeDepth1 rows T_22 (x.val : ℤ)).card ≤
      ∑ j ∈ J1, if ∃ d ∈ T_22.erase 1, (rows j).modulus = 7 * d ∧
        (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 := by
    intro x _
    unfold activeDepth1
    calc
      ((Finset.univ.filter (fun j : ι =>
          ∃ d ∈ T_22, (rows j).modulus = 7 * d ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).image
          (fun j => intMod7 (rows j).residue)).card
          ≤ (Finset.univ.filter (fun j : ι =>
              ∃ d ∈ T_22, (rows j).modulus = 7 * d ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).card :=
        Finset.card_image_le
      _ ≤ (J1.filter (fun j : ι =>
            ∃ d ∈ T_22.erase 1, (rows j).modulus = 7 * d ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, J1] at hj ⊢
        rcases hj with ⟨d, hdT, hm, hmod⟩
        have hdne : d ≠ 1 := by
          intro h1; subst h1; exact hno7 j (by omega)
        have hde : d ∈ T_22.erase 1 := Finset.mem_erase.mpr ⟨hdne, hdT⟩
        exact ⟨⟨d, hde, hm⟩, ⟨d, hde, hm, hmod⟩⟩
      _ = ∑ j ∈ J1, if ∃ d ∈ T_22.erase 1, (rows j).modulus = 7 * d ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 := by
        simp [Finset.sum_boole]
  calc
    ∑ x ∈ L, (activeDepth1 rows T_22 (x.val : ℤ)).card
        ≤ ∑ x ∈ L, ∑ j ∈ J1, if ∃ d ∈ T_22.erase 1, (rows j).modulus = 7 * d ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 :=
      Finset.sum_le_sum hstep
    _ = ∑ j ∈ J1, ∑ x ∈ L, if ∃ d ∈ T_22.erase 1, (rows j).modulus = 7 * d ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ J1, 225 / ((rows j).modulus / 7) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [J1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨d, hd, hm⟩
      have hd_eq : (rows j).modulus / 7 = d := by omega
      rw [hd_eq]
      have hdvd : d ∣ 225 := by
        have hmem : d ∈ T_22.erase 1 := hd
        fin_cases hmem <;> decide
      have hsub : L.filter (fun x : Fin 225 =>
          ∃ d' ∈ T_22.erase 1, (rows j).modulus = 7 * d' ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)]) ⊆
          Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)]) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx.2 with ⟨d', _, hm', hmod'⟩
        have : d' = d := by omega
        subst this
        exact hmod'
      calc
        (∑ x ∈ L, if ∃ d' ∈ T_22.erase 1, (rows j).modulus = 7 * d' ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)] then 1 else 0)
            = (L.filter (fun x : Fin 225 =>
                ∃ d' ∈ T_22.erase 1, (rows j).modulus = 7 * d' ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)])).card := by
          simp [Finset.sum_boole]
        _ ≤ (Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).card :=
          Finset.card_le_card hsub
        _ = 225 / d := card_hits_mod_M 225 d (by decide) hdvd (rows j).residue
    _ = ∑ d ∈ J1.image (fun j => (rows j).modulus / 7), 225 / d := by
      symm
      apply Finset.sum_image
      intro j1 hj1 j2 hj2 heq
      simp only [J1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with ⟨d1, _, hm1⟩
      rcases hj2 with ⟨d2, _, hm2⟩
      dsimp only at heq
      have hmod : (rows j1).modulus = (rows j2).modulus := by omega
      exact hinj hmod
    _ ≤ ∑ d ∈ T_22.erase 1, 225 / d := by
      apply Finset.sum_le_sum_of_subset
      intro d hd
      simp only [Finset.mem_image, J1, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases hd with ⟨j, ⟨d0, hd0, hm⟩, rfl⟩
      have : (rows j).modulus / 7 = d0 := by omega
      rwa [this]
    _ = 178 := by decide

/-- Sum of active depth-2 `T_22` counts over any `L ⊆ Fin 225` is at most `|L| + 178`. -/
lemma sum_activeDepth2_T22_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (L : Finset (Fin 225)) :
    ∑ x ∈ L, (activeDepth2 rows T_22 (x.val : ℤ)).card ≤ L.card + 178 := by
  let J2 : Finset ι := Finset.univ.filter (fun j : ι => ∃ d ∈ T_22, (rows j).modulus = 49 * d)
  have hstep : ∀ x ∈ L, (activeDepth2 rows T_22 (x.val : ℤ)).card ≤
      ∑ j ∈ J2, if ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧
        (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 := by
    intro x _
    unfold activeDepth2
    calc
      ((Finset.univ.filter (fun j : ι =>
          ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).image
          (fun j => intMod49 (rows j).residue)).card
          ≤ (Finset.univ.filter (fun j : ι =>
              ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).card :=
        Finset.card_image_le
      _ ≤ (J2.filter (fun j : ι =>
            ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, J2] at hj ⊢
        rcases hj with ⟨d, hdT, hm, hmod⟩
        exact ⟨⟨d, hdT, hm⟩, ⟨d, hdT, hm, hmod⟩⟩
      _ = ∑ j ∈ J2, if ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 := by
        simp [Finset.sum_boole]
  calc
    ∑ x ∈ L, (activeDepth2 rows T_22 (x.val : ℤ)).card
        ≤ ∑ x ∈ L, ∑ j ∈ J2, if ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 :=
      Finset.sum_le_sum hstep
    _ = ∑ j ∈ J2, ∑ x ∈ L, if ∃ d ∈ T_22, (rows j).modulus = 49 * d ∧
            (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)] then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ J2, (if (rows j).modulus / 49 = 1 then L.card else 225 / ((rows j).modulus / 49)) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [J2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨d, hd, hm⟩
      have hd_eq : (rows j).modulus / 49 = d := by omega
      rw [hd_eq]
      split_ifs with h1
      · calc
          (∑ x ∈ L, if ∃ d' ∈ T_22, (rows j).modulus = 49 * d' ∧
              (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)] then 1 else 0)
              = (L.filter (fun x : Fin 225 =>
                  ∃ d' ∈ T_22, (rows j).modulus = 49 * d' ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)])).card := by
            simp [Finset.sum_boole]
          _ ≤ L.card := Finset.card_filter_le L _
      · have hdvd : d ∣ 225 := by
          have hmem : d ∈ T_22 := hd
          fin_cases hmem <;> decide
        have hsub : L.filter (fun x : Fin 225 =>
            ∃ d' ∈ T_22, (rows j).modulus = 49 * d' ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)]) ⊆
            Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)]) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rcases hx.2 with ⟨d', _, hm', hmod'⟩
          have : d' = d := by omega
          subst this
          exact hmod'
        calc
          (∑ x ∈ L, if ∃ d' ∈ T_22, (rows j).modulus = 49 * d' ∧
              (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)] then 1 else 0)
              = (L.filter (fun x : Fin 225 =>
                  ∃ d' ∈ T_22, (rows j).modulus = 49 * d' ∧ (x.val : ℤ) ≡ (rows j).residue [ZMOD (d' : ℤ)])).card := by
            simp [Finset.sum_boole]
          _ ≤ (Finset.univ.filter (fun x : Fin 225 => (x.val : ℤ) ≡ (rows j).residue [ZMOD (d : ℤ)])).card :=
            Finset.card_le_card hsub
          _ = 225 / d := card_hits_mod_M 225 d (by decide) hdvd (rows j).residue
    _ = ∑ d ∈ J2.image (fun j => (rows j).modulus / 49), if d = 1 then L.card else 225 / d := by
      symm
      apply Finset.sum_image
      intro j1 hj1 j2 hj2 heq
      simp only [J2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with ⟨d1, _, hm1⟩
      rcases hj2 with ⟨d2, _, hm2⟩
      dsimp only at heq
      have hmod : (rows j1).modulus = (rows j2).modulus := by omega
      exact hinj hmod
    _ ≤ ∑ d ∈ T_22, if d = 1 then L.card else 225 / d := by
      apply Finset.sum_le_sum_of_subset
      intro d hd
      simp only [Finset.mem_image, J2, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rcases hd with ⟨j, ⟨d0, hd0, hm⟩, rfl⟩
      have : (rows j).modulus / 49 = d0 := by omega
      rwa [this]
    _ = L.card + 178 := by
      have h1 : (1 : ℕ) ∈ T_22 := by decide
      rw [← Finset.add_sum_erase _ _ h1]
      simp only [↓reduceIte]
      have hrest : ∑ d ∈ T_22.erase 1, (if d = 1 then L.card else 225 / d) = 178 := by
        have hcongr : ∑ d ∈ T_22.erase 1, (if d = 1 then L.card else 225 / d) =
            ∑ d ∈ T_22.erase 1, 225 / d := by
          apply Finset.sum_congr rfl
          intro d hd
          have hne : d ≠ 1 := (Finset.mem_erase.mp hd).1
          simp [hne]
        rw [hcongr]
        decide
      rw [hrest]

/-- Averaged `T_22` rescue at depth 2 (`Fin 49`) over ANY live set `L ⊆ Fin 225` with `71 ≤ |L|`:
despite single-fibre `T_22` failing (`|S(0)| = 0`), the live-fibre average surviving mass is
`≥ 1984 / 3479 ≈ 0.5703` and the live-fibre average zero weight is `≥ 2477 / 6958 ≈ 0.3560 > 0`. -/
theorem T22_averaged_depth2_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rows : ι → CongruenceRow) (hinj : Function.Injective (fun j => (rows j).modulus))
    (hno7 : ∀ j : ι, (rows j).modulus ≠ 7)
    (L : Finset (Fin 225)) (hL : 71 ≤ L.card) :
    let S : Fin 225 → Finset (Fin 49) := fun x =>
      survivingSet (activeDepth1 rows T_22 (x.val : ℤ)) (activeDepth2 rows T_22 (x.val : ℤ))
    (1984 : ℚ) / 3479 ≤ (∑ x ∈ L, fibreMass 49 (optDensity 49 C7 (S x))) / (L.card : ℚ) ∧
    (2477 : ℚ) / 6958 ≤ (∑ x ∈ L, zeroWeight (fibreMass 49 (optDensity 49 C7 (S x)))) / (L.card : ℚ) := by
  intro S
  have h1 := sum_activeDepth1_T22_le rows hinj hno7 L
  have h2 := sum_activeDepth2_T22_le rows hinj L
  have hLpos : (0 : ℚ) < (L.card : ℚ) := by
    have : 0 < L.card := by omega
    exact_mod_cast this
  have hL71 : (71 : ℚ) ≤ (L.card : ℚ) := by exact_mod_cast hL
  -- Pointwise lower bound on |S x| in ℚ: 49 - 7*|A1 x| - |A2 x| ≤ |S x|
  have hS_sum : 49 * (L.card : ℚ) - (1424 + (L.card : ℚ)) ≤ ∑ x ∈ L, ((S x).card : ℚ) := by
    have hpt : ∀ x ∈ L, (49 : ℚ) - 7 * ((activeDepth1 rows T_22 (x.val : ℤ)).card : ℚ) -
        ((activeDepth2 rows T_22 (x.val : ℤ)).card : ℚ) ≤ ((S x).card : ℚ) := by
      intro x _
      have hlo : 49 - (7 * (activeDepth1 rows T_22 (x.val : ℤ)).card +
          (activeDepth2 rows T_22 (x.val : ℤ)).card) ≤ (S x).card :=
        card_survivingSet_lower (activeDepth1 rows T_22 (x.val : ℤ))
          (activeDepth2 rows T_22 (x.val : ℤ))
      have hnat : 49 ≤ (S x).card + 7 * (activeDepth1 rows T_22 (x.val : ℤ)).card +
          (activeDepth2 rows T_22 (x.val : ℤ)).card := by omega
      have hq : (49 : ℚ) ≤ ((S x).card : ℚ) + 7 * ((activeDepth1 rows T_22 (x.val : ℤ)).card : ℚ) +
          ((activeDepth2 rows T_22 (x.val : ℤ)).card : ℚ) := by exact_mod_cast hnat
      linarith
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have h1q : (∑ x ∈ L, ((activeDepth1 rows T_22 (x.val : ℤ)).card : ℚ)) ≤ 178 := by
      exact_mod_cast h1
    have h2q : (∑ x ∈ L, ((activeDepth2 rows T_22 (x.val : ℤ)).card : ℚ)) ≤ (L.card : ℚ) + 178 := by
      exact_mod_cast h2
    linarith
  -- Apply chord lower bound |S x| / 49 ≤ fibreMass 49 (optDensity 49 C7 (S x))
  have hM_sum : (∑ x ∈ L, ((S x).card : ℚ)) / 49 ≤
      ∑ x ∈ L, fibreMass 49 (optDensity 49 C7 (S x)) := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro x _
    have hch := depthK_chord_lower 2 (S x)
    norm_num at hch
    exact hch
  have hM_avg : (1984 : ℚ) / 3479 ≤
      (∑ x ∈ L, fibreMass 49 (optDensity 49 C7 (S x))) / (L.card : ℚ) := by
    rw [le_div_iff₀ hLpos]
    nlinarith
  have hw_avg : (2477 : ℚ) / 6958 ≤
      (∑ x ∈ L, zeroWeight (fibreMass 49 (optDensity 49 C7 (S x)))) / (L.card : ℚ) := by
    have hzw : (∑ x ∈ L, zeroWeight (fibreMass 49 (optDensity 49 C7 (S x)))) / (L.card : ℚ) =
        (∑ x ∈ L, fibreMass 49 (optDensity 49 C7 (S x))) / (L.card : ℚ) - 3 / 14 := by
      unfold zeroWeight level1Cap
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hLpos.ne']
    rw [hzw]
    linarith
  exact ⟨hM_avg, hw_avg⟩

/-- Uniform all-depths (`k ≥ 1`) averaged `T_22` rescue over any live set `L ⊆ Fin 225` with
`71 ≤ |L|`: if the depth-`k` covered-count sum satisfies the `T_22` distinct-moduli cap
`∑ x ∈ L, (7^k - |S x|) ≤ 178 * 7^(k-1) + (|L| + 178) * ((7^(k-1) - 1) / 6)`, then
`avg M_k* ≥ 555 / 994` and `avg w_0 ≥ 171 / 497 > 0` uniformly for EVERY `k ≥ 1`. -/
theorem T22_averaged_all_depths_positive (k : ℕ) (hk : 1 ≤ k)
    (L : Finset (Fin 225)) (hL : 71 ≤ L.card)
    (S : Fin 225 → Finset (Fin (7 ^ k)))
    (hcov : ∑ x ∈ L, (7 ^ k - (S x).card) ≤
      178 * 7 ^ (k - 1) + (L.card + 178) * ((7 ^ (k - 1) - 1) / 6)) :
    (555 : ℚ) / 994 ≤
      (∑ x ∈ L, fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x))) / (L.card : ℚ) ∧
    (171 : ℚ) / 497 ≤
      (∑ x ∈ L, zeroWeight (fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x)))) / (L.card : ℚ) := by
  have hpow : 7 ^ k = 7 * 7 ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    ring
  have hdvd := six_dvd_seven_pow_sub_one (k - 1)
  have h6 : 6 * ((7 ^ (k - 1) - 1) / 6) = 7 ^ (k - 1) - 1 := Nat.mul_div_cancel' hdvd
  have h1le : 1 ≤ 7 ^ (k - 1) := Nat.one_le_pow (k - 1) 7 (by decide)
  have hposk : (0 : ℚ) < (7 ^ k : ℚ) := by exact_mod_cast seven_pow_pos k
  have hpowq : (7 ^ k : ℚ) = 7 * (7 ^ (k - 1) : ℚ) := by exact_mod_cast hpow
  have hLpos : (0 : ℚ) < (L.card : ℚ) := by
    have : 0 < L.card := by omega
    exact_mod_cast this
  have hL71 : (71 : ℚ) ≤ (L.card : ℚ) := by exact_mod_cast hL
  -- Multiply hcov by 6 to clear division by 6
  have hcov6 : 6 * (∑ x ∈ L, (7 ^ k - (S x).card)) ≤
      (L.card + 1246) * 7 ^ (k - 1) := by
    have hmul : 6 * (178 * 7 ^ (k - 1) + (L.card + 178) * ((7 ^ (k - 1) - 1) / 6)) =
        6 * 178 * 7 ^ (k - 1) + (L.card + 178) * (7 ^ (k - 1) - 1) := by
      have : (L.card + 178) * (6 * ((7 ^ (k - 1) - 1) / 6)) =
          (L.card + 178) * (7 ^ (k - 1) - 1) := by rw [h6]
      linarith
    have hsub : (L.card + 178) * (7 ^ (k - 1) - 1) ≤ (L.card + 178) * 7 ^ (k - 1) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have hS_sum : ∀ x ∈ L, (S x).card ≤ 7 ^ k := by
    intro x _
    have := Finset.card_le_univ (S x)
    simpa [Fintype.card_fin] using this
  have hsum_ident : (∑ x ∈ L, (7 ^ k - (S x).card)) + (∑ x ∈ L, (S x).card) = L.card * 7 ^ k := by
    rw [← Finset.sum_add_distrib]
    have : ∑ x ∈ L, (7 ^ k - (S x).card + (S x).card) = ∑ _x ∈ L, 7 ^ k := by
      apply Finset.sum_congr rfl
      intro x hx
      have := hS_sum x hx
      omega
    rw [this, Finset.sum_const, smul_eq_mul]
  have hS_sum_q : 6 * (L.card : ℚ) * (7 ^ k : ℚ) - ((L.card : ℚ) + 1246) * (7 ^ (k - 1) : ℚ) ≤
      6 * (∑ x ∈ L, ((S x).card : ℚ)) := by
    have hcov6q : 6 * (∑ x ∈ L, ((7 ^ k - (S x).card : ℕ) : ℚ)) ≤
        ((L.card : ℚ) + 1246) * (7 ^ (k - 1) : ℚ) := by exact_mod_cast hcov6
    have hidq : (∑ x ∈ L, ((7 ^ k - (S x).card : ℕ) : ℚ)) + (∑ x ∈ L, ((S x).card : ℚ)) =
        (L.card : ℚ) * (7 ^ k : ℚ) := by exact_mod_cast hsum_ident
    linarith
  have hM_sum : (∑ x ∈ L, ((S x).card : ℚ)) / (7 ^ k : ℚ) ≤
      ∑ x ∈ L, fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x)) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => depthK_chord_lower k (S x))
  have hM_avg : (555 : ℚ) / 994 ≤
      (∑ x ∈ L, fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x))) / (L.card : ℚ) := by
    rw [le_div_iff₀ hLpos]
    have h1 : (555 : ℚ) / 994 * (L.card : ℚ) * (7 ^ k : ℚ) ≤ ∑ x ∈ L, ((S x).card : ℚ) := by
      have hposkm1 : (0 : ℚ) < (7 ^ (k - 1) : ℚ) := by exact_mod_cast seven_pow_pos (k - 1)
      rw [hpowq]
      nlinarith
    have h2 : (555 : ℚ) / 994 * (L.card : ℚ) ≤ (∑ x ∈ L, ((S x).card : ℚ)) / (7 ^ k : ℚ) := by
      rw [le_div_iff₀ hposk]
      exact h1
    linarith
  have hw_avg : (171 : ℚ) / 497 ≤
      (∑ x ∈ L, zeroWeight (fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x)))) / (L.card : ℚ) := by
    have hzw : (∑ x ∈ L, zeroWeight (fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x)))) / (L.card : ℚ) =
        (∑ x ∈ L, fibreMass (7 ^ k) (optDensity (7 ^ k) C7 (S x))) / (L.card : ℚ) - 3 / 14 := by
      unfold zeroWeight level1Cap
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hLpos.ne']
    rw [hzw]
    linarith
  exact ⟨hM_avg, hw_avg⟩

#print axioms depthK_phase_transition
#print axioms depthK_zeroWeight_nonneg_iff
#print axioms depthK_chord_lower
#print axioms depthK_schroeder_and_box21_uniform_floors
#print axioms depth3_schroeder_and_box21
#print axioms T22_single_fibre_counterexample
#print axioms live_fibres_225_lower
#print axioms T22_averaged_depth2_positive
#print axioms T22_averaged_all_depths_positive

end MissingSevenDepthK
