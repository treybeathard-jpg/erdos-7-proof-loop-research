import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PureCapSelector

/-! ## Interface definitions matching `CoverCRTProjection` and `PhysicalDistortion` -/

/-- Definitionally identical to `CoverCRTProjection.Phase`. -/
abbrev Phase := ℕ × ℤ

/-- Definitionally identical to `CoverCRTProjection.Phase.hits`. -/
def phaseHits (phase : Phase) (x : ℕ) : Prop :=
  (x : ℤ) ≡ phase.2 [ZMOD (phase.1 : ℤ)]

instance instDecidablePhaseHits (phase : Phase) (x : ℕ) : Decidable (phaseHits phase x) :=
  inferInstanceAs (Decidable ((x : ℤ) ≡ phase.2 [ZMOD (phase.1 : ℤ)]))

/-- Definitionally identical to `PhysicalDistortion.mass`. -/
def mass {ι : Type*} [Fintype ι] (w : ι → ℚ) (a : ι → Bool) : ℚ :=
  ∑ i, if a i then w i else 0

theorem mass_partition {ι : Type*} [Fintype ι] (w : ι → ℚ) (a : ι → Bool) :
    mass w a + mass w (fun i => !(a i)) = ∑ i, w i := by
  simp only [mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = true <;> simp_all

/-! ## Section 1: Concrete deterministic capped phase selector -/

/-- Deterministically select at most `c` phases from `P` at cofactor `d`,
ordered by ascending integer residue. -/
def capSelectAt (d c : ℕ) (P : Finset Phase) : Finset Phase :=
  ((((P.filter fun p => p.1 = d).image Prod.snd).sort (· ≤ ·)).take c).toFinset.image
    (fun r => (d, r))

/-- Deterministically select at most `cap d` phases from `P` for every cofactor `d`. -/
def capSelect (cap : ℕ → ℕ) (P : Finset Phase) : Finset Phase :=
  (P.image Prod.fst).biUnion (fun d => capSelectAt d (cap d) P)

theorem capSelectAt_subset (d c : ℕ) (P : Finset Phase) :
    capSelectAt d c P ⊆ P.filter (fun p => p.1 = d) := by
  intro p hp
  unfold capSelectAt at hp
  rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
  have hrTake : r ∈ (((P.filter fun q => q.1 = d).image Prod.snd).sort (· ≤ ·)).take c :=
    List.mem_toFinset.mp hr
  have hrSort : r ∈ ((P.filter fun q => q.1 = d).image Prod.snd).sort (· ≤ ·) :=
    List.mem_of_mem_take hrTake
  have hrImg : r ∈ (P.filter fun q => q.1 = d).image Prod.snd :=
    (Finset.mem_sort (· ≤ ·)).mp hrSort
  rcases Finset.mem_image.mp hrImg with ⟨q, hq, hqr⟩
  have hqd : q.1 = d := (Finset.mem_filter.mp hq).2
  have hqeq : q = (d, r) := Prod.ext hqd hqr
  rwa [← hqeq]

theorem capSelectAt_subset_self (d c : ℕ) (P : Finset Phase) :
    capSelectAt d c P ⊆ P :=
  (capSelectAt_subset d c P).trans (Finset.filter_subset _ _)

theorem capSelectAt_fst {d c : ℕ} {P : Finset Phase} {p : Phase}
    (hp : p ∈ capSelectAt d c P) : p.1 = d :=
  (Finset.mem_filter.mp (capSelectAt_subset d c P hp)).2

theorem capSelectAt_empty_of_not_mem {d c : ℕ} {P : Finset Phase}
    (hd : d ∉ P.image Prod.fst) : capSelectAt d c P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hmem := capSelectAt_subset d c P hp
  have h1 := (Finset.mem_filter.mp hmem).1
  have h2 := (Finset.mem_filter.mp hmem).2
  exact hd (Finset.mem_image.mpr ⟨p, h1, h2⟩)

theorem capSelectAt_card (d c : ℕ) (P : Finset Phase) :
    (capSelectAt d c P).card = min (P.filter fun p => p.1 = d).card c := by
  unfold capSelectAt
  let Pd := P.filter fun p => p.1 = d
  let R := Pd.image Prod.snd
  let L := R.sort (· ≤ ·)
  have hPairInj : Function.Injective (fun r : ℤ => (d, r)) := by
    intro r₁ r₂ h
    exact congrArg Prod.snd h
  have hSndInj : Set.InjOn Prod.snd (Pd : Set Phase) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have h1 : p₁.1 = d := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 = d := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) hEq
  have hRcard : R.card = Pd.card := Finset.card_image_of_injOn hSndInj
  have hNodup : (L.take c).Nodup := (R.sort_nodup (· ≤ ·)).take
  calc
    ((L.take c).toFinset.image (fun r => (d, r))).card
        = (L.take c).toFinset.card := Finset.card_image_of_injective _ hPairInj
    _ = (L.take c).length := List.toFinset_card_of_nodup hNodup
    _ = min c L.length := List.length_take
    _ = min L.length c := Nat.min_comm _ _
    _ = min R.card c := by rw [Finset.length_sort]
    _ = min Pd.card c := by rw [hRcard]

theorem capSelect_subset (cap : ℕ → ℕ) (P : Finset Phase) :
    capSelect cap P ⊆ P := by
  intro p hp
  unfold capSelect at hp
  rcases Finset.mem_biUnion.mp hp with ⟨d, _, hpd⟩
  exact capSelectAt_subset_self d (cap d) P hpd

theorem capSelect_filter_cofactor (cap : ℕ → ℕ) (P : Finset Phase) (d : ℕ) :
    (capSelect cap P).filter (fun p => p.1 = d) = capSelectAt d (cap d) P := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hpKeep, hpd⟩
    rcases Finset.mem_biUnion.mp hpKeep with ⟨d', _, hpd'⟩
    have hEq : d' = d := (capSelectAt_fst hpd').symm.trans hpd
    rwa [← hEq]
  · intro hp
    have hpd : p.1 = d := capSelectAt_fst hp
    have hpP : p ∈ P := capSelectAt_subset_self d (cap d) P hp
    have hdMem : d ∈ P.image Prod.fst := Finset.mem_image.mpr ⟨p, hpP, hpd⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, hdMem, hp⟩, hpd⟩

theorem capSelect_cofactor_card (cap : ℕ → ℕ) (P : Finset Phase) (d : ℕ) :
    ((capSelect cap P).filter (fun p => p.1 = d)).card =
      min (P.filter (fun p => p.1 = d)).card (cap d) := by
  rw [capSelect_filter_cofactor, capSelectAt_card]

theorem capSelect_cofactor_card_le (cap : ℕ → ℕ) (P : Finset Phase) (d : ℕ) :
    ((capSelect cap P).filter (fun p => p.1 = d)).card ≤ cap d := by
  rw [capSelect_cofactor_card]
  exact min_le_right _ _

/-- Exact discarded-count identity in `ℕ` truncated subtraction, matching
`TernaryRetention.lcm_cofactor_occupancy_region`. -/
theorem capSelect_discarded_filter_cofactor (cap : ℕ → ℕ) (P : Finset Phase) (d : ℕ) :
    ((P \ capSelect cap P).filter (fun p => p.1 = d)).card =
      (P.filter (fun p => p.1 = d)).card - cap d := by
  have hset : (P \ capSelect cap P).filter (fun p => p.1 = d) =
      (P.filter (fun p => p.1 = d)) \ ((capSelect cap P).filter (fun p => p.1 = d)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : (capSelect cap P).filter (fun p => p.1 = d) ⊆ P.filter (fun p => p.1 = d) := by
    rw [capSelect_filter_cofactor]
    exact capSelectAt_subset d (cap d) P
  rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, capSelect_cofactor_card]
  omega

/-! ### Edge cases for `capSelect` -/

theorem capSelect_empty (cap : ℕ → ℕ) : capSelect cap ∅ = ∅ := by
  simp [capSelect]

theorem capSelect_zero (P : Finset Phase) : capSelect (fun _ => 0) P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨d, _, hpd⟩
  simp [capSelectAt] at hpd

theorem capSelect_eq_self_of_le (cap : ℕ → ℕ) (P : Finset Phase)
    (hle : ∀ d, (P.filter (fun p => p.1 = d)).card ≤ cap d) :
    capSelect cap P = P := by
  apply Finset.eq_of_subset_of_card_le (capSelect_subset cap P)
  have hdiff : P \ capSelect cap P = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hcard0 : ((P \ capSelect cap P).filter (fun q => q.1 = p.1)).card = 0 := by
      rw [capSelect_discarded_filter_cofactor]
      have := hle p.1
      omega
    have hmem : p ∈ (P \ capSelect cap P).filter (fun q => q.1 = p.1) :=
      Finset.mem_filter.mpr ⟨hp, rfl⟩
    exact absurd (Finset.card_pos.mpr ⟨p, hmem⟩) (by omega)
  have hsub : P ⊆ capSelect cap P := Finset.sdiff_eq_empty_iff_subset.mp hdiff
  exact Finset.card_le_card hsub

/-! ## Section 2: Uniform Haar measure and congruence counting on `Fin (p ^ e)` -/

/-- Uniform Haar probability weight on the prime-power axis `Fin (p ^ e)`. -/
def haarWeight (p e : ℕ) : Fin (p ^ e) → ℚ :=
  fun _ => 1 / ((p ^ e : ℕ) : ℚ)

theorem haarWeight_nonneg (p e : ℕ) (x : Fin (p ^ e)) : 0 ≤ haarWeight p e x := by
  unfold haarWeight
  positivity

theorem haarWeight_sum_one {p : ℕ} (hp : 0 < p) (e : ℕ) :
    ∑ x : Fin (p ^ e), haarWeight p e x = 1 := by
  have hne : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp.ne')
  simp [haarWeight, hne]

theorem mass_haarWeight_eq_card_div (p e : ℕ) (a : Fin (p ^ e) → Bool) :
    mass (haarWeight p e) a =
      ((Finset.univ.filter fun x : Fin (p ^ e) => a x = true).card : ℚ) /
        ((p ^ e : ℕ) : ℚ) := by
  unfold mass haarWeight
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The set of points in `Fin (p ^ e)` hit by a phase `q`. -/
def hitFinset (p e : ℕ) (q : Phase) : Finset (Fin (p ^ e)) :=
  Finset.univ.filter (fun x => phaseHits q x.val)

/-- A single congruence mod `p ^ k` (`k ≤ e`) hits exactly `p ^ (e - k)` points
in `Fin (p ^ e)`. -/
theorem hitFinset_card_primePow {p : ℕ} (hp : 0 < p) {e k : ℕ} (hk : k ≤ e) (r : ℤ) :
    (hitFinset p e (p ^ k, r)).card = p ^ (e - k) := by
  let d : ℕ := p ^ k
  have hdp : 0 < d := pow_pos hp k
  have hdi : (0 : ℤ) < d := by exact_mod_cast hdp
  let a : ℕ := (r % (d : ℤ)).toNat
  have ha : (a : ℤ) = r % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdi.ne')
  have heq (x : ℕ) : phaseHits (d, r) x ↔ x ≡ a [MOD d] := by
    have hmod : (a : ℤ) ≡ r [ZMOD (d : ℤ)] := by
      rw [ha]
      exact Int.mod_modEq _ _
    exact ⟨fun hx => Int.natCast_modEq_iff.mp (hx.trans hmod.symm),
      fun hx => (Int.natCast_modEq_iff.mpr hx).trans hmod⟩
  have hprod : p ^ e = p ^ (e - k) * d := by
    dsimp [d]
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hcard : (hitFinset p e (d, r)).card = (p ^ e).count (fun x => x ≡ a [MOD d]) := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (hitFinset p e (d, r)).map Fin.valEmbedding =
        (Finset.range (p ^ e)).filter (fun x => x ≡ a [MOD d]) := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, Finset.filter_map]
      congr 1
      ext x
      simpa [hitFinset, Function.comp_def] using heq x.val
    rw [← hset, Finset.card_map]
  rw [hcard, Nat.count_modEq_card _ hdp, hprod]
  simp [hdp]

theorem hitFinset_card_of_cofactor {p : ℕ} (hp : 0 < p) {e k : ℕ} (hk : k ≤ e)
    {q : Phase} (hq : q.1 = p ^ k) :
    (hitFinset p e q).card = p ^ (e - k) := by
  rcases q with ⟨d, r⟩
  dsimp at hq
  subst hq
  exact hitFinset_card_primePow hp hk r

/-! ## Section 3: Geometric surviving Haar mass inequality -/

/-- Boolean indicator of whether `x : Fin (p ^ e)` is hit by any phase in `Q`. -/
def pureHit (Q : Finset Phase) (p e : ℕ) (x : Fin (p ^ e)) : Bool :=
  decide (∃ q ∈ Q, phaseHits q x.val)

/-- Phases in `P` whose cofactor is a positive power `p ^ k` (`1 ≤ k ≤ e`). -/
def pureAxis (P : Finset Phase) (p e : ℕ) : Finset Phase :=
  P.filter (fun q => q.1 ∈ (Finset.Icc 1 e).image (fun k => p ^ k))

/-- For prime `p`, membership in `pureAxis P p e` is equivalent to having
cofactor `d ≠ 1` dividing `p ^ e`. -/
theorem mem_pureAxis_iff_dvd_of_prime {p : ℕ} (hp : p.Prime) (P : Finset Phase) (e : ℕ)
    (q : Phase) :
    q ∈ pureAxis P p e ↔ q ∈ P ∧ q.1 ≠ 1 ∧ q.1 ∣ p ^ e := by
  simp only [pureAxis, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hqP, k, ⟨hk1, hke⟩, hqk⟩
    refine ⟨hqP, ?_, ?_⟩
    · rw [← hqk]
      exact (one_lt_pow₀ hp.one_lt (by omega)).ne'
    · rw [← hqk]
      exact pow_dvd_pow p hke
  · rintro ⟨hqP, hne1, hdvd⟩
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hke, hqk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp at hqk
      exact hne1 hqk
    exact ⟨hqP, k, ⟨hk1, hke⟩, hqk.symm⟩

theorem pureAxis_filter_pow {p : ℕ} (P : Finset Phase) {e k : ℕ}
    (hk : k ∈ Finset.Icc 1 e) :
    (pureAxis P p e).filter (fun q => q.1 = p ^ k) = P.filter (fun q => q.1 = p ^ k) := by
  ext q
  simp only [pureAxis, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨hqP, _⟩, hqk⟩
    exact ⟨hqP, hqk⟩
  · rintro ⟨hqP, hqk⟩
    exact ⟨⟨hqP, ⟨k, hk, hqk.symm⟩⟩, hqk⟩

/-- Union-bound upper estimate on the Haar mass hit by a set `Q` of prime-power
phases on `Fin (p ^ e)`. -/
theorem haar_hit_mass_le_sum {p : ℕ} (hp : 1 < p) (e : ℕ) (Q : Finset Phase)
    (hQ : ∀ q ∈ Q, ∃ k ∈ Finset.Icc 1 e, q.1 = p ^ k)
    (c : ℕ → ℕ)
    (hc : ∀ k ∈ Finset.Icc 1 e, (Q.filter (fun q => q.1 = p ^ k)).card ≤ c k) :
    mass (haarWeight p e) (pureHit Q p e) ≤
      ∑ k ∈ Finset.Icc 1 e, (c k : ℚ) / (p : ℚ) ^ k := by
  have hp0 : 0 < p := by omega
  have hpe_pos : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by
    exact_mod_cast pow_pos hp0 e
  have hUnion : Finset.univ.filter (fun x : Fin (p ^ e) => pureHit Q p e x = true) =
      Q.biUnion (hitFinset p e) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      pureHit, hitFinset, decide_eq_true_eq]
  have hCardLe : (Q.biUnion (hitFinset p e)).card ≤
      ∑ q ∈ Q, (hitFinset p e q).card := Finset.card_biUnion_le
  have hQeq : Q = (Finset.Icc 1 e).biUnion (fun k => Q.filter fun q => q.1 = p ^ k) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hq
      rcases hQ q hq with ⟨k, hk, hqk⟩
      exact ⟨k, hk, hq, hqk⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hDisj : Set.PairwiseDisjoint (Finset.Icc 1 e : Set ℕ)
      (fun k => Q.filter fun q => q.1 = p ^ k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq1 : q.1 = p ^ k₁ := (Finset.mem_filter.mp h1).2
    have hq2 : q.1 = p ^ k₂ := (Finset.mem_filter.mp h2).2
    have hpow : p ^ k₁ = p ^ k₂ := hq1.symm.trans hq2
    exact hne (Nat.pow_right_injective hp hpow)
  have hSumDecomp : ∑ q ∈ Q, (hitFinset p e q).card =
      ∑ k ∈ Finset.Icc 1 e, (Q.filter fun q => q.1 = p ^ k).card * p ^ (e - k) := by
    conv_lhs => rw [hQeq]
    rw [Finset.sum_biUnion hDisj]
    apply Finset.sum_congr rfl
    intro k hk
    have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
    have hconst : ∑ q ∈ Q.filter (fun q => q.1 = p ^ k), (hitFinset p e q).card =
        ∑ _q ∈ Q.filter (fun q => q.1 = p ^ k), p ^ (e - k) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hitFinset_card_of_cofactor hp0 hke (Finset.mem_filter.mp hq).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hCardBound : (Q.biUnion (hitFinset p e)).card ≤
      ∑ k ∈ Finset.Icc 1 e, c k * p ^ (e - k) := by
    calc
      (Q.biUnion (hitFinset p e)).card
          ≤ ∑ q ∈ Q, (hitFinset p e q).card := hCardLe
      _ = ∑ k ∈ Finset.Icc 1 e, (Q.filter fun q => q.1 = p ^ k).card * p ^ (e - k) :=
          hSumDecomp
      _ ≤ ∑ k ∈ Finset.Icc 1 e, c k * p ^ (e - k) := by
          apply Finset.sum_le_sum
          intro k hk
          exact Nat.mul_le_mul_right _ (hc k hk)
  rw [mass_haarWeight_eq_card_div, hUnion]
  have hCardBoundQ : ((Q.biUnion (hitFinset p e)).card : ℚ) ≤
      ∑ k ∈ Finset.Icc 1 e, (c k : ℚ) * (p : ℚ) ^ (e - k) := by
    exact_mod_cast hCardBound
  calc
    ((Q.biUnion (hitFinset p e)).card : ℚ) / ((p ^ e : ℕ) : ℚ)
        ≤ (∑ k ∈ Finset.Icc 1 e, (c k : ℚ) * (p : ℚ) ^ (e - k)) / ((p ^ e : ℕ) : ℚ) :=
          div_le_div_of_nonneg_right hCardBoundQ hpe_pos.le
    _ = ∑ k ∈ Finset.Icc 1 e, ((c k : ℚ) * (p : ℚ) ^ (e - k)) / ((p ^ e : ℕ) : ℚ) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          simp only [← div_eq_mul_inv]
    _ = ∑ k ∈ Finset.Icc 1 e, (c k : ℚ) / (p : ℚ) ^ k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hke : k ≤ e := (Finset.mem_Icc.mp hk).2
          have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
          have hpow : ((p ^ e : ℕ) : ℚ) = (p : ℚ) ^ (e - k) * (p : ℚ) ^ k := by
            push_cast
            rw [← pow_add, Nat.sub_add_cancel hke]
          rw [hpow]
          have hpek : (p : ℚ) ^ (e - k) ≠ 0 := pow_ne_zero _ hpq
          field_simp [hpek, pow_ne_zero k hpq]

/-- Geometric surviving Haar mass lower bound on a single prime-power axis `Fin (p ^ e)`. -/
theorem haar_surviving_mass_ge {p : ℕ} (hp : 1 < p) (e : ℕ) (Q : Finset Phase)
    (hQ : ∀ q ∈ Q, ∃ k ∈ Finset.Icc 1 e, q.1 = p ^ k)
    (c : ℕ → ℕ)
    (hc : ∀ k ∈ Finset.Icc 1 e, (Q.filter (fun q => q.1 = p ^ k)).card ≤ c k) :
    1 - ∑ k ∈ Finset.Icc 1 e, (c k : ℚ) / (p : ℚ) ^ k ≤
      mass (haarWeight p e) (fun x => !(pureHit Q p e x)) := by
  have hp0 : 0 < p := by omega
  have hpart := mass_partition (haarWeight p e) (pureHit Q p e)
  rw [haarWeight_sum_one hp0 e] at hpart
  have hhit := haar_hit_mass_le_sum hp e Q hQ c hc
  linarith

/-- End-to-end Gap B theorem: `capSelect cap P` guarantees the geometric surviving
Haar mass bound on every prime-power axis `Fin (p ^ e)`. -/
theorem capSelect_haar_surviving_mass_ge {p : ℕ} (hp : 1 < p) (e : ℕ)
    (cap : ℕ → ℕ) (P : Finset Phase) :
    1 - ∑ k ∈ Finset.Icc 1 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k ≤
      mass (haarWeight p e)
        (fun x => !(pureHit (pureAxis (capSelect cap P) p e) p e x)) := by
  apply haar_surviving_mass_ge hp e (pureAxis (capSelect cap P) p e)
  · intro q hq
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).2 with ⟨k, hk, hqk⟩
    exact ⟨k, hk, hqk.symm⟩
  · intro k hk
    rw [pureAxis_filter_pow (capSelect cap P) hk]
    exact capSelect_cofactor_card_le cap P (p ^ k)

/-! ## Section 4: Depth-2 schedule `(a_p, b_p)` specialization and positivity -/

/-- Depth-2 geometric survival bound: if `cap (p^1) ≤ a`, `cap (p^2) ≤ b`,
and `cap (p^k) = 0` for `3 ≤ k ≤ e`, then surviving Haar mass is at least
`1 - a / p - b / p^2` (for all `e : ℕ`, including `e = 0, 1` and `e ≥ 2`). -/
theorem capSelect_haar_surviving_depth2 {p : ℕ} (hp : 1 < p) (e a b : ℕ)
    (cap : ℕ → ℕ) (P : Finset Phase)
    (h1 : cap (p ^ 1) ≤ a)
    (h2 : cap (p ^ 2) ≤ b)
    (h3 : ∀ k, 3 ≤ k → k ≤ e → cap (p ^ k) = 0) :
    1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ) ^ 2 ≤
      mass (haarWeight p e)
        (fun x => !(pureHit (pureAxis (capSelect cap P) p e) p e x)) := by
  have hmain := capSelect_haar_surviving_mass_ge hp e cap P
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hsum_le : ∑ k ∈ Finset.Icc 1 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k ≤
      (a : ℚ) / (p : ℚ) + (b : ℚ) / (p : ℚ) ^ 2 := by
    have hsplit : ∑ k ∈ Finset.Icc 1 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k ≤
        ∑ k ∈ ({1, 2} : Finset ℕ), (cap (p ^ k) : ℚ) / (p : ℚ) ^ k := by
      have hzero : ∀ k ∈ Finset.Icc 1 e, k ∉ ({1, 2} : Finset ℕ) →
          (cap (p ^ k) : ℚ) / (p : ℚ) ^ k = 0 := by
        intro k hk hnot
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hke := (Finset.mem_Icc.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hk3 : 3 ≤ k := by omega
        rw [h3 k hk3 hke]
        simp
      calc
        ∑ k ∈ Finset.Icc 1 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k
            = ∑ k ∈ (Finset.Icc 1 e).filter (fun k => k ∈ ({1, 2} : Finset ℕ)),
                (cap (p ^ k) : ℚ) / (p : ℚ) ^ k := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro k hk hnot
              exact hzero k hk (fun hmem => hnot (Finset.mem_filter.mpr ⟨hk, hmem⟩))
        _ ≤ ∑ k ∈ ({1, 2} : Finset ℕ), (cap (p ^ k) : ℚ) / (p : ℚ) ^ k := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk
                exact (Finset.mem_filter.mp hk).2
              · intro k _ _
                positivity
    have h12 : ∑ k ∈ ({1, 2} : Finset ℕ), (cap (p ^ k) : ℚ) / (p : ℚ) ^ k =
        (cap (p ^ 1) : ℚ) / (p : ℚ) + (cap (p ^ 2) : ℚ) / (p : ℚ) ^ 2 := by
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp
    have h1q : (cap (p ^ 1) : ℚ) / (p : ℚ) ≤ (a : ℚ) / (p : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) hp0.le
    have h2q : (cap (p ^ 2) : ℚ) / (p : ℚ) ^ 2 ≤ (b : ℚ) / (p : ℚ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)
    linarith
  linarith

/-- Explicit positivity criterion for the depth-2 survival lower bound `S_p > 0`,
ready to feed `hS : 0 < S` into `PhysicalDistortion.stage`. -/
theorem depth2_survival_pos {p a b : ℕ} (hp : 0 < p) (hab : a * p + b < p ^ 2) :
    0 < 1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ) ^ 2 := by
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := by positivity
  have habq : (a : ℚ) * (p : ℚ) + (b : ℚ) < (p : ℚ) ^ 2 := by exact_mod_cast hab
  have heq : 1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ) ^ 2 =
      ((p : ℚ) ^ 2 - (a : ℚ) * (p : ℚ) - (b : ℚ)) / (p : ℚ) ^ 2 := by
    field_simp [hpq.ne']
  rw [heq]
  exact div_pos (by linarith) hp2

/-- Concrete arithmetic regime for odd primes `p ≥ 5` with `a_p ≤ 2`, `b_p ≤ 4`
(since `2p + 4 < p^2` for all `p ≥ 5`). -/
theorem depth2_survival_pos_odd_ge_five {p a b : ℕ} (_hodd : Odd p) (hp5 : 5 ≤ p)
    (ha : a ≤ 2) (hb : b ≤ 4) :
    0 < 1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / (p : ℚ) ^ 2 := by
  apply depth2_survival_pos (by omega)
  nlinarith

/-! ### All-depth geometric-series schedule `(a_p, b_p)` (`k ≥ 2`) -/

/-- Exact telescoping identity for the tail geometric series `∑_{k=2}^e 1 / p^k`
for `1 ≤ e`. -/
theorem inv_pow_sum_Icc_two_eq {p : ℕ} (hp : 1 < p) {e : ℕ} (he : 1 ≤ e) :
    ((p : ℚ) - 1) * (∑ k ∈ Finset.Icc 2 e, (1 : ℚ) / (p : ℚ) ^ k) =
      1 / (p : ℚ) - 1 / (p : ℚ) ^ e := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  induction e, he using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have hpm : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m hpq
    rw [pow_succ]
    field_simp [hpq, hpm]
    ring

/-- Upper bound on the finite geometric tail `∑_{k=2}^e 1 / p^k ≤ 1 / (p * (p - 1))`,
uniformly for all `e : ℕ`. -/
theorem inv_pow_sum_Icc_two_le {p : ℕ} (hp : 1 < p) (e : ℕ) :
    ∑ k ∈ Finset.Icc 2 e, (1 : ℚ) / (p : ℚ) ^ k ≤
      1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [show Finset.Icc 2 0 = ∅ by decide, Finset.sum_empty]
    positivity
  · have hEq := inv_pow_sum_Icc_two_eq hp he
    have hterm_nonneg : (0 : ℚ) ≤ 1 / (p : ℚ) ^ e := by positivity
    have hle : ((p : ℚ) - 1) * (∑ k ∈ Finset.Icc 2 e, (1 : ℚ) / (p : ℚ) ^ k) ≤ 1 / (p : ℚ) := by
      linarith
    have hdiv := (le_div_iff₀' hpm1).mpr hle
    have hrhs : (1 / (p : ℚ)) / ((p : ℚ) - 1) = 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
      field_simp [hp0.ne', hpm1.ne']
    rwa [hrhs] at hdiv

/-- All-depth geometric-series survival bound matching `schedule_and_caps.py`'s exact `S_p`:
if `cap (p ^ 1) ≤ a` and `cap (p ^ k) ≤ b` for all `2 ≤ k ≤ e`, then surviving Haar mass
is at least `1 - a / p - b / (p * (p - 1))` (uniformly for all `e : ℕ`). -/
theorem capSelect_haar_surviving_all_depth {p : ℕ} (hp : 1 < p) (e a b : ℕ)
    (cap : ℕ → ℕ) (P : Finset Phase)
    (h1 : cap (p ^ 1) ≤ a)
    (h2 : ∀ k, 2 ≤ k → k ≤ e → cap (p ^ k) ≤ b) :
    1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) ≤
      mass (haarWeight p e)
        (fun x => !(pureHit (pureAxis (capSelect cap P) p e) p e x)) := by
  have hmain := capSelect_haar_surviving_mass_ge hp e cap P
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k ≤
      (a : ℚ) / (p : ℚ) + (b : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
      positivity
    · have hIcc : Finset.Icc 1 e = insert 1 (Finset.Icc 2 e) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : 1 ∉ Finset.Icc 2 e := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnot]
      have hterm1 : (cap (p ^ 1) : ℚ) / (p : ℚ) ^ 1 ≤ (a : ℚ) / (p : ℚ) := by
        rw [pow_one (p : ℚ)]
        have h1q : (cap (p ^ 1) : ℚ) ≤ (a : ℚ) := by exact_mod_cast h1
        exact div_le_div_of_nonneg_right h1q hp0.le
      have htail : ∑ k ∈ Finset.Icc 2 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k ≤
          (b : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
        calc
          ∑ k ∈ Finset.Icc 2 e, (cap (p ^ k) : ℚ) / (p : ℚ) ^ k
              ≤ ∑ k ∈ Finset.Icc 2 e, (b : ℚ) * ((1 : ℚ) / (p : ℚ) ^ k) := by
                apply Finset.sum_le_sum
                intro k hk
                have hk2 := (Finset.mem_Icc.mp hk).1
                have hke := (Finset.mem_Icc.mp hk).2
                have hbk : (cap (p ^ k) : ℚ) ≤ (b : ℚ) := by exact_mod_cast h2 k hk2 hke
                rw [mul_one_div]
                exact div_le_div_of_nonneg_right hbk (by positivity)
          _ = (b : ℚ) * (∑ k ∈ Finset.Icc 2 e, (1 : ℚ) / (p : ℚ) ^ k) := by
                rw [← Finset.mul_sum]
          _ ≤ (b : ℚ) * (1 / ((p : ℚ) * ((p : ℚ) - 1))) :=
                mul_le_mul_of_nonneg_left (inv_pow_sum_Icc_two_le hp e) (Nat.cast_nonneg b)
          _ = (b : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by ring
      linarith
  linarith

/-- Explicit positivity criterion for the all-depth survival lower bound `S_p > 0`:
`a * (p - 1) + b < p * (p - 1)` implies `1 - a / p - b / (p * (p - 1)) > 0`. -/
theorem all_depth_survival_pos {p a b : ℕ} (hp : 1 < p)
    (hab : a * (p - 1) + b < p * (p - 1)) :
    0 < 1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) := by
  have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    linarith
  have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have habq : (a : ℚ) * ((p : ℚ) - 1) + (b : ℚ) < (p : ℚ) * ((p : ℚ) - 1) := by
    have h : ((a * (p - 1) + b : ℕ) : ℚ) < ((p * (p - 1) : ℕ) : ℚ) := by exact_mod_cast hab
    push_cast at h
    rwa [hcast] at h
  have heq : 1 - (a : ℚ) / (p : ℚ) - (b : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) =
      ((p : ℚ) * ((p : ℚ) - 1) - (a : ℚ) * ((p : ℚ) - 1) - (b : ℚ)) /
        ((p : ℚ) * ((p : ℚ) - 1)) := by
    field_simp [hp0.ne', hpm1.ne']
  rw [heq]
  exact div_pos (by linarith) (mul_pos hp0 hpm1)

/-! ## Section 5: Formalized Control 1 (`{5, 15, 45, 135, 405}` on `t = 0`) -/

/-- The 5 active mod-5 phases on live fibre `t = 0` from `{5, 15, 45, 135, 405}`. -/
def control1Phases : Finset Phase :=
  {(5, 0), (5, 1), (5, 2), (5, 3), (5, 4)}

/-- Uncapped survival on `control1Phases` is strictly `0` (violating `S > 0`). -/
theorem control1_uncapped_survival_zero :
    mass (haarWeight 5 1) (fun x => !(pureHit control1Phases 5 1 x)) = 0 := by
  have hall : ∀ x : Fin (5 ^ 1), pureHit control1Phases 5 1 x = true := by
    intro x
    have hx : x.val < 5 := by simp
    apply decide_eq_true
    refine ⟨(5, (x.val : ℤ)), ?_, ?_⟩
    · simp only [control1Phases, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
      omega
    · simp [phaseHits]
  simp [mass, hall]

/-- Capping cofactor `5` at `a ≤ 4` rescues positive surviving Haar mass `≥ 1 - a / 5 > 0`
and discards exactly `5 - a` phases. -/
theorem control1_capped_survival {a : ℕ} (ha : a ≤ 4) :
    let cap : ℕ → ℕ := fun d => if d = 5 then a else 0
    ((control1Phases \ capSelect cap control1Phases).filter (fun p => p.1 = 5)).card = 5 - a ∧
    0 < 1 - (a : ℚ) / 5 ∧
    1 - (a : ℚ) / 5 ≤
      mass (haarWeight 5 1)
        (fun x => !(pureHit (pureAxis (capSelect cap control1Phases) 5 1) 5 1 x)) := by
  dsimp only
  let cap : ℕ → ℕ := fun d => if d = 5 then a else 0
  have hcard5 : (control1Phases.filter (fun p => p.1 = 5)).card = 5 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [capSelect_discarded_filter_cofactor, hcard5]
    simp
  · have haq : (a : ℚ) ≤ 4 := by exact_mod_cast ha
    linarith
  · have h := capSelect_haar_surviving_depth2 (p := 5) (by decide) 1 a 0 cap control1Phases
      (by simp [cap]) (by simp [cap]) (by intro k hk3 hk1; omega)
    simpa using h

#print axioms capSelect_subset
#print axioms capSelect_filter_cofactor
#print axioms capSelect_cofactor_card
#print axioms capSelect_cofactor_card_le
#print axioms capSelect_discarded_filter_cofactor
#print axioms capSelect_empty
#print axioms capSelect_zero
#print axioms capSelect_eq_self_of_le
#print axioms haarWeight_sum_one
#print axioms hitFinset_card_primePow
#print axioms mem_pureAxis_iff_dvd_of_prime
#print axioms haar_hit_mass_le_sum
#print axioms haar_surviving_mass_ge
#print axioms capSelect_haar_surviving_mass_ge
#print axioms capSelect_haar_surviving_depth2
#print axioms depth2_survival_pos
#print axioms depth2_survival_pos_odd_ge_five
#print axioms inv_pow_sum_Icc_two_eq
#print axioms inv_pow_sum_Icc_two_le
#print axioms capSelect_haar_surviving_all_depth
#print axioms all_depth_survival_pos
#print axioms control1_uncapped_survival_zero
#print axioms control1_capped_survival

end PureCapSelector
