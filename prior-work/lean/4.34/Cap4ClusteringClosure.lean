import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace Cap4ClusteringClosure

/-! ## Section 1: Universal `b_p = 4, (1,1,1,1)` Dominance Over All `b_p ≤ 3` -/

/-- Ordinary `(4,)` maximum live-digit failure cap `u_ord p b = (p - 1) / (p * (p - b - 1))`. -/
def uOrd (p b : ℕ) : ℚ :=
  ((p : ℚ) - 1) / ((p : ℚ) * ((p : ℚ) - (b : ℚ) - 1))

/-- Balanced `b_p = 4, (1,1,1,1)` Global-`D_hi` water-filling cap `u_bal4 p = 1 / (p - 4)`. -/
def uBal4 (p : ℕ) : ℚ :=
  1 / ((p : ℚ) - 4)

/-- Ordinary `(4,)` stage multiplier `g_ord p b = (p - 1) / (p - b - 1)`. -/
def gOrd (p b : ℕ) : ℚ :=
  ((p : ℚ) - 1) / ((p : ℚ) - (b : ℚ) - 1)

/-- Balanced `b_p = 4, (1,1,1,1)` Global-`D_hi` water-filling stage multiplier
`g_bal4 p = p^2 * (p - 1) / ((p - 4) * (p - 3) * (p + 1))`. -/
def gBal4 (p : ℕ) : ℚ :=
  (p : ℚ) ^ 2 * ((p : ℚ) - 1) / (((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1))

/-- **Universal `u` Dominance (`b_p ≤ 3`)**:
for EVERY `p ≥ 5` and EVERY `b ≤ 3`, `uOrd p b < uBal4 p`. -/
theorem uOrd_lt_uBal4 {p b : ℕ} (hp : 5 ≤ p) (hb : b ≤ 3) :
    uOrd p b < uBal4 p := by
  unfold uOrd uBal4
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hbQ : (b : ℚ) ≤ 3 := by exact_mod_cast hb
  have hden1 : (0 : ℚ) < (p : ℚ) * ((p : ℚ) - (b : ℚ) - 1) := by
    apply mul_pos (by linarith) (by linarith)
  have hden2 : (0 : ℚ) < (p : ℚ) - 4 := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  nlinarith

/-- **Universal `g` Dominance (`b_p ≤ 3`)**:
for EVERY `p ≥ 5` and EVERY `b ≤ 3`, `gOrd p b < gBal4 p`. -/
theorem gOrd_lt_gBal4 {p b : ℕ} (hp : 5 ≤ p) (hb : b ≤ 3) :
    gOrd p b < gBal4 p := by
  unfold gOrd gBal4
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hbQ : (b : ℚ) ≤ 3 := by exact_mod_cast hb
  have hden1 : (0 : ℚ) < (p : ℚ) - (b : ℚ) - 1 := by linarith
  have hden2 : (0 : ℚ) < ((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1) := by
    apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_lt_div_iff₀ hden1 hden2]
  have hstep1 : ((p : ℚ) - 1) * (((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1)) <
      (p : ℚ) ^ 2 * ((p : ℚ) - 1) * ((p : ℚ) - 4) := by
    have hdiff : (p : ℚ) ^ 2 * ((p : ℚ) - 1) * ((p : ℚ) - 4) -
        ((p : ℚ) - 1) * (((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1)) =
        ((p : ℚ) - 1) * ((p : ℚ) - 4) * (2 * (p : ℚ) + 3) := by ring
    have hpos : (0 : ℚ) < ((p : ℚ) - 1) * ((p : ℚ) - 4) * (2 * (p : ℚ) + 3) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hstep2 : (p : ℚ) ^ 2 * ((p : ℚ) - 1) * ((p : ℚ) - 4) ≤
      (p : ℚ) ^ 2 * ((p : ℚ) - 1) * ((p : ℚ) - (b : ℚ) - 1) := by
    apply mul_le_mul_of_nonneg_left (by linarith)
    apply mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- **Combined Universal Dominance (`balanced_four_dominates_le_three`)**:
for EVERY `p ≥ 5` and EVERY `b ≤ 3`, `b_p = 4, (1,1,1,1)` strictly dominates `b_p = b` in BOTH
`u` and `g` (`uOrd p b < uBal4 p ∧ gOrd p b < gBal4 p`). -/
theorem balanced_four_dominates_le_three {p b : ℕ} (hp : 5 ≤ p) (hb : b ≤ 3) :
    uOrd p b < uBal4 p ∧ gOrd p b < gBal4 p :=
  ⟨uOrd_lt_uBal4 hp hb, gOrd_lt_gBal4 hp hb⟩

/-! ## Section 2: Closed-Form Global-`D_hi` `(1,1,1,1)` Cap Drop at `b_p = 4` -/

/-- **Exact Closed-Form `u` Drop (`u_ord4_sub_u_bal4_eq`)**:
for EVERY `p ≥ 6`, `uOrd p 4 - uBal4 p = 4 / (p * (p - 4) * (p - 5))` (and strictly `> 0`). -/
theorem u_ord4_sub_u_bal4_eq {p : ℕ} (hp : 6 ≤ p) :
    uOrd p 4 - uBal4 p = 4 / ((p : ℚ) * ((p : ℚ) - 4) * ((p : ℚ) - 5)) := by
  unfold uOrd uBal4
  have hpQ : (6 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp4 : (p : ℚ) - 4 ≠ 0 := by linarith
  have hp5 : (p : ℚ) - 5 ≠ 0 := by linarith
  have hp41 : (p : ℚ) - (4 : ℕ) - 1 = (p : ℚ) - 5 := by push_cast; ring
  rw [hp41]
  field_simp [hp0, hp4, hp5]
  ring

theorem uBal4_lt_uOrd4 {p : ℕ} (hp : 6 ≤ p) : uBal4 p < uOrd p 4 := by
  have h := u_ord4_sub_u_bal4_eq hp
  have hpQ : (6 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpos : (0 : ℚ) < 4 / ((p : ℚ) * ((p : ℚ) - 4) * ((p : ℚ) - 5)) := by
    apply div_pos (by norm_num)
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

/-! ## Section 3: Square-Phase Partition Taxonomy & Grand-Slam Logical Closure -/

/-- The 5 partitions of `4` effective `p^2` classes across live first digits mod `p`. -/
inductive SquarePart : Type
  | bal1111
  | p211
  | p22
  | p31
  | p4
  deriving DecidableEq

/-- A prime `p` has a square-phase cluster at `p^2` iff its partition is not balanced `(1,1,1,1)`. -/
def isClustered : SquarePart → Prop
  | .bal1111 => False
  | _ => True

/-- A prime `p` has a `≥ 3`-cluster at `p^2` iff its partition is `(3, 1)` or `(4,)`. -/
def hasTripleCluster : SquarePart → Prop
  | .p31 => True
  | .p4 => True
  | _ => False

theorem isClustered_of_hasTripleCluster {s : SquarePart} (h : hasTripleCluster s) :
    isClustered s := by
  cases s <;> simp [hasTripleCluster, isClustered] at h ⊢

theorem isClustered_of_ne_bal1111 {s : SquarePart} (h : s ≠ .bal1111) :
    isClustered s := by
  cases s with
  | bal1111 => exact absurd rfl h
  | p211 => trivial
  | p22 => trivial
  | p31 => trivial
  | p4 => trivial

/-- The 8-prime window `S8 = {11, 13, 17, 19, 23, 29, 31, 37}`. -/
def S8 : Finset ℕ :=
  {11, 13, 17, 19, 23, 29, 31, 37}

/-- **Grand-Slam Logical Closure (`two_distinct_clustering_primes_in_S8`)**:
from the audited dispersed-`11` exclusion (`π 11 = bal1111 → hasTripleCluster (π 13) ∧ hasTripleCluster (π 17)`)
and the audited 7-prime exclusion (`∃ q ∈ {13, 17, 19, 23, 29, 31, 37}, isClustered (π q)`),
there MUST exist two distinct primes `p < q` in `S8 = {11, 13, 17, 19, 23, 29, 31, 37}` that BOTH cluster! -/
theorem two_distinct_clustering_primes_in_S8 (π : ℕ → SquarePart)
    (h11_13_17 : π 11 = .bal1111 → hasTripleCluster (π 13) ∧ hasTripleCluster (π 17))
    (h_ge13 : ∃ q ∈ ({13, 17, 19, 23, 29, 31, 37} : Finset ℕ), isClustered (π q)) :
    ∃ p ∈ S8, ∃ q ∈ S8, p < q ∧ isClustered (π p) ∧ isClustered (π q) := by
  by_cases h11 : π 11 = .bal1111
  · obtain ⟨h13, h17⟩ := h11_13_17 h11
    refine ⟨13, by decide, 17, by decide, by decide,
      isClustered_of_hasTripleCluster h13, isClustered_of_hasTripleCluster h17⟩
  · obtain ⟨q, hq_mem, hq_cl⟩ := h_ge13
    have hq_S8 : q ∈ S8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h11_lt_q : 11 < q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨11, by decide, q, hq_S8, h11_lt_q, isClustered_of_ne_bal1111 h11, hq_cl⟩

/-- **Dispersed-`11` Three-Cluster Closure (`dispersed_11_forces_three_clusters_two_triples`)**:
when `π 11 = bal1111`, there exist THREE distinct primes `p₁ < p₂ < p₃` in `S8` with
`hasTripleCluster (π p₁)`, `hasTripleCluster (π p₂)`, and `isClustered (π p₃)`. -/
theorem dispersed_11_forces_three_clusters_two_triples (π : ℕ → SquarePart)
    (h11_13_17 : π 11 = .bal1111 → hasTripleCluster (π 13) ∧ hasTripleCluster (π 17))
    (h11_23_31 : π 11 = .bal1111 → ∃ r ∈ ({23, 29, 31} : Finset ℕ), isClustered (π r))
    (h11 : π 11 = .bal1111) :
    ∃ p₁ ∈ S8, ∃ p₂ ∈ S8, ∃ p₃ ∈ S8,
      p₁ < p₂ ∧ p₂ < p₃ ∧
      hasTripleCluster (π p₁) ∧ hasTripleCluster (π p₂) ∧ isClustered (π p₃) := by
  obtain ⟨h13, h17⟩ := h11_13_17 h11
  obtain ⟨r, hr_mem, hr_cl⟩ := h11_23_31 h11
  have hr_S8 : r ∈ S8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl <;> decide
  have h17_lt_r : 17 < r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl <;> decide
  exact ⟨13, by decide, 17, by decide, r, hr_S8, by decide, h17_lt_r, h13, h17, hr_cl⟩

#print axioms uOrd_lt_uBal4
#print axioms gOrd_lt_gBal4
#print axioms balanced_four_dominates_le_three
#print axioms u_ord4_sub_u_bal4_eq
#print axioms uBal4_lt_uOrd4
#print axioms two_distinct_clustering_primes_in_S8
#print axioms dispersed_11_forces_three_clusters_two_triples

end Cap4ClusteringClosure
