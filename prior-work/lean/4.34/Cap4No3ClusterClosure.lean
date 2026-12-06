import Cap4ClusteringClosure

namespace Cap4No3ClusterClosure

open Cap4ClusteringClosure

/-! ## Section 1: Universal No-3-Cluster Envelope Dominance (`gBal4 < gNo3Env`, `gOrd < gNo3Env`) -/

/-- Universal no-3-cluster stage multiplier envelope
`gNo3Env p = p^2 * (p - 1) / ((p - 4) * (p^2 - 3*p - 2))`. -/
def gNo3Env (p : ℕ) : ℚ :=
  (p : ℚ) ^ 2 * ((p : ℚ) - 1) / (((p : ℚ) - 4) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) - 2))

/-- **Strict Dominance Over Balanced `(1,1,1,1)` (`gNo3Env_gt_gBal4`)**:
for EVERY `p ≥ 5`, `gBal4 p < gNo3Env p`. -/
theorem gNo3Env_gt_gBal4 {p : ℕ} (hp : 5 ≤ p) :
    gBal4 p < gNo3Env p := by
  unfold gBal4 gNo3Env
  have hpQ : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hnum_pos : (0 : ℚ) < (p : ℚ) ^ 2 * ((p : ℚ) - 1) := by
    apply mul_pos (by positivity) (by linarith)
  have hq1 : (0 : ℚ) < (p : ℚ) ^ 2 - 3 * (p : ℚ) - 2 := by nlinarith
  have hden_no3 : (0 : ℚ) < ((p : ℚ) - 4) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) - 2) :=
    mul_pos (by linarith) hq1
  have hden_bal : (0 : ℚ) < ((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hden_lt : ((p : ℚ) - 4) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) - 2) <
      ((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1) := by
    have hdiff : ((p : ℚ) - 4) * ((p : ℚ) - 3) * ((p : ℚ) + 1) -
        ((p : ℚ) - 4) * ((p : ℚ) ^ 2 - 3 * (p : ℚ) - 2) =
        ((p : ℚ) - 4) * ((p : ℚ) - 1) := by ring
    have hpos : (0 : ℚ) < ((p : ℚ) - 4) * ((p : ℚ) - 1) := mul_pos (by linarith) (by linarith)
    linarith
  exact div_lt_div_of_pos_left hnum_pos hden_no3 hden_lt

/-- **Universal Dominance Over All `b_p ≤ 3` (`no3cluster_env_dominates_le_three`)**:
for EVERY `p ≥ 5` and EVERY `b ≤ 3`, `gOrd p b < gNo3Env p` (and `uOrd p b < uBal4 p`). -/
theorem no3cluster_env_dominates_le_three {p b : ℕ} (hp : 5 ≤ p) (hb : b ≤ 3) :
    uOrd p b < uBal4 p ∧ gOrd p b < gNo3Env p :=
  ⟨uOrd_lt_uBal4 hp hb, (gOrd_lt_gBal4 hp hb).trans (gNo3Env_gt_gBal4 hp)⟩

/-! ## Section 2: Combined `S5` + `S8` Cap-4 Structural Closure -/

/-- The 5-prime triple-cluster window `S5 = {11, 13, 17, 19, 23}`. -/
def S5 : Finset ℕ :=
  {11, 13, 17, 19, 23}

theorem S5_subset_S8 : S5 ⊆ S8 := by
  decide

/-- General closure: a triple-cluster prime in `A` plus two distinct clustering primes in `B`
yields a triple-cluster prime `p ∈ A` and a *distinct* clustering prime `q ∈ B` (`p ≠ q`). -/
theorem triple_and_distinct_cluster_of_two {A B : Finset ℕ} (π : ℕ → SquarePart)
    (hA : ∃ p ∈ A, hasTripleCluster (π p))
    (hB : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ isClustered (π a) ∧ isClustered (π b)) :
    ∃ p ∈ A, ∃ q ∈ B, p ≠ q ∧ hasTripleCluster (π p) ∧ isClustered (π q) := by
  obtain ⟨p, hpA, hp3⟩ := hA
  obtain ⟨a, haB, b, hbB, hab, ha_cl, hb_cl⟩ := hB
  by_cases hpa : p = a
  · exact ⟨p, hpA, b, hbB, hpa ▸ hab, hp3, hb_cl⟩
  · exact ⟨p, hpA, a, haB, hpa, hp3, ha_cl⟩

/-- **Combined `S5` + `S8` Cap-4 Structural Closure (`cap4_S5_triple_and_distinct_S8_cluster`)**:
from the audited `S5` no-3-cluster exclusion (`∃ p ∈ S5, hasTripleCluster (π p)`) and the audited
`S8` two-cluster hypotheses (`h11_13_17`, `h_ge13`), there MUST exist a `≥ 3`-cluster prime `p` in
`S5 = {11, 13, 17, 19, 23}` AND a *distinct* second clustering prime `q ≠ p` in
`S8 = {11, 13, 17, 19, 23, 29, 31, 37}`! -/
theorem cap4_S5_triple_and_distinct_S8_cluster (π : ℕ → SquarePart)
    (hS5 : ∃ p ∈ S5, hasTripleCluster (π p))
    (h11_13_17 : π 11 = .bal1111 → hasTripleCluster (π 13) ∧ hasTripleCluster (π 17))
    (h_ge13 : ∃ q ∈ ({13, 17, 19, 23, 29, 31, 37} : Finset ℕ), isClustered (π q)) :
    ∃ p ∈ S5, ∃ q ∈ S8, p ≠ q ∧ hasTripleCluster (π p) ∧ isClustered (π q) := by
  obtain ⟨a, haS8, b, hbS8, hab, ha_cl, hb_cl⟩ :=
    two_distinct_clustering_primes_in_S8 π h11_13_17 h_ge13
  exact triple_and_distinct_cluster_of_two π hS5 ⟨a, haS8, b, hbS8, hab.ne, ha_cl, hb_cl⟩

#print axioms gNo3Env_gt_gBal4
#print axioms no3cluster_env_dominates_le_three
#print axioms S5_subset_S8
#print axioms triple_and_distinct_cluster_of_two
#print axioms cap4_S5_triple_and_distinct_S8_cluster

end Cap4No3ClusterClosure
