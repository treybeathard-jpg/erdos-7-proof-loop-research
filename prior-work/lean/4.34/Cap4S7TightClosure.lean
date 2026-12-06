import Cap4No3ClusterClosure

namespace Cap4S7TightClosure

open Cap4ClusteringClosure Cap4No3ClusterClosure

/-! ## Section 1: Tightened `S7` Window & Full 4-Cluster Predicate -/

/-- The sharpened 7-prime clustering window `S7 = {11, 13, 17, 19, 23, 29, 31}`. -/
def S7 : Finset ℕ :=
  {11, 13, 17, 19, 23, 29, 31}

/-- A prime `p` has a maximal full 4-cluster at `p^2` iff its partition is `(4,)`. -/
def hasFull4Cluster (s : SquarePart) : Prop :=
  s = SquarePart.p4

theorem hasTripleCluster_of_hasFull4Cluster {s : SquarePart} (h : hasFull4Cluster s) :
    hasTripleCluster s := by
  subst h
  trivial

theorem S5_subset_S7 : S5 ⊆ S7 := by
  decide

theorem S7_subset_S8 : S7 ⊆ S8 := by
  decide

/-! ## Section 2: Sharpened `S7` Two-Cluster & `S5 + S7` Combined Structural Closure -/

/-- **Sharpened 7-Prime Two-Cluster Closure (`two_distinct_clustering_primes_in_S7`)**:
from the audited dispersed-`11` exclusion (`h11_13_17`) and the `64k` 6-prime exclusion
(`h_ge13_S7 : ∃ q ∈ {13, 17, 19, 23, 29, 31}, isClustered (π q)`), there MUST exist two
distinct primes `p < q` in `S7 = {11, 13, 17, 19, 23, 29, 31}` that BOTH cluster! -/
theorem two_distinct_clustering_primes_in_S7 (π : ℕ → SquarePart)
    (h11_13_17 : π 11 = .bal1111 → hasTripleCluster (π 13) ∧ hasTripleCluster (π 17))
    (h_ge13_S7 : ∃ q ∈ ({13, 17, 19, 23, 29, 31} : Finset ℕ), isClustered (π q)) :
    ∃ p ∈ S7, ∃ q ∈ S7, p < q ∧ isClustered (π p) ∧ isClustered (π q) := by
  by_cases h11 : π 11 = .bal1111
  · obtain ⟨h13, h17⟩ := h11_13_17 h11
    refine ⟨13, by decide, 17, by decide, by decide,
      isClustered_of_hasTripleCluster h13, isClustered_of_hasTripleCluster h17⟩
  · obtain ⟨q, hq_mem, hq_cl⟩ := h_ge13_S7
    have hq_S7 : q ∈ S7 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h11_lt_q : 11 < q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨11, by decide, q, hq_S7, h11_lt_q, isClustered_of_ne_bal1111 h11, hq_cl⟩

/-- **Combined `S5` + `S7` Structural Closure (`cap4_S5_triple_and_distinct_S7_cluster`)**:
combines the `S5` no-3-cluster exclusion with `two_distinct_clustering_primes_in_S7` to force
a `≥ 3`-cluster prime `p ∈ S5 = {11, 13, 17, 19, 23}` AND a *distinct* second clustering prime
`q ≠ p` in `S7 = {11, 13, 17, 19, 23, 29, 31}`! -/
theorem cap4_S5_triple_and_distinct_S7_cluster (π : ℕ → SquarePart)
    (hS5 : ∃ p ∈ S5, hasTripleCluster (π p))
    (h11_13_17 : π 11 = .bal1111 → hasTripleCluster (π 13) ∧ hasTripleCluster (π 17))
    (h_ge13_S7 : ∃ q ∈ ({13, 17, 19, 23, 29, 31} : Finset ℕ), isClustered (π q)) :
    ∃ p ∈ S5, ∃ q ∈ S7, p ≠ q ∧ hasTripleCluster (π p) ∧ isClustered (π q) := by
  obtain ⟨a, haS7, b, hbS7, hab, ha_cl, hb_cl⟩ :=
    two_distinct_clustering_primes_in_S7 π h11_13_17 h_ge13_S7
  exact triple_and_distinct_cluster_of_two π hS5 ⟨a, haS7, b, hbS7, hab.ne, ha_cl, hb_cl⟩

/-- **Sharpened Dispersed-`11` Full-4 + Triple + Cluster Closure**:
from `T2` (`π 11 = bal1111 → hasFull4Cluster (π 13)`), `#371` (`π 11 = bal1111 → hasTripleCluster (π 17)`),
and `T3` (`π 11 = bal1111 → ∃ r ∈ {23, 29}, isClustered (π r)`), proves that whenever `π 11 = bal1111`,
there exist THREE distinct primes `p₁ < p₂ < p₃` in `S7` with `hasFull4Cluster (π p₁)`,
`hasTripleCluster (π p₂)`, and `isClustered (π p₃)`! -/
theorem cap4_dispersed_11_forces_full4_13_triple_17_cluster_23_29 (π : ℕ → SquarePart)
    (h11_13_full4 : π 11 = .bal1111 → hasFull4Cluster (π 13))
    (h11_17_triple : π 11 = .bal1111 → hasTripleCluster (π 17))
    (h11_23_29 : π 11 = .bal1111 → ∃ r ∈ ({23, 29} : Finset ℕ), isClustered (π r))
    (h11 : π 11 = .bal1111) :
    ∃ p₁ ∈ S7, ∃ p₂ ∈ S7, ∃ p₃ ∈ S7,
      p₁ < p₂ ∧ p₂ < p₃ ∧
      hasFull4Cluster (π p₁) ∧ hasTripleCluster (π p₂) ∧ isClustered (π p₃) := by
  have h13 := h11_13_full4 h11
  have h17 := h11_17_triple h11
  obtain ⟨r, hr_mem, hr_cl⟩ := h11_23_29 h11
  have hr_S7 : r ∈ S7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl <;> decide
  have h17_lt_r : 17 < r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl <;> decide
  exact ⟨13, by decide, 17, by decide, r, hr_S7, by decide, h17_lt_r, h13, h17, hr_cl⟩

#print axioms hasTripleCluster_of_hasFull4Cluster
#print axioms S5_subset_S7
#print axioms S7_subset_S8
#print axioms two_distinct_clustering_primes_in_S7
#print axioms cap4_S5_triple_and_distinct_S7_cluster
#print axioms cap4_dispersed_11_forces_full4_13_triple_17_cluster_23_29

end Cap4S7TightClosure
