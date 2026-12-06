import CRTSameFibreDensity

open scoped BigOperators

namespace CRT3AdicBallNesting

open MixedCapSchedule CRTTernaryHeightTail CRTConcreteRepeatCounts CRTTop52CapTable
  CRTTwoRepeatElimination CRTSharedPrimeLoad CRTArbitraryPrimeLoad CRTPrimeLoadCascade
  CRTS13InfiniteTail CRTMod6TailSharpening CRTSameFibreDensity

/-! ## Section 1: Ultrametric `3`-Adic Balls & Nesting Dichotomy -/

/-- A `3`-adic cylinder (ball) of depth `j` and residue `r` inside `Finset.range (3 ^ H)`. -/
def adic3Ball (H j r : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ H)).filter (fun t => t % 3 ^ j = r % 3 ^ j)

/-- **Ultrametric `3`-Adic Ball Nesting (`adic3_ball_nested_or_disjoint`)**:
if `j₁ ≤ j₂` and two `3`-adic balls `adic3Ball H j₁ r₁` and `adic3Ball H j₂ r₂` share any point,
then the deeper ball is contained in the shallower ball. -/
theorem adic3_ball_nested_or_disjoint (H j₁ j₂ r₁ r₂ : ℕ) (hj : j₁ ≤ j₂)
    (hinter : ∃ t, t ∈ adic3Ball H j₁ r₁ ∧ t ∈ adic3Ball H j₂ r₂) :
    adic3Ball H j₂ r₂ ⊆ adic3Ball H j₁ r₁ := by
  obtain ⟨t₀, ht₀_1, ht₀_2⟩ := hinter
  have h1 : t₀ % 3 ^ j₁ = r₁ % 3 ^ j₁ := (Finset.mem_filter.mp ht₀_1).2
  have h2 : t₀ % 3 ^ j₂ = r₂ % 3 ^ j₂ := (Finset.mem_filter.mp ht₀_2).2
  have hdvd : 3 ^ j₁ ∣ 3 ^ j₂ := Nat.pow_dvd_pow 3 hj
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hx_range, hx_mod⟩
  refine Finset.mem_filter.mpr ⟨hx_range, ?_⟩
  calc
    x % 3 ^ j₁ = (x % 3 ^ j₂) % 3 ^ j₁ := (Nat.mod_mod_of_dvd x hdvd).symm
    _ = (r₂ % 3 ^ j₂) % 3 ^ j₁ := by rw [hx_mod]
    _ = (t₀ % 3 ^ j₂) % 3 ^ j₁ := by rw [← h2]
    _ = t₀ % 3 ^ j₁ := Nat.mod_mod_of_dvd t₀ hdvd
    _ = r₁ % 3 ^ j₁ := h1

/-! ## Section 2: Ambient Multiplicity Extension & Double-Counting Sum Bounds -/

/-- **Ambient Multiplicity Extension (`adic3_ambient_multiplicity_le`)**:
if every witness ball `W d = adic3Ball H (j d) (r d)` (`d ∈ D`) hits the good set `G`, and at
most `k` witness balls cover any point `t ∈ G`, then at most `k` witness balls cover ANY point
`t : ℕ` (including bad or deleted fibres outside `G`!). -/
theorem adic3_ambient_multiplicity_le {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (H k : ℕ) (G : Finset ℕ) (j r : ι → ℕ)
    (hhit : ∀ d ∈ D, ∃ t ∈ G, t ∈ adic3Ball H (j d) (r d))
    (hG_mult : ∀ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card ≤ k) :
    ∀ t : ℕ, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card ≤ k := by
  intro t
  let S : Finset ι := D.filter (fun d => t ∈ adic3Ball H (j d) (r d))
  by_cases hSne : S.Nonempty
  · obtain ⟨d_star, hd_star_S, hd_star_max⟩ := Finset.exists_max_image S j hSne
    have hd_star_D : d_star ∈ D := (Finset.mem_filter.mp hd_star_S).1
    have ht_star : t ∈ adic3Ball H (j d_star) (r d_star) := (Finset.mem_filter.mp hd_star_S).2
    obtain ⟨tG, htG_G, htG_star⟩ := hhit d_star hd_star_D
    have hS_sub : S ⊆ D.filter (fun d => tG ∈ adic3Ball H (j d) (r d)) := by
      intro d hdS
      have hdD : d ∈ D := (Finset.mem_filter.mp hdS).1
      have ht_d : t ∈ adic3Ball H (j d) (r d) := (Finset.mem_filter.mp hdS).2
      have hle : j d ≤ j d_star := hd_star_max d hdS
      have hnest := adic3_ball_nested_or_disjoint H (j d) (j d_star) (r d) (r d_star) hle
        ⟨t, ht_d, ht_star⟩
      exact Finset.mem_filter.mpr ⟨hdD, hnest htG_star⟩
    exact (Finset.card_le_card hS_sub).trans (hG_mult tG htG_G)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    change S.card ≤ k
    rw [hSne, Finset.card_empty]
    exact Nat.zero_le k

/-- **Witness-Ball Volume Sum Bound (`adic3_witness_ball_sum_card_le`)**:
if every witness ball `W d ⊆ U_set` hits `G` and has multiplicity `≤ k` on `G`, then
`∑ d ∈ D, (W d).card ≤ k * U_set.card`. -/
theorem adic3_witness_ball_sum_card_le {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (H k : ℕ) (G U_set : Finset ℕ) (j r : ι → ℕ)
    (hW_sub : ∀ d ∈ D, adic3Ball H (j d) (r d) ⊆ U_set)
    (hhit : ∀ d ∈ D, ∃ t ∈ G, t ∈ adic3Ball H (j d) (r d))
    (hG_mult : ∀ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card ≤ k) :
    ∑ d ∈ D, (adic3Ball H (j d) (r d)).card ≤ k * U_set.card := by
  have hamb := adic3_ambient_multiplicity_le D H k G j r hhit hG_mult
  have hrew : ∑ d ∈ D, (adic3Ball H (j d) (r d)).card =
      ∑ t ∈ U_set, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card := by
    calc
      ∑ d ∈ D, (adic3Ball H (j d) (r d)).card
          = ∑ d ∈ D, ∑ t ∈ U_set, (if t ∈ adic3Ball H (j d) (r d) then 1 else 0) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext t
            simp only [Finset.mem_filter]
            exact ⟨fun ht => ⟨hW_sub d hd ht, ht⟩, fun h => h.2⟩
      _ = ∑ t ∈ U_set, ∑ d ∈ D, (if t ∈ adic3Ball H (j d) (r d) then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ t ∈ U_set, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
  rw [hrew]
  calc
    ∑ t ∈ U_set, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card
        ≤ ∑ _t ∈ U_set, k := Finset.sum_le_sum fun t _ => hamb t
    _ = U_set.card * k := by simp [Finset.sum_const]
    _ = k * U_set.card := Nat.mul_comm _ _

/-- **Good-Set Onset Sum Bound (`adic3_good_ball_sum_card_le`)**:
`∑ d ∈ D, (G.filter (· ∈ W d)).card ≤ k * G.card`. -/
theorem adic3_good_ball_sum_card_le {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (H k : ℕ) (G : Finset ℕ) (j r : ι → ℕ)
    (hG_mult : ∀ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card ≤ k) :
    ∑ d ∈ D, (G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card ≤ k * G.card := by
  have hrew : ∑ d ∈ D, (G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card =
      ∑ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card := by
    calc
      ∑ d ∈ D, (G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card
          = ∑ d ∈ D, ∑ t ∈ G, (if t ∈ adic3Ball H (j d) (r d) then 1 else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ t ∈ G, ∑ d ∈ D, (if t ∈ adic3Ball H (j d) (r d) then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
  rw [hrew]
  calc
    ∑ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card
        ≤ ∑ _t ∈ G, k := Finset.sum_le_sum hG_mult
    _ = G.card * k := by simp [Finset.sum_const]
    _ = k * G.card := Nat.mul_comm _ _

/-! ## Section 3: Exact Same-Fibre Charge Bound & Direct Bridge to `CRTSameFibreDensity` -/

/-- **Exact Same-Fibre Charge Bound (`adic3_good_charge_bound`)**:
if each tower `d ∈ D` has total excess charge on `G` bounded by
`(G.filter (· ∈ W d)).card + (W d).card / 2`, then
`∑ d ∈ D, ∑ t ∈ G, e d t ≤ k * (G.card + U_set.card / 2)`. -/
theorem adic3_good_charge_bound {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (H k : ℕ) (G U_set : Finset ℕ) (j r : ι → ℕ) (e : ι → ℕ → ℚ)
    (hW_sub : ∀ d ∈ D, adic3Ball H (j d) (r d) ⊆ U_set)
    (hhit : ∀ d ∈ D, ∃ t ∈ G, t ∈ adic3Ball H (j d) (r d))
    (hG_mult : ∀ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card ≤ k)
    (he : ∀ d ∈ D, ∑ t ∈ G, e d t ≤
      ((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) +
        ((adic3Ball H (j d) (r d)).card : ℚ) / 2) :
    ∑ d ∈ D, ∑ t ∈ G, e d t ≤ (k : ℚ) * ((G.card : ℚ) + (U_set.card : ℚ) / 2) := by
  have hG_sum : ∑ d ∈ D, ((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) ≤
      (k : ℚ) * (G.card : ℚ) := by
    exact_mod_cast adic3_good_ball_sum_card_le D H k G j r hG_mult
  have hU_sum : ∑ d ∈ D, ((adic3Ball H (j d) (r d)).card : ℚ) ≤
      (k : ℚ) * (U_set.card : ℚ) := by
    exact_mod_cast adic3_witness_ball_sum_card_le D H k G U_set j r hW_sub hhit hG_mult
  have h1 : ∑ d ∈ D, ∑ t ∈ G, e d t ≤
      ∑ d ∈ D, ((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) +
        (∑ d ∈ D, ((adic3Ball H (j d) (r d)).card : ℚ)) / 2 := by
    calc
      ∑ d ∈ D, ∑ t ∈ G, e d t
          ≤ ∑ d ∈ D, (((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) +
              ((adic3Ball H (j d) (r d)).card : ℚ) / 2) := Finset.sum_le_sum he
      _ = ∑ d ∈ D, ((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) +
            ∑ d ∈ D, ((adic3Ball H (j d) (r d)).card : ℚ) / 2 := Finset.sum_add_distrib
      _ = ∑ d ∈ D, ((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) +
            (∑ d ∈ D, ((adic3Ball H (j d) (r d)).card : ℚ)) / 2 := by rw [Finset.sum_div]
  linarith

/-- **Normalized Per-Prime Charge Density Bound (`adic3_normalized_charge_le`)**:
dividing `adic3_good_charge_bound` by the live-fibre count `L > 0` with `x = |G| / L`,
`U = |U_set| / 3^H`, `lam = L / 3^H`, and `rho = 1 / (2 * lam)` yields
`(∑ d ∈ D, ∑ t ∈ G, e d t) / L ≤ k * (x + U * rho)`. -/
theorem adic3_normalized_charge_le {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (H k : ℕ) (G U_set : Finset ℕ) (j r : ι → ℕ) (e : ι → ℕ → ℚ)
    (L : ℚ) (hL : 0 < L)
    (hW_sub : ∀ d ∈ D, adic3Ball H (j d) (r d) ⊆ U_set)
    (hhit : ∀ d ∈ D, ∃ t ∈ G, t ∈ adic3Ball H (j d) (r d))
    (hG_mult : ∀ t ∈ G, (D.filter (fun d => t ∈ adic3Ball H (j d) (r d))).card ≤ k)
    (he : ∀ d ∈ D, ∑ t ∈ G, e d t ≤
      ((G.filter (fun t => t ∈ adic3Ball H (j d) (r d))).card : ℚ) +
        ((adic3Ball H (j d) (r d)).card : ℚ) / 2) :
    (∑ d ∈ D, ∑ t ∈ G, e d t) / L ≤
      (k : ℚ) * ((G.card : ℚ) / L +
        ((U_set.card : ℚ) / ((3 ^ H : ℕ) : ℚ)) * (1 / (2 * (L / ((3 ^ H : ℕ) : ℚ))))) := by
  have hcharge := adic3_good_charge_bound D H k G U_set j r e hW_sub hhit hG_mult he
  have h3H_pos : (0 : ℚ) < ((3 ^ H : ℕ) : ℚ) := by
    have : 0 < 3 ^ H := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hdiv : (∑ d ∈ D, ∑ t ∈ G, e d t) / L ≤
      ((k : ℚ) * ((G.card : ℚ) + (U_set.card : ℚ) / 2)) / L :=
    div_le_div_of_nonneg_right hcharge hL.le
  have hrew : ((k : ℚ) * ((G.card : ℚ) + (U_set.card : ℚ) / 2)) / L =
      (k : ℚ) * ((G.card : ℚ) / L +
        ((U_set.card : ℚ) / ((3 ^ H : ℕ) : ℚ)) * (1 / (2 * (L / ((3 ^ H : ℕ) : ℚ))))) := by
    field_simp [hL.ne', h3H_pos.ne']
  linarith

/-- **End-to-End Multi-Prime `3`-Adic Nesting → Same-Fibre Density Bridge
(`adic3_multi_prime_same_fibre_density_ge`)**:
composing per-prime `3`-adic witness-ball nesting across ANY finite prime support `P_supp` of
primes `≥ 5` directly with `CRTSameFibreDensity.same_fibre_bad_density_ge_of_prime_sum` (ZERO
`60k` table, ZERO `hU`, ZERO `|R|` bound!). -/
theorem adic3_multi_prime_same_fibre_density_ge {ι : Type*} [DecidableEq ι]
    (P_supp : Finset ℕ) (hP : ∀ p ∈ P_supp, 5 ≤ p ∧ p.Prime)
    (H k : ℕ) (G U_set : Finset ℕ)
    (D : ℕ → Finset ι) (j r : ℕ → ι → ℕ) (e : ℕ → ι → ℕ → ℚ)
    (L B_rho : ℚ) (hL : 0 < L)
    (hW_sub : ∀ p ∈ P_supp, ∀ d ∈ D p, adic3Ball H (j p d) (r p d) ⊆ U_set)
    (hhit : ∀ p ∈ P_supp, ∀ d ∈ D p, ∃ t ∈ G, t ∈ adic3Ball H (j p d) (r p d))
    (hG_mult : ∀ p ∈ P_supp, ∀ t ∈ G,
      ((D p).filter (fun d => t ∈ adic3Ball H (j p d) (r p d))).card ≤ k)
    (he : ∀ p ∈ P_supp, ∀ d ∈ D p, ∑ t ∈ G, e p d t ≤
      ((G.filter (fun t => t ∈ adic3Ball H (j p d) (r p d))).card : ℚ) +
        ((adic3Ball H (j p d) (r p d)).card : ℚ) / 2)
    (hbal : (G.card : ℚ) / L ≤ B_rho +
      ∑ p ∈ P_supp, symDualPrice s13FirstCap p * ((∑ d ∈ D p, ∑ t ∈ G, e p d t) / L))
    (hkS : (k : ℚ) * (95121 / 1000000) < 1) :
    (1 - B_rho - (k : ℚ) * (95121 / 1000000) *
        (1 + ((U_set.card : ℚ) / ((3 ^ H : ℕ) : ℚ)) * (1 / (2 * (L / ((3 ^ H : ℕ) : ℚ)))))) /
      (1 - (k : ℚ) * (95121 / 1000000)) ≤ 1 - (G.card : ℚ) / L := by
  set x : ℚ := (G.card : ℚ) / L
  set U : ℚ := (U_set.card : ℚ) / ((3 ^ H : ℕ) : ℚ)
  set rho : ℚ := 1 / (2 * (L / ((3 ^ H : ℕ) : ℚ)))
  have h3H_pos : (0 : ℚ) < ((3 ^ H : ℕ) : ℚ) := by
    have : 0 < 3 ^ H := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hx0 : 0 ≤ x := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hrho0 : 0 ≤ rho := by positivity
  have hsum_le : ∑ p ∈ P_supp, symDualPrice s13FirstCap p * ((∑ d ∈ D p, ∑ t ∈ G, e p d t) / L) ≤
      (k : ℚ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho) := by
    calc
      ∑ p ∈ P_supp, symDualPrice s13FirstCap p * ((∑ d ∈ D p, ∑ t ∈ G, e p d t) / L)
          ≤ ∑ p ∈ P_supp, symDualPrice s13FirstCap p * ((k : ℚ) * (x + U * rho)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpi0 := symDualPrice_nonneg s13FirstCap p
            have hnorm := adic3_normalized_charge_le (D p) H k G U_set (j p) (r p) (e p) L hL
              (hW_sub p hp) (hhit p hp) (hG_mult p hp) (he p hp)
            exact mul_le_mul_of_nonneg_left hnorm hpi0
      _ = (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * ((k : ℚ) * (x + U * rho)) := by
            rw [Finset.sum_mul]
      _ = (k : ℚ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho) := by ring
  have hx : x ≤ B_rho + (k : ℚ) * (∑ p ∈ P_supp, symDualPrice s13FirstCap p) * (x + U * rho) :=
    by linarith
  exact same_fibre_bad_density_ge_of_prime_sum P_supp hP hx0 hU0 hrho0 hx hkS

#print axioms adic3_ball_nested_or_disjoint
#print axioms adic3_ambient_multiplicity_le
#print axioms adic3_witness_ball_sum_card_le
#print axioms adic3_good_ball_sum_card_le
#print axioms adic3_good_charge_bound
#print axioms adic3_normalized_charge_le
#print axioms adic3_multi_prime_same_fibre_density_ge

end CRT3AdicBallNesting
