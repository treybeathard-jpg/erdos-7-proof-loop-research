import GlobalDhiWaterFill
import KappaMinTransport
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace WaterFillKappaBridge

open GlobalDhiWaterFill KappaMinTransport

/-! ## Section 1: Discrete First-Order Stochastic Dominance & Abel Summation -/

/-- Upper-tail cumulative mass `∑_{j ≥ k} μ j` on `Fin n`. -/
def tailMass {n : ℕ} (μ : Fin n → ℚ) (k : Fin n) : ℚ :=
  ∑ j : Fin n, if k ≤ j then μ j else 0

/-- First-order stochastic dominance `μ ⪯_{st} ν` on `Fin n`:
equal total mass and pointwise upper-tail domination `tailMass μ k ≤ tailMass ν k`. -/
def stDom {n : ℕ} (μ ν : Fin n → ℚ) : Prop :=
  (∑ i : Fin n, μ i = ∑ i : Fin n, ν i) ∧ ∀ k : Fin n, tailMass μ k ≤ tailMass ν k

private theorem tailMass_castSucc_add_last {n : ℕ} (f : Fin (n + 2) → ℚ) (k : Fin (n + 1)) :
    tailMass f k.castSucc = tailMass (fun i : Fin (n + 1) => f i.castSucc) k + f (Fin.last (n + 1)) := by
  unfold tailMass
  rw [Fin.sum_univ_castSucc]
  have hlast : k.castSucc ≤ Fin.last (n + 1) := Fin.le_last _
  rw [ite_eq_left hlast]
  apply congrArg (· + f (Fin.last (n + 1)))
  apply Finset.sum_congr rfl
  intro j _
  have hiff : k.castSucc ≤ j.castSucc ↔ k ≤ j := Fin.castSucc_le_castSucc_iff
  by_cases h : k ≤ j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

private theorem tailMass_last {n : ℕ} (f : Fin (n + 1) → ℚ) :
    tailMass f (Fin.last n) = f (Fin.last n) := by
  unfold tailMass
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hne
    have hnot : ¬ Fin.last n ≤ j := by
      intro hle
      exact hne (le_antisymm (Fin.le_last j) hle)
    exact ite_eq_right hnot
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem telescope_fin {n : ℕ} (g : Fin (n + 1) → ℚ) :
    g 0 + ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i : Fin (m + 1) => g i.castSucc)
    have h0 : g (0 : Fin (m + 1)).castSucc = g 0 := rfl
    have hsum : (∑ k : Fin m, (g k.castSucc.succ - g k.castSucc.castSucc)) =
        ∑ k : Fin m, (g k.succ.castSucc - g k.castSucc.castSucc) := by
      apply Finset.sum_congr rfl
      intro k _
      rfl
    have hlast1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    have hlast2 : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
    rw [hsum]
    linarith [hih, h0, congrArg g hlast1, congrArg g hlast2]

/-- **Exact Discrete Abel Summation Identity** on `Fin (n + 1)`:
`∑ i, f i * g i = (∑ i, f i) * g 0 + ∑ k, tailMass f k.succ * (g k.succ - g k.castSucc)`. -/
theorem abel_sum_fin {n : ℕ} (f g : Fin (n + 1) → ℚ) :
    ∑ i : Fin (n + 1), f i * g i =
      (∑ i : Fin (n + 1), f i) * g 0 +
        ∑ k : Fin n, tailMass f k.succ * (g k.succ - g k.castSucc) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Fin.sum_univ_castSucc (f := f)]
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) =>
      tailMass f k.succ * (g k.succ - g k.castSucc))]
    have h0 : g (0 : Fin (m + 1)).castSucc = g 0 := rfl
    have hlast : tailMass f (Fin.last m).succ = f (Fin.last (m + 1)) := by
      rw [Fin.succ_last]
      exact tailMass_last f
    have htail_split :
        (∑ k : Fin m, tailMass f k.castSucc.succ * (g k.castSucc.succ - g k.castSucc.castSucc)) =
        (∑ k : Fin m, tailMass (fun i => f i.castSucc) k.succ *
            (g k.succ.castSucc - g k.castSucc.castSucc)) +
        f (Fin.last (m + 1)) * ∑ k : Fin m, (g k.succ.castSucc - g k.castSucc.castSucc) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hsucc : k.castSucc.succ = k.succ.castSucc := rfl
      rw [hsucc, tailMass_castSucc_add_last f k.succ]
      ring
    have htele := telescope_fin (fun i : Fin (m + 1) => g i.castSucc)
    have hlast_succ : g (Fin.last m).succ = g (Fin.last (m + 1)) := by
      rw [Fin.succ_last]
    rw [htail_split, hlast, hlast_succ, h0]
    have htele' : g 0 + ∑ k : Fin m, (g k.succ.castSucc - g k.castSucc.castSucc) =
        g (Fin.last m).castSucc := htele
    have hmul : f (Fin.last (m + 1)) * g 0 +
        f (Fin.last (m + 1)) * ∑ k : Fin m, (g k.succ.castSucc - g k.castSucc.castSucc) =
        f (Fin.last (m + 1)) * g (Fin.last m).castSucc := by
      rw [← mul_add, htele']
    linarith

/-- **Discrete First-Order Stochastic Dominance Theorem**:
if `μ ⪯_{st} ν` on `Fin n` and `g` is nondecreasing, then `∑ i, μ i * g i ≤ ∑ i, ν i * g i`. -/
theorem stDom_expect_le {n : ℕ} (μ ν g : Fin n → ℚ)
    (hdom : stDom μ ν) (hmono : ∀ i j : Fin n, i ≤ j → g i ≤ g j) :
    ∑ i : Fin n, μ i * g i ≤ ∑ i : Fin n, ν i * g i := by
  cases n with
  | zero => simp
  | succ m =>
    rw [abel_sum_fin μ g, abel_sum_fin ν g, hdom.1]
    have hsum :
        (∑ k : Fin m, tailMass μ k.succ * (g k.succ - g k.castSucc)) ≤
          ∑ k : Fin m, tailMass ν k.succ * (g k.succ - g k.castSucc) := by
      apply Finset.sum_le_sum
      intro k _
      have hdiff : 0 ≤ g k.succ - g k.castSucc :=
        sub_nonneg.mpr (hmono k.castSucc k.succ (Fin.castSucc_le_succ k))
      exact mul_le_mul_of_nonneg_right (hdom.2 k.succ) hdiff
    linarith

/-! ## Section 2: Net-Payoff Monotonicity Bridge (`WaterFill` × `KappaMinTransport`) -/

/-- **Net-Payoff Monotonicity Bridge**:
if `U_actual d ≤ U_comp d - S d` pointwise (from `kappaMin_transport_bellman`),
the net payoff `d ↦ U_comp d - S d` is nondecreasing (`mono_checks`), and
`μ_actual ⪯_{st} ν_wf`, then `∑ d, μ_actual d * U_actual d ≤ ∑ d, ν_wf d * (U_comp d - S d)`. -/
theorem wf_kappa_net_payoff_le {n : ℕ} (μ_actual ν_wf U_actual U_comp S : Fin n → ℚ)
    (hμ : ∀ d, 0 ≤ μ_actual d)
    (hdom : stDom μ_actual ν_wf)
    (hpt : ∀ d, U_actual d ≤ U_comp d - S d)
    (hmono : ∀ i j : Fin n, i ≤ j → U_comp i - S i ≤ U_comp j - S j) :
    ∑ d : Fin n, μ_actual d * U_actual d ≤
      ∑ d : Fin n, ν_wf d * (U_comp d - S d) := by
  have h1 : ∑ d : Fin n, μ_actual d * U_actual d ≤
      ∑ d : Fin n, μ_actual d * (U_comp d - S d) :=
    Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hpt d) (hμ d)
  exact h1.trans (stDom_expect_le μ_actual ν_wf (fun d => U_comp d - S d) hdom hmono)

/-- Combined instantiation directly plugging `KappaMinTransport.kappaMin_transport_bellman`
into `wf_kappa_net_payoff_le`. -/
theorem wf_kappa_transport_combined {n : ℕ} {m_dim : ℕ → ℕ}
    (D : (q : ℕ) → Fin (m_dim q + 1) → ℚ)
    (w : (q : ℕ) → Fin (m_dim q) → ℚ)
    (r κ_min U_ext U_comp : ℕ → ℚ → ℚ)
    (hD0 : ∀ q, D q 0 = 1) (hD1 : ∀ q i, 1 ≤ D q i) (hw : ∀ q i, 0 ≤ w q i)
    (hr0 : ∀ q m, 0 ≤ m → 0 ≤ r q m)
    (hrmono : ∀ q m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ → r q m₁ ≤ r q m₂)
    (hκ0 : ∀ q m, 0 ≤ m → 0 ≤ κ_min q m)
    (hκ1 : ∀ q m, 0 ≤ m → κ_min q m * tailSum (w q) ≤ 1)
    (hκmono : ∀ q m₁ m₂, 0 ≤ m₁ → m₁ ≤ m₂ → κ_min q m₁ ≤ κ_min q m₂)
    (hstep : ∀ q m, 0 ≤ m →
      ∃ κ₁ κ₂ : ℚ,
        κ_min q m ≤ κ₁ ∧ κ₁ * tailSum (w q) ≤ 1 ∧
        κ_min q m ≤ κ₂ ∧ κ₂ * tailSum (w q) ≤ 1 ∧
        r q m + min
          (expectKappa (D q) (w q) κ₁ (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d)))
          (expectKappa (D q) (w q) κ₂ (fun d => U_comp (q + 1) (m * d) - U_ext (q + 1) (m * d))) ≤
          U_comp q m - U_ext q m)
    (k q : ℕ) (hbase : ∀ m, 0 ≤ m → U_ext (q + k) m ≤ U_comp (q + k) m)
    (state : Fin n → ℚ) (hstate : ∀ d, 0 ≤ state d)
    (μ_actual ν_wf : Fin n → ℚ) (hμ : ∀ d, 0 ≤ μ_actual d) (hdom : stDom μ_actual ν_wf)
    (hmono : ∀ i j : Fin n, i ≤ j →
      U_comp q (state i) - transportRec D w r κ_min k q (state i) ≤
        U_comp q (state j) - transportRec D w r κ_min k q (state j)) :
    ∑ d : Fin n, μ_actual d * U_ext q (state d) ≤
      ∑ d : Fin n, ν_wf d * (U_comp q (state d) - transportRec D w r κ_min k q (state d)) := by
  apply wf_kappa_net_payoff_le μ_actual ν_wf
    (fun d => U_ext q (state d))
    (fun d => U_comp q (state d))
    (fun d => transportRec D w r κ_min k q (state d))
    hμ hdom _ hmono
  intro d
  have htr := kappaMin_transport_bellman D w r κ_min U_ext U_comp
    hD0 hD1 hw hr0 hrmono hκ0 hκ1 hκmono hstep k q hbase (state d) (hstate d)
  linarith

/-! ## Section 3: Exhaustive 4-Way `(b_{187}, b_{221})` Case-Split Reduction -/

/-- **4-Way Case-Split Reduction**:
for any cap-4 donor with `b187 ≤ 4` and `b221 ≤ 4`, an upper bound over all 4 exhaustive
branches `(4, 4), (4, ≤3), (≤3, 4), (≤3, ≤3)` yields an unconditional upper bound on `U`. -/
theorem four_way_case_split_le {b187 b221 : ℕ} (hb1 : b187 ≤ 4) (hb2 : b221 ≤ 4)
    {U B44 B43 B34 B33 : ℚ}
    (h44 : b187 = 4 → b221 = 4 → U ≤ B44)
    (h43 : b187 = 4 → b221 ≤ 3 → U ≤ B43)
    (h34 : b187 ≤ 3 → b221 = 4 → U ≤ B34)
    (h33 : b187 ≤ 3 → b221 ≤ 3 → U ≤ B33) :
    U ≤ max (max B44 B43) (max B34 B33) := by
  by_cases h1 : b187 = 4
  · by_cases h2 : b221 = 4
    · exact (h44 h1 h2).trans ((le_max_left B44 B43).trans (le_max_left _ _))
    · have h2' : b221 ≤ 3 := by omega
      exact (h43 h1 h2').trans ((le_max_right B44 B43).trans (le_max_left _ _))
  · have h1' : b187 ≤ 3 := by omega
    by_cases h2 : b221 = 4
    · exact (h34 h1' h2).trans ((le_max_left B34 B33).trans (le_max_right _ _))
    · have h2' : b221 ≤ 3 := by omega
      exact (h33 h1' h2').trans ((le_max_right B34 B33).trans (le_max_right _ _))

/-! ## Section 4: Convex-Increment Superadditivity for Disjoint Multi-Anchor Savings -/

/-- Hinge function `hinge T x = max 0 (x - T)`. -/
def hinge (T x : ℚ) : ℚ := max 0 (x - T)

/-- Increasing differences of `hinge T`: for `x ≤ y` and `0 ≤ w`,
`hinge T (x + w) - hinge T x ≤ hinge T (y + w) - hinge T y`. -/
theorem hinge_increasing_diff (T x y w : ℚ) (hxy : x ≤ y) (hw : 0 ≤ w) :
    hinge T (x + w) - hinge T x ≤ hinge T (y + w) - hinge T y := by
  unfold hinge
  rcases le_total T x with hx | hx
  · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith : x - T ≤ 0)]
    rcases le_total T y with hy | hy
    · rw [max_eq_right (by linarith : 0 ≤ y + w - T), max_eq_right (by linarith : 0 ≤ y - T)]
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    · rw [max_eq_left (by linarith : y - T ≤ 0)]
      exact sub_le_sub_right (max_le_max_left 0 (by linarith)) 0

/-- **Two-Anchor Convex-Increment Superadditivity**:
`(hinge T (a + b₁) - hinge T a) + (hinge T (a + b₂) - hinge T a) ≤ hinge T (a + b₁ + b₂) - hinge T a`
for all `b₁, b₂ ≥ 0` (kernel-verifying zero double-counting when summing disjoint anchor savings). -/
theorem hinge_two_anchor_superadd (T a b₁ b₂ : ℚ) (hb1 : 0 ≤ b₁) (hb2 : 0 ≤ b₂) :
    (hinge T (a + b₁) - hinge T a) + (hinge T (a + b₂) - hinge T a) ≤
      hinge T (a + b₁ + b₂) - hinge T a := by
  have hinc := hinge_increasing_diff T a (a + b₁) b₂ (by linarith) hb2
  linarith

/-- **Multi-Anchor Convex-Increment Superadditivity** over any finite set `J` of disjoint anchors:
`∑ j ∈ J, (hinge T (a + b j) - hinge T a) ≤ hinge T (a + ∑ j ∈ J, b j) - hinge T a`. -/
theorem hinge_multi_anchor_superadd {ι : Type*} (J : Finset ι) (T a : ℚ) (b : ι → ℚ)
    (hb : ∀ j ∈ J, 0 ≤ b j) :
    ∑ j ∈ J, (hinge T (a + b j) - hinge T a) ≤
      hinge T (a + ∑ j ∈ J, b j) - hinge T a := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hbj : 0 ≤ b j := hb j (Finset.mem_insert_self j J)
    have hbJ : ∀ i ∈ J, 0 ≤ b i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ J, b i := Finset.sum_nonneg hbJ
    have h1 := ih hbJ
    have h2 := hinge_two_anchor_superadd T a (b j) (∑ i ∈ J, b i) hbj hsum_nn
    have hadd : a + (b j + ∑ i ∈ J, b i) = a + b j + ∑ i ∈ J, b i := by ring
    rw [hadd]
    linarith

#print axioms abel_sum_fin
#print axioms stDom_expect_le
#print axioms wf_kappa_net_payoff_le
#print axioms wf_kappa_transport_combined
#print axioms four_way_case_split_le
#print axioms hinge_increasing_diff
#print axioms hinge_two_anchor_superadd
#print axioms hinge_multi_anchor_superadd

end WaterFillKappaBridge
