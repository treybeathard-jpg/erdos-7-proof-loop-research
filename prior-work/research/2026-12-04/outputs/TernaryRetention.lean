import LiveTernaryCount
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace CoverCRTProjection

noncomputable def cofactorPhases {ι : Type*} [Fintype ι]
    (rows : ι → Row) (d t : ℕ) : Finset Phase := by
  classical
  exact (phasesAt rows t).filter fun p => p.1 = d

noncomputable def cofactorTailRows {ι : Type*} [Fintype ι]
    (rows : ι → Row) (d k : ℕ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => (rows j).cofactor = d ∧ k ≤ (rows j).level

noncomputable def cofactorActiveTail {ι : Type*} [Fintype ι]
    (rows : ι → Row) (d k t : ℕ) : Finset ι := by
  classical
  exact (cofactorTailRows rows d k).filter fun j => (rows j).active t

theorem mem_cofactorTailRows {ι : Type*} [Fintype ι] (rows : ι → Row) (d k : ℕ) (j : ι) :
    j ∈ cofactorTailRows rows d k ↔ (rows j).cofactor = d ∧ k ≤ (rows j).level := by
  classical
  simp [cofactorTailRows]

theorem level_injective_on_cofactor {ι : Type*} (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    {j l : ι} {d : ℕ} (hj : (rows j).cofactor = d)
    (hl : (rows l).cofactor = d) (he : (rows j).level = (rows l).level) : j = l := by
  apply hmod
  change 3 ^ (rows j).level * (rows j).cofactor =
    3 ^ (rows l).level * (rows l).cofactor
  rw [hj, hl, he]

/-- Deduplicated phases above a retention cap k are paid for by active
original rows at levels at least k. This holds on every fibre. -/
theorem cofactor_phase_excess_le_tail {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (d k t : ℕ) :
    (cofactorPhases rows d t).card - k ≤ (cofactorActiveTail rows d k t).card := by
  classical
  let A := (cofactorTailRows rows d 0).filter fun j => (rows j).active t
  let L := A.filter fun j => (rows j).level < k
  let H := cofactorActiveTail rows d k t
  have hphase : cofactorPhases rows d t ⊆ A.image (fun j => (rows j).phase) := by
    intro p hp
    have hmp := Finset.mem_filter.mp hp
    obtain ⟨j, _, hj, he⟩ := (mem_phasesAt rows t p).mp hmp.1
    have hc : (rows j).cofactor = d := by
      change ((rows j).phase).1 = d
      rw [he]
      exact hmp.2
    exact Finset.mem_image.mpr ⟨j,
      Finset.mem_filter.mpr ⟨(mem_cofactorTailRows _ _ _ _).mpr ⟨hc, Nat.zero_le _⟩, hj⟩,
      he⟩
  have hN := (Finset.card_le_card hphase).trans Finset.card_image_le
  have hsmall : L.card ≤ k := by
    have hsubset : L.image (fun j => (rows j).level) ⊆ Finset.range k := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hlevel : Set.InjOn (fun j => (rows j).level) (L : Set ι) := by
      intro j hj l hl he
      have dj := ((mem_cofactorTailRows rows d 0 j).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1
      have dl := ((mem_cofactorTailRows rows d 0 l).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1
      exact level_injective_on_cofactor rows hmod dj dl he
    have hc := Finset.card_le_card hsubset
    rwa [Finset.card_image_of_injOn hlevel, Finset.card_range] at hc
  have hpart : (A.filter (fun j => ¬ (rows j).level < k)) = H := by
    ext j
    simp [A, H, cofactorActiveTail, Finset.mem_filter, mem_cofactorTailRows,
      not_lt, and_assoc, and_left_comm, and_comm]
  have hsplit : L.card + H.card = A.card := by
    change (A.filter (fun j => (rows j).level < k)).card + H.card = A.card
    rw [← hpart, Finset.card_filter_add_card_filter_not]
  change (cofactorPhases rows d t).card - k ≤ H.card
  omega

private theorem twice_power_sum_plus_one (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Swap the finite sums and count the ambient original cylinders. The
uniform mean of the original tail is at most 3^(1-k). -/
theorem live_cofactor_tail_mean_le {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h d k : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card) :
    ((∑ t ∈ liveFibres rows h, ((cofactorActiveTail rows d k t.val).card : ℚ)) /
      ((liveFibres rows h).card : ℚ)) ≤ 3 / (3 : ℚ) ^ k := by
  classical
  let T := liveFibres rows h
  let H := cofactorTailRows rows d k
  let total := ∑ t ∈ T, (cofactorActiveTail rows d k t.val).card
  have hswap : total = ∑ j ∈ H, (T.filter fun t => (rows j).active t.val).card := by
    simp only [total, cofactorActiveTail, ← show H = cofactorTailRows rows d k from rfl,
      Finset.card_filter]
    rw [Finset.sum_comm]
  have hbound : total ≤ ∑ i ∈ Finset.range (h + 1 - k), (3 : ℕ) ^ i := by
    let e := fun j => h - (rows j).level
    have hE : H.image e ⊆ Finset.range (h + 1 - k) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hk := ((mem_cofactorTailRows rows d k j).mp hj).2
      have hh := hdepth j
      exact Finset.mem_range.mpr (by dsimp [e]; omega)
    have hinj : ∀ j ∈ H, ∀ l ∈ H, e j = e l → j = l := by
      intro j hj l hl he
      apply level_injective_on_cofactor rows hmod
        ((mem_cofactorTailRows rows d k j).mp hj).1
        ((mem_cofactorTailRows rows d k l).mp hl).1
      have hjh := hdepth j
      have hlh := hdepth l
      dsimp [e] at he
      omega
    calc
      total = ∑ j ∈ H, (T.filter fun t => (rows j).active t.val).card := hswap
      _ ≤ ∑ j ∈ H, (3 : ℕ) ^ e j := by
        apply Finset.sum_le_sum
        intro j _
        rw [← activeFibres_card _ _ (hdepth j)]
        apply Finset.card_le_card
        intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      _ = ∑ i ∈ H.image e, (3 : ℕ) ^ i := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _)
  have hT : (3 : ℕ) ^ h ≤ 2 * T.card := by
    change (3 ^ h + 1) / 2 ≤ T.card at hlower
    omega
  have hpos : 0 < T.card := by
    have hp : 0 < (3 : ℕ) ^ h := pow_pos (by decide) _
    omega
  have hscaled : total * (3 : ℕ) ^ k ≤ 3 * T.card := by
    by_cases hk : k ≤ h + 1
    · let S := ∑ i ∈ Finset.range (h + 1 - k), (3 : ℕ) ^ i
      have he : 2 * (S * 3 ^ k) + 3 ^ k = 3 ^ h * 3 := by
        calc
          _ = (2 * S + 1) * 3 ^ k := by rw [Nat.add_mul, one_mul, Nat.mul_assoc]
          _ = 3 ^ (h + 1 - k) * 3 ^ k := by rw [twice_power_sum_plus_one (h + 1 - k)]
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk, pow_succ]
      have hmul : total * 3 ^ k ≤ S * 3 ^ k :=
        Nat.mul_le_mul_right ((3 : ℕ) ^ k) hbound
      have hsum := Nat.le_add_right (2 * (S * 3 ^ k)) (3 ^ k)
      rw [he] at hsum
      have h2 : 2 * (total * 3 ^ k) ≤ 3 ^ h * 3 :=
        (Nat.mul_le_mul_left 2 hmul).trans hsum
      omega
    · have hk' : h + 1 - k = 0 := by omega
      rw [hk'] at hbound
      simp at hbound
      simp [hbound]
  have hTq : 0 < (T.card : ℚ) := by exact_mod_cast hpos
  have hPq : 0 < (3 : ℚ) ^ k := pow_pos (by decide) _
  apply (div_le_div_iff₀ hTq hPq).mpr
  change _ ≤ (3 : ℚ) * (T.card : ℚ)
  have hSq : (total : ℚ) * (3 : ℚ) ^ k ≤ 3 * (T.card : ℚ) := by exact_mod_cast hscaled
  simpa only [total, Nat.cast_sum] using hSq

noncomputable def meanOn {α : Type*} (T : Finset α) (f : α → ℚ) : ℚ :=
  (∑ t ∈ T, f t) / (T.card : ℚ)

theorem live_cofactor_excess_mean_le {ι : Type*} [Fintype ι] (rows : ι → Row)
    (hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor)
    (h d k : ℕ) (hdepth : ∀ j, (rows j).level ≤ h)
    (hlower : (3 ^ h + 1) / 2 ≤ (liveFibres rows h).card) :
    meanOn (liveFibres rows h) (fun t => ((cofactorPhases rows d t.val).card - k : ℕ)) ≤
      3 / (3 : ℚ) ^ k := by
  unfold meanOn
  refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity))
    (live_cofactor_tail_mean_le rows hmod h d k hdepth hlower)
  intro t _
  exact_mod_cast cofactor_phase_excess_le_tail rows hmod d k t.val

theorem occupancy_excess_identity (N cap : ℕ) (hcap : 0 < cap) :
    (if cap ≤ N then (1 : ℚ) else 0) + ((N - cap : ℕ) : ℚ) =
      ((N - (cap - 1) : ℕ) : ℚ) := by
  split_ifs with h
  · exact_mod_cast (show 1 + (N - cap) = N - (cap - 1) by omega)
  · simpa using (show N - cap = N - (cap - 1) by omega)

/-- The three occupancy region constraints in the mixed separation argument,
for distinct physical moduli and a single exterior cofactor. -/
theorem lcm_cofactor_occupancy_region {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm : ∀ j, 1 < m j) (hinj : Function.Injective m) (d cap : ℕ) (hcap : 0 < cap) :
    let h := (Finset.univ.lcm m).factorization 3
    let rows := fun j => Row.ofCongruence (m j) (a j)
    let T := liveFibres rows h
    let N := fun t : Fin (3 ^ h) => (cofactorPhases rows d t.val).card
    let q := meanOn T (fun t => if cap ≤ N t then 1 else 0)
    let e := meanOn T (fun t => ((N t - cap : ℕ) : ℚ))
    let u := 3 / (3 : ℚ) ^ cap
    0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ e ∧ e ≤ u ∧ q + e ≤ 3 * u := by
  classical
  let h := (Finset.univ.lcm m).factorization 3
  let rows := fun j => Row.ofCongruence (m j) (a j)
  let T := liveFibres rows h
  let N := fun t : Fin (3 ^ h) => (cofactorPhases rows d t.val).card
  let q := meanOn T (fun t => if cap ≤ N t then 1 else 0)
  let e := meanOn T (fun t => ((N t - cap : ℕ) : ℚ))
  let u := 3 / (3 : ℚ) ^ cap
  change 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ e ∧ e ≤ u ∧ q + e ≤ 3 * u
  have hm0 (j : ι) : m j ≠ 0 := (Nat.zero_lt_of_lt (hm j)).ne'
  obtain ⟨_, hdepth, _⟩ := lcm_split_data m a hm0
  have hlow := lcm_liveFibres_card_lower m a hm hinj
  have hmod : Function.Injective fun j => 3 ^ (rows j).level * (rows j).cofactor := by
    have he (j : ι) : 3 ^ (rows j).level * (rows j).cofactor = m j :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    intro j l hjl
    exact hinj ((he j).symm.trans (hjl.trans (he l)))
  have htail (k : ℕ) : meanOn T (fun t => ((N t - k : ℕ) : ℚ)) ≤ 3 / (3 : ℚ) ^ k :=
    live_cofactor_excess_mean_le rows hmod h d k hdepth hlow
  have ht : 0 < (T.card : ℚ) := by
    exact_mod_cast (lcm_liveFibres_nonempty m a hm hinj).card_pos
  refine ⟨?_, ?_, ?_, htail cap, ?_⟩
  · unfold q meanOn
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) ht.le
  · unfold q meanOn
    apply (div_le_iff₀ ht).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _ ∈ T, (1 : ℚ) :=
        Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp
  · unfold e meanOn
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) ht.le
  · have hqe : q + e = meanOn T (fun t => ((N t - (cap - 1) : ℕ) : ℚ)) := by
      unfold q e meanOn
      rw [← add_div, ← Finset.sum_add_distrib]
      apply congrArg (fun x : ℚ => x / (T.card : ℚ))
      exact Finset.sum_congr rfl (fun t _ => occupancy_excess_identity (N t) cap hcap)
    rw [hqe]
    apply (htail (cap - 1)).trans_eq
    unfold u
    have hpow : (3 : ℚ) ^ cap = (3 : ℚ) ^ (cap - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hcap)]
    rw [hpow]
    field_simp

#print axioms cofactor_phase_excess_le_tail
#print axioms live_cofactor_tail_mean_le
#print axioms occupancy_excess_identity
#print axioms lcm_cofactor_occupancy_region

end CoverCRTProjection

