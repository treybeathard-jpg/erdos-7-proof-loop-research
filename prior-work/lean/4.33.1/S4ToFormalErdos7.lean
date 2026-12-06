import FormalConjectures.ErdosProblems.«7»
import S4ToErdos7Lift
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Nat.Prime.Basic

/-! The exact Formal Conjectures conclusion of AGY's conditional lift.

The ideal adapter uses the singleton-span argument from `E7Blueprint.Equiv`.
The three terminal moduli are made internally by successively adding one to
multiples of 210, the donor period and the earlier terminals.
-/

namespace S4ToFormalErdos7

open Pointwise

/-- A finite cover by up to four classes at each nontrivial divisor of a
positive period coprime to 210. Repeat classes to pad a palette to four. -/
def DonorExists : Prop :=
  ∃ (period : ℕ) (divisors : List ℕ) (a₁ a₂ a₃ a₄ : ℕ → ℤ),
    0 < period ∧ Nat.Coprime 210 period ∧ divisors.Nodup ∧
    (∀ d ∈ divisors, 1 < d ∧ d ∣ period) ∧
    ∀ x : ℤ, ∃ d ∈ divisors,
      x ≡ a₁ d [ZMOD d] ∨ x ≡ a₂ d [ZMOD d] ∨
      x ≡ a₃ d [ZMOD d] ∨ x ≡ a₄ d [ZMOD d]

private theorem span_nat_injective :
    Function.Injective (fun n : ℕ => (Ideal.span {(n : ℤ)} : Ideal ℤ)) := by
  intro m n h
  apply Nat.dvd_antisymm
  · exact Int.natCast_dvd_natCast.mp (Ideal.span_singleton_le_span_singleton.mp h.ge)
  · exact Int.natCast_dvd_natCast.mp (Ideal.span_singleton_le_span_singleton.mp h.le)

private theorem coverFromRows (rows : List (ℕ × ℤ))
    (valid : ∀ row ∈ rows, Odd row.1 ∧ 1 < row.1)
    (distinct : (rows.map Prod.fst).Nodup)
    (covers : ∀ x : ℤ, ∃ row ∈ rows, x ≡ row.2 [ZMOD row.1]) :
    type_of% Erdos7.erdos_7 := by
  let C : StrictCoveringSystem ℤ :=
    { ι := Fin rows.length
      residue := fun i => (rows.get i).2
      moduli := fun i => Ideal.span {((rows.get i).1 : ℤ)}
      unionCovers := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨row, hrow, hx⟩ := covers x
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hrow
        exact Set.mem_iUnion.mpr ⟨i, (rows.get i).2, Set.mem_singleton _,
          x - (rows.get i).2, Ideal.mem_span_singleton.mpr (Int.modEq_iff_dvd.mp hx.symm),
          by ring⟩
      ne_bot := by
        intro i h
        have hz := Ideal.span_singleton_eq_bot.mp h
        have hv := (valid _ (List.get_mem rows i)).2
        exact (Nat.ne_of_gt (by omega : 0 < (rows.get i).1)) (Int.natCast_eq_zero.mp hz)
      ne_top := by
        intro i h
        have hu := Ideal.span_singleton_eq_top.mp h
        have hd : (rows.get i).1 ∣ 1 := Int.natCast_dvd_natCast.mp (isUnit_iff_dvd_one.mp hu)
        exact (Nat.ne_of_gt (valid _ (List.get_mem rows i)).2) (Nat.dvd_one.mp hd)
      injective_moduli := by
        intro i j h
        have he : (rows.get i).1 = (rows.get j).1 := span_nat_injective h
        let i' : Fin (rows.map Prod.fst).length := i.cast (List.length_map _).symm
        let j' : Fin (rows.map Prod.fst).length := j.cast (List.length_map _).symm
        have hh : (rows.map Prod.fst).get i' = (rows.map Prod.fst).get j' := by
          simpa [i', j'] using he
        have heq := distinct.injective_get hh
        exact Fin.ext (congrArg (fun k : Fin (rows.map Prod.fst).length => k.val) heq) }
  refine ⟨C, fun i => ⟨?_, C.ne_top i⟩⟩
  change ¬ Ideal.span {((rows.get i).1 : ℤ)} ≤ Ideal.span {2}
  rw [Ideal.span_singleton_le_span_singleton]
  exact fun h => (valid _ (List.get_mem rows i)).1.not_two_dvd_nat
    (Int.natCast_dvd_natCast.mp h)

private theorem coprime_succ_of_dvd {a n : ℕ} (h : a ∣ n) : Nat.Coprime a (n + 1) := by
  exact (Nat.coprime_add_iff_right h).2 (Nat.coprime_one_right a)

/-- An S4 donor coprime to 210 implies the exact upstream Erdős 7 proposition. -/
theorem erdos_7_of_s4_donor (donor : DonorExists) : type_of% Erdos7.erdos_7 := by
  obtain ⟨period, divisors, a₁, a₂, a₃, a₄, hp, hc, hnodup, hd, hcov⟩ := donor
  let B := 210 * period
  let q₁ := B + 1
  let q₂ := B * q₁ + 1
  let q₃ := B * q₁ * q₂ + 1
  have hB : 0 < B := Nat.mul_pos (by decide) hp
  have hq₁ : 1 < q₁ := by dsimp [q₁]; omega
  have hq₂ : 1 < q₂ := by dsimp [q₂]; have := Nat.mul_pos hB (by omega : 0 < q₁); omega
  have hq₃ : 1 < q₃ := by
    dsimp [q₃]
    have := Nat.mul_pos (Nat.mul_pos hB (by omega : 0 < q₁)) (by omega : 0 < q₂)
    omega
  have h₁ (a : ℕ) (ha : a ∣ B) : Nat.Coprime a q₁ := coprime_succ_of_dvd ha
  have h₂ (a : ℕ) (ha : a ∣ B) : Nat.Coprime a q₂ :=
    coprime_succ_of_dvd (ha.trans (Nat.dvd_mul_right B q₁))
  have h₃ (a : ℕ) (ha : a ∣ B) : Nat.Coprime a q₃ :=
    coprime_succ_of_dvd (ha.trans ((Nat.dvd_mul_right B q₁).trans (Nat.dvd_mul_right _ q₂)))
  have hBdiv {a : ℕ} (ha : a ∣ 210) : a ∣ B := ha.trans (Nat.dvd_mul_right 210 period)
  have hBp : period ∣ B := Nat.dvd_mul_left period 210
  have h12 : Nat.Coprime q₁ q₂ := coprime_succ_of_dvd (Nat.dvd_mul_left q₁ B)
  have h13 : Nat.Coprime q₁ q₃ :=
    coprime_succ_of_dvd ((Nat.dvd_mul_left q₁ B).trans (Nat.dvd_mul_right _ q₂))
  have h23 : Nat.Coprime q₂ q₃ := coprime_succ_of_dvd (Nat.dvd_mul_left q₂ _)
  obtain ⟨rows, hvalid, hdistinct, hcover⟩ := S4ToErdos7Lift.s4_of_M0_lifts_to_erdos7
    period divisors hnodup (fun d h => (hd d h).2) (fun d h => (hd d h).1)
    (hc.coprime_dvd_left (by decide : 2 ∣ 210)).odd_of_left
    (hc.coprime_dvd_left (by decide : 3 ∣ 210))
    (hc.coprime_dvd_left (by decide : 5 ∣ 210))
    (hc.coprime_dvd_left (by decide : 7 ∣ 210))
    a₁ a₂ a₃ a₄ hcov q₁ q₂ q₃
    (h₁ 2 (hBdiv (by decide))).odd_of_left
    (h₂ 2 (hBdiv (by decide))).odd_of_left
    (h₃ 2 (hBdiv (by decide))).odd_of_left hq₁ hq₂ hq₃
    (h₁ 3 (hBdiv (by decide))) (h₁ 5 (hBdiv (by decide))) (h₁ 7 (hBdiv (by decide)))
    (h₂ 3 (hBdiv (by decide))) (h₂ 5 (hBdiv (by decide))) (h₂ 7 (hBdiv (by decide)))
    (h₃ 3 (hBdiv (by decide))) (h₃ 5 (hBdiv (by decide))) (h₃ 7 (hBdiv (by decide)))
    h12 h13 h23 (h₁ period hBp).symm (h₂ period hBp).symm (h₃ period hBp).symm
  exact coverFromRows rows hvalid hdistinct hcover

#print axioms erdos_7_of_s4_donor

end S4ToFormalErdos7
