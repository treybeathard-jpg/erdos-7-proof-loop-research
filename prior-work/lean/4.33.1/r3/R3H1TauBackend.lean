import Flights.FD121T3.Solution
import R3H1PrimeBridge

namespace R3H1Bridge

private theorem no_double_three (F : Finset (ℕ × ℤ)) : ¬ DoubleCover 3 F := by
  classical
  rintro ⟨_, _, hcover, hmods, hcnt, _, hunique⟩
  let e := Fintype.equivFin (↥F)
  let G : SchroederCovering.CongruenceFamily :=
    ⟨Fintype.card (↥F), fun i => (e.symm i).val.2, fun i => (e.symm i).val.1⟩
  have hgt : G.ModuliGtOne := fun i => (hmods _ (e.symm i).property).1
  have hodd : G.OddModuli := fun i => (hmods _ (e.symm i).property).2.1
  have hsq : G.SquarefreeModuli := fun i => (hmods _ (e.symm i).property).2.2
  have hun : G.DistinctExceptThree := by
    intro i j hij hn
    apply e.symm.injective
    exact Subtype.ext (hunique _ (e.symm i).property _ (e.symm j).property hij hn)
  have htwo : G.AtMostTwoThrees := by
    obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.mp hcnt
    have ha : a ∈ F.filter (fun c => c.1 = 3) := by rw [heq]; simp
    have hb : b ∈ F.filter (fun c => c.1 = 3) := by rw [heq]; simp
    have haF := (Finset.mem_filter.mp ha).1
    have hbF := (Finset.mem_filter.mp hb).1
    let i := e ⟨a, haF⟩
    let j := e ⟨b, hbF⟩
    have subset : (Finset.univ.filter (fun k => G.m k = 3)) ⊆ {i, j} := by
      intro k hk
      have hk3 := (Finset.mem_filter.mp hk).2
      have hmem : (e.symm k).val ∈ F.filter (fun c => c.1 = 3) :=
        Finset.mem_filter.mpr ⟨(e.symm k).property, hk3⟩
      rw [heq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with hm | hm
      · exact Or.inl (e.symm.injective (by simpa [i] using (Subtype.ext hm :
          e.symm k = ⟨a, haF⟩)))
      · exact Or.inr (e.symm.injective (by simpa [j] using (Subtype.ext hm :
          e.symm k = ⟨b, hbF⟩)))
    exact (Finset.card_le_card subset).trans Finset.card_le_two
  refine SchroederCovering.tau3_holds G hgt hodd hsq hun htwo ?_
  intro x
  obtain ⟨c, hc, hdvd⟩ := hcover x
  refine ⟨e ⟨c, hc⟩, ?_⟩
  simpa [G] using (Int.modEq_iff_dvd.mpr hdvd).symm

theorem no_double_prime : ¬ ∃ p F, DoubleCover p F := by
  rintro ⟨p, F, h⟩
  obtain ⟨G, hG⟩ := double_three_of_double_prime h
  exact no_double_three G hG

#print axioms no_double_prime

end R3H1Bridge
