module
public import Flights.FD121T3.CappedM1Proof
public import Flights.FD121T3.M3Proof
@[expose] public section
namespace SchroederCovering.Capped
open Finset M1

lemma capElig_one (h : ℕ → ℕ) (q : ℕ) (K : ℕ → ℕ) : CapElig h q K 1 := by
  refine ⟨one_ne_zero, odd_one, ?_, ?_⟩
  · intro p hp hd
    have := Nat.le_of_dvd one_pos hd
    have := hp.two_le
    omega
  · intro p _ _
    simp

lemma capElig_fact_zero (h : ℕ → ℕ) {q : ℕ} {K : ℕ → ℕ} {d : ℕ}
    (hd : CapElig h q K d) {p : ℕ} (hp : p ∉ capProcessed h q) : d.factorization p = 0 := by
  by_cases hprime : p.Prime
  swap
  · exact Nat.factorization_eq_zero_of_not_prime d hprime
  by_cases hpq : p < q
  swap
  · exact Nat.factorization_eq_zero_of_not_dvd (fun hpd => hpq (hd.2.2.1 p hprime hpd))
  by_cases hp3 : 3 ≤ p
  · have hh : h p = 0 := by
      by_contra hh
      exact hp (mem_filter.2 ⟨mem_range.2 hpq, hprime, hp3, by omega⟩)
    have := hd.2.2.2 p hprime hpq
    simp only [hh, Nat.min_zero] at this
    omega
  · have hp2 : p = 2 := by have := hprime.two_le; omega
    subst p
    exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd =>
      (Nat.not_even_iff_odd.2 hd.2.1) (even_iff_two_dvd.2 hdvd))

theorem cappedM3_cofactorCount (h : ℕ → ℕ) : CappedM3_CofactorCount h := by
  classical
  intro q K D hD
  have h1 : 1 ∉ D := fun hm => (hD 1 hm).1 rfl
  have hE : ∀ d ∈ insert 1 D, CapElig h q K d := by
    intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact capElig_one h q K
    · exact (hD d hd).2
  let E := insert 1 D
  let T := (p : capProcessed h q) → Fin (1 + min (K p) (h p))
  let enc : E → T := fun d p => ⟨d.val.factorization p.val, by
    have hh := (hE d.val d.property).2.2.2 p.val (mem_filter.1 p.property).2.1
      (mem_range.1 (mem_filter.1 p.property).1)
    omega⟩
  have hinj : Function.Injective enc := by
    intro d d' he
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hE d.val d.property).1 (hE d'.val d'.property).1
    intro p
    by_cases hp : p ∈ capProcessed h q
    · exact congrArg Fin.val (congrFun he ⟨p, hp⟩)
    · rw [capElig_fact_zero h (hE d.val d.property) hp,
        capElig_fact_zero h (hE d'.val d'.property) hp]
  have hb := Fintype.card_le_of_injective enc hinj
  have hT : Fintype.card T = capCount h q K := by
    simp only [T, Fintype.card_pi, Fintype.card_fin, capCount]
    exact Finset.prod_coe_sort _ (fun p => 1 + min (K p) (h p))
  rw [hT, Fintype.card_coe, card_insert_of_notMem h1] at hb
  exact hb

lemma capCount_mono (h : ℕ → ℕ) (q : ℕ) {K K' : ℕ → ℕ} (hK : ∀ p, K p ≤ K' p) :
    capCount h q K ≤ capCount h q K' := by
  apply Finset.prod_le_prod'
  intro p _
  exact Nat.add_le_add_left (min_le_min_right _ (hK p)) 1

lemma capCount_pos (h : ℕ → ℕ) (q : ℕ) (K : ℕ → ℕ) : 1 ≤ capCount h q K := by
  apply Finset.one_le_prod
  intro p _
  omega

lemma capHeightExpect_nonneg (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H q : ℕ)
    (f : (ℕ → ℕ) → ℝ) (hf : ∀ K, 0 ≤ f K) : 0 ≤ capHeightExpect h δ H q f := by
  unfold capHeightExpect
  refine sum_nonneg (fun K _ => mul_nonneg (prod_nonneg (fun p _ => ?_)) (hf _))
  have h3 := (mem_filter.1 p.2).2.2.1
  exact M3.truncHeightMass_nonneg (by linarith [capConst_ge_one h δ hδ p.1 h3]) (by omega) _ _

lemma capStageBound_nonneg (h : ℕ → ℕ) (δ : ℕ → ℝ) (hδ : ValidSchedule δ) (H q : ℕ)
    (hq : 3 ≤ q) (hh : 1 ≤ h q) : 0 ≤ capStageBound h δ H q := by
  unfold capStageBound
  have hd := capD_pos h hq hh
  have := hδ q
  exact div_nonneg (capHeightExpect_nonneg h δ hδ H q _ (fun K => le_max_left _ _))
    (mul_nonneg hd.le (by linarith))
end SchroederCovering.Capped
