import CRTLeafWeightedReduction
import CRTMixedSlotBudget
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace CRTExponentInventory

open CoverCRTProjection CRTMixedStageBridge PhysicalCRT

/-- Finite words of earlier-prime exponents, retaining the zero word until the
mixed-cofactor restriction is applied. -/
noncomputable def words {ι : Type*} [Fintype ι] [DecidableEq ι] (depths : ι → Finset ℕ) :
    Finset (ι → ℕ) :=
  Fintype.piFinset depths

theorem words_erase_zero_card {ι : Type*} [Fintype ι] [DecidableEq ι] (depths : ι → Finset ℕ)
    (hzero : ∀ r, 0 ∈ depths r) :
    ((words depths).erase (fun _ => 0)).card = (∏ r, (depths r).card) - 1 := by
  classical
  have hz : (fun _ => (0 : ℕ)) ∈ words depths := Fintype.mem_piFinset.mpr hzero
  rw [Finset.card_erase_of_mem hz, words, Fintype.card_piFinset]

def word {M : ℕ} (q : M.primeFactors) (d : ℕ) : EarlierPrime M q.val → ℕ :=
  fun r => d.factorization r.val.val

theorem earlier_word_ne_zero {M d : ℕ} (q : M.primeFactors)
    (hdM : d ∣ M) (hM : M ≠ 0) (hmixed : MixedCofactor d)
    (hmax : hasMaxPrime q d) : word q d ≠ fun _ => 0 := by
  intro hz
  obtain ⟨a, ha, b, hb, hab⟩ := hmixed
  have hex : ∃ r ∈ d.primeFactors, r ≠ q.val := by
    by_cases ha' : a = q.val
    · exact ⟨b, hb, fun hb' => hab (ha'.trans hb'.symm)⟩
    · exact ⟨a, ha, ha'⟩
  obtain ⟨r, hr, hrq⟩ := hex
  have hrM : r ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors] at hr ⊢
    exact ⟨hr.1, hr.2.1.trans hdM, hM⟩
  let s : EarlierPrime M q.val := ⟨⟨r, hrM⟩, lt_of_le_of_ne (hmax.2 r hr) hrq⟩
  have hs : r ∈ d.factorization.support := by
    simpa only [Nat.support_factorization] using hr
  exact (Finsupp.mem_support_iff.mp hs) (congrFun hz s)

theorem mixed_word_and_depth_identify {M d e : ℕ}
    (hM : M ≠ 0) (q : M.primeFactors)
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hdM : d ∣ M) (heM : e ∣ M)
    (hdmax : hasMaxPrime q d) (hemax : hasMaxPrime q e)
    (hword : word q d = word q e) (hdepth : d.factorization q.val = e.factorization q.val) :
    d = e := by
  have hf : d.factorization = e.factorization := by
    ext r
    by_cases hrM : r ∈ M.primeFactors
    · rcases lt_trichotomy r q.val with hr | hr | hr
      · exact congrFun hword ⟨⟨r, hrM⟩, hr⟩
      · simpa [hr] using hdepth
      · have beyond {n : ℕ} (hmax : hasMaxPrime q n) : n.factorization r = 0 := by
          by_contra hn
          have hmem : r ∈ n.primeFactors := by
            simpa only [← Nat.support_factorization] using Finsupp.mem_support_iff.mpr hn
          exact (not_le_of_gt hr) (hmax.2 r hmem)
        rw [beyond hdmax, beyond hemax]
    · have hl : M.factorization r = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hrM
      have hd := (Nat.factorization_le_iff_dvd hd0 hM).mpr hdM r
      have he := (Nat.factorization_le_iff_dvd he0 hM).mpr heM r
      omega
  exact (Nat.factorization_le_iff_dvd hd0 he0).mp hf.le |>.antisymm
    ((Nat.factorization_le_iff_dvd he0 hd0).mp hf.ge)

theorem mixedKeep_injOn_cofactor {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ) :
    ∀ p ∈ mixedKeep rows t, ∀ p' ∈ mixedKeep rows t, p.1 = p'.1 → p = p' := by
  classical
  intro p hp p' hp' he
  have h₁ : p ∈ pickOne (cofactorPhases rows p.1 t) := (Finset.mem_filter.mp hp).2.2
  have h₂ : p' ∈ pickOne (cofactorPhases rows p.1 t) := by
    rw [he]
    exact (Finset.mem_filter.mp hp').2.2
  have hne := Finset.Nonempty.mono (pickOne_subset _) ⟨p, h₁⟩
  exact Finset.card_le_one.mp ((pickOne_card _ hne).le) p h₁ p' h₂

/-- At any fixed earlier prefix, a surviving mixed cofactor can spend one slot
for each nonzero earlier exponent word and each positive current depth. -/
theorem mixed_prefix_slot_budget {ι : Type*} [Fintype ι] (rows : ι → Row) (t : ℕ)
    {M : ℕ} (hM : M ≠ 0) (q : M.primeFactors) (S : ℚ) (hS : 0 < S)
    (active : Finset Phase) (depths : EarlierPrime M q.val → Finset ℕ)
    (hzero : ∀ r, 0 ∈ depths r)
    (hactive : ∀ p ∈ active, p ∈ mixedKeep rows t ∧ p.1 ≠ 0 ∧ p.1 ∣ M ∧
      hasMaxPrime q p.1 ∧ ∀ r, p.1.factorization r.val.val ∈ depths r) :
    (∑ p ∈ active, 1 / (S * (q.val : ℚ) ^ p.1.factorization q.val)) ≤
      (((∏ r, (depths r).card) - 1 : ℕ) : ℚ) / (S * ((q.val : ℚ) - 1)) := by
  classical
  let key (p : Phase) := (word q p.1, p.1.factorization q.val)
  have hpr := Nat.prime_of_mem_primeFactors q.property
  have hbudget := CRTMixedSlotBudget.indexed_mixed_stage_budget active (words depths)
    (fun _ => 0) key hpr.one_lt (M.factorization q.val) S hS
  rw [← words_erase_zero_card depths hzero]
  apply hbudget
  · intro p hp p' hp' he
    obtain ⟨hk, hp0, hpM, hpq, _⟩ := hactive p hp
    obtain ⟨hk', hp'0, hp'M, hp'q, _⟩ := hactive p' hp'
    exact mixedKeep_injOn_cofactor rows t p hk p' hk'
      (mixed_word_and_depth_identify hM q hp0 hp'0 hpM hp'M hpq hp'q
        (congrArg Prod.fst he) (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨hk, hp0, hpM, hpq, hpd⟩ := hactive p hp
    have hmixed : MixedCofactor p.1 := (Finset.mem_filter.mp hk).2.1
    refine ⟨Finset.mem_erase.mpr ⟨earlier_word_ne_zero q hpM hM hmixed hpq,
      Fintype.mem_piFinset.mpr hpd⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have hmem : q.val ∈ p.1.factorization.support := by
        simpa only [Nat.support_factorization] using hpq.1
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    · exact (Nat.factorization_le_iff_dvd hp0 hM).mpr hpM q.val

#print axioms mixed_prefix_slot_budget

end CRTExponentInventory
