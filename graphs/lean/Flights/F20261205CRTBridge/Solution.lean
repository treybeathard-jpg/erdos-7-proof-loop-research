import Flights.F20261205CRTBridge.Target

namespace E7

open Finset BigOperators

-- ============================================================================
-- Part 0: Shared Utilities (`FinProb`, `cappedVal`, `headPart`, `extPart`, CRT)
-- ============================================================================

private lemma finprob_prob_nonneg {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : 0 ≤ μ.prob P := by
  unfold FinProb.prob
  exact Finset.sum_nonneg (fun x _ => μ.nonneg x)

private lemma finprob_prob_le_one {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] : μ.prob P ≤ 1 := by
  unfold FinProb.prob
  calc ∑ x ∈ Finset.univ.filter P, μ.pmf x
      ≤ ∑ x : α, μ.pmf x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => μ.nonneg x)
    _ = 1 := μ.sum_eq_one

private lemma finprob_prob_compl {α : Type*} [Fintype α] (μ : FinProb α)
    (P : α → Prop) [DecidablePred P] :
    μ.prob (fun x => ¬ P x) = 1 - μ.prob P := by
  unfold FinProb.prob
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ P μ.pmf
  rw [μ.sum_eq_one] at h
  linarith

private lemma finprob_prob_mono {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q x) : μ.prob P ≤ μ.prob Q := by
  unfold FinProb.prob
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => μ.nonneg x)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hPQ x hx

private lemma finprob_prob_or_le {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  unfold FinProb.prob
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro x _
  have hx := μ.nonneg x
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ, hx]

private lemma finprob_prob_or_eq {α : Type*} [Fintype α] (μ : FinProb α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    μ.prob (fun x => P x ∨ Q x) = μ.prob P + μ.prob Q - μ.prob (fun x => P x ∧ Q x) := by
  unfold FinProb.prob
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [hP, hQ]

private lemma finprob_prob_exists_le_sum {α ι : Type*} [Fintype α] (μ : FinProb α)
    (s : Finset ι) (P : ι → α → Prop) [∀ j, DecidablePred (P j)]
    [DecidablePred (fun x => ∃ j ∈ s, P j x)] :
    μ.prob (fun x => ∃ j ∈ s, P j x) ≤ ∑ j ∈ s, μ.prob (P j) := by
  unfold FinProb.prob
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro x _
  split_ifs with hex
  · rcases hex with ⟨j₀, hj₀, hPj₀⟩
    have hle : (if P j₀ x then μ.pmf x else 0) ≤ ∑ j ∈ s, (if P j x then μ.pmf x else 0) :=
      Finset.single_le_sum (f := fun j => if P j x then μ.pmf x else 0)
        (fun j _ => by split_ifs <;> [exact μ.nonneg x; exact le_refl 0]) hj₀
    simpa [hPj₀] using hle
  · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact μ.nonneg x; exact le_refl 0])

private lemma finProbPi_prob_forall {n : ℕ} {α : Fin n → Type} [∀ i, Fintype (α i)]
    (μ : ∀ i : Fin n, FinProb (α i))
    (P : ∀ i : Fin n, α i → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun x : ∀ i, α i => ∀ i : Fin n, P i (x i))] :
    (finProbPi μ).prob (fun x => ∀ i : Fin n, P i (x i))
      = ∏ i : Fin n, (μ i).prob (P i) := by
  unfold FinProb.prob finProbPi
  dsimp only
  simp_rw [Finset.sum_filter]
  rw [Fintype.prod_sum (fun i y => if P i y then (μ i).pmf y else 0)]
  refine Finset.sum_congr rfl ?_
  intro x _
  split_ifs with hall
  · symm
    refine Finset.prod_congr rfl ?_
    intro i _
    split_ifs with hi
    · rfl
    · exact absurd (hall i) hi
  · symm
    have hex : ∃ i : Fin n, ¬ P i (x i) := by
      by_contra h
      exact hall (fun i => by by_contra hi; exact h ⟨i, hi⟩)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

private lemma finProbPi3_prob {α : Fin 3 → Type} [∀ i, Fintype (α i)]
    (μ : ∀ i : Fin 3, FinProb (α i))
    (P0 : α 0 → Prop) [DecidablePred P0]
    (P1 : α 1 → Prop) [DecidablePred P1]
    (P2 : α 2 → Prop) [DecidablePred P2] :
    (finProbPi μ).prob (fun x => P0 (x 0) ∧ P1 (x 1) ∧ P2 (x 2))
      = (μ 0).prob P0 * (μ 1).prob P1 * (μ 2).prob P2 := by
  let g : ∀ i : Fin 3, α i → ℚ
    | ⟨0, _⟩ => fun y => if P0 y then (μ 0).pmf y else 0
    | ⟨1, _⟩ => fun y => if P1 y then (μ 1).pmf y else 0
    | ⟨2, _⟩ => fun y => if P2 y then (μ 2).pmf y else 0
  unfold FinProb.prob finProbPi
  dsimp only
  simp_rw [Finset.sum_filter]
  have hprod_sum : (∑ y : α 0, if P0 y then (μ 0).pmf y else 0)
      * (∑ y : α 1, if P1 y then (μ 1).pmf y else 0)
      * (∑ y : α 2, if P2 y then (μ 2).pmf y else 0)
      = ∑ x : (∀ i : Fin 3, α i), ∏ i : Fin 3, g i (x i) := by
    rw [← Fintype.prod_sum g, Fin.prod_univ_three]
  rw [hprod_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  dsimp only [g]
  by_cases h0 : P0 (x 0) <;> by_cases h1 : P1 (x 1) <;> by_cases h2 : P2 (x 2) <;>
    simp [h0, h1, h2]

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

private lemma pairwise_unique_modulus {S : List Row}
    (hpair : S.Pairwise (fun a b => a.2 ≠ b.2))
    {a b : Row} (ha : a ∈ S) (hb : b ∈ S) (heq : a.2 = b.2) : a = b := by
  induction S with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpair
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (hpair.1 b hb heq)
    · exact False.elim (hpair.1 a ha heq.symm)
    · exact ih hpair.2 ha hb

private lemma cappedVal_le (p h d : ℕ) : cappedVal p h d ≤ h := by
  unfold cappedVal
  have hm := Finset.max'_mem ((Finset.range (h + 1)).filter (fun e => p ^ e ∣ d))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ h), by simp⟩⟩
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  omega

private lemma pow_cappedVal_dvd (p h d : ℕ) : p ^ cappedVal p h d ∣ d := by
  have hm := Finset.max'_mem ((Finset.range (h + 1)).filter (fun e => p ^ e ∣ d))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ h), by simp⟩⟩
  exact (Finset.mem_filter.mp hm).2

private lemma le_cappedVal_of_dvd {p h d e : ℕ} (he : e ≤ h) (hdvd : p ^ e ∣ d) :
    e ≤ cappedVal p h d := by
  unfold cappedVal
  exact Finset.le_max' _ e (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd⟩)

private lemma validHeadPrimes_coprime {n : ℕ} {P : Fin n → ℕ} (hP : ValidHeadPrimes P)
    {i j : Fin n} (hij : i ≠ j) (a b : ℕ) : Nat.Coprime ((P i) ^ a) ((P j) ^ b) :=
  ((Nat.coprime_primes (hP.1 i).1 (hP.1 j).1).mpr (fun h => hij (hP.2 h))).pow a b

private lemma prod_pow_dvd_of_forall_dvd {n : ℕ} {P : Fin n → ℕ} (hP : ValidHeadPrimes P)
    (e : Fin n → ℕ) {m : ℕ} (h : ∀ i, (P i) ^ (e i) ∣ m) :
    (∏ i : Fin n, (P i) ^ (e i)) ∣ m := by
  have hgen : ∀ s : Finset (Fin n), (∏ i ∈ s, (P i) ^ (e i)) ∣ m := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime ((P a) ^ (e a)) (∏ i ∈ s, (P i) ^ (e i)) := by
        refine Nat.Coprime.prod_right ?_
        intro j hj
        have hne : a ≠ j := fun hEq => ha (hEq ▸ hj)
        exact validHeadPrimes_coprime hP hne (e a) (e j)
      exact hcop.mul_dvd_of_dvd_of_dvd (h a) ih
  exact hgen Finset.univ

private lemma coprime_prod_pow {n : ℕ} {P : Fin n → ℕ} (e : Fin n → ℕ) {m : ℕ}
    (hm : ∀ i : Fin n, Nat.Coprime (P i) m) :
    Nat.Coprime (∏ i : Fin n, (P i) ^ (e i)) m :=
  Nat.Coprime.prod_left (fun i _ => (hm i).pow_left (e i))

private lemma headPart_dvd {n : ℕ} {P : Fin n → ℕ} (hP : ValidHeadPrimes P)
    (H : Fin n → ℕ) (d : ℕ) : headPart P H d ∣ d :=
  prod_pow_dvd_of_forall_dvd hP _ (fun i => pow_cappedVal_dvd (P i) (H i) d)

private lemma headPart_pos {n : ℕ} {P : Fin n → ℕ} (hP : ValidHeadPrimes P)
    (H : Fin n → ℕ) (d : ℕ) : 0 < headPart P H d :=
  Finset.prod_pos (fun i _ => pow_pos (hP.1 i).1.pos _)

private lemma mul_extPart_eq {n : ℕ} {P : Fin n → ℕ} (hP : ValidHeadPrimes P)
    (H : Fin n → ℕ) (d : ℕ) : headPart P H d * extPart P H d = d :=
  Nat.mul_div_cancel' (headPart_dvd hP H d)

private lemma cappedVal_eq_factorization {p h d : ℕ} (hp : p.Prime) (hd : d ≠ 0)
    (hle : d.factorization p ≤ h) : cappedVal p h d = d.factorization p := by
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hd).mp (pow_cappedVal_dvd p h d)
  · exact le_cappedVal_of_dvd hle (Nat.ordProj_dvd d p)

private lemma factorization_le_of_dvd_head_mul {n : ℕ} {P H : Fin n → ℕ}
    (hP : ValidHeadPrimes P) {L d : ℕ} (hLcop : ∀ i, Nat.Coprime (P i) L)
    (_hd0 : d ≠ 0) (hdvd : d ∣ (∏ i : Fin n, (P i) ^ (H i)) * L) (i : Fin n) :
    d.factorization (P i) ≤ H i := by
  by_contra hgt
  have hsucc : H i + 1 ≤ d.factorization (P i) := by omega
  have hpow_d : (P i) ^ (H i + 1) ∣ d :=
    (Nat.pow_dvd_pow (P i) hsucc).trans (Nat.ordProj_dvd d (P i))
  have hpow_QL : (P i) ^ (H i + 1) ∣ (∏ j : Fin n, (P j) ^ (H j)) * L :=
    hpow_d.trans hdvd
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (P j) ^ (H j)) (Finset.mem_univ i),
      mul_assoc, pow_succ] at hpow_QL
  have hpi_dvd : P i ∣ (∏ j ∈ Finset.univ.erase i, (P j) ^ (H j)) * L :=
    (Nat.mul_dvd_mul_iff_left (pow_pos (hP.1 i).1.pos (H i))).mp hpow_QL
  have hcop_rest : Nat.Coprime (P i) ((∏ j ∈ Finset.univ.erase i, (P j) ^ (H j)) * L) := by
    refine Nat.Coprime.mul_right ?_ (hLcop i)
    refine Nat.Coprime.prod_right ?_
    intro j hj
    have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    have h1 := validHeadPrimes_coprime hP hne 1 (H j)
    simpa using h1
  have hdvd1 : P i ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl (P i)) hpi_dvd
    rw [hcop_rest.gcd_eq_one] at this
    exact this
  exact (hP.1 i).1.not_dvd_one hdvd1

private lemma extPart_spec {n : ℕ} {P H : Fin n → ℕ}
    (hP : ValidHeadPrimes P) {L d : ℕ} (hLcop : ∀ i, Nat.Coprime (P i) L)
    (hd0 : d ≠ 0) (hdvd : d ∣ (∏ i : Fin n, (P i) ^ (H i)) * L) :
    d = headPart P H d * extPart P H d
    ∧ extPart P H d ∣ L
    ∧ (∀ i : Fin n, Nat.Coprime (P i) (extPart P H d))
    ∧ (d ∣ ∏ i : Fin n, (P i) ^ (H i) ↔ extPart P H d = 1) := by
  have hmul : headPart P H d * extPart P H d = d := mul_extPart_eq hP H d
  have hval : ∀ i, cappedVal (P i) (H i) d = d.factorization (P i) := fun i =>
    cappedVal_eq_factorization (hP.1 i).1 hd0 (factorization_le_of_dvd_head_mul hP hLcop hd0 hdvd i)
  have hcop_ext : ∀ i : Fin n, Nat.Coprime (P i) (extPart P H d) := by
    intro i
    refine (hP.1 i).1.coprime_iff_not_dvd.mpr ?_
    intro hpi
    have hpow_mul : (P i) ^ (cappedVal (P i) (H i) d + 1) ∣ headPart P H d * extPart P H d := by
      rw [pow_succ]
      refine mul_dvd_mul ?_ hpi
      unfold headPart
      exact Finset.dvd_prod_of_mem (fun j => (P j) ^ (cappedVal (P j) (H j) d)) (Finset.mem_univ i)
    rw [hmul] at hpow_mul
    have hle := ((hP.1 i).1.pow_dvd_iff_le_factorization hd0).mp hpow_mul
    rw [hval i] at hle
    omega
  have hext_dvd_L : extPart P H d ∣ L := by
    have hext_d : extPart P H d ∣ d := ⟨headPart P H d, by rw [mul_comm, hmul]⟩
    have hdvd_QL : extPart P H d ∣ (∏ i : Fin n, (P i) ^ (H i)) * L := hext_d.trans hdvd
    have hcop_prod : Nat.Coprime (extPart P H d) (∏ i : Fin n, (P i) ^ (H i)) :=
      (coprime_prod_pow H hcop_ext).symm
    exact hcop_prod.dvd_of_dvd_mul_left hdvd_QL
  have hsupp_iff : d ∣ ∏ i : Fin n, (P i) ^ (H i) ↔ extPart P H d = 1 := by
    constructor
    · intro hd_head
      have hext_d : extPart P H d ∣ d := ⟨headPart P H d, by rw [mul_comm, hmul]⟩
      have hext_head : extPart P H d ∣ ∏ i : Fin n, (P i) ^ (H i) := hext_d.trans hd_head
      have hcop_prod : Nat.Coprime (extPart P H d) (∏ i : Fin n, (P i) ^ (H i)) :=
        (coprime_prod_pow H hcop_ext).symm
      have hdvd1 : extPart P H d ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl (extPart P H d)) hext_head
        rw [hcop_prod.gcd_eq_one] at this
        exact this
      exact Nat.dvd_one.mp hdvd1
    · intro heq1
      rw [← hmul, heq1, mul_one]
      unfold headPart
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => Nat.pow_dvd_pow (P i) (cappedVal_le _ _ _))
  exact ⟨hmul.symm, hext_dvd_L, hcop_ext, hsupp_iff⟩

-- ============================================================================
-- Part 1: CRT Period Factorization (`CRTPeriodFactorizationProp`)
-- ============================================================================

private theorem crt_period_factorization_proof : CRTPeriodFactorizationProp := by
  intro n P S hP hS
  let Q : ℕ := S.foldr (fun c acc => Nat.lcm c.2 acc) 1
  have hQ_spec : 0 < Q ∧ ∀ c ∈ S, c.2 ∣ Q := by
    have hgen : ∀ (L0 : List Row), (∀ c ∈ L0, 0 < c.2) →
        0 < L0.foldr (fun c acc => Nat.lcm c.2 acc) 1 ∧
        ∀ c ∈ L0, c.2 ∣ L0.foldr (fun c acc => Nat.lcm c.2 acc) 1 := by
      intro L0 hpos
      induction L0 with
      | nil => simp
      | cons a xs ih =>
        have ha : 0 < a.2 := hpos a (by simp)
        have hxs := ih (fun c hc => hpos c (by simp [hc]))
        refine ⟨Nat.lcm_pos ha hxs.1, ?_⟩
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact Nat.dvd_lcm_left _ _
        · exact (hxs.2 c hc).trans (Nat.dvd_lcm_right _ _)
    exact hgen S (fun c hc => by have := (hS.1 c hc).1; omega)
  have hQ_pos : 0 < Q := hQ_spec.1
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  let H : Fin n → ℕ := fun i => Q.factorization (P i)
  let M_H : ℕ := ∏ i : Fin n, (P i) ^ (H i)
  have hMH_dvd : M_H ∣ Q := prod_pow_dvd_of_forall_dvd hP H (fun i => Nat.ordProj_dvd Q (P i))
  have hMH_pos : 0 < M_H := Finset.prod_pos (fun i _ => pow_pos (hP.1 i).1.pos _)
  let L : ℕ := Q / M_H
  have hMHL : M_H * L = Q := Nat.mul_div_cancel' hMH_dvd
  have hL_pos : 0 < L := by
    by_contra hle
    have h0 : L = 0 := Nat.eq_zero_of_not_pos hle
    rw [h0, mul_zero] at hMHL
    omega
  have hL_cop : ∀ i : Fin n, Nat.Coprime (P i) L := by
    intro i
    refine (hP.1 i).1.coprime_iff_not_dvd.mpr ?_
    intro hpi
    have hpow : (P i) ^ (H i + 1) ∣ Q := by
      rw [← hMHL, pow_succ]
      refine mul_dvd_mul ?_ hpi
      exact Finset.dvd_prod_of_mem (fun j => (P j) ^ (H j)) (Finset.mem_univ i)
    have hle := ((hP.1 i).1.pow_dvd_iff_le_factorization hQ_ne).mp hpow
    dsimp only [H] at hle
    omega
  refine ⟨H, L, hL_pos, hL_cop, ?_, ?_⟩
  · intro c hc
    rw [hMHL]
    exact hQ_spec.2 c hc
  · intro c hc
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hc).1; omega
    have hcdvd : c.2 ∣ (∏ i : Fin n, (P i) ^ (H i)) * L := by
      rw [hMHL]
      exact hQ_spec.2 c hc
    exact extPart_spec hP hL_cop hc0 hcdvd

-- ============================================================================
-- Part 2: Per-Prime Survivor Lower Bounds & Cylinder Caps (`PrimeSurvivorCapProp`)
-- ============================================================================

private lemma geom_sum_identity (p h : ℕ) (hp : 1 ≤ p) :
    1 + (p - 1) * (∑ j ∈ Finset.range h, p ^ j) = p ^ h := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc, ih]
    have hstep : p ^ k + (p - 1) * p ^ k = p * p ^ k := by
      have : 1 + (p - 1) = p := by omega
      calc p ^ k + (p - 1) * p ^ k = (1 + (p - 1)) * p ^ k := by ring
        _ = p * p ^ k := by rw [this]
    rw [hstep, pow_succ, mul_comm]

private lemma sum_Icc_pow_eq_range (p h k : ℕ) (hk : 1 ≤ k) (hkh : k ≤ h) :
    ∑ e ∈ Finset.Icc k h, p ^ (h - e) = ∑ j ∈ Finset.range (h - k + 1), p ^ j := by
  refine Finset.sum_bij (fun e _ => h - e) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_Icc] at he
    rw [Finset.mem_range]
    omega
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_Icc] at he₁ he₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨h - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro e _
    rfl

private lemma card_inClass_div_le {M d : ℕ} (hd : 0 < d) (hdvd : d ∣ M) (a : ℤ) :
    (Finset.univ.filter (fun t : Fin M => InClass (a, d) (t.val : ℤ))).card ≤ M / d := by
  let S := Finset.univ.filter (fun t : Fin M => InClass (a, d) (t.val : ℤ))
  have hM : (M / d) * d = M := Nat.div_mul_cancel hdvd
  have hdiv_lt : ∀ t : Fin M, t.val / d < M / d := by
    intro t
    exact (Nat.div_lt_iff_lt_mul hd).mpr (by rw [hM]; exact t.isLt)
  let f : Fin M → Fin (M / d) := fun t => ⟨t.val / d, hdiv_lt t⟩
  have hinj : Set.InjOn f S := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    have h1 : (d : ℤ) ∣ ((t₁.val : ℤ) - a) := (Finset.mem_filter.mp ht₁).2
    have h2 : (d : ℤ) ∣ ((t₂.val : ℤ) - a) := (Finset.mem_filter.mp ht₂).2
    have hdiff : (d : ℤ) ∣ ((t₁.val : ℤ) - (t₂.val : ℤ)) := by
      have : (t₁.val : ℤ) - (t₂.val : ℤ) = ((t₁.val : ℤ) - a) - ((t₂.val : ℤ) - a) := by ring
      rw [this]
      exact dvd_sub h1 h2
    have hmod_int : (t₁.val : ℤ) % (d : ℤ) = (t₂.val : ℤ) % (d : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff)
    have hmod : t₁.val % d = t₂.val % d := by
      have hm1 : ((t₁.val % d : ℕ) : ℤ) = (t₁.val : ℤ) % (d : ℤ) := by simp [Int.natCast_emod]
      have hm2 : ((t₂.val % d : ℕ) : ℤ) = (t₂.val : ℤ) % (d : ℤ) := by simp [Int.natCast_emod]
      exact Int.ofNat.inj (hm1.trans (hmod_int.trans hm2.symm))
    have hdiv : t₁.val / d = t₂.val / d := congrArg Fin.val hfeq
    apply Fin.ext
    rw [← Nat.div_add_mod t₁.val d, ← Nat.div_add_mod t₂.val d, hdiv, hmod]
  have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fin] using hcard

private lemma card_inClass_pow_le (p h e : ℕ) (hp : 0 < p) (he : e ≤ h) (a : ℤ) :
    (Finset.univ.filter (fun t : Fin (p ^ h) => InClass (a, p ^ e) (t.val : ℤ))).card ≤ p ^ (h - e) := by
  have hd : 0 < p ^ e := pow_pos hp e
  have hdvd : p ^ e ∣ p ^ h := Nat.pow_dvd_pow p he
  have hdiv : p ^ h / p ^ e = p ^ (h - e) := by
    have hmul : p ^ (h - e) * p ^ e = p ^ h := by rw [← pow_add, Nat.sub_add_cancel he]
    rw [← hmul, Nat.mul_div_cancel _ hd]
  simpa [hdiv] using card_inClass_div_le hd hdvd a

private lemma primeSurvProb_inClass_raw {p h e : ℕ} {S : List Row}
    (hp : 0 < p) (he : e ≤ h) (hne : 0 < (primeSurvivors p h S).card) (a : ℤ) :
    (primeSurvProb hne).prob (fun t => InClass (a, p ^ e) (t.val.val : ℤ))
      ≤ (p ^ (h - e) : ℚ) / ((primeSurvivors p h S).card : ℚ) := by
  unfold FinProb.prob primeSurvProb uniformFinProb
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_coe]
  have hcard_le :
      (Finset.univ.filter (fun t : PrimeSurv p h S => InClass (a, p ^ e) (t.val.val : ℤ))).card
        ≤ p ^ (h - e) := by
    let f : PrimeSurv p h S → Fin (p ^ h) := Subtype.val
    have hinj : Set.InjOn f
        (Finset.univ.filter (fun t : PrimeSurv p h S => InClass (a, p ^ e) (t.val.val : ℤ))) :=
      fun _ _ _ _ h => Subtype.ext h
    have hmaps : ∀ t ∈ Finset.univ.filter (fun t : PrimeSurv p h S =>
          InClass (a, p ^ e) (t.val.val : ℤ)),
        f t ∈ Finset.univ.filter (fun t : Fin (p ^ h) => InClass (a, p ^ e) (t.val : ℤ)) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (card_inClass_pow_le p h e hp he a)
  have hcard_q :
      ((Finset.univ.filter (fun t : PrimeSurv p h S => InClass (a, p ^ e) (t.val.val : ℤ))).card : ℚ)
        ≤ (p ^ (h - e) : ℚ) := by exact_mod_cast hcard_le
  have hpos : (0 : ℚ) < ((primeSurvivors p h S).card : ℚ) := Nat.cast_pos.mpr hne
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right hcard_q (le_of_lt hpos)

private lemma primeSurvivors_card_bound (p h : ℕ) (S : List Row)
    (hS : DistinctOddModuliGtOne S) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p - 2) * p ^ h + 1 ≤ (p - 1) * (primeSurvivors p h S).card := by
  classical
  let killed : ℕ → Finset (Fin (p ^ h)) := fun e =>
    Finset.univ.filter (fun t => ∃ c ∈ S, c.2 = p ^ e ∧ InClass c (t.val : ℤ))
  have hkilled_card : ∀ e ∈ Finset.Icc 1 h, (killed e).card ≤ p ^ (h - e) := by
    intro e he
    have heh : e ≤ h := (Finset.mem_Icc.mp he).2
    by_cases hex : ∃ c ∈ S, c.2 = p ^ e
    · rcases hex with ⟨c₀, hc₀, hmod₀⟩
      have hsub : killed e ⊆ Finset.univ.filter (fun t : Fin (p ^ h) =>
          InClass (c₀.1, p ^ e) (t.val : ℤ)) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨c, hc, hmod, hinc⟩
        have hceq : c = c₀ := pairwise_unique_modulus hS.2 hc hc₀ (hmod.trans hmod₀.symm)
        subst hceq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold InClass at hinc ⊢
        simpa [hmod] using hinc
      exact (Finset.card_le_card hsub).trans (card_inClass_pow_le p h e hp.pos heh c₀.1)
    · have hemp : killed e = ∅ := by
        ext t
        simp only [killed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro ⟨c, hc, hmod, _⟩
        exact hex ⟨c, hc, hmod⟩
      simp [hemp]
  have hcompl_sub :
      (Finset.univ \ primeSurvivors p h S) ⊆ (Finset.Icc 1 h).biUnion killed := by
    intro t ht
    have hnot : t ∉ primeSurvivors p h S := (Finset.mem_sdiff.mp ht).2
    simp only [primeSurvivors, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_not] at hnot
    rcases hnot with ⟨c, hc, ⟨hpure, hinc⟩⟩
    rcases hpure with ⟨e, he, hmod⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hmod, hinc⟩⟩
  have hcompl_le : (Finset.univ \ primeSurvivors p h S).card ≤ ∑ j ∈ Finset.range h, p ^ j := by
    calc (Finset.univ \ primeSurvivors p h S).card
        ≤ ((Finset.Icc 1 h).biUnion killed).card := Finset.card_le_card hcompl_sub
      _ ≤ ∑ e ∈ Finset.Icc 1 h, (killed e).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) := Finset.sum_le_sum hkilled_card
      _ = ∑ j ∈ Finset.range h, p ^ j := by
          cases h with
          | zero => simp
          | succ k =>
            simpa using sum_Icc_pow_eq_range p (k + 1) 1 (le_refl 1) (by omega)
  have hsdiff :
      (Finset.univ \ primeSurvivors p h S).card + (primeSurvivors p h S).card = p ^ h := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have hgeom := geom_sum_identity p h (by omega)
  have hmul : (p - 1) * (Finset.univ \ primeSurvivors p h S).card + 1 ≤ p ^ h := by
    have h1 := Nat.mul_le_mul_left (p - 1) hcompl_le
    omega
  have hpm : (p - 2) * p ^ h + p ^ h = (p - 1) * p ^ h := by
    have : (p - 2) + 1 = p - 1 := by omega
    calc (p - 2) * p ^ h + p ^ h = ((p - 2) + 1) * p ^ h := by ring
      _ = (p - 1) * p ^ h := by rw [this]
  have hsdiff_mul :
      (p - 1) * (Finset.univ \ primeSurvivors p h S).card + (p - 1) * (primeSurvivors p h S).card
      = (p - 1) * p ^ h := by
    rw [← Nat.mul_add, hsdiff]
  omega

private lemma primeSurvivors_card_bound_no3 (h : ℕ) (S : List Row)
    (hS : DistinctOddModuliGtOne S) (hno3 : ∀ c ∈ S, c.2 ≠ 3) (hh : 1 ≤ h) :
    5 * 3 ^ (h - 1) + 1 ≤ 2 * (primeSurvivors 3 h S).card := by
  classical
  let killed : ℕ → Finset (Fin (3 ^ h)) := fun e =>
    Finset.univ.filter (fun t => ∃ c ∈ S, c.2 = 3 ^ e ∧ InClass c (t.val : ℤ))
  have hkilled_card : ∀ e ∈ Finset.Icc 2 h, (killed e).card ≤ 3 ^ (h - e) := by
    intro e he
    have heh : e ≤ h := (Finset.mem_Icc.mp he).2
    by_cases hex : ∃ c ∈ S, c.2 = 3 ^ e
    · rcases hex with ⟨c₀, hc₀, hmod₀⟩
      have hsub : killed e ⊆ Finset.univ.filter (fun t : Fin (3 ^ h) =>
          InClass (c₀.1, 3 ^ e) (t.val : ℤ)) := by
        intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨c, hc, hmod, hinc⟩
        have hceq : c = c₀ := pairwise_unique_modulus hS.2 hc hc₀ (hmod.trans hmod₀.symm)
        subst hceq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold InClass at hinc ⊢
        simpa [hmod] using hinc
      exact (Finset.card_le_card hsub).trans (card_inClass_pow_le 3 h e (by decide) heh c₀.1)
    · have hemp : killed e = ∅ := by
        ext t
        simp only [killed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro ⟨c, hc, hmod, _⟩
        exact hex ⟨c, hc, hmod⟩
      simp [hemp]
  have hcompl_sub :
      (Finset.univ \ primeSurvivors 3 h S) ⊆ (Finset.Icc 2 h).biUnion killed := by
    intro t ht
    have hnot : t ∉ primeSurvivors 3 h S := (Finset.mem_sdiff.mp ht).2
    simp only [primeSurvivors, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_not] at hnot
    rcases hnot with ⟨c, hc, ⟨hpure, hinc⟩⟩
    rcases hpure with ⟨e, he, hmod⟩
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have heh : e ≤ h := (Finset.mem_Icc.mp he).2
    have hne1 : e ≠ 1 := by
      intro h1
      subst h1
      exact hno3 c hc (by simpa using hmod)
    have he2 : e ∈ Finset.Icc 2 h := Finset.mem_Icc.mpr ⟨by omega, heh⟩
    exact Finset.mem_biUnion.mpr ⟨e, he2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hmod, hinc⟩⟩
  have hcompl_le :
      (Finset.univ \ primeSurvivors 3 h S).card ≤ ∑ j ∈ Finset.range (h - 1), 3 ^ j := by
    calc (Finset.univ \ primeSurvivors 3 h S).card
        ≤ ((Finset.Icc 2 h).biUnion killed).card := Finset.card_le_card hcompl_sub
      _ ≤ ∑ e ∈ Finset.Icc 2 h, (killed e).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ Finset.Icc 2 h, 3 ^ (h - e) := Finset.sum_le_sum hkilled_card
      _ = ∑ j ∈ Finset.range (h - 1), 3 ^ j := by
          by_cases h2 : 2 ≤ h
          · have hsub : h - 2 + 1 = h - 1 := by omega
            simpa [hsub] using sum_Icc_pow_eq_range 3 h 2 (by decide) h2
          · have hemp : Finset.Icc 2 h = ∅ := Finset.Icc_eq_empty (by omega)
            have h0 : h - 1 = 0 := by omega
            simp [hemp, h0]
  have hsdiff :
      (Finset.univ \ primeSurvivors 3 h S).card + (primeSurvivors 3 h S).card = 3 ^ h := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have hgeom := geom_sum_identity 3 (h - 1) (by decide)
  have hpow3 : 3 ^ h = 3 * 3 ^ (h - 1) := by
    have : h = (h - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  omega

private lemma sum_pow_div_card_le {p h : ℕ} {S : List Row}
    (hS : DistinctOddModuliGtOne S) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hne : 0 < (primeSurvivors p h S).card) :
    (∑ e ∈ Finset.Icc 1 h, (p ^ (h - e) : ℚ) / ((primeSurvivors p h S).card : ℚ))
      ≤ 1 / ((p : ℚ) - 2) := by
  have hcard := primeSurvivors_card_bound p h S hS hp hp3
  have hsum_nat : ∑ e ∈ Finset.Icc 1 h, p ^ (h - e) = ∑ j ∈ Finset.range h, p ^ j := by
    cases h with
    | zero => simp
    | succ k => simpa using sum_Icc_pow_eq_range p (k + 1) 1 (le_refl 1) (by omega)
  have hgeom := geom_sum_identity p h (by omega)
  have hnat_ineq : (p - 2) * (∑ e ∈ Finset.Icc 1 h, p ^ (h - e)) ≤ (primeSurvivors p h S).card := by
    rw [hsum_nat]
    have hmul : (p - 1) * ((p - 2) * ∑ j ∈ Finset.range h, p ^ j) ≤ (p - 1) * (primeSurvivors p h S).card := by
      have h1 : (p - 2) * (1 + (p - 1) * ∑ j ∈ Finset.range h, p ^ j) = (p - 2) * p ^ h :=
        congrArg ((p - 2) * ·) hgeom
      have h2 : (p - 2) * (1 + (p - 1) * ∑ j ∈ Finset.range h, p ^ j)
          = (p - 2) + (p - 1) * ((p - 2) * ∑ j ∈ Finset.range h, p ^ j) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hcard_pos : (0 : ℚ) < ((primeSurvivors p h S).card : ℚ) := Nat.cast_pos.mpr hne
  have hp2_pos : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    linarith
  rw [← Finset.sum_div, div_le_div_iff₀ hcard_pos hp2_pos, one_mul]
  have hq : (((p - 2) * (∑ e ∈ Finset.Icc 1 h, p ^ (h - e)) : ℕ) : ℚ)
      ≤ ((primeSurvivors p h S).card : ℚ) := by exact_mod_cast hnat_ineq
  have hsub_cast : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
    exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
  push_cast at hq
  rw [hsub_cast] at hq
  linarith

private lemma sum_p3_ge2_div_card_le {h : ℕ} {S : List Row}
    (hS : DistinctOddModuliGtOne S) (hne : 0 < (primeSurvivors 3 h S).card) :
    (∑ e ∈ Finset.Icc 2 h, ((3 ^ (h - e) : ℕ) : ℚ) / ((primeSurvivors 3 h S).card : ℚ))
      ≤ 1 / 3 := by
  have hcard_pos : (0 : ℚ) < ((primeSurvivors 3 h S).card : ℚ) := Nat.cast_pos.mpr hne
  by_cases h2 : 2 ≤ h
  · have hcard := primeSurvivors_card_bound 3 h S hS (by norm_num) (by decide)
    have hsum_nat : ∑ e ∈ Finset.Icc 2 h, 3 ^ (h - e) = ∑ j ∈ Finset.range (h - 1), 3 ^ j := by
      have hsub : h - 2 + 1 = h - 1 := by omega
      simpa [hsub] using sum_Icc_pow_eq_range 3 h 2 (by decide) h2
    have hgeom := geom_sum_identity 3 (h - 1) (by decide)
    have hpow3 : 3 ^ h = 3 * 3 ^ (h - 1) := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hnat : 3 * (∑ e ∈ Finset.Icc 2 h, 3 ^ (h - e)) ≤ (primeSurvivors 3 h S).card := by
      rw [hsum_nat]
      omega
    rw [← Finset.sum_div, div_le_div_iff₀ hcard_pos (by norm_num : (0 : ℚ) < 3), one_mul]
    have hq : ((3 * (∑ e ∈ Finset.Icc 2 h, 3 ^ (h - e)) : ℕ) : ℚ)
        ≤ ((primeSurvivors 3 h S).card : ℚ) := by exact_mod_cast hnat
    push_cast at hq ⊢
    linarith
  · have hemp : Finset.Icc 2 h = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]

private lemma sum_p3_no3_div_card_le {h : ℕ} {S : List Row}
    (hS : DistinctOddModuliGtOne S) (hno3 : ∀ c ∈ S, c.2 ≠ 3)
    (hne : 0 < (primeSurvivors 3 h S).card) :
    (∑ e ∈ Finset.Icc 1 h, ((3 ^ (h - e) : ℕ) : ℚ) / ((primeSurvivors 3 h S).card : ℚ))
      ≤ 3 / 5 := by
  have hcard_pos : (0 : ℚ) < ((primeSurvivors 3 h S).card : ℚ) := Nat.cast_pos.mpr hne
  by_cases hh : 1 ≤ h
  · have hcard := primeSurvivors_card_bound_no3 h S hS hno3 hh
    have hsum_nat : ∑ e ∈ Finset.Icc 1 h, 3 ^ (h - e) = ∑ j ∈ Finset.range h, 3 ^ j := by
      cases h with
      | zero => omega
      | succ k => simpa using sum_Icc_pow_eq_range 3 (k + 1) 1 (le_refl 1) (by omega)
    have hgeom := geom_sum_identity 3 h (by decide)
    have hpow3 : 3 ^ h = 3 * 3 ^ (h - 1) := by
      have : h = (h - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hnat : 5 * (∑ e ∈ Finset.Icc 1 h, 3 ^ (h - e)) ≤ 3 * (primeSurvivors 3 h S).card := by
      rw [hsum_nat]
      omega
    rw [← Finset.sum_div, div_le_div_iff₀ hcard_pos (by norm_num : (0 : ℚ) < 5)]
    have hq : ((5 * (∑ e ∈ Finset.Icc 1 h, 3 ^ (h - e)) : ℕ) : ℚ)
        ≤ ((3 * (primeSurvivors 3 h S).card : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq ⊢
    linarith
  · have hemp : Finset.Icc 1 h = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hemp]
    norm_num

private theorem prime_survivor_cap_proof : PrimeSurvivorCapProp := by
  intro S hS
  refine ⟨?_, ?_⟩
  · intro p h hp hp3
    have hcard := primeSurvivors_card_bound p h S hS hp hp3
    refine ⟨hcard, ?_, ?_⟩
    · intro hne e he a
      by_cases he0 : e = 0
      · simp only [he0, ↓reduceIte]
        exact finprob_prob_le_one _ _
      · simp only [he0, ↓reduceIte]
        have hraw := primeSurvProb_inClass_raw hp.pos he hne a
        have hcard_pos : (0 : ℚ) < ((primeSurvivors p h S).card : ℚ) := Nat.cast_pos.mpr hne
        have hp2_pos : (0 : ℚ) < (p : ℚ) - 2 := by
          have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
          linarith
        have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by exact_mod_cast hp.pos) e
        have hcard_q : (((p - 2) * p ^ h + 1 : ℕ) : ℚ)
            ≤ (((p - 1) * (primeSurvivors p h S).card : ℕ) : ℚ) := by exact_mod_cast hcard
        have hsub1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
        have hsub2 : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ p)
        push_cast at hcard_q
        rw [hsub1, hsub2] at hcard_q
        have hpow_mul : (p : ℚ) ^ (h - e) * (p : ℚ) ^ e = (p : ℚ) ^ h := by
          rw [← pow_add, Nat.sub_add_cancel he]
        have hstep : (p ^ (h - e) : ℚ) / ((primeSurvivors p h S).card : ℚ)
            ≤ (((p : ℚ) - 1) / ((p : ℚ) - 2)) / (p : ℚ) ^ e := by
          rw [div_div, div_le_div_iff₀ hcard_pos (mul_pos hp2_pos hpe_pos)]
          calc (p : ℚ) ^ (h - e) * (((p : ℚ) - 2) * (p : ℚ) ^ e)
              = ((p : ℚ) - 2) * ((p : ℚ) ^ (h - e) * (p : ℚ) ^ e) := by ring
            _ = ((p : ℚ) - 2) * (p : ℚ) ^ h := by rw [hpow_mul]
            _ ≤ ((p : ℚ) - 1) * ((primeSurvivors p h S).card : ℚ) := by linarith
        exact le_trans hraw hstep
    · intro hne a
      calc ∑ e ∈ Finset.Icc 1 h,
              (primeSurvProb hne).prob (fun t => InClass (a e, p ^ e) (t.val.val : ℤ))
          ≤ ∑ e ∈ Finset.Icc 1 h, (p ^ (h - e) : ℚ) / ((primeSurvivors p h S).card : ℚ) :=
            Finset.sum_le_sum (fun e he =>
              primeSurvProb_inClass_raw hp.pos (Finset.mem_Icc.mp he).2 hne (a e))
        _ ≤ 1 / ((p : ℚ) - 2) := sum_pow_div_card_le hS hp hp3 hne
  · intro hno3 h
    refine ⟨fun hh => primeSurvivors_card_bound_no3 h S hS hno3 hh, ?_⟩
    intro hne a
    calc ∑ e ∈ Finset.Icc 1 h,
            (primeSurvProb hne).prob (fun t => InClass (a e, 3 ^ e) (t.val.val : ℤ))
        ≤ ∑ e ∈ Finset.Icc 1 h, ((3 ^ (h - e) : ℕ) : ℚ) / ((primeSurvivors 3 h S).card : ℚ) :=
          Finset.sum_le_sum (fun e he => by
            simpa using primeSurvProb_inClass_raw (by decide : 0 < 3) (Finset.mem_Icc.mp he).2 hne (a e))
      _ ≤ 3 / 5 := sum_p3_no3_div_card_le hS hno3 hne

-- ============================================================================
-- Part 3: Product Measure Satisfies `CondCapHyp` (`CRTProductCondCapProp`)
-- ============================================================================

private theorem finProbPi_condCapHyp
    (n : ℕ) (α : Fin n → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (ι : Type) (μ : ∀ i : Fin n, FinProb (α i))
    (A : ∀ i : Fin n, ι → α i → Prop) [∀ i c, DecidablePred (A i c)]
    (r : Fin n → ι → ℚ)
    (hcap : ∀ i c, (μ i).prob (A i c) ≤ r i c) :
    CondCapHyp (finProbPi μ) A r := by
  intro i c x_pre
  let g : ∀ k : Fin n, α k → ℚ := fun k y =>
    if h : k < i then (if y = x_pre k h then (μ k).pmf y else 0) else (μ k).pmf y
  let gA : ∀ k : Fin n, α k → ℚ := fun k y =>
    if h : k < i then (if y = x_pre k h then (μ k).pmf y else 0)
    else if h2 : k = i then (if A i c (cast (congrArg α h2) y) then (μ k).pmf y else 0)
    else (μ k).pmf y
  have hg_prod : ∀ x : (∀ k, α k),
      (if ∀ j (h : j < i), x j = x_pre j h then (finProbPi μ).pmf x else 0)
      = ∏ k : Fin n, g k (x k) := by
    intro x
    split_ifs with hall
    · unfold finProbPi
      dsimp only
      refine Finset.prod_congr rfl ?_
      intro k _
      dsimp only [g]
      split_ifs with hk heq
      · rfl
      · exact absurd (hall k hk) heq
      · rfl
    · symm
      have hex : ∃ j : Fin n, ∃ h : j < i, x j ≠ x_pre j h := by
        by_contra hnone
        exact hall (fun j hj => by by_contra hne; exact hnone ⟨j, hj, hne⟩)
      rcases hex with ⟨j₀, hj₀, hne₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      dsimp only [g]
      simp only [hj₀, hne₀, ↓reduceDIte, ↓reduceIte]
  have hgA_prod : ∀ x : (∀ k, α k),
      (if (∀ j (h : j < i), x j = x_pre j h) ∧ A i c (x i) then (finProbPi μ).pmf x else 0)
      = ∏ k : Fin n, gA k (x k) := by
    intro x
    split_ifs with hboth
    · unfold finProbPi
      dsimp only
      refine Finset.prod_congr rfl ?_
      intro k _
      dsimp only [gA]
      split_ifs with hk heq hki hA
      · rfl
      · exact absurd (hboth.1 k hk) heq
      · rfl
      · subst hki
        exact absurd hboth.2 hA
      · rfl
    · symm
      by_cases hall : ∀ j (h : j < i), x j = x_pre j h
      · have hnA : ¬ A i c (x i) := fun hA => hboth ⟨hall, hA⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        dsimp only [gA]
        simp [hnA]
      · have hex : ∃ j : Fin n, ∃ h : j < i, x j ≠ x_pre j h := by
          by_contra hnone
          exact hall (fun j hj => by by_contra hne; exact hnone ⟨j, hj, hne⟩)
        rcases hex with ⟨j₀, hj₀, hne₀⟩
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        dsimp only [gA]
        simp only [hj₀, hne₀, ↓reduceDIte, ↓reduceIte]
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [hgA_prod, hg_prod]
  rw [← Fintype.prod_sum gA, ← Fintype.prod_sum g]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ y, gA k y) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ y, g k y) (Finset.mem_univ i)]
  have hrest_eq :
      (∏ k ∈ Finset.univ.erase i, ∑ y, gA k y) = ∏ k ∈ Finset.univ.erase i, ∑ y, g k y := by
    refine Finset.prod_congr rfl ?_
    intro k hk
    have hne : k ≠ i := Finset.ne_of_mem_erase hk
    refine Finset.sum_congr rfl ?_
    intro y _
    dsimp only [g, gA]
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, hne, ↓reduceDIte]
  have hrest_nn : 0 ≤ ∏ k ∈ Finset.univ.erase i, ∑ y, g k y := by
    refine Finset.prod_nonneg ?_
    intro k _
    refine Finset.sum_nonneg ?_
    intro y _
    dsimp only [g]
    split_ifs <;> [exact (μ k).nonneg y; exact le_refl 0; exact (μ k).nonneg y]
  have hi_g : ∑ y : α i, g i y = 1 := by
    have : ∀ y : α i, g i y = (μ i).pmf y := fun y => by
      dsimp only [g]; simp only [lt_irrefl, ↓reduceDIte]
    simp_rw [this]
    exact (μ i).sum_eq_one
  have hi_gA : ∑ y : α i, gA i y = (μ i).prob (A i c) := by
    unfold FinProb.prob
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro y _
    dsimp only [gA]
    simp only [lt_irrefl, ↓reduceDIte]
    rfl
  rw [hrest_eq, hi_g, hi_gA, one_mul]
  exact mul_le_mul_of_nonneg_right (hcap i c) hrest_nn

private theorem crt_product_cond_cap_proof : CRTProductCondCapProp := by
  refine ⟨finProbPi_condCapHyp, ?_⟩
  intro n P H S hP hS hne
  have hcap_all := (prime_survivor_cap_proof S hS).1
  refine ⟨?_, ?_⟩
  · intro i idx
    dsimp only
    set e := cappedVal (P i) (H i) (S.get idx).2
    by_cases he0 : e = 0
    · simp only [he0, ↓reduceIte]
      exact ⟨by norm_num, le_refl 1⟩
    · simp only [he0, ↓reduceIte]
      have hp3 : 3 ≤ P i := (hP.1 i).2
      have hpq : (3 : ℚ) ≤ (P i : ℚ) := by exact_mod_cast hp3
      have hp2_pos : (0 : ℚ) < (P i : ℚ) - 2 := by linarith
      have hp1_pos : (0 : ℚ) < (P i : ℚ) - 1 := by linarith
      have hpe_ge : (P i : ℚ) ≤ (P i : ℚ) ^ e := by
        have he1 : 1 ≤ e := by omega
        calc (P i : ℚ) = (P i : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (P i : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he1
      have hpe_pos : (0 : ℚ) < (P i : ℚ) ^ e := by linarith
      refine ⟨by positivity, ?_⟩
      rw [div_div, div_le_one (mul_pos hp2_pos hpe_pos)]
      nlinarith
  · refine finProbPi_condCapHyp n (fun i => PrimeSurv (P i) (H i) S) (Fin S.length)
      (fun i => primeSurvProb (hne i)) _ _ ?_
    intro i idx
    exact (hcap_all (P i) (H i) (hP.1 i).1 (hP.1 i).2).2.1 (hne i)
      (cappedVal (P i) (H i) (S.get idx).2) (cappedVal_le _ _ _) (S.get idx).1

-- ============================================================================
-- Part 4: Live-Fibre CRT Covering & Exterior Decomposition
-- ============================================================================

private lemma exists_crt_two {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : Nat.Coprime m₁ m₂) (r₁ r₂ : ℤ) :
    ∃ z : ℤ, (m₁ : ℤ) ∣ (z - r₁) ∧ (m₂ : ℤ) ∣ (z - r₂) := by
  have hm₁Z : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm₁
  have hm₂Z : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₂
  set u₁ : ℕ := (r₁ % (m₁ : ℤ)).toNat
  set u₂ : ℕ := (r₂ % (m₂ : ℤ)).toNat
  have hu₁ : (u₁ : ℤ) = r₁ % (m₁ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r₁ hm₁Z.ne')
  have hu₂ : (u₂ : ℤ) = r₂ % (m₂ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r₂ hm₂Z.ne')
  obtain ⟨k, hk₁, hk₂⟩ := Nat.chineseRemainder hcop u₁ u₂
  refine ⟨(k : ℤ), ?_, ?_⟩
  · have hmod : (k : ℤ) % (m₁ : ℤ) = r₁ % (m₁ : ℤ) := by
      have hcast : ((k % m₁ : ℕ) : ℤ) = ((u₁ % m₁ : ℕ) : ℤ) := congrArg Nat.cast hk₁
      rw [Int.natCast_emod, Int.natCast_emod, hu₁, Int.emod_emod] at hcast
      exact hcast
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  · have hmod : (k : ℤ) % (m₂ : ℤ) = r₂ % (m₂ : ℤ) := by
      have hcast : ((k % m₂ : ℕ) : ℤ) = ((u₂ % m₂ : ℕ) : ℤ) := congrArg Nat.cast hk₂
      rw [Int.natCast_emod, Int.natCast_emod, hu₂, Int.emod_emod] at hcast
      exact hcast
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)

private lemma exists_crt_lift {n : ℕ} (P H : Fin n → ℕ) (L : ℕ)
    (hP : ValidHeadPrimes P) (hL : 0 < L) (hLcop : ∀ i, Nat.Coprime (P i) L)
    (x : Fin n → ℤ) (y : ℤ) :
    ∃ z : ℤ, (∀ i : Fin n, ((P i) ^ (H i) : ℤ) ∣ (z - x i)) ∧ (L : ℤ) ∣ (z - y) := by
  have hhead : ∀ s : Finset (Fin n), ∃ z₀ : ℤ, ∀ i ∈ s, ((P i) ^ (H i) : ℤ) ∣ (z₀ - x i) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      rcases ih with ⟨z₁, hz₁⟩
      have hma : 0 < (P a) ^ (H a) := pow_pos (hP.1 a).1.pos (H a)
      have hms : 0 < ∏ j ∈ s, (P j) ^ (H j) := Finset.prod_pos (fun j _ => pow_pos (hP.1 j).1.pos _)
      have hcop : Nat.Coprime ((P a) ^ (H a)) (∏ j ∈ s, (P j) ^ (H j)) := by
        refine Nat.Coprime.prod_right ?_
        intro j hj
        exact validHeadPrimes_coprime hP (fun (h : a = j) => ha (h ▸ hj)) (H a) (H j)
      obtain ⟨z₂, hza, hzs⟩ := exists_crt_two hma hms hcop (x a) z₁
      refine ⟨z₂, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hza
      · have hdvd_s : ((P i) ^ (H i) : ℤ) ∣ ((∏ j ∈ s, (P j) ^ (H j) : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun j => (P j) ^ (H j)) his)
        have h1 : ((P i) ^ (H i) : ℤ) ∣ (z₂ - z₁) := dvd_trans hdvd_s hzs
        have h2 : z₂ - x i = (z₂ - z₁) + (z₁ - x i) := by ring
        rw [h2]
        exact dvd_add h1 (hz₁ i his)
  obtain ⟨z₀, hz₀⟩ := hhead Finset.univ
  have hMH_pos : 0 < ∏ i : Fin n, (P i) ^ (H i) :=
    Finset.prod_pos (fun i _ => pow_pos (hP.1 i).1.pos _)
  have hcop : Nat.Coprime (∏ i : Fin n, (P i) ^ (H i)) L := coprime_prod_pow H hLcop
  obtain ⟨z, hzH, hzL⟩ := exists_crt_two hMH_pos hL hcop z₀ y
  refine ⟨z, ?_, hzL⟩
  intro i
  have hdvd_H : ((P i) ^ (H i) : ℤ) ∣ ((∏ j : Fin n, (P j) ^ (H j) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun j => (P j) ^ (H j)) (Finset.mem_univ i))
  have h1 : ((P i) ^ (H i) : ℤ) ∣ (z - z₀) := dvd_trans hdvd_H hzH
  have h2 : z - x i = (z - z₀) + (z₀ - x i) := by ring
  rw [h2]
  exact dvd_add h1 (hz₀ i (Finset.mem_univ i))

private theorem live_fibre_exterior_decomp_proof : LiveFibreExteriorDecompProp := by
  intro n P H L S hP hL hLcop hCov hS hdvd x hlive
  have hcover_ext :
      ∀ y : ℤ, ∃ c ∈ activeExtRows P H S x,
        1 < extPart P H c.2 ∧ extPart P H c.2 ∣ L ∧ InClass (c.1, extPart P H c.2) y := by
    intro y
    obtain ⟨z, hzH, hzL⟩ := exists_crt_lift P H L hP hL hLcop (fun i => ((x i).val.val : ℤ)) y
    obtain ⟨c, hcS, hcz⟩ := hCov z
    have hc0 : c.2 ≠ 0 := by have := hS.1 c hcS; omega
    have hspec := extPart_spec hP hLcop hc0 (hdvd c hcS)
    have hact : rowActiveOnFibre P H S c x := by
      intro i
      set e := cappedVal (P i) (H i) c.2
      have hedvd_c : ((P i) ^ e : ℤ) ∣ (c.2 : ℤ) :=
        Int.natCast_dvd_natCast.mpr (pow_cappedVal_dvd (P i) (H i) c.2)
      have hedvd_H : ((P i) ^ e : ℤ) ∣ ((P i) ^ (H i) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow (P i) (cappedVal_le _ _ _))
      have h1 : ((P i) ^ e : ℤ) ∣ (z - c.1) := dvd_trans hedvd_c hcz
      have h2 : ((P i) ^ e : ℤ) ∣ (z - ((x i).val.val : ℤ)) := dvd_trans hedvd_H (hzH i)
      have hdiff : ((x i).val.val : ℤ) - c.1 = (z - c.1) - (z - ((x i).val.val : ℤ)) := by ring
      unfold InClass
      dsimp only
      rw [hdiff]
      exact dvd_sub h1 h2
    have hnot_pure : ¬ isPureHeadRow P H c := by
      intro hpure
      rcases hpure with ⟨i, e, he, hmod⟩
      have heh : e ≤ H i := (Finset.mem_Icc.mp he).2
      have hedvd_H : ((P i) ^ e : ℤ) ∣ ((P i) ^ (H i) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow (P i) heh)
      have h1 : (c.2 : ℤ) ∣ (z - ((x i).val.val : ℤ)) := by
        rw [hmod]
        exact dvd_trans hedvd_H (hzH i)
      have hinc : InClass c ((x i).val.val : ℤ) := by
        unfold InClass at hcz ⊢
        have hdiff : ((x i).val.val : ℤ) - c.1 = (z - c.1) - (z - ((x i).val.val : ℤ)) := by ring
        rw [hdiff]
        exact dvd_sub hcz h1
      have hsurv := (Finset.mem_filter.mp (x i).property).2 c hcS
      exact hsurv ⟨⟨e, he, hmod⟩, hinc⟩
    have hnot_supp : ¬ isHeadSupported P H c := by
      intro hsupp
      exact hlive ⟨c, hcS, ⟨hsupp, hnot_pure⟩, hact⟩
    have hmem : c ∈ activeExtRows P H S x := by
      unfold activeExtRows
      exact List.mem_filter.mpr ⟨hcS, decide_eq_true ⟨hnot_supp, hact⟩⟩
    have hext_ne1 : extPart P H c.2 ≠ 1 := fun h1 => hnot_supp (hspec.2.2.2.mpr h1)
    have hext_pos : 0 < extPart P H c.2 := by
      by_contra hle
      have h0 : extPart P H c.2 = 0 := by omega
      have hmul := hspec.1
      rw [h0, mul_zero] at hmul
      exact hc0 hmul
    have hext_gt1 : 1 < extPart P H c.2 := by omega
    have hinc_y : InClass (c.1, extPart P H c.2) y := by
      have hdvd_c : (extPart P H c.2 : ℤ) ∣ (c.2 : ℤ) :=
        Int.natCast_dvd_natCast.mpr ⟨headPart P H c.2, by rw [mul_comm, ← hspec.1]⟩
      have hdvd_L : (extPart P H c.2 : ℤ) ∣ (L : ℤ) :=
        Int.natCast_dvd_natCast.mpr hspec.2.1
      have h1 : (extPart P H c.2 : ℤ) ∣ (z - c.1) := dvd_trans hdvd_c hcz
      have h2 : (extPart P H c.2 : ℤ) ∣ (z - y) := dvd_trans hdvd_L hzL
      have hdiff : y - c.1 = (z - c.1) - (z - y) := by ring
      unfold InClass
      dsimp only
      rw [hdiff]
      exact dvd_sub h1 h2
    exact ⟨c, hmem, hext_gt1, hspec.2.1, hinc_y⟩
  refine ⟨hcover_ext, ?_, ?_⟩
  · intro μ_ext
    refine ⟨?_, ?_⟩
    · unfold FinProb.prob
      refine Finset.sum_eq_zero ?_
      intro y hy
      exfalso
      obtain ⟨c, hc, _, _, hinc⟩ := hcover_ext (y.val : ℤ)
      exact (Finset.mem_filter.mp hy).2 c hc hinc
    · intro Q1 Q2 Q3 _ _ _ hQcov
      let E1 : Fin L → Prop := fun y =>
        ∃ c ∈ activeExtRows P H S x, Q1 c ∧ InClass (c.1, extPart P H c.2) (y.val : ℤ)
      let E2 : Fin L → Prop := fun y =>
        ∃ c ∈ activeExtRows P H S x, Q2 c ∧ InClass (c.1, extPart P H c.2) (y.val : ℤ)
      let E3 : Fin L → Prop := fun y =>
        ∃ c ∈ activeExtRows P H S x, Q3 c ∧ InClass (c.1, extPart P H c.2) (y.val : ℤ)
      have hall : ∀ y : Fin L, E1 y ∨ E2 y ∨ E3 y := by
        intro y
        obtain ⟨c, hc, _, _, hinc⟩ := hcover_ext (y.val : ℤ)
        rcases hQcov c hc with h1 | h2 | h3
        · exact Or.inl ⟨c, hc, h1, hinc⟩
        · exact Or.inr (Or.inl ⟨c, hc, h2, hinc⟩)
        · exact Or.inr (Or.inr ⟨c, hc, h3, hinc⟩)
      have hprob1 : μ_ext.prob (fun y => E1 y ∨ (E2 y ∨ E3 y)) = 1 := by
        unfold FinProb.prob
        have hfilt : Finset.univ.filter (fun y => E1 y ∨ (E2 y ∨ E3 y)) = Finset.univ := by
          ext y
          simp [hall y]
        rw [hfilt]
        exact μ_ext.sum_eq_one
      have hle1 := finprob_prob_or_le μ_ext E1 (fun y => E2 y ∨ E3 y)
      have hle2 := finprob_prob_or_le μ_ext E2 E3
      linarith
  · let μ_u : FinProb (Fin L) := uniformFinProb (by simpa [Fintype.card_fin] using hL)
    let Pidx : Fin (activeExtRows P H S x).length → Fin L → Prop := fun idx y =>
      InClass (((activeExtRows P H S x).get idx).1, extPart P H ((activeExtRows P H S x).get idx).2)
        (y.val : ℤ)
    have hcov_idx : ∀ y : Fin L, ∃ idx : Fin (activeExtRows P H S x).length, Pidx idx y := by
      intro y
      obtain ⟨c, hc, _, _, hinc⟩ := hcover_ext (y.val : ℤ)
      rcases List.mem_iff_get.mp hc with ⟨idx, rfl⟩
      exact ⟨idx, hinc⟩
    have hprob_one : μ_u.prob (fun y => ∃ idx ∈ Finset.univ, Pidx idx y) = 1 := by
      unfold FinProb.prob
      have hfilt : Finset.univ.filter (fun y : Fin L => ∃ idx ∈ Finset.univ, Pidx idx y) = Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hcov_idx y
      rw [hfilt]
      exact μ_u.sum_eq_one
    have hsum_le : (1 : ℚ) ≤ ∑ idx : Fin (activeExtRows P H S x).length, μ_u.prob (Pidx idx) := by
      rw [← hprob_one]
      exact finprob_prob_exists_le_sum μ_u Finset.univ Pidx
    refine le_trans hsum_le (Finset.sum_le_sum ?_)
    intro idx _
    set c := (activeExtRows P H S x).get idx
    have hc_mem : c ∈ activeExtRows P H S x := List.get_mem _ idx
    have hcS : c ∈ S := (List.mem_filter.mp hc_mem).1
    have hc0 : c.2 ≠ 0 := by have := hS.1 c hcS; omega
    have hspec := extPart_spec hP hLcop hc0 (hdvd c hcS)
    have hd_pos : 0 < extPart P H c.2 := by
      by_contra hle
      have h0 : extPart P H c.2 = 0 := by omega
      have hm := hspec.1
      rw [h0, mul_zero] at hm
      exact hc0 hm
    have hcard := card_inClass_div_le hd_pos hspec.2.1 c.1
    unfold FinProb.prob μ_u uniformFinProb
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, mul_one_div]
    have hL_q : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL
    have hd_q : (0 : ℚ) < (extPart P H c.2 : ℚ) := Nat.cast_pos.mpr hd_pos
    have hmul_L : (L / extPart P H c.2) * extPart P H c.2 = L := Nat.div_mul_cancel hspec.2.1
    have hcard_q :
        ((Finset.univ.filter (fun y : Fin L => InClass (c.1, extPart P H c.2) (y.val : ℤ))).card : ℚ)
          ≤ ((L / extPart P H c.2 : ℕ) : ℚ) := by exact_mod_cast hcard
    rw [div_le_div_iff₀ hL_q hd_q, one_mul]
    have hmul_q : ((L / extPart P H c.2 : ℕ) : ℚ) * (extPart P H c.2 : ℚ) = (L : ℚ) := by
      exact_mod_cast hmul_L
    nlinarith

-- ============================================================================
-- Part 5: Head-Mixed Measure Bounds (`HeadMixedBoundsProp`)
-- ============================================================================

private lemma prod_one_add_split {n : ℕ} (f : Fin n → ℚ) :
    (∏ i : Fin n, (1 + f i)) - 1 - (∑ i : Fin n, f i)
      = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card), ∏ i ∈ J, f i := by
  have hexp : ∏ i : Fin n, (1 + f i) = ∑ J : Finset (Fin n), ∏ i ∈ J, f i := by
    have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n))) (f := f)
    simpa using h
  rw [hexp]
  let S0 := Finset.univ.filter (fun J : Finset (Fin n) => J.card = 0)
  let S1 := Finset.univ.filter (fun J : Finset (Fin n) => J.card = 1)
  let S2 := Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card)
  have hS0 : S0 = {∅} := by
    ext J
    simp [S0]
  have hS1 : S1 = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext J
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.card_eq_one]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  have hpart :
      ∑ J : Finset (Fin n), (∏ i ∈ J, f i)
      = (∑ J ∈ S0, ∏ i ∈ J, f i) + (∑ J ∈ S1, ∏ i ∈ J, f i) + (∑ J ∈ S2, ∏ i ∈ J, f i) := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · congr 1
      ext J
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _; omega
      · intro _; trivial
    · rw [Finset.disjoint_left]
      intro J h1 h2
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    · rw [Finset.disjoint_left]
      intro J h1 h2
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hsum0 : ∑ J ∈ S0, ∏ i ∈ J, f i = 1 := by rw [hS0]; simp
  have hsum1 : ∑ J ∈ S1, ∏ i ∈ J, f i = ∑ i : Fin n, f i := by
    rw [hS1, Finset.sum_image]
    · simp
    · intro i _ j _ h
      exact Finset.singleton_injective h
  rw [hpart, hsum0, hsum1]
  ring

private lemma bilinear_mod3_core
    (pR pB uR uB vR vB : ℚ)
    (hpR0 : 0 ≤ pR) (hpB0 : 0 ≤ pB) (hpSum : pR + pB = 1)
    (hpR : pR ≤ 2 / 3) (hpB : pB ≤ 2 / 3)
    (huR0 : 0 ≤ uR) (huB0 : 0 ≤ uB) (huSum : uR + uB ≤ 1 / 3)
    (hvR0 : 0 ≤ vR) (hvB0 : 0 ≤ vB) (hvSum : vR + vB ≤ 1 / 5) :
    pR * (uR + vR - uR * vR) + pB * (uB + vB - uB * vB) ≤ 14 / 45 := by
  have h1 : uB + vB - uB * vB ≤ (1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR) := by
    have hdiff : ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR))
        - (uB + vB - uB * vB)
        = (1 - (1 / 5 - vR)) * ((1 / 3 - uR) - uB) + (1 - uB) * ((1 / 5 - vR) - vB) := by
      ring
    nlinarith
  have hstep1 :
      pR * (uR + vR - uR * vR) + pB * (uB + vB - uB * vB)
      ≤ pR * (uR + vR - uR * vR)
        + pB * ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR)) := by
    nlinarith
  have h_id :
      pR * (uR + vR - uR * vR)
        + pB * ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR))
      = (3 * uR) * (5 * vR) * (pR * (7 / 15))
        + (3 * uR) * (1 - 5 * vR) * (pR * (1 / 3) + pB * (1 / 5))
        + (1 - 3 * uR) * (5 * vR) * (pR * (1 / 5) + pB * (1 / 3))
        + (1 - 3 * uR) * (1 - 5 * vR) * (pB * (7 / 15)) := by
    ring
  have hc1 : pR * (7 / 15) ≤ 14 / 45 := by linarith
  have hc2 : pR * (1 / 3) + pB * (1 / 5) ≤ 14 / 45 := by linarith
  have hc3 : pR * (1 / 5) + pB * (1 / 3) ≤ 14 / 45 := by linarith
  have hc4 : pB * (7 / 15) ≤ 14 / 45 := by linarith
  have hw1 : 0 ≤ (3 * uR) * (5 * vR) := by nlinarith
  have hw2 : 0 ≤ (3 * uR) * (1 - 5 * vR) := by nlinarith
  have hw3 : 0 ≤ (1 - 3 * uR) * (5 * vR) := by nlinarith
  have hw4 : 0 ≤ (1 - 3 * uR) * (1 - 5 * vR) := by nlinarith
  have hwsum :
      (3 * uR) * (5 * vR) + (3 * uR) * (1 - 5 * vR)
        + (1 - 3 * uR) * (5 * vR) + (1 - 3 * uR) * (1 - 5 * vR) = 1 := by
    ring
  have hstep2 :
      pR * (uR + vR - uR * vR)
        + pB * ((1 / 3 - uR) + (1 / 5 - vR) - (1 / 3 - uR) * (1 / 5 - vR))
      ≤ 14 / 45 := by
    rw [h_id]
    nlinarith
  exact le_trans hstep1 hstep2

/-- General `n`-prime head-mixed union bound (used directly for `H = {3, 5}` and arbitrary `H`). -/
private lemma head_mixed_general_bound {n : ℕ} (P H : Fin n → ℕ) (S : List Row)
    (hP : ValidHeadPrimes P) (hS : DistinctOddModuliGtOne S)
    (hne : ∀ i : Fin n, 0 < (primeSurvivors (P i) (H i) S).card) :
    (crtFibreMeasure hne).prob (hitHeadMixed P H S)
      ≤ (∏ i : Fin n, (1 + 1 / ((P i : ℚ) - 2))) - 1
        - ∑ i : Fin n, 1 / ((P i : ℚ) - 2) := by
  -- Map each head-mixed row c ∈ S to its exponent tuple `e : ∀ i, Fin (H i + 1)`
  let EType := ∀ i : Fin n, Fin (H i + 1)
  let supp : EType → Finset (Fin n) := fun e => Finset.univ.filter (fun i => 1 ≤ (e i).val)
  let modOf : EType → ℕ := fun e => ∏ i : Fin n, (P i) ^ (e i).val
  let hitTuple : EType → (∀ i : Fin n, PrimeSurv (P i) (H i) S) → Prop := fun e x =>
    ∃ c ∈ S, c.2 = modOf e ∧ rowActiveOnFibre P H S c x
  let S2E : Finset EType := Finset.univ.filter (fun e : EType => 2 ≤ (supp e).card)
  have hsub : ∀ x, hitHeadMixed P H S x →
      ∃ e ∈ S2E, hitTuple e x := by
    intro x ⟨c, hcS, ⟨hsupp, hnot_pure⟩, hact⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hspec := extPart_spec hP (fun i => Nat.coprime_one_right (P i)) hc0
      (by rw [mul_one]; exact hsupp)
    have hext1 : extPart P H c.2 = 1 := hspec.2.2.2.mp hsupp
    have hc_eq : c.2 = headPart P H c.2 := by
      conv_lhs => rw [hspec.1, hext1, mul_one]
    let e : EType := fun i => ⟨cappedVal (P i) (H i) c.2, Nat.lt_succ_of_le (cappedVal_le _ _ _)⟩
    have hmod_eq : c.2 = modOf e := hc_eq
    have hcard2 : 2 ≤ (supp e).card := by
      by_contra hlt
      have hle1 : (supp e).card ≤ 1 := by omega
      rcases Nat.eq_zero_or_pos (supp e).card with h0 | hpos
      · have hemp : supp e = ∅ := Finset.card_eq_zero.mp h0
        have hall0 : ∀ i : Fin n, (e i).val = 0 := by
          intro i
          have hnot : i ∉ supp e := by rw [hemp]; simp
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          omega
        have hc1 : c.2 = 1 := by
          rw [hmod_eq]
          exact Finset.prod_eq_one (fun i _ => by rw [hall0 i, pow_zero])
        have := (hS.1 c hcS).1
        omega
      · have h1 : (supp e).card = 1 := by omega
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1
        have hi₀_mem : i₀ ∈ supp e := by rw [hi₀_eq]; simp
        have he_ge1 : 1 ≤ (e i₀).val := (Finset.mem_filter.mp hi₀_mem).2
        have he_leH : (e i₀).val ≤ H i₀ := cappedVal_le (P i₀) (H i₀) c.2
        have hc_pow : c.2 = (P i₀) ^ (e i₀).val := by
          rw [hmod_eq]
          unfold modOf
          rw [Finset.prod_eq_single i₀]
          · intro j _ hjne
            have hnot : j ∉ supp e := by rw [hi₀_eq]; simp [hjne]
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have h0 : (e j).val = 0 := by omega
            rw [h0, pow_zero]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        exact hnot_pure ⟨i₀, (e i₀).val, Finset.mem_Icc.mpr ⟨he_ge1, he_leH⟩, hc_pow⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2⟩, c, hcS, hmod_eq, hact⟩
  have htuple_prob : ∀ e : EType,
      (crtFibreMeasure hne).prob (hitTuple e)
        ≤ ∏ i ∈ supp e, ((P i) ^ (H i - (e i).val) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) := by
    intro e
    by_cases hex : ∃ c ∈ S, c.2 = modOf e
    · rcases hex with ⟨c₀, hc₀, hmod₀⟩
      have hmono : (crtFibreMeasure hne).prob (hitTuple e)
          ≤ (crtFibreMeasure hne).prob (fun x => ∀ i : Fin n,
              InClass (c₀.1, (P i) ^ (e i).val) ((x i).val.val : ℤ)) := by
        refine finprob_prob_mono _ _ _ ?_
        intro x ⟨c, hc, hmod, hact⟩
        have hceq : c = c₀ := pairwise_unique_modulus hS.2 hc hc₀ (hmod.trans hmod₀.symm)
        subst hceq
        intro i
        have hval_e : cappedVal (P i) (H i) c.2 = (e i).val := by
          have hc0 : c.2 ≠ 0 := by have := (hS.1 c hc).1; omega
          have hle_e : (e i).val ≤ H i := Nat.le_of_lt_succ (e i).isLt
          have hdvd_e : (P i) ^ (e i).val ∣ c.2 := by
            rw [hmod]
            exact Finset.dvd_prod_of_mem (fun j => (P j) ^ (e j).val) (Finset.mem_univ i)
          have hge := le_cappedVal_of_dvd hle_e hdvd_e
          have hle : cappedVal (P i) (H i) c.2 ≤ (e i).val := by
            by_contra hgt
            have hpow : (P i) ^ ((e i).val + 1) ∣ modOf e := by
              rw [← hmod]
              exact (Nat.pow_dvd_pow (P i) (by omega)).trans (pow_cappedVal_dvd (P i) (H i) c.2)
            unfold modOf at hpow
            rw [← Finset.mul_prod_erase Finset.univ (fun j => (P j) ^ (e j).val) (Finset.mem_univ i),
                pow_succ] at hpow
            have hpi : P i ∣ ∏ j ∈ Finset.univ.erase i, (P j) ^ (e j).val :=
              (Nat.mul_dvd_mul_iff_left (pow_pos (hP.1 i).1.pos (e i).val)).mp hpow
            have hcop : Nat.Coprime (P i) (∏ j ∈ Finset.univ.erase i, (P j) ^ (e j).val) := by
              refine Nat.Coprime.prod_right ?_
              intro j hj
              have := validHeadPrimes_coprime hP (Ne.symm (Finset.ne_of_mem_erase hj)) 1 (e j).val
              simpa using this
            have hdvd1 : P i ∣ 1 := by
              have := Nat.dvd_gcd (dvd_refl (P i)) hpi
              rw [hcop.gcd_eq_one] at this
              exact this
            exact (hP.1 i).1.not_dvd_one hdvd1
          omega
        simpa [hval_e] using hact i
      refine le_trans hmono ?_
      unfold crtFibreMeasure
      rw [finProbPi_prob_forall (fun i => primeSurvProb (hne i))
        (fun i t => InClass (c₀.1, (P i) ^ (e i).val) (t.val.val : ℤ))]
      have hprod_le :
          (∏ i : Fin n, (primeSurvProb (hne i)).prob (fun t => InClass (c₀.1, (P i) ^ (e i).val) (t.val.val : ℤ)))
          ≤ ∏ i : Fin n, (if i ∈ supp e then ((P i) ^ (H i - (e i).val) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) else 1) := by
        refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => finprob_prob_nonneg _ _) ?_
        intro i _
        split_ifs with hi
        · exact primeSurvProb_inClass_raw (hP.1 i).1.pos (Nat.le_of_lt_succ (e i).isLt) (hne i) c₀.1
        · exact finprob_prob_le_one _ _
      refine le_trans hprod_le ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine le_of_eq (Finset.prod_congr ?_ (fun _ _ => rfl))
      ext i
      simp
    · have hzero : (crtFibreMeasure hne).prob (hitTuple e) = 0 := by
        unfold FinProb.prob
        refine Finset.sum_eq_zero ?_
        intro x hx
        exfalso
        rcases (Finset.mem_filter.mp hx).2 with ⟨c, hc, hmod, _⟩
        exact hex ⟨c, hc, hmod⟩
      rw [hzero]
      refine Finset.prod_nonneg ?_
      intro i _
      positivity
  -- Group sum over tuples `e` with `2 ≤ (supp e).card` by `J = supp e`!
  let w : ∀ i : Fin n, Fin (H i + 1) → ℚ := fun i k =>
    if 1 ≤ k.val then ((P i) ^ (H i - k.val) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) else 1
  have htuple_w : ∀ e : EType,
      (∏ i ∈ supp e, ((P i) ^ (H i - (e i).val) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ))
      = ∏ i : Fin n, w i (e i) := by
    intro e
    unfold w
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hsum_by_J :
      ∀ J : Finset (Fin n),
        (∑ e ∈ Finset.univ.filter (fun e : EType => supp e = J),
          ∏ i : Fin n, w i (e i))
        = ∏ i ∈ J, ∑ k ∈ Finset.Icc 1 (H i),
            ((P i) ^ (H i - k) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) := by
    intro J
    let fJ : ∀ i : Fin n, Fin (H i + 1) → ℚ := fun i k =>
      if i ∈ J then
        (if 1 ≤ k.val then ((P i) ^ (H i - k.val) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) else 0)
      else (if k.val = 0 then 1 else 0)
    have hprod_eq : ∀ e : EType,
        (if supp e = J then ∏ i : Fin n, w i (e i) else 0) = ∏ i : Fin n, fJ i (e i) := by
      intro e
      by_cases hJ : supp e = J
      · simp only [hJ, ↓reduceIte]
        refine Finset.prod_congr rfl ?_
        intro i _
        dsimp only [fJ, w]
        by_cases hi : i ∈ J
        · have hge1 : 1 ≤ (e i).val := by
            have : i ∈ supp e := hJ.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          simp [hi, hge1]
        · have hnot : i ∉ supp e := hJ.symm ▸ hi
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have h0 : (e i).val = 0 := by omega
          simp [hi, h0]
      · simp only [hJ, ↓reduceIte]
        symm
        have hdiff : ∃ i : Fin n, (i ∈ supp e ∧ i ∉ J) ∨ (i ∉ supp e ∧ i ∈ J) := by
          by_contra hall
          apply hJ
          ext i
          by_cases h1 : i ∈ supp e <;> by_cases h2 : i ∈ J
          · simp [h1, h2]
          · exact False.elim (hall ⟨i, Or.inl ⟨h1, h2⟩⟩)
          · exact False.elim (hall ⟨i, Or.inr ⟨h1, h2⟩⟩)
          · simp [h1, h2]
        rcases hdiff with ⟨i₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hge1 : 1 ≤ (e i₀).val := (Finset.mem_filter.mp h1).2
          have hne0 : (e i₀).val ≠ 0 := by omega
          dsimp only [fJ]
          simp only [h2, hne0, ↓reduceIte]
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          dsimp only [fJ]
          simp only [h2, h1, ↓reduceIte]
    rw [Finset.sum_filter]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum fJ]
    have hfactor : ∀ i : Fin n,
        (∑ k : Fin (H i + 1), fJ i k)
        = if i ∈ J then ∑ k ∈ Finset.Icc 1 (H i),
            ((P i) ^ (H i - k) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) else 1 := by
      intro i
      by_cases hi : i ∈ J
      · simp only [hi, ↓reduceIte, fJ]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
        · intro k hk
          have h1 := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Icc.mpr ⟨h1, Nat.le_of_lt_succ k.isLt⟩
        · intro k₁ _ k₂ _ heq
          exact Fin.ext heq
        · intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmH⟩
          exact ⟨⟨m, Nat.lt_succ_of_le hmH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
        · intro k _
          rfl
      · simp only [hi, ↓reduceIte, fJ]
        rw [Finset.sum_eq_single (0 : Fin (H i + 1))]
        · simp
        · intro k _ hne0
          have hv : k.val ≠ 0 := fun h => hne0 (Fin.ext h)
          simp [hv]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext i
    simp
  have hstep_mono : (crtFibreMeasure hne).prob (hitHeadMixed P H S)
      ≤ (crtFibreMeasure hne).prob (fun x => ∃ e ∈ S2E, hitTuple e x) :=
    finprob_prob_mono _ _ _ hsub
  have hstep_sum : (crtFibreMeasure hne).prob (fun x => ∃ e ∈ S2E, hitTuple e x)
      ≤ ∑ e ∈ S2E, (crtFibreMeasure hne).prob (hitTuple e) :=
    finprob_prob_exists_le_sum (crtFibreMeasure hne) S2E hitTuple
  calc (crtFibreMeasure hne).prob (hitHeadMixed P H S)
      ≤ ∑ e ∈ S2E, (crtFibreMeasure hne).prob (hitTuple e) := le_trans hstep_mono hstep_sum
    _ ≤ ∑ e ∈ S2E, ∏ i : Fin n, w i (e i) :=
        Finset.sum_le_sum (fun e _ => by rw [← htuple_w e]; exact htuple_prob e)
    _ = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card),
          ∑ e ∈ Finset.univ.filter (fun e : EType => supp e = J), ∏ i : Fin n, w i (e i) := by
        symm
        calc ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card),
                ∑ e ∈ Finset.univ.filter (fun e : EType => supp e = J), ∏ i : Fin n, w i (e i)
            = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card),
                ∑ e ∈ S2E.filter (fun e : EType => supp e = J), ∏ i : Fin n, w i (e i) := by
              refine Finset.sum_congr rfl ?_
              intro J hJ
              congr 1
              ext e
              simp only [S2E, Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
              constructor
              · intro h; exact ⟨by rw [h]; exact hJ, h⟩
              · intro h; exact h.2
          _ = ∑ e ∈ S2E, ∏ i : Fin n, w i (e i) := by
              refine Finset.sum_fiberwise_of_maps_to (g := supp) ?_ (fun e => ∏ i : Fin n, w i (e i))
              intro e he
              simp only [S2E, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              exact he
    _ = ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card),
          ∏ i ∈ J, ∑ k ∈ Finset.Icc 1 (H i),
            ((P i) ^ (H i - k) : ℚ) / ((primeSurvivors (P i) (H i) S).card : ℚ) := by
        refine Finset.sum_congr rfl (fun J _ => hsum_by_J J)
    _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => 2 ≤ J.card),
          ∏ i ∈ J, (1 / ((P i : ℚ) - 2)) := by
        refine Finset.sum_le_sum (fun J _ => ?_)
        refine prod_le_prod_nonneg J _ _ ?_ ?_
        · intro i _
          exact Finset.sum_nonneg (fun k _ => by positivity)
        · intro i _
          exact sum_pow_div_card_le hS (hP.1 i).1 (hP.1 i).2 (hne i)
    _ = (∏ i : Fin n, (1 + 1 / ((P i : ℚ) - 2))) - 1 - ∑ i : Fin n, 1 / ((P i : ℚ) - 2) :=
        (prod_one_add_split (fun i => 1 / ((P i : ℚ) - 2))).symm

/-- Helper: bound the union over a `{3, 5, 7}` exponent-product family on `B_3 × B_5 × B_7`. -/
private lemma prob_box357_le (H : Fin 3 → ℕ) (S : List Row)
    (hS : DistinctOddModuliGtOne S)
    (hne : ∀ i : Fin 3, 0 < (primeSurvivors (headPrimes357 i) (H i) S).card)
    (I3 I5 I7 : Finset ℕ)
    (hI3 : ∀ a ∈ I3, a ≤ H 0) (hI5 : ∀ b ∈ I5, b ≤ H 1) (hI7 : ∀ k ∈ I7, k ≤ H 2) :
    (crtFibreMeasure hne).prob (fun x =>
      ∃ c ∈ S,
        (∃ a ∈ I3, ∃ b ∈ I5, ∃ k ∈ I7, c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧
        rowActiveOnFibre headPrimes357 H S c x)
    ≤ (∑ a ∈ I3, (if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ)))
      * (∑ b ∈ I5, (if b = 0 then (1 : ℚ) else ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ)))
      * (∑ k ∈ I7, (if k = 0 then (1 : ℚ) else ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ))) := by
  let T := I3 ×ˢ (I5 ×ˢ I7)
  let hitT : (ℕ × ℕ × ℕ) → (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop :=
    fun t x => ∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * 7 ^ t.2.2 ∧ rowActiveOnFibre headPrimes357 H S c x
  have hsub : ∀ x,
      (∃ c ∈ S, (∃ a ∈ I3, ∃ b ∈ I5, ∃ k ∈ I7, c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧
        rowActiveOnFibre headPrimes357 H S c x) →
      ∃ t ∈ T, hitT t x := by
    rintro x ⟨c, hcS, ⟨a, ha, b, hb, k, hk, hmod⟩, hact⟩
    exact ⟨(a, b, k), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hk⟩⟩, c, hcS, hmod, hact⟩
  have ht_prob : ∀ t ∈ T,
      (crtFibreMeasure hne).prob (hitT t)
      ≤ (if t.1 = 0 then (1 : ℚ) else ((3 ^ (H 0 - t.1) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
        * (if t.2.1 = 0 then (1 : ℚ) else ((5 ^ (H 1 - t.2.1) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
        * (if t.2.2 = 0 then (1 : ℚ) else ((7 ^ (H 2 - t.2.2) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ)) := by
    intro t ht
    rcases Finset.mem_product.mp ht with ⟨ha, hbk⟩
    rcases Finset.mem_product.mp hbk with ⟨hb, hk⟩
    by_cases hex : ∃ c ∈ S, c.2 = 3 ^ t.1 * 5 ^ t.2.1 * 7 ^ t.2.2
    · rcases hex with ⟨c₀, hc₀, hmod₀⟩
      have hle_a : t.1 ≤ H 0 := hI3 t.1 ha
      have hle_b : t.2.1 ≤ H 1 := hI5 t.2.1 hb
      have hle_k : t.2.2 ≤ H 2 := hI7 t.2.2 hk
      have h3_dvd : 3 ^ t.1 ∣ c₀.2 := by rw [hmod₀]; exact ⟨5 ^ t.2.1 * 7 ^ t.2.2, by ring⟩
      have h5_dvd : 5 ^ t.2.1 ∣ c₀.2 := by rw [hmod₀]; exact ⟨3 ^ t.1 * 7 ^ t.2.2, by ring⟩
      have h7_dvd : 7 ^ t.2.2 ∣ c₀.2 := by rw [hmod₀]; exact ⟨3 ^ t.1 * 5 ^ t.2.1, by ring⟩
      have hge3 : t.1 ≤ cappedVal 3 (H 0) c₀.2 := le_cappedVal_of_dvd hle_a h3_dvd
      have hge5 : t.2.1 ≤ cappedVal 5 (H 1) c₀.2 := le_cappedVal_of_dvd hle_b h5_dvd
      have hge7 : t.2.2 ≤ cappedVal 7 (H 2) c₀.2 := le_cappedVal_of_dvd hle_k h7_dvd
      let P3 : PrimeSurv (headPrimes357 0) (H 0) S → Prop := fun y => InClass (c₀.1, 3 ^ t.1) (y.val.val : ℤ)
      let P5 : PrimeSurv (headPrimes357 1) (H 1) S → Prop := fun y => InClass (c₀.1, 5 ^ t.2.1) (y.val.val : ℤ)
      let P7 : PrimeSurv (headPrimes357 2) (H 2) S → Prop := fun y => InClass (c₀.1, 7 ^ t.2.2) (y.val.val : ℤ)
      have hmono : (crtFibreMeasure hne).prob (hitT t)
          ≤ (crtFibreMeasure hne).prob (fun x => P3 (x 0) ∧ P5 (x 1) ∧ P7 (x 2)) := by
        refine finprob_prob_mono _ _ _ ?_
        rintro x ⟨c, hc, hmod, hact⟩
        have hceq : c = c₀ := pairwise_unique_modulus hS.2 hc hc₀ (hmod.trans hmod₀.symm)
        subst hceq
        refine ⟨?_, ?_, ?_⟩
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 3 hge3)) (hact 0)
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 5 hge5)) (hact 1)
        · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 hge7)) (hact 2)
      refine le_trans hmono ?_
      unfold crtFibreMeasure
      rw [finProbPi3_prob (fun i => primeSurvProb (hne i)) P3 P5 P7]
      have hb3 : (primeSurvProb (hne 0)).prob P3
          ≤ if t.1 = 0 then 1 else ((3 ^ (H 0 - t.1) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) := by
        split_ifs
        · exact finprob_prob_le_one _ _
        · have h := primeSurvProb_inClass_raw (by decide : 0 < 3) hle_a (hne 0) c₀.1
          push_cast at h ⊢
          exact h
      have hb5 : (primeSurvProb (hne 1)).prob P5
          ≤ if t.2.1 = 0 then 1 else ((5 ^ (H 1 - t.2.1) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) := by
        split_ifs
        · exact finprob_prob_le_one _ _
        · have h := primeSurvProb_inClass_raw (by decide : 0 < 5) hle_b (hne 1) c₀.1
          push_cast at h ⊢
          exact h
      have hb7 : (primeSurvProb (hne 2)).prob P7
          ≤ if t.2.2 = 0 then 1 else ((7 ^ (H 2 - t.2.2) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) := by
        split_ifs
        · exact finprob_prob_le_one _ _
        · have h := primeSurvProb_inClass_raw (by decide : 0 < 7) hle_k (hne 2) c₀.1
          push_cast at h ⊢
          exact h
      have hnn3 := finprob_prob_nonneg (primeSurvProb (hne 0)) P3
      have hnn5 := finprob_prob_nonneg (primeSurvProb (hne 1)) P5
      have hnn7 := finprob_prob_nonneg (primeSurvProb (hne 2)) P7
      have hrb3 : 0 ≤ (if t.1 = 0 then (1 : ℚ) else ((3 ^ (H 0 - t.1) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ)) := by
        split_ifs <;> positivity
      have hrb5 : 0 ≤ (if t.2.1 = 0 then (1 : ℚ) else ((5 ^ (H 1 - t.2.1) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ)) := by
        split_ifs <;> positivity
      exact mul_le_mul (mul_le_mul hb3 hb5 hnn5 hrb3) hb7 hnn7 (mul_nonneg hrb3 hrb5)
    · have hzero : (crtFibreMeasure hne).prob (hitT t) = 0 := by
        unfold FinProb.prob
        refine Finset.sum_eq_zero ?_
        intro x hx
        exfalso
        rcases (Finset.mem_filter.mp hx).2 with ⟨c, hc, hmod, _⟩
        exact hex ⟨c, hc, hmod⟩
      rw [hzero]
      have h1 : 0 ≤ (if t.1 = 0 then (1 : ℚ) else ((3 ^ (H 0 - t.1) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ)) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if t.2.1 = 0 then (1 : ℚ) else ((5 ^ (H 1 - t.2.1) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ)) := by
        split_ifs <;> positivity
      have h3 : 0 ≤ (if t.2.2 = 0 then (1 : ℚ) else ((7 ^ (H 2 - t.2.2) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ)) := by
        split_ifs <;> positivity
      exact mul_nonneg (mul_nonneg h1 h2) h3
  calc (crtFibreMeasure hne).prob _
      ≤ (crtFibreMeasure hne).prob (fun x => ∃ t ∈ T, hitT t x) := finprob_prob_mono _ _ _ hsub
    _ ≤ ∑ t ∈ T, (crtFibreMeasure hne).prob (hitT t) := finprob_prob_exists_le_sum _ _ _
    _ ≤ ∑ t ∈ T,
          (if t.1 = 0 then (1 : ℚ) else ((3 ^ (H 0 - t.1) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          * (if t.2.1 = 0 then (1 : ℚ) else ((5 ^ (H 1 - t.2.1) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          * (if t.2.2 = 0 then (1 : ℚ) else ((7 ^ (H 2 - t.2.2) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ)) :=
        Finset.sum_le_sum ht_prob
    _ = _ := by
        simp only [T, Finset.sum_product]
        have hfactor :
            ∀ (f g h : ℕ → ℚ),
              (∑ a ∈ I3, ∑ b ∈ I5, ∑ k ∈ I7, f a * g b * h k)
              = (∑ a ∈ I3, f a) * (∑ b ∈ I5, g b) * (∑ k ∈ I7, h k) := by
          intro f g h
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum, Finset.sum_mul]
        exact hfactor _ _ _

private lemma head357_bilinear_bound (H : Fin 3 → ℕ) (S : List Row)
    (hS : DistinctOddModuliGtOne S)
    (hne : ∀ i : Fin 3, 0 < (primeSurvivors (headPrimes357 i) (H i) S).card) :
    (crtFibreMeasure hne).prob (hitHeadMixed headPrimes357 H S) ≤ 28 / 45 := by
  have hP357 : ValidHeadPrimes headPrimes357 := fixture_valid_head_primes_357
  have hsum5 : (∑ b ∈ Finset.Icc 1 (H 1),
      ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ)) ≤ 1 / 3 := by
    have h := sum_pow_div_card_le hS (by norm_num : Nat.Prime 5) (by decide) (hne 1)
    norm_num at h ⊢
    exact h
  have hsum7 : (∑ k ∈ Finset.Icc 1 (H 2),
      ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ)) ≤ 1 / 5 := by
    have h := sum_pow_div_card_le hS (by norm_num : Nat.Prime 7) (by decide) (hne 2)
    norm_num at h ⊢
    exact h
  have hsum3_all : (∑ a ∈ Finset.Icc 1 (H 0),
      ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ)) ≤ 1 := by
    have h := sum_pow_div_card_le hS (by norm_num : Nat.Prime 3) (by decide) (hne 0)
    norm_num at h ⊢
    exact h
  have hsum3_ge2 : (∑ a ∈ Finset.Icc 2 (H 0),
      ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ)) ≤ 1 / 3 :=
    sum_p3_ge2_div_card_le hS (hne 0)
  have hsum5_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hsum7_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hsum3_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  -- Helper classifying every `{3, 5, 7}`-mixed row into its `(a, b, k)` exponents
  have hclassify : ∀ c ∈ S, isHeadMixedRow headPrimes357 H c →
      ∃ a ≤ H 0, ∃ b ≤ H 1, ∃ k ≤ H 2,
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k ∧
        ((1 ≤ a ∧ 1 ≤ b ∧ k = 0) ∨ (1 ≤ a ∧ b = 0 ∧ 1 ≤ k) ∨
         (a = 0 ∧ 1 ≤ b ∧ 1 ≤ k) ∨ (1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ k)) := by
    intro c hcS ⟨hsupp, hnot_pure⟩
    have hc0 : c.2 ≠ 0 := by have := (hS.1 c hcS).1; omega
    have hspec := extPart_spec hP357 (fun i => Nat.coprime_one_right (headPrimes357 i)) hc0
      (by rw [mul_one]; exact hsupp)
    have hext1 : extPart headPrimes357 H c.2 = 1 := hspec.2.2.2.mp hsupp
    have hc_eq : c.2 = headPart headPrimes357 H c.2 := by
      conv_lhs => rw [hspec.1, hext1, mul_one]
    unfold headPart at hc_eq
    rw [Fin.prod_univ_three] at hc_eq
    dsimp only [headPrimes357] at hc_eq
    set a := cappedVal 3 (H 0) c.2
    set b := cappedVal 5 (H 1) c.2
    set k := cappedVal 7 (H 2) c.2
    have ha : a ≤ H 0 := cappedVal_le 3 (H 0) c.2
    have hb : b ≤ H 1 := cappedVal_le 5 (H 1) c.2
    have hk : k ≤ H 2 := cappedVal_le 7 (H 2) c.2
    refine ⟨a, ha, b, hb, k, hk, hc_eq, ?_⟩
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> by_cases hk0 : k = 0
    · exfalso; rw [ha0, hb0, hk0] at hc_eq; have := (hS.1 c hcS).1; omega
    · exfalso; rw [ha0, hb0] at hc_eq; simp only [pow_zero, one_mul] at hc_eq
      exact hnot_pure ⟨2, k, Finset.mem_Icc.mpr ⟨by omega, hk⟩, hc_eq⟩
    · exfalso; rw [ha0, hk0] at hc_eq; simp only [pow_zero, one_mul, mul_one] at hc_eq
      exact hnot_pure ⟨1, b, Finset.mem_Icc.mpr ⟨by omega, hb⟩, hc_eq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha0, by omega, by omega⟩))
    · exfalso; rw [hb0, hk0] at hc_eq; simp only [pow_zero, mul_one] at hc_eq
      exact hnot_pure ⟨0, a, Finset.mem_Icc.mpr ⟨by omega, ha⟩, hc_eq⟩
    · exact Or.inr (Or.inl ⟨by omega, hb0, by omega⟩)
    · exact Or.inl ⟨by omega, by omega, hk0⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  -- Common bounds for `{5, 7}` and `{3, 5, 7}`
  let E57 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
    ∃ c ∈ S, (∃ a ∈ ({0} : Finset ℕ), ∃ b ∈ Finset.Icc 1 (H 1), ∃ k ∈ Finset.Icc 1 (H 2),
      c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
  have hE57 : (crtFibreMeasure hne).prob E57 ≤ 1 / 15 := by
    have h := prob_box357_le H S hS hne {0} (Finset.Icc 1 (H 1)) (Finset.Icc 1 (H 2))
      (by simp) (fun _ hb => (Finset.mem_Icc.mp hb).2) (fun _ hk => (Finset.mem_Icc.mp hk).2)
    have hs5 : (∑ b ∈ Finset.Icc 1 (H 1),
        if b = 0 then (1 : ℚ) else ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
        = ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
      Finset.sum_congr rfl (fun b hb => by have hne0 : b ≠ 0 := (by have := (Finset.mem_Icc.mp hb).1; omega); simp only [hne0, ↓reduceIte])
    have hs7 : (∑ k ∈ Finset.Icc 1 (H 2),
        if k = 0 then (1 : ℚ) else ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ))
        = ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
      Finset.sum_congr rfl (fun k hk => by have hne0 : k ≠ 0 := (by have := (Finset.mem_Icc.mp hk).1; omega); simp only [hne0, ↓reduceIte])
    simp only [Finset.sum_singleton, ↓reduceIte, one_mul, hs5, hs7] at h
    exact le_trans h (by nlinarith)
  -- Case split: `1 ≤ H 0 ∧ ∃ c₀ ∈ S, c₀.2 = 3` vs otherwise!
  by_cases hcase : 1 ≤ H 0 ∧ ∃ c₀ ∈ S, c₀.2 = 3
  · rcases hcase with ⟨hH0_pos, ⟨c₀, hc₀S, hc₀_mod⟩⟩
    -- Case A (`3 ∈ S` and `1 ≤ H 0`): Bilinear mod-3 branch bound on `a = 1` + remaining 4 families!
    let Ea1 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, ((∃ b ∈ Finset.Icc 1 (H 1), c.2 = 3 * 5 ^ b) ∨
        (∃ k ∈ Finset.Icc 1 (H 2), c.2 = 3 * 7 ^ k)) ∧ rowActiveOnFibre headPrimes357 H S c x
    let E35_ge2 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, (∃ a ∈ Finset.Icc 2 (H 0), ∃ b ∈ Finset.Icc 1 (H 1), ∃ k ∈ ({0} : Finset ℕ),
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
    let E37_ge2 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, (∃ a ∈ Finset.Icc 2 (H 0), ∃ b ∈ ({0} : Finset ℕ), ∃ k ∈ Finset.Icc 1 (H 2),
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
    let E357 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, (∃ a ∈ Finset.Icc 1 (H 0), ∃ b ∈ Finset.Icc 1 (H 1), ∃ k ∈ Finset.Icc 1 (H 2),
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
    have hcover_5 : ∀ x, hitHeadMixed headPrimes357 H S x →
        Ea1 x ∨ (E35_ge2 x ∨ (E37_ge2 x ∨ (E57 x ∨ E357 x))) := by
      rintro x ⟨c, hcS, hmix, hact⟩
      rcases hclassify c hcS hmix with ⟨a, ha, b, hb, k, hk, hmod, hcases⟩
      rcases hcases with ⟨ha1, hb1, rfl⟩ | ⟨ha1, rfl, hk1⟩ | ⟨rfl, hb1, hk1⟩ | ⟨ha1, hb1, hk1⟩
      · by_cases ha_eq1 : a = 1
        · subst ha_eq1
          exact Or.inl ⟨c, hcS, Or.inl ⟨b, Finset.mem_Icc.mpr ⟨hb1, hb⟩, by simpa using hmod⟩, hact⟩
        · exact Or.inr (Or.inl ⟨c, hcS,
            ⟨a, Finset.mem_Icc.mpr ⟨by omega, ha⟩, b, Finset.mem_Icc.mpr ⟨hb1, hb⟩,
             0, by simp, hmod⟩, hact⟩)
      · by_cases ha_eq1 : a = 1
        · subst ha_eq1
          exact Or.inl ⟨c, hcS, Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, by simpa using hmod⟩, hact⟩
        · exact Or.inr (Or.inr (Or.inl ⟨c, hcS,
            ⟨a, Finset.mem_Icc.mpr ⟨by omega, ha⟩, 0, by simp,
             k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, hmod⟩, hact⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hcS,
          ⟨0, by simp, b, Finset.mem_Icc.mpr ⟨hb1, hb⟩, k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, hmod⟩, hact⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hcS,
          ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha⟩, b, Finset.mem_Icc.mpr ⟨hb1, hb⟩,
           k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, hmod⟩, hact⟩)))
    have hE35_ge2 : (crtFibreMeasure hne).prob E35_ge2 ≤ 1 / 9 := by
      have h := prob_box357_le H S hS hne (Finset.Icc 2 (H 0)) (Finset.Icc 1 (H 1)) {0}
        (fun _ ha => (Finset.mem_Icc.mp ha).2) (fun _ hb => (Finset.mem_Icc.mp hb).2) (by simp)
      have hs3 : (∑ a ∈ Finset.Icc 2 (H 0),
          if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          = ∑ a ∈ Finset.Icc 2 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_congr rfl (fun a ha => by have hne0 : a ≠ 0 := (by have := (Finset.mem_Icc.mp ha).1; omega); simp only [hne0, ↓reduceIte])
      have hs5 : (∑ b ∈ Finset.Icc 1 (H 1),
          if b = 0 then (1 : ℚ) else ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          = ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
        Finset.sum_congr rfl (fun b hb => by have hne0 : b ≠ 0 := (by have := (Finset.mem_Icc.mp hb).1; omega); simp only [hne0, ↓reduceIte])
      simp only [Finset.sum_singleton, ↓reduceIte, mul_one, hs3, hs5] at h
      have h3nn : 0 ≤ ∑ a ∈ Finset.Icc 2 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      exact le_trans h (by nlinarith)
    have hE37_ge2 : (crtFibreMeasure hne).prob E37_ge2 ≤ 1 / 15 := by
      have h := prob_box357_le H S hS hne (Finset.Icc 2 (H 0)) {0} (Finset.Icc 1 (H 2))
        (fun _ ha => (Finset.mem_Icc.mp ha).2) (by simp) (fun _ hk => (Finset.mem_Icc.mp hk).2)
      have hs3 : (∑ a ∈ Finset.Icc 2 (H 0),
          if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          = ∑ a ∈ Finset.Icc 2 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_congr rfl (fun a ha => by have hne0 : a ≠ 0 := (by have := (Finset.mem_Icc.mp ha).1; omega); simp only [hne0, ↓reduceIte])
      have hs7 : (∑ k ∈ Finset.Icc 1 (H 2),
          if k = 0 then (1 : ℚ) else ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ))
          = ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
        Finset.sum_congr rfl (fun k hk => by have hne0 : k ≠ 0 := (by have := (Finset.mem_Icc.mp hk).1; omega); simp only [hne0, ↓reduceIte])
      simp only [Finset.sum_singleton, ↓reduceIte, mul_one, hs3, hs7] at h
      have h3nn : 0 ≤ ∑ a ∈ Finset.Icc 2 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      exact le_trans h (by nlinarith)
    have hE357 : (crtFibreMeasure hne).prob E357 ≤ 1 / 15 := by
      have h := prob_box357_le H S hS hne (Finset.Icc 1 (H 0)) (Finset.Icc 1 (H 1)) (Finset.Icc 1 (H 2))
        (fun _ ha => (Finset.mem_Icc.mp ha).2) (fun _ hb => (Finset.mem_Icc.mp hb).2)
        (fun _ hk => (Finset.mem_Icc.mp hk).2)
      have hs3 : (∑ a ∈ Finset.Icc 1 (H 0),
          if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          = ∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_congr rfl (fun a ha => by have hne0 : a ≠ 0 := (by have := (Finset.mem_Icc.mp ha).1; omega); simp only [hne0, ↓reduceIte])
      have hs5 : (∑ b ∈ Finset.Icc 1 (H 1),
          if b = 0 then (1 : ℚ) else ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          = ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
        Finset.sum_congr rfl (fun b hb => by have hne0 : b ≠ 0 := (by have := (Finset.mem_Icc.mp hb).1; omega); simp only [hne0, ↓reduceIte])
      have hs7 : (∑ k ∈ Finset.Icc 1 (H 2),
          if k = 0 then (1 : ℚ) else ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ))
          = ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
        Finset.sum_congr rfl (fun k hk => by have hne0 : k ≠ 0 := (by have := (Finset.mem_Icc.mp hk).1; omega); simp only [hne0, ↓reduceIte])
      rw [hs3, hs5, hs7] at h
      have h12 : (∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          * (∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          ≤ 1 / 3 := by nlinarith
      have h12_nn : 0 ≤ (∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          * (∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ)) :=
        mul_nonneg hsum3_nn hsum5_nn
      exact le_trans h (by nlinarith)
    -- Bilinear mod-3 branch bound on `Ea1`: `≤ 14/45`!
    let rR : ℤ := c₀.1 + 1
    let rB : ℤ := c₀.1 + 2
    let BR : PrimeSurv 3 (H 0) S → Prop := fun t3 => InClass (rR, 3) (t3.val.val : ℤ)
    let BB : PrimeSurv 3 (H 0) S → Prop := fun t3 => InClass (rB, 3) (t3.val.val : ℤ)
    have hB_part : ∀ t3 : PrimeSurv 3 (H 0) S, (BR t3 ∨ BB t3) ∧ ¬ (BR t3 ∧ BB t3) := by
      intro t3
      have hnot0 : ¬ InClass c₀ (t3.val.val : ℤ) := by
        have hsurv := (Finset.mem_filter.mp t3.property).2 c₀ hc₀S
        exact fun hinc => hsurv ⟨⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hH0_pos⟩, by simpa using hc₀_mod⟩, hinc⟩
      unfold InClass at hnot0
      rw [hc₀_mod] at hnot0
      dsimp only [BR, BB, InClass, rR, rB]
      constructor <;> omega
    let UR : PrimeSurv 5 (H 1) S → Prop := fun t5 =>
      ∃ b ∈ Finset.Icc 1 (H 1), ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rR ∧
        InClass (c.1, 5 ^ b) (t5.val.val : ℤ)
    let UB : PrimeSurv 5 (H 1) S → Prop := fun t5 =>
      ∃ b ∈ Finset.Icc 1 (H 1), ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rB ∧
        InClass (c.1, 5 ^ b) (t5.val.val : ℤ)
    let VR : PrimeSurv 7 (H 2) S → Prop := fun t7 =>
      ∃ k ∈ Finset.Icc 1 (H 2), ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rR ∧
        InClass (c.1, 7 ^ k) (t7.val.val : ℤ)
    let VB : PrimeSurv 7 (H 2) S → Prop := fun t7 =>
      ∃ k ∈ Finset.Icc 1 (H 2), ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rB ∧
        InClass (c.1, 7 ^ k) (t7.val.val : ℤ)
    let ν3 : FinProb (PrimeSurv 3 (H 0) S) := primeSurvProb (hne 0)
    let ν5 : FinProb (PrimeSurv 5 (H 1) S) := primeSurvProb (hne 1)
    let ν7 : FinProb (PrimeSurv 7 (H 2) S) := primeSurvProb (hne 2)
    set pR := ν3.prob BR
    set pB := ν3.prob BB
    set uR := ν5.prob UR
    set uB := ν5.prob UB
    set vR := ν7.prob VR
    set vB := ν7.prob VB
    have hpR0 : 0 ≤ pR := finprob_prob_nonneg ν3 BR
    have hpB0 : 0 ≤ pB := finprob_prob_nonneg ν3 BB
    have hpSum : pR + pB = 1 := by
      have hdisj : ν3.prob (fun t3 => BR t3 ∧ BB t3) = 0 := by
        unfold FinProb.prob
        refine Finset.sum_eq_zero (fun t3 ht3 => False.elim ((hB_part t3).2 (Finset.mem_filter.mp ht3).2))
      have hunion : ν3.prob (fun t3 => BR t3 ∨ BB t3) = 1 := by
        unfold FinProb.prob
        have hf : Finset.univ.filter (fun t3 => BR t3 ∨ BB t3) = Finset.univ := by
          ext t3; simp [(hB_part t3).1]
        rw [hf]
        exact ν3.sum_eq_one
      have heq := finprob_prob_or_eq ν3 BR BB
      linarith
    have hcap3 := (prime_survivor_cap_proof S hS).1 3 (H 0) (by norm_num) (by decide)
    have hpR_le : pR ≤ 2 / 3 := by
      have h := hcap3.2.1 (hne 0) 1 hH0_pos rR
      norm_num at h
      exact h
    have hpB_le : pB ≤ 2 / 3 := by
      have h := hcap3.2.1 (hne 0) 1 hH0_pos rB
      norm_num at h
      exact h
    have huR0 : 0 ≤ uR := finprob_prob_nonneg ν5 UR
    have huB0 : 0 ≤ uB := finprob_prob_nonneg ν5 UB
    have hvR0 : 0 ≤ vR := finprob_prob_nonneg ν7 VR
    have hvB0 : 0 ≤ vB := finprob_prob_nonneg ν7 VB
    have huSum : uR + uB ≤ 1 / 3 := by
      have hR_le : uR ≤ ∑ b ∈ Finset.Icc 1 (H 1),
          ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ)) :=
        finprob_prob_exists_le_sum ν5 (Finset.Icc 1 (H 1)) _
      have hB_le : uB ≤ ∑ b ∈ Finset.Icc 1 (H 1),
          ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ)) :=
        finprob_prob_exists_le_sum ν5 (Finset.Icc 1 (H 1)) _
      have hpair : ∀ b ∈ Finset.Icc 1 (H 1),
          ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ))
          + ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ))
          ≤ ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) := by
        intro b hb
        have hbh : b ≤ H 1 := (Finset.mem_Icc.mp hb).2
        by_cases hex : ∃ c ∈ S, c.2 = 3 * 5 ^ b
        · rcases hex with ⟨c₁, hc₁, hmod₁⟩
          have hnot_both : ¬ (InClass (c₁.1, 3) rR ∧ InClass (c₁.1, 3) rB) := by
            dsimp only [InClass, rR, rB]
            omega
          by_cases h1R : InClass (c₁.1, 3) rR
          · have h1B : ¬ InClass (c₁.1, 3) rB := fun h => hnot_both ⟨h1R, h⟩
            have hzeroB : ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ)) = 0 := by
              unfold FinProb.prob
              refine Finset.sum_eq_zero (fun t5 ht5 => ?_)
              exfalso
              rcases (Finset.mem_filter.mp ht5).2 with ⟨c, hc, hmod, hB, _⟩
              have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
              subst hceq
              exact h1B hB
            rw [hzeroB, add_zero]
            refine le_trans (finprob_prob_mono ν5 _ (fun t5 => InClass (c₁.1, 5 ^ b) (t5.val.val : ℤ)) ?_)
              (by simpa [ν5] using primeSurvProb_inClass_raw (by decide : 0 < 5) hbh (hne 1) c₁.1)
            rintro t5 ⟨c, hc, hmod, _, hinc⟩
            have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
            subst hceq
            exact hinc
          · have hzeroR : ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ)) = 0 := by
              unfold FinProb.prob
              refine Finset.sum_eq_zero (fun t5 ht5 => ?_)
              exfalso
              rcases (Finset.mem_filter.mp ht5).2 with ⟨c, hc, hmod, hR, _⟩
              have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
              subst hceq
              exact h1R hR
            rw [hzeroR, zero_add]
            refine le_trans (finprob_prob_mono ν5 _ (fun t5 => InClass (c₁.1, 5 ^ b) (t5.val.val : ℤ)) ?_)
              (by simpa [ν5] using primeSurvProb_inClass_raw (by decide : 0 < 5) hbh (hne 1) c₁.1)
            rintro t5 ⟨c, hc, hmod, _, hinc⟩
            have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
            subst hceq
            exact hinc
        · have hz1 : ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ)) = 0 := by
            unfold FinProb.prob
            refine Finset.sum_eq_zero (fun _ ht => False.elim (by rcases (Finset.mem_filter.mp ht).2 with ⟨c, hc, hm, _⟩; exact hex ⟨c, hc, hm⟩))
          have hz2 : ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ)) = 0 := by
            unfold FinProb.prob
            refine Finset.sum_eq_zero (fun _ ht => False.elim (by rcases (Finset.mem_filter.mp ht).2 with ⟨c, hc, hm, _⟩; exact hex ⟨c, hc, hm⟩))
          rw [hz1, hz2, add_zero]
          positivity
      calc uR + uB
          ≤ ∑ b ∈ Finset.Icc 1 (H 1),
              (ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ))
              + ν5.prob (fun t5 => ∃ c ∈ S, c.2 = 3 * 5 ^ b ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 5 ^ b) (t5.val.val : ℤ))) := by
            rw [Finset.sum_add_distrib]; linarith
        _ ≤ ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
            Finset.sum_le_sum hpair
        _ ≤ 1 / 3 := hsum5
    have hvSum : vR + vB ≤ 1 / 5 := by
      have hR_le : vR ≤ ∑ k ∈ Finset.Icc 1 (H 2),
          ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ)) :=
        finprob_prob_exists_le_sum ν7 (Finset.Icc 1 (H 2)) _
      have hB_le : vB ≤ ∑ k ∈ Finset.Icc 1 (H 2),
          ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ)) :=
        finprob_prob_exists_le_sum ν7 (Finset.Icc 1 (H 2)) _
      have hpair : ∀ k ∈ Finset.Icc 1 (H 2),
          ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ))
          + ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ))
          ≤ ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) := by
        intro k hk
        have hkh : k ≤ H 2 := (Finset.mem_Icc.mp hk).2
        by_cases hex : ∃ c ∈ S, c.2 = 3 * 7 ^ k
        · rcases hex with ⟨c₁, hc₁, hmod₁⟩
          have hnot_both : ¬ (InClass (c₁.1, 3) rR ∧ InClass (c₁.1, 3) rB) := by
            dsimp only [InClass, rR, rB]
            omega
          by_cases h1R : InClass (c₁.1, 3) rR
          · have h1B : ¬ InClass (c₁.1, 3) rB := fun h => hnot_both ⟨h1R, h⟩
            have hzeroB : ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ)) = 0 := by
              unfold FinProb.prob
              refine Finset.sum_eq_zero (fun t7 ht7 => ?_)
              exfalso
              rcases (Finset.mem_filter.mp ht7).2 with ⟨c, hc, hmod, hB, _⟩
              have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
              subst hceq
              exact h1B hB
            rw [hzeroB, add_zero]
            refine le_trans (finprob_prob_mono ν7 _ (fun t7 => InClass (c₁.1, 7 ^ k) (t7.val.val : ℤ)) ?_)
              (by simpa [ν7] using primeSurvProb_inClass_raw (by decide : 0 < 7) hkh (hne 2) c₁.1)
            rintro t7 ⟨c, hc, hmod, _, hinc⟩
            have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
            subst hceq
            exact hinc
          · have hzeroR : ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ)) = 0 := by
              unfold FinProb.prob
              refine Finset.sum_eq_zero (fun t7 ht7 => ?_)
              exfalso
              rcases (Finset.mem_filter.mp ht7).2 with ⟨c, hc, hmod, hR, _⟩
              have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
              subst hceq
              exact h1R hR
            rw [hzeroR, zero_add]
            refine le_trans (finprob_prob_mono ν7 _ (fun t7 => InClass (c₁.1, 7 ^ k) (t7.val.val : ℤ)) ?_)
              (by simpa [ν7] using primeSurvProb_inClass_raw (by decide : 0 < 7) hkh (hne 2) c₁.1)
            rintro t7 ⟨c, hc, hmod, _, hinc⟩
            have hceq := pairwise_unique_modulus hS.2 hc hc₁ (hmod.trans hmod₁.symm)
            subst hceq
            exact hinc
        · have hz1 : ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ)) = 0 := by
            unfold FinProb.prob
            refine Finset.sum_eq_zero (fun _ ht => False.elim (by rcases (Finset.mem_filter.mp ht).2 with ⟨c, hc, hm, _⟩; exact hex ⟨c, hc, hm⟩))
          have hz2 : ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ)) = 0 := by
            unfold FinProb.prob
            refine Finset.sum_eq_zero (fun _ ht => False.elim (by rcases (Finset.mem_filter.mp ht).2 with ⟨c, hc, hm, _⟩; exact hex ⟨c, hc, hm⟩))
          rw [hz1, hz2, add_zero]
          positivity
      calc vR + vB
          ≤ ∑ k ∈ Finset.Icc 1 (H 2),
              (ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rR ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ))
              + ν7.prob (fun t7 => ∃ c ∈ S, c.2 = 3 * 7 ^ k ∧ InClass (c.1, 3) rB ∧ InClass (c.1, 7 ^ k) (t7.val.val : ℤ))) := by
            rw [Finset.sum_add_distrib]; linarith
        _ ≤ ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
            Finset.sum_le_sum hpair
        _ ≤ 1 / 5 := hsum7
    -- Show `Ea1 x` implies `(BR (x 0) ∧ (UR (x 1) ∨ VR (x 2))) ∨ (BB (x 0) ∧ (UB (x 1) ∨ VB (x 2)))`
    have hEa1_sub : ∀ x, Ea1 x →
        (BR (x 0) ∧ (UR (x 1) ∨ VR (x 2))) ∨ (BB (x 0) ∧ (UB (x 1) ∨ VB (x 2))) := by
      rintro x ⟨c, hcS, hmod_or, hact⟩
      have h3_act : InClass (c.1, 3) ((x 0).val.val : ℤ) := by
        have h3_dvd : 3 ^ 1 ∣ c.2 := by
          rcases hmod_or with ⟨b, _, hmod⟩ | ⟨k, _, hmod⟩
          · rw [hmod]; exact ⟨5 ^ b, by ring⟩
          · rw [hmod]; exact ⟨7 ^ k, by ring⟩
        have hge1 : 1 ≤ cappedVal 3 (H 0) c.2 := le_cappedVal_of_dvd hH0_pos h3_dvd
        have h := hact 0
        unfold InClass
        dsimp only
        simpa [headPrimes357] using
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 3 hge1)) h
      rcases (hB_part (x 0)).1 with hR | hB
      · refine Or.inl ⟨hR, ?_⟩
        have hcR : InClass (c.1, 3) rR := by
          dsimp only [BR] at hR
          unfold InClass at h3_act hR ⊢
          dsimp only at h3_act hR ⊢
          have : rR - c.1 = ((x 0).val.val - c.1) - ((x 0).val.val - rR) := by ring
          rw [this]
          exact dvd_sub h3_act hR
        rcases hmod_or with ⟨b, hb, hmod⟩ | ⟨k, hk, hmod⟩
        · refine Or.inl ⟨b, hb, c, hcS, hmod, hcR, ?_⟩
          have h5_dvd : 5 ^ b ∣ c.2 := by rw [hmod]; exact ⟨3, by ring⟩
          have hge := le_cappedVal_of_dvd (Finset.mem_Icc.mp hb).2 h5_dvd
          exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 5 hge)) (hact 1)
        · refine Or.inr ⟨k, hk, c, hcS, hmod, hcR, ?_⟩
          have h7_dvd : 7 ^ k ∣ c.2 := by rw [hmod]; exact ⟨3, by ring⟩
          have hge := le_cappedVal_of_dvd (Finset.mem_Icc.mp hk).2 h7_dvd
          exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 hge)) (hact 2)
      · refine Or.inr ⟨hB, ?_⟩
        have hcB : InClass (c.1, 3) rB := by
          dsimp only [BB] at hB
          unfold InClass at h3_act hB ⊢
          dsimp only at h3_act hB ⊢
          have : rB - c.1 = ((x 0).val.val - c.1) - ((x 0).val.val - rB) := by ring
          rw [this]
          exact dvd_sub h3_act hB
        rcases hmod_or with ⟨b, hb, hmod⟩ | ⟨k, hk, hmod⟩
        · refine Or.inl ⟨b, hb, c, hcS, hmod, hcB, ?_⟩
          have h5_dvd : 5 ^ b ∣ c.2 := by rw [hmod]; exact ⟨3, by ring⟩
          have hge := le_cappedVal_of_dvd (Finset.mem_Icc.mp hb).2 h5_dvd
          exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 5 hge)) (hact 1)
        · refine Or.inr ⟨k, hk, c, hcS, hmod, hcB, ?_⟩
          have h7_dvd : 7 ^ k ∣ c.2 := by rw [hmod]; exact ⟨3, by ring⟩
          have hge := le_cappedVal_of_dvd (Finset.mem_Icc.mp hk).2 h7_dvd
          exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 hge)) (hact 2)
    -- Compute exact product probabilities of `BR ∧ (UR ∨ VR)` and `BB ∧ (UB ∨ VB)`
    have hprod_branch : ∀ (B3 : PrimeSurv (headPrimes357 0) (H 0) S → Prop) [DecidablePred B3]
        (U5 : PrimeSurv (headPrimes357 1) (H 1) S → Prop) [DecidablePred U5]
        (V7 : PrimeSurv (headPrimes357 2) (H 2) S → Prop) [DecidablePred V7],
        (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ (U5 (x 1) ∨ V7 (x 2)))
        = (primeSurvProb (hne 0)).prob B3 *
            ((primeSurvProb (hne 1)).prob U5 + (primeSurvProb (hne 2)).prob V7
              - (primeSurvProb (hne 1)).prob U5 * (primeSurvProb (hne 2)).prob V7) := by
      intro B3 _ U5 _ V7 _
      have hor : (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ (U5 (x 1) ∨ V7 (x 2)))
          = (crtFibreMeasure hne).prob (fun x => (B3 (x 0) ∧ U5 (x 1)) ∨ (B3 (x 0) ∧ V7 (x 2))) := by
        unfold FinProb.prob
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_or_left]
      rw [hor, finprob_prob_or_eq]
      have h1 : (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ U5 (x 1))
          = (primeSurvProb (hne 0)).prob B3 * (primeSurvProb (hne 1)).prob U5 := by
        have heq : (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ U5 (x 1))
            = (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ U5 (x 1) ∧ True) := by
          unfold FinProb.prob; congr 1; ext x; simp
        rw [heq]
        unfold crtFibreMeasure
        rw [finProbPi3_prob (fun i => primeSurvProb (hne i)) B3 U5 (fun _ => True)]
        have htrue : (primeSurvProb (hne 2)).prob (fun _ => True) = 1 := by
          unfold FinProb.prob
          rw [Finset.filter_true]
          exact (primeSurvProb (hne 2)).sum_eq_one
        rw [htrue, mul_one]
      have h2 : (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ V7 (x 2))
          = (primeSurvProb (hne 0)).prob B3 * (primeSurvProb (hne 2)).prob V7 := by
        have heq : (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ V7 (x 2))
            = (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ True ∧ V7 (x 2)) := by
          unfold FinProb.prob; congr 1; ext x; simp
        rw [heq]
        unfold crtFibreMeasure
        rw [finProbPi3_prob (fun i => primeSurvProb (hne i)) B3 (fun _ => True) V7]
        have htrue : (primeSurvProb (hne 1)).prob (fun _ => True) = 1 := by
          unfold FinProb.prob
          rw [Finset.filter_true]
          exact (primeSurvProb (hne 1)).sum_eq_one
        rw [htrue, mul_one]
      have h3 : (crtFibreMeasure hne).prob (fun x => (B3 (x 0) ∧ U5 (x 1)) ∧ (B3 (x 0) ∧ V7 (x 2)))
          = (primeSurvProb (hne 0)).prob B3 * (primeSurvProb (hne 1)).prob U5 * (primeSurvProb (hne 2)).prob V7 := by
        have heq : (crtFibreMeasure hne).prob (fun x => (B3 (x 0) ∧ U5 (x 1)) ∧ (B3 (x 0) ∧ V7 (x 2)))
            = (crtFibreMeasure hne).prob (fun x => B3 (x 0) ∧ U5 (x 1) ∧ V7 (x 2)) := by
          unfold FinProb.prob; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [heq]
        unfold crtFibreMeasure
        exact finProbPi3_prob (fun i => primeSurvProb (hne i)) B3 U5 V7
      rw [h1, h2, h3]
      ring
    have hEa1 : (crtFibreMeasure hne).prob Ea1 ≤ 14 / 45 := by
      calc (crtFibreMeasure hne).prob Ea1
          ≤ (crtFibreMeasure hne).prob (fun x =>
              (BR (x 0) ∧ (UR (x 1) ∨ VR (x 2))) ∨ (BB (x 0) ∧ (UB (x 1) ∨ VB (x 2)))) :=
            finprob_prob_mono _ _ _ hEa1_sub
        _ ≤ (crtFibreMeasure hne).prob (fun x => BR (x 0) ∧ (UR (x 1) ∨ VR (x 2)))
            + (crtFibreMeasure hne).prob (fun x => BB (x 0) ∧ (UB (x 1) ∨ VB (x 2))) :=
            finprob_prob_or_le _ _ _
        _ = pR * (uR + vR - uR * vR) + pB * (uB + vB - uB * vB) := by
            rw [hprod_branch BR UR VR, hprod_branch BB UB VB]; rfl
        _ ≤ 14 / 45 := bilinear_mod3_core pR pB uR uB vR vB hpR0 hpB0 hpSum hpR_le hpB_le
            huR0 huB0 huSum hvR0 hvB0 hvSum
    have htot1 := finprob_prob_mono (crtFibreMeasure hne) _ _ hcover_5
    have htot2 := finprob_prob_or_le (crtFibreMeasure hne) Ea1 (fun x => E35_ge2 x ∨ (E37_ge2 x ∨ (E57 x ∨ E357 x)))
    have htot3 := finprob_prob_or_le (crtFibreMeasure hne) E35_ge2 (fun x => E37_ge2 x ∨ (E57 x ∨ E357 x))
    have htot4 := finprob_prob_or_le (crtFibreMeasure hne) E37_ge2 (fun x => E57 x ∨ E357 x)
    have htot5 := finprob_prob_or_le (crtFibreMeasure hne) E57 E357
    linarith
  · -- Case B: either `H 0 = 0` or `∀ c ∈ S, c.2 ≠ 3`! In BOTH cases `∑_{a ∈ Icc 1 (H 0)} ≤ 3/5`!
    have hsum3_le : (∑ a ∈ Finset.Icc 1 (H 0),
        ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ)) ≤ 3 / 5 := by
      by_cases hH0 : 1 ≤ H 0
      · have hno3 : ∀ c ∈ S, c.2 ≠ 3 := by
          intro c hc h3
          exact hcase ⟨hH0, c, hc, h3⟩
        exact sum_p3_no3_div_card_le hS hno3 (hne 0)
      · have hemp : Finset.Icc 1 (H 0) = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hemp]
        norm_num
    let E35 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, (∃ a ∈ Finset.Icc 1 (H 0), ∃ b ∈ Finset.Icc 1 (H 1), ∃ k ∈ ({0} : Finset ℕ),
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
    let E37 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, (∃ a ∈ Finset.Icc 1 (H 0), ∃ b ∈ ({0} : Finset ℕ), ∃ k ∈ Finset.Icc 1 (H 2),
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
    let E357 : (∀ i : Fin 3, PrimeSurv (headPrimes357 i) (H i) S) → Prop := fun x =>
      ∃ c ∈ S, (∃ a ∈ Finset.Icc 1 (H 0), ∃ b ∈ Finset.Icc 1 (H 1), ∃ k ∈ Finset.Icc 1 (H 2),
        c.2 = 3 ^ a * 5 ^ b * 7 ^ k) ∧ rowActiveOnFibre headPrimes357 H S c x
    have hcover_4 : ∀ x, hitHeadMixed headPrimes357 H S x →
        E35 x ∨ (E37 x ∨ (E57 x ∨ E357 x)) := by
      rintro x ⟨c, hcS, hmix, hact⟩
      rcases hclassify c hcS hmix with ⟨a, ha, b, hb, k, hk, hmod, hcases⟩
      rcases hcases with ⟨ha1, hb1, rfl⟩ | ⟨ha1, rfl, hk1⟩ | ⟨rfl, hb1, hk1⟩ | ⟨ha1, hb1, hk1⟩
      · exact Or.inl ⟨c, hcS, ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha⟩, b, Finset.mem_Icc.mpr ⟨hb1, hb⟩, 0, by simp, hmod⟩, hact⟩
      · exact Or.inr (Or.inl ⟨c, hcS, ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha⟩, 0, by simp, k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, hmod⟩, hact⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c, hcS, ⟨0, by simp, b, Finset.mem_Icc.mpr ⟨hb1, hb⟩, k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, hmod⟩, hact⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨c, hcS, ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha⟩, b, Finset.mem_Icc.mpr ⟨hb1, hb⟩, k, Finset.mem_Icc.mpr ⟨hk1, hk⟩, hmod⟩, hact⟩))
    have hE35 : (crtFibreMeasure hne).prob E35 ≤ (3 / 5) * (1 / 3) := by
      have h := prob_box357_le H S hS hne (Finset.Icc 1 (H 0)) (Finset.Icc 1 (H 1)) {0}
        (fun _ ha => (Finset.mem_Icc.mp ha).2) (fun _ hb => (Finset.mem_Icc.mp hb).2) (by simp)
      have hs3 : (∑ a ∈ Finset.Icc 1 (H 0),
          if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          = ∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_congr rfl (fun a ha => by have hne0 : a ≠ 0 := (by have := (Finset.mem_Icc.mp ha).1; omega); simp only [hne0, ↓reduceIte])
      have hs5 : (∑ b ∈ Finset.Icc 1 (H 1),
          if b = 0 then (1 : ℚ) else ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          = ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
        Finset.sum_congr rfl (fun b hb => by have hne0 : b ≠ 0 := (by have := (Finset.mem_Icc.mp hb).1; omega); simp only [hne0, ↓reduceIte])
      simp only [Finset.sum_singleton, ↓reduceIte, mul_one, hs3, hs5] at h
      exact le_trans h (by nlinarith)
    have hE37 : (crtFibreMeasure hne).prob E37 ≤ (3 / 5) * (1 / 5) := by
      have h := prob_box357_le H S hS hne (Finset.Icc 1 (H 0)) {0} (Finset.Icc 1 (H 2))
        (fun _ ha => (Finset.mem_Icc.mp ha).2) (by simp) (fun _ hk => (Finset.mem_Icc.mp hk).2)
      have hs3 : (∑ a ∈ Finset.Icc 1 (H 0),
          if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          = ∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_congr rfl (fun a ha => by have hne0 : a ≠ 0 := (by have := (Finset.mem_Icc.mp ha).1; omega); simp only [hne0, ↓reduceIte])
      have hs7 : (∑ k ∈ Finset.Icc 1 (H 2),
          if k = 0 then (1 : ℚ) else ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ))
          = ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
        Finset.sum_congr rfl (fun k hk => by have hne0 : k ≠ 0 := (by have := (Finset.mem_Icc.mp hk).1; omega); simp only [hne0, ↓reduceIte])
      simp only [Finset.sum_singleton, ↓reduceIte, mul_one, hs3, hs7] at h
      exact le_trans h (by nlinarith)
    have hE357 : (crtFibreMeasure hne).prob E357 ≤ (3 / 5) * (1 / 3) * (1 / 5) := by
      have h := prob_box357_le H S hS hne (Finset.Icc 1 (H 0)) (Finset.Icc 1 (H 1)) (Finset.Icc 1 (H 2))
        (fun _ ha => (Finset.mem_Icc.mp ha).2) (fun _ hb => (Finset.mem_Icc.mp hb).2)
        (fun _ hk => (Finset.mem_Icc.mp hk).2)
      have hs3 : (∑ a ∈ Finset.Icc 1 (H 0),
          if a = 0 then (1 : ℚ) else ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          = ∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ) :=
        Finset.sum_congr rfl (fun a ha => by have hne0 : a ≠ 0 := (by have := (Finset.mem_Icc.mp ha).1; omega); simp only [hne0, ↓reduceIte])
      have hs5 : (∑ b ∈ Finset.Icc 1 (H 1),
          if b = 0 then (1 : ℚ) else ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          = ∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ) :=
        Finset.sum_congr rfl (fun b hb => by have hne0 : b ≠ 0 := (by have := (Finset.mem_Icc.mp hb).1; omega); simp only [hne0, ↓reduceIte])
      have hs7 : (∑ k ∈ Finset.Icc 1 (H 2),
          if k = 0 then (1 : ℚ) else ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ))
          = ∑ k ∈ Finset.Icc 1 (H 2), ((7 ^ (H 2 - k) : ℕ) : ℚ) / ((primeSurvivors 7 (H 2) S).card : ℚ) :=
        Finset.sum_congr rfl (fun k hk => by have hne0 : k ≠ 0 := (by have := (Finset.mem_Icc.mp hk).1; omega); simp only [hne0, ↓reduceIte])
      rw [hs3, hs5, hs7] at h
      have h12 : (∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          * (∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ))
          ≤ (3 / 5) * (1 / 3) := by nlinarith
      have h12_nn : 0 ≤ (∑ a ∈ Finset.Icc 1 (H 0), ((3 ^ (H 0 - a) : ℕ) : ℚ) / ((primeSurvivors 3 (H 0) S).card : ℚ))
          * (∑ b ∈ Finset.Icc 1 (H 1), ((5 ^ (H 1 - b) : ℕ) : ℚ) / ((primeSurvivors 5 (H 1) S).card : ℚ)) :=
        mul_nonneg hsum3_nn hsum5_nn
      exact le_trans h (by nlinarith)
    have htot1 := finprob_prob_mono (crtFibreMeasure hne) _ _ hcover_4
    have htot2 := finprob_prob_or_le (crtFibreMeasure hne) E35 (fun x => E37 x ∨ (E57 x ∨ E357 x))
    have htot3 := finprob_prob_or_le (crtFibreMeasure hne) E37 (fun x => E57 x ∨ E357 x)
    have htot4 := finprob_prob_or_le (crtFibreMeasure hne) E57 E357
    linarith

private theorem head_mixed_bounds_proof : HeadMixedBoundsProp := by
  intro S hS
  refine ⟨fun P H hP hne => head_mixed_general_bound P H S hP hS hne, ?_, ?_⟩
  · intro H hne
    have h := head_mixed_general_bound headPrimes35 H S fixture_valid_head_primes_35 hS hne
    rw [Fin.prod_univ_two, Fin.sum_univ_two] at h
    dsimp only [headPrimes35] at h
    have h13 : (crtFibreMeasure hne).prob (hitHeadMixed headPrimes35 H S) ≤ 1 / 3 := by
      norm_num at h
      exact h
    have hlive : (crtFibreMeasure hne).prob (liveHeadFibre headPrimes35 H S)
        = 1 - (crtFibreMeasure hne).prob (hitHeadMixed headPrimes35 H S) :=
      finprob_prob_compl _ _
    exact ⟨h13, by linarith⟩
  · intro H hne
    have h28 := head357_bilinear_bound H S hS hne
    have hlive : (crtFibreMeasure hne).prob (liveHeadFibre headPrimes357 H S)
        = 1 - (crtFibreMeasure hne).prob (hitHeadMixed headPrimes357 H S) :=
      finprob_prob_compl _ _
    exact ⟨h28, by linarith⟩

theorem crt_covering_bridge :
    CRTPeriodFactorizationProp
    ∧ PrimeSurvivorCapProp
    ∧ CRTProductCondCapProp
    ∧ LiveFibreExteriorDecompProp
    ∧ HeadMixedBoundsProp :=
  ⟨crt_period_factorization_proof,
   prime_survivor_cap_proof,
   crt_product_cond_cap_proof,
   live_fibre_exterior_decomp_proof,
   head_mixed_bounds_proof⟩

end E7
