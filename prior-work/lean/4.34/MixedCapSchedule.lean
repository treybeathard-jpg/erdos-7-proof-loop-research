import Mathlib

open scoped BigOperators

namespace MixedCapSchedule

def bareCap (p : ℕ) : ℕ :=
  if p = 5 then 1
  else if p ≤ 11 then 2
  else if p ≤ 151 then
    3 + (if 23 < p then 1 else 0) + (if 61 < p then 1 else 0) +
      (if 113 < p then 1 else 0)
  else p.log2 - 1

def higherCap (p : ℕ) : ℕ :=
  if p = 5 then 1 else if p ≤ 11 then 2 else if p ≤ 151 then 3 else 1

def earlyCut : ℕ → ℕ
  | 11 => 1
  | 13 => 2
  | 17 | 19 => 3
  | 23 => 5
  | 29 | 31 | 37 => 7
  | 41 | 43 | 47 => 11
  | 53 | 59 | 61 | 67 | 71 => 15
  | 73 => 17
  | 79 | 83 | 89 | 97 => 23
  | _ => 0

def threshold (p : ℕ) : ℚ :=
  if p ≤ 7 then 0
  else if p ≤ 97 then (earlyCut p : ℚ) / ((p : ℚ) - 2)
  else if p ≤ 3000 then 31 / 100
  else 89 / 200

def survivor (p : ℕ) : ℚ :=
  1 - (bareCap p : ℚ) / p - (higherCap p : ℚ) / ((p : ℚ) * ((p : ℚ) - 1))

def firstCap (p : ℕ) : ℚ :=
  1 / ((p : ℚ) * survivor p * (1 - threshold p))

def depthCap (p e : ℕ) : ℚ :=
  firstCap p / (p : ℚ) ^ (e - 1)

noncomputable def cofactorCap (d : ℕ) : ℚ :=
  ∏ p ∈ d.primeFactors, depthCap p (d.factorization p)

private theorem scaled_index_le_pow (c b : ℕ) (hb : 1 ≤ b) (hbase : c * b ≤ 2 ^ b)
    (m : ℕ) (hm : b ≤ m) : c * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ n hbn ih =>
    have hn : 1 ≤ n := hb.trans hbn
    have hs : n + 1 ≤ n * 2 := by omega
    calc
      c * (n + 1) ≤ c * (n * 2) := Nat.mul_le_mul_left _ hs
      _ = c * n * 2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (n + 1) := (pow_succ (2 : ℕ) n).symm

private theorem scaled_log2_le (p c b : ℕ) (hp : 0 < p) (hb : 1 ≤ b)
    (hp2 : 2 ^ b ≤ p) (hbase : c * b ≤ 2 ^ b) : c * p.log2 ≤ p := by
  have hl : b ≤ p.log2 := (Nat.le_log2 hp.ne').mpr hp2
  exact (scaled_index_le_pow c b hb hbase p.log2 hl).trans (Nat.log2_self_le hp.ne')

private theorem tail_threshold (p : ℕ) (hp : 151 < p) :
    0 ≤ threshold p ∧ threshold p ≤ 89 / 200 := by
  unfold threshold
  rw [ite_eq_right (by omega : ¬p ≤ 7), ite_eq_right (by omega : ¬p ≤ 97)]
  split <;> norm_num

private theorem tail_survivor_lower (p B K : ℕ) (hp : 151 < p)
    (hBp : B ≤ p) (hB : 1 < B) (hK : 0 < K) (hlog : K * p.log2 ≤ p) :
    1 - 1 / (K : ℚ) - 1 / ((B : ℚ) * ((B : ℚ) - 1)) ≤ survivor p := by
  have hpQ : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hKQ : 0 < (K : ℚ) := by exact_mod_cast hK
  have hBQ : (1 : ℚ) < B := by exact_mod_cast hB
  have hBpQ : (B : ℚ) ≤ p := by exact_mod_cast hBp
  have hprod : (B : ℚ) * ((B : ℚ) - 1) ≤ (p : ℚ) * ((p : ℚ) - 1) :=
    mul_le_mul hBpQ (by linarith) (by linarith) hpQ.le
  have hbare : bareCap p ≤ p.log2 := by
    unfold bareCap
    rw [ite_eq_right (by omega : p ≠ 5), ite_eq_right (by omega : ¬p ≤ 11),
      ite_eq_right hp.not_ge]
    exact Nat.sub_le _ _
  have hscaled : K * bareCap p ≤ p := (Nat.mul_le_mul_left _ hbare).trans hlog
  have hscaledQ : (K : ℚ) * (bareCap p : ℚ) ≤ (p : ℚ) := by exact_mod_cast hscaled
  have hratio : (bareCap p : ℚ) / (p : ℚ) ≤ 1 / (K : ℚ) := by
    apply (div_le_div_iff₀ hpQ hKQ).mpr
    simpa [mul_comm] using hscaledQ
  have hratio2 :
      1 / ((p : ℚ) * ((p : ℚ) - 1)) ≤ 1 / ((B : ℚ) * ((B : ℚ) - 1)) :=
    one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) hprod
  have hb : higherCap p = 1 := by
    unfold higherCap
    rw [ite_eq_right (by omega : p ≠ 5), ite_eq_right (by omega : ¬p ≤ 11),
      ite_eq_right hp.not_ge]
  unfold survivor
  rw [hb, Nat.cast_one]
  linarith

set_option maxHeartbeats 2000000 in
private theorem head_case_check :
    ∀ p : Fin 152, 5 ≤ p.val → p.val.Prime →
      0 < survivor p.val ∧ 0 ≤ threshold p.val ∧ threshold p.val < 1 ∧
        firstCap p.val ≤ 4 / 15 ∧ (p.val ≠ 5 → firstCap p.val ≤ 3 / 14) := by
  intro p hlo hPrime
  let q := p.val
  have hhi : q ≤ 151 := Nat.le_of_lt_succ p.isLt
  change 5 ≤ q at hlo
  change q.Prime at hPrime
  change 0 < survivor q ∧ 0 ≤ threshold q ∧ threshold q < 1 ∧
    firstCap q ≤ 4 / 15 ∧ (q ≠ 5 → firstCap q ≤ 3 / 14)
  interval_cases q <;>
    norm_num [survivor, threshold, earlyCut, bareCap, higherCap, firstCap] at *

theorem tail_firstCap_lt_three_div (p : ℕ) (hp : 151 < p) :
    0 < survivor p ∧ 0 ≤ threshold p ∧ threshold p < 1 ∧ firstCap p < 3 / (p : ℚ) := by
  let L : ℚ := 1 - 1 / 16 - 1 / (151 * (151 - 1))
  have hlog : 16 * p.log2 ≤ p :=
    scaled_log2_le p 16 7 (by omega) (by decide) (by norm_num; omega) (by decide)
  have hS := tail_survivor_lower p 151 16 hp hp.le (by decide) (by decide) hlog
  change L ≤ survivor p at hS
  have hL : 0 < L := by norm_num [L]
  have hSp := hL.trans_le hS
  obtain ⟨hD0, hD⟩ := tail_threshold p hp
  have hD1 : threshold p < 1 := by linarith
  have hpQ : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hSD : L * (111 / 200) ≤ survivor p * (1 - threshold p) :=
    mul_le_mul hS (by linarith) (by norm_num) hSp.le
  have hs : (1 : ℚ) < 3 * (survivor p * (1 - threshold p)) :=
    (by norm_num [L] : (1 : ℚ) < 3 * (L * (111 / 200))).trans_le
      (mul_le_mul_of_nonneg_left hSD (by norm_num))
  refine ⟨hSp, hD0, hD1, ?_⟩
  unfold firstCap
  apply (div_lt_div_iff₀ (mul_pos (mul_pos hpQ hSp) (by linarith)) hpQ).mpr
  simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using mul_lt_mul_of_pos_right hs hpQ

/-- The frozen exact tail bound used at the 60,000 cutoff. -/
theorem tail_firstCap_lt_frozenBound (p : ℕ) (hp : 60000 < p) :
    firstCap p < 11999800 / 395597406489 := by
  let L : ℚ := 1 - 1 / 100 - 1 / (60000 * (60000 - 1))
  have hlog : 100 * p.log2 ≤ p :=
    scaled_log2_le p 100 15 (by omega) (by decide) (by norm_num; omega) (by decide)
  have hS := tail_survivor_lower p 60000 100 (by omega) hp.le (by decide) (by decide) hlog
  change L ≤ survivor p at hS
  have hD : threshold p = 89 / 200 := by
    unfold threshold
    rw [ite_eq_right (by omega : ¬p ≤ 7), ite_eq_right (by omega : ¬p ≤ 97),
      ite_eq_right (by omega : ¬p ≤ 3000)]
  have hpQ : (60000 : ℚ) < p := by exact_mod_cast hp
  have hcut : 0 < (60000 : ℚ) * (L * (1 - 89 / 200)) := by norm_num [L]
  have hmul : (60000 : ℚ) * (L * (1 - 89 / 200)) <
      (p : ℚ) * (survivor p * (1 - threshold p)) := by
    rw [hD]
    calc
      _ < (p : ℚ) * (L * (1 - 89 / 200)) := mul_lt_mul_of_pos_right hpQ (by norm_num [L])
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hS (by norm_num)) (by linarith)
  unfold firstCap
  rw [mul_assoc]
  exact (one_div_lt_one_div_of_lt hcut hmul).trans_eq (by norm_num [L])

theorem scheduled_prime_bounds (p : ℕ) (hp : 5 ≤ p) (hprime : p.Prime) :
    0 < survivor p ∧ 0 ≤ threshold p ∧ threshold p < 1 ∧
      firstCap p ≤ 4 / 15 ∧ (p ≠ 5 → firstCap p ≤ 3 / 14) := by
  by_cases hhead : p < 152
  · exact head_case_check ⟨p, hhead⟩ hp hprime
  · obtain ⟨hS, hD0, hD1, hcap⟩ := tail_firstCap_lt_three_div p (by omega)
    have hpQ : (152 : ℚ) ≤ p := by exact_mod_cast (show 152 ≤ p by omega)
    have hcmp : (3 : ℚ) / p ≤ 3 / 152 := by
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    have hu := hcap.le.trans hcmp
    exact ⟨hS, hD0, hD1, hu.trans (by norm_num), fun _ => hu.trans (by norm_num)⟩

theorem firstCap_five : firstCap 5 = 4 / 15 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold]

theorem firstCap_seven : firstCap 7 = 3 / 14 := by
  norm_num [firstCap, survivor, bareCap, higherCap, threshold]

theorem depthCap_le_firstCap (p e : ℕ) (hp : 5 ≤ p) (hprime : p.Prime) :
    0 ≤ depthCap p e ∧ depthCap p e ≤ firstCap p := by
  obtain ⟨hS, _, hD, _, _⟩ := scheduled_prime_bounds p hp hprime
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc : 0 ≤ firstCap p := by
    unfold firstCap
    exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg hpQ.le hS.le) (by linarith))
  have hp1Q : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have he : (1 : ℚ) ≤ (p : ℚ) ^ (e - 1) := one_le_pow₀ hp1Q
  unfold depthCap
  exact ⟨div_nonneg hc (zero_le_one.trans he), div_le_self hc he⟩

theorem product_cap_le_two_thirtyfifths (P : Finset ℕ) (e : ℕ → ℕ)
    (hP : P.Nontrivial) (hadm : ∀ p ∈ P, 5 ≤ p ∧ p.Prime) :
    (∏ p ∈ P, depthCap p (e p)) ≤ 2 / 35 := by
  classical
  obtain ⟨r₀, hr₀, s₀, hs₀, hrs₀⟩ := hP
  have hpair : ∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ s ≠ 5 := by
    by_cases hs : s₀ = 5
    · exact ⟨s₀, hs₀, r₀, hr₀, hrs₀.symm, fun hr => hrs₀ (hr.trans hs.symm)⟩
    · exact ⟨r₀, hr₀, s₀, hs₀, hrs₀, hs⟩
  obtain ⟨r, hr, s, hs, hrs, hsf⟩ := hpair
  let g := fun p : ℕ => if p = r then (4 / 15 : ℚ) else if p = s then 3 / 14 else 1
  have hg (p : ℕ) (hp : p ∈ P) : depthCap p (e p) ≤ g p := by
    obtain ⟨hp5, hprime⟩ := hadm p hp
    obtain ⟨_, hdep⟩ := depthCap_le_firstCap p (e p) hp5 hprime
    obtain ⟨_, _, _, hc, hc'⟩ := scheduled_prime_bounds p hp5 hprime
    by_cases hpr : p = r
    · simpa [g, hpr] using hdep.trans hc
    · by_cases hps : p = s
      · simpa [g, hpr, hps, Ne.symm hrs] using
          hdep.trans (hc' (fun he => hsf (hps.symm.trans he)))
      · simpa [g, hpr, hps] using (hdep.trans (hc.trans (by norm_num : (4 / 15 : ℚ) ≤ 1)))
  have hsub : ({r, s} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hr
    · exact hs
  calc
    _ ≤ ∏ p ∈ P, g p :=
      Finset.prod_le_prod₀ (fun p hp => (depthCap_le_firstCap p (e p) (hadm p hp).1 (hadm p hp).2).1) hg
    _ = ∏ p ∈ ({r, s} : Finset ℕ), g p := by
      symm
      apply Finset.prod_subset hsub
      intro p _ hp
      have hpr : p ≠ r := by intro he; apply hp; simp [he]
      have hps : p ≠ s := by intro he; apply hp; simp [he]
      simp [g, hpr, hps]
    _ = 2 / 35 := by norm_num [g, hrs, Ne.symm hrs]

theorem coprime_mixed_cofactor_cap_le (d : ℕ) (hc : d.Coprime 6)
    (hmix : d.primeFactors.Nontrivial) : cofactorCap d ≤ 2 / 35 := by
  unfold cofactorCap
  refine product_cap_le_two_thirtyfifths _ _ hmix ?_
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpc := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨?_, hprime⟩
  by_contra hn
  have h2 := hprime.two_le
  interval_cases p
  · exact (by decide : ¬ Nat.Coprime 2 6) hpc
  · exact (by decide : ¬ Nat.Coprime 3 6) hpc
  · exact (by decide : ¬ Nat.Prime 4) hprime

theorem cofactorCap_thirtyfive : cofactorCap 35 = 2 / 35 := by
  have hfive : Nat.Prime 5 := by decide
  have hseven : Nat.Prime 7 := by decide
  have h35 : (35 : ℕ) = 5 * 7 := rfl
  have hP : (35 : ℕ).primeFactors = {5, 7} := by
    rw [h35, Nat.primeFactors_mul hfive.ne_zero hseven.ne_zero,
      hfive.primeFactors, hseven.primeFactors, Finset.singleton_union]
  have he₅ : (35 : ℕ).factorization 5 = 1 := by
    rw [h35, Nat.factorization_mul hfive.ne_zero hseven.ne_zero, Finsupp.add_apply,
      hfive.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5 ∣ 7),
      add_zero]
  have he₇ : (35 : ℕ).factorization 7 = 1 := by
    rw [h35, Nat.factorization_mul hfive.ne_zero hseven.ne_zero, Finsupp.add_apply,
      hseven.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7 ∣ 5),
      zero_add]
  rw [cofactorCap, hP, Finset.prod_insert (by decide), Finset.prod_singleton, he₅, he₇]
  norm_num [depthCap, firstCap_five, firstCap_seven]

#print axioms scheduled_prime_bounds
#print axioms tail_firstCap_lt_three_div
#print axioms tail_firstCap_lt_frozenBound
#print axioms depthCap_le_firstCap
#print axioms product_cap_le_two_thirtyfifths
#print axioms coprime_mixed_cofactor_cap_le
#print axioms cofactorCap_thirtyfive

end MixedCapSchedule

