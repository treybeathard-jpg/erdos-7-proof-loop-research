module

public import RequestProject.LcmSupport

@[expose] public section
namespace SchroederCovering.Capped.Lcm
open Finset

noncomputable def oddPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 1)

theorem oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _

theorem oddPrime_strictMono : StrictMono oddPrime := by
  intro i j hij
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime) (by omega)

theorem oddPrime_ge_three (i : ℕ) : 3 ≤ oddPrime i := by
  have h := oddPrime_strictMono.monotone (Nat.zero_le i)
  simpa [oddPrime] using h

/-- The i-th odd prime is at most the i-th member of any increasing list of odd primes. -/
theorem oddPrime_le {k : ℕ} (p : Fin k → ℕ) (hp : StrictMono p)
    (hprime : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i) (i : Fin k) :
    oddPrime i ≤ p i := by
  have h : ∀ n, ∀ hn : n < k, oddPrime n ≤ p ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; simpa [oddPrime] using hodd ⟨0, hn⟩
    | succ n ih =>
      intro hn
      have hprev := ih (show n < k by omega)
      unfold oddPrime at hprev ⊢
      apply (Nat.nth_add_one_le_iff Nat.infinite_setOf_prime (hprime ⟨n + 1, hn⟩)).2
      exact lt_of_le_of_lt hprev (hp (show (⟨n, by omega⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n))
  exact h i i.isLt

/-- Extend indexed data by zero outside its prime support. -/
noncomputable def indexed {α : Type} [Zero α] {k : ℕ} (p : Fin k → ℕ) (v : Fin k → α) : ℕ → α :=
  Function.extend p v (fun _ => 0)

theorem indexed_apply {α : Type} [Zero α] {k : ℕ} (p : Fin k → ℕ)
    (hp : Function.Injective p) (v : Fin k → α) (i : Fin k) : indexed p v (p i) = v i :=
  hp.extend_apply v (fun _ => 0) i

theorem indexed_zero {α : Type} [Zero α] {k : ℕ} (p : Fin k → ℕ)
    (v : Fin k → α) (n : ℕ) (hn : ¬ ∃ i, p i = n) : indexed p v n = 0 :=
  Function.extend_apply' v (fun _ => 0) n hn

theorem indexed_support {k : ℕ} (p : Fin k → ℕ) (hp : Function.Injective p)
    (hprime : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i)
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i) :
    IsSupport (indexed p e) (univ.image p) := by
  classical
  intro n
  constructor
  · intro hn
    obtain ⟨i, _, rfl⟩ := mem_image.1 hn
    rw [indexed_apply p hp]
    exact ⟨hprime i, hodd i, he i⟩
  · rintro ⟨_, _, hpos⟩
    by_contra hn
    have hnot : ¬ ∃ i, p i = n := by simpa using hn
    rw [indexed_zero p e n hnot] at hpos
    omega

theorem indexed_valid {k : ℕ} (p : Fin k → ℕ) (hp : Function.Injective p)
    (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i < 1) : ValidSchedule (indexed p d) := by
  intro n
  by_cases hn : ∃ i, p i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [indexed_apply p hp]
    exact hd i
  · rw [indexed_zero p d n hn]
    norm_num

/-- Lemma A stated directly for two indexed, strictly increasing prime supports. -/
theorem indexed_stage_le {k : ℕ} (p p' : Fin k → ℕ)
    (hp : StrictMono p) (hp' : StrictMono p')
    (hprime : ∀ i, (p i).Prime) (hprime' : ∀ i, (p' i).Prime)
    (hodd : ∀ i, 3 ≤ p i) (hodd' : ∀ i, 3 ≤ p' i)
    (hle : ∀ i, p i ≤ p' i) (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i < 1) (H : ℕ) (i : Fin k) :
    capStageBound (indexed p' e) (indexed p' d) H (p' i) ≤
      capStageBound (indexed p e) (indexed p d) H (p i) := by
  classical
  let r : ℕ → ℕ := Function.extend p p' id
  have hrp : ∀ i, r (p i) = p' i := hp.injective.extend_apply p' id
  have hr : StrictMonoOn r (univ.image p) := by
    intro a ha b hb hab
    obtain ⟨ia, _, rfl⟩ := mem_image.1 ha
    obtain ⟨ib, _, rfl⟩ := mem_image.1 hb
    rw [hrp, hrp]
    exact hp' (hp.lt_iff_lt.1 hab)
  have himage : (univ.image p).image r = univ.image p' := by
    rw [image_image]
    congr 1
    funext j
    exact hrp j
  have hcap : ∀ x ∈ univ.image p, indexed p e x = indexed p' e (r x) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hx
    rw [hrp, indexed_apply p hp.injective, indexed_apply p' hp'.injective]
  have hsched : ∀ x ∈ univ.image p, indexed p d x = indexed p' d (r x) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hx
    rw [hrp, indexed_apply p hp.injective, indexed_apply p' hp'.injective]
  have hincrease : ∀ x ∈ univ.image p, x ≤ r x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hx
    rw [hrp]
    exact hle j
  simpa only [hrp] using stage_support_le (indexed p e) (indexed p' e)
    (univ.image p) (univ.image p')
    (indexed_support p hp.injective hprime hodd e he)
    (indexed_support p' hp'.injective hprime' hodd' e he)
    r hr himage hincrease hcap (indexed p d) (indexed p' d)
    (indexed_valid p hp.injective d hd) (indexed_valid p' hp'.injective d hd)
    hsched H (mem_image_of_mem p (mem_univ i))

/-- The consecutive-prime product is no greater than the original grid. -/
theorem consecutive_product_le {k : ℕ} (p : Fin k → ℕ) (hp : StrictMono p)
    (hprime : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i) (e : Fin k → ℕ) :
    (∏ i : Fin k, oddPrime i ^ e i) ≤ ∏ i, p i ^ e i := by
  apply prod_le_prod
  intro i _
  exact Nat.pow_le_pow_left (oddPrime_le p hp hprime hodd i) _

/-- The claimed termwise comparison with the consecutive grid, sharing δ by index. -/
theorem consecutive_stage_le {k : ℕ} (p : Fin k → ℕ) (hp : StrictMono p)
    (hprime : ∀ i, (p i).Prime) (hodd : ∀ i, 3 ≤ p i)
    (e : Fin k → ℕ) (he : ∀ i, 1 ≤ e i)
    (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i < 1) (H : ℕ) (i : Fin k) :
    capStageBound (indexed p e) (indexed p d) H (p i) ≤
      capStageBound (indexed (fun j : Fin k => oddPrime j) e)
        (indexed (fun j : Fin k => oddPrime j) d) H (oddPrime i) := by
  exact indexed_stage_le _ p (fun _ _ hij => oddPrime_strictMono hij) hp
    (fun j => oddPrime_prime j) hprime (fun j => oddPrime_ge_three j) hodd
    (oddPrime_le p hp hprime hodd) e he d hd H i

end SchroederCovering.Capped.Lcm

#print axioms SchroederCovering.Capped.Lcm.oddPrime
#print axioms SchroederCovering.Capped.Lcm.oddPrime_prime
#print axioms SchroederCovering.Capped.Lcm.oddPrime_strictMono
#print axioms SchroederCovering.Capped.Lcm.oddPrime_ge_three
#print axioms SchroederCovering.Capped.Lcm.oddPrime_le
#print axioms SchroederCovering.Capped.Lcm.indexed
#print axioms SchroederCovering.Capped.Lcm.indexed_apply
#print axioms SchroederCovering.Capped.Lcm.indexed_zero
#print axioms SchroederCovering.Capped.Lcm.indexed_support
#print axioms SchroederCovering.Capped.Lcm.indexed_valid
#print axioms SchroederCovering.Capped.Lcm.indexed_stage_le
#print axioms SchroederCovering.Capped.Lcm.consecutive_product_le
#print axioms SchroederCovering.Capped.Lcm.consecutive_stage_le
