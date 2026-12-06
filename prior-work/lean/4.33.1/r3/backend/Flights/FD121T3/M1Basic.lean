module

public import Flights.FD121T3.M1Proposals

/-!
# M1: arithmetic of the CRT coordinates (helper lemmas)

Basic facts about the coordinate primes and exponents of `Q = lcm (m i)`, the residue-class
counting bound, and the size of the pure-class removed set.
-/

@[expose] public section

namespace SchroederCovering

namespace M1

open Finset

variable (F : CongruenceFamily)

lemma coordPrime_mem (j : Fin (numCoords F)) : coordPrime F j ∈ (lcmModuli F).primeFactors :=
  Finset.orderEmbOfFin_mem _ _ _

lemma coordPrime_prime (j : Fin (numCoords F)) : (coordPrime F j).Prime :=
  Nat.prime_of_mem_primeFactors (coordPrime_mem F j)

lemma coordPrime_dvd (j : Fin (numCoords F)) : coordPrime F j ∣ lcmModuli F :=
  Nat.dvd_of_mem_primeFactors (coordPrime_mem F j)

lemma lcm_ne_zero (j : Fin (numCoords F)) : lcmModuli F ≠ 0 :=
  (Nat.mem_primeFactors.1 (coordPrime_mem F j)).2.2

lemma coordPrime_strictMono : StrictMono (coordPrime F) :=
  ((lcmModuli F).primeFactors.orderEmbOfFin rfl).strictMono

lemma coordPrime_injective : Function.Injective (coordPrime F) :=
  (coordPrime_strictMono F).injective

lemma exists_coord_of_mem {p : ℕ} (hp : p ∈ (lcmModuli F).primeFactors) :
    ∃ j, coordPrime F j = p := by
  have : p ∈ Set.range ((lcmModuli F).primeFactors.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  obtain ⟨j, hj⟩ := this
  exact ⟨j, hj⟩

lemma m_dvd_lcm (i : Fin F.size) : F.m i ∣ lcmModuli F :=
  Finset.dvd_lcm (mem_univ i)

lemma lcm_ne_zero_of_gtOne (h : F.ModuliGtOne) : lcmModuli F ≠ 0 := by
  unfold lcmModuli
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨i, _, hi⟩
  have := h i; omega

lemma m_ne_zero (j : Fin (numCoords F)) (i : Fin F.size) : F.m i ≠ 0 := by
  intro h0
  apply lcm_ne_zero F j
  exact Nat.eq_zero_of_zero_dvd (h0 ▸ m_dvd_lcm F i)

lemma fact_le_coordExp (j : Fin (numCoords F)) (i : Fin F.size) :
    (F.m i).factorization (coordPrime F j) ≤ coordExp F j :=
  (Nat.factorization_le_iff_dvd (m_ne_zero F j i) (lcm_ne_zero F j)).2 (m_dvd_lcm F i) _

lemma coordPow_pos (j : Fin (numCoords F)) : 0 < coordPrime F j ^ coordExp F j :=
  pow_pos (coordPrime_prime F j).pos _

instance coord_neZero (j : Fin (numCoords F)) : NeZero (coordPrime F j ^ coordExp F j) :=
  ⟨(coordPow_pos F j).ne'⟩

instance coord_nonempty (j : Fin (numCoords F)) : Nonempty (Coord F j) :=
  ⟨⟨0, coordPow_pos F j⟩⟩

lemma card_coord (j : Fin (numCoords F)) :
    Fintype.card (Coord F j) = coordPrime F j ^ coordExp F j := Fintype.card_fin _

/-- Every prime factor of `Q` divides some modulus. -/
lemma exists_m_of_prime_dvd_lcm {p : ℕ} (hp : p.Prime) (hd : p ∣ lcmModuli F) :
    ∃ i, p ∣ F.m i := by
  have h1 : lcmModuli F ∣ ∏ i, F.m i :=
    Finset.lcm_dvd (fun i _ => Finset.dvd_prod_of_mem F.m (mem_univ i))
  obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff hp.prime F.m).1 (dvd_trans hd h1)
  exact ⟨i, hi⟩

lemma coordPrime_dvd_m (j : Fin (numCoords F)) : ∃ i, coordPrime F j ∣ F.m i :=
  exists_m_of_prime_dvd_lcm F (coordPrime_prime F j) (coordPrime_dvd F j)

lemma three_le_coordPrime (hodd : F.OddModuli) (j : Fin (numCoords F)) :
    3 ≤ coordPrime F j := by
  have hp := coordPrime_prime F j
  obtain ⟨i, hi⟩ := coordPrime_dvd_m F j
  have h2 := hp.two_le
  by_contra hlt
  have : coordPrime F j = 2 := by omega
  rw [this] at hi
  exact (Nat.not_even_iff_odd.2 (hodd i)) (even_iff_two_dvd.2 hi)

lemma coordExp_pos (j : Fin (numCoords F)) : 1 ≤ coordExp F j := by
  unfold coordExp
  exact (Nat.Prime.factorization_pos_of_dvd (coordPrime_prime F j) (lcm_ne_zero F j)
    (coordPrime_dvd F j))

/-! ## Counting residues in a congruence class -/

/-- At most `N / d` elements of `Fin N` share a residue modulo `d`, if `d ∣ N`. -/
lemma card_le_of_sameMod {N d : ℕ} (hdN : d ∣ N) (s : Finset (Fin N))
    (hs : ∀ z ∈ s, ∀ z' ∈ s, (z : ℕ) % d = (z' : ℕ) % d) : s.card ≤ N / d := by
  have : s.card ≤ (range (N / d)).card := by
    refine Finset.card_le_card_of_injOn (fun z : Fin N => (z : ℕ) / d) ?_ ?_
    · intro z _
      simp only [coe_range, Set.mem_Iio]
      exact Nat.div_lt_div_of_lt_of_dvd hdN z.2
    · intro z hz z' hz' h
      apply Fin.ext
      have h1 := Nat.div_add_mod (z : ℕ) d
      have h2 := Nat.div_add_mod (z' : ℕ) d
      simp only at h
      rw [← h1, ← h2, h, hs z hz z' hz']
  simpa using this

/-- Real form: at most `N / d` elements. -/
lemma card_le_of_sameMod_real {N d : ℕ} (hd : 0 < d) (hdN : d ∣ N) (s : Finset (Fin N))
    (hs : ∀ z ∈ s, ∀ z' ∈ s, (z : ℕ) % d = (z' : ℕ) % d) :
    (s.card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
  have h := card_le_of_sameMod hdN s hs
  obtain ⟨k, rfl⟩ := hdN
  rw [Nat.mul_div_cancel_left _ hd] at h
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')]
  exact_mod_cast h

/-- Integer congruence gives equal natural residues. -/
lemma natMod_eq_of_zmodEq {z z' : ℕ} {a : ℤ} {d : ℕ}
    (hz : (z : ℤ) ≡ a [ZMOD (d : ℤ)]) (hz' : (z' : ℤ) ≡ a [ZMOD (d : ℤ)]) : z % d = z' % d := by
  have : (z : ℤ) ≡ z' [ZMOD (d : ℤ)] := hz.trans hz'.symm
  exact Int.ofNat_inj.mp this

/-! ## Pure classes -/

lemma pure_fact {i : Fin F.size} {j : Fin (numCoords F)} (h : IsPureAt F i j) :
    F.m i = coordPrime F j ^ (F.m i).factorization (coordPrime F j) ∧
      1 ≤ (F.m i).factorization (coordPrime F j) := by
  obtain ⟨a, ha, he⟩ := h
  have hfa : (F.m i).factorization (coordPrime F j) = a := by
    rw [he, (coordPrime_prime F j).factorization_pow]; simp
  rw [hfa]; exact ⟨he, ha⟩

open Classical in
/-- The removed set is covered by the residue sets of the pure classes. -/
lemma removedSet_subset (j : Fin (numCoords F)) :
    removedSet F j ⊆ (univ.filter fun i => IsPureAt F i j).biUnion fun i =>
      univ.filter fun z : Coord F j => ((z : ℕ) : ℤ) ≡ F.a i [ZMOD (F.m i : ℤ)] := by
  classical
  intro z hz
  unfold removedSet at hz
  obtain ⟨i, hi, hz⟩ := (mem_filter.1 hz).2
  exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, mem_filter.2 ⟨mem_univ _, hz⟩⟩

open Classical in
/-- `|removed| ≤ ∑_{i pure at j} p^e / m_i`. -/
lemma card_removed_le (j : Fin (numCoords F)) :
    ((removedSet F j).card : ℝ) ≤
      ∑ i ∈ univ.filter (fun i => IsPureAt F i j),
        ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) / (F.m i : ℝ) := by
  classical
  calc ((removedSet F j).card : ℝ)
      ≤ (((univ.filter fun i => IsPureAt F i j).biUnion fun i =>
          univ.filter fun z : Coord F j => ((z : ℕ) : ℤ) ≡ F.a i [ZMOD (F.m i : ℤ)]).card : ℝ) := by
        exact_mod_cast card_le_card (removedSet_subset F j)
    _ ≤ ∑ i ∈ univ.filter (fun i => IsPureAt F i j),
          ((univ.filter fun z : Coord F j => ((z : ℕ) : ℤ) ≡ F.a i [ZMOD (F.m i : ℤ)]).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ _ := by
        refine sum_le_sum (fun i hi => ?_)
        have hpure := (mem_filter.1 hi).2
        have hpos : 0 < F.m i := Nat.pos_of_ne_zero (m_ne_zero F j i)
        have hdvd : F.m i ∣ coordPrime F j ^ coordExp F j := by
          rw [(pure_fact F hpure).1]
          exact pow_dvd_pow _ (fact_le_coordExp F j i)
        refine card_le_of_sameMod_real hpos hdvd _ (fun z hz z' hz' => ?_)
        exact natMod_eq_of_zmodEq (mem_filter.1 hz).2 (mem_filter.1 hz').2

lemma geom_inv_sum (p : ℝ) (hp : 1 < p) (e : ℕ) :
    ∑ a ∈ range e, (1 / p) ^ (a + 1) = (1 - (1 / p) ^ e) / (p - 1) := by
  have : p - 1 ≠ 0 := by linarith
  have : p ≠ 0 := by linarith
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, div_pow, div_pow, one_pow, one_pow]
    field_simp
    ring

/-- Geometric bound `∑_{a ∈ A} p^{-a} ≤ 1/(p-1)` for `A ⊆ [1, ∞)`. -/
lemma sum_inv_pow_le (p : ℝ) (hp : 1 < p) (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a) :
    ∑ a ∈ A, 1 / p ^ a ≤ 1 / (p - 1) := by
  obtain ⟨e, he⟩ : ∃ e, ∀ a ∈ A, a < e + 1 := ⟨A.sup id, fun a ha => by
    have := Finset.le_sup (f := id) ha; simp at this; omega⟩
  have hsub : A ⊆ (range e).image (· + 1) := by
    intro a ha
    simp only [mem_image, mem_range]
    exact ⟨a - 1, by have := hA a ha; have := he a ha; omega, by have := hA a ha; omega⟩
  have hp0 : 0 < p := by linarith
  calc ∑ a ∈ A, 1 / p ^ a ≤ ∑ a ∈ (range e).image (· + 1), 1 / p ^ a :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ a ∈ range e, (1 / p) ^ (a + 1) := by
        rw [sum_image (fun x _ y _ h => by simpa using h)]
        refine sum_congr rfl (fun a _ => ?_)
        rw [div_pow, one_pow]
    _ = (1 - (1 / p) ^ e) / (p - 1) := geom_inv_sum p hp e
    _ ≤ 1 / (p - 1) := by
        have h1 : 0 ≤ (1 / p) ^ e := by positivity
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

end M1

end SchroederCovering
