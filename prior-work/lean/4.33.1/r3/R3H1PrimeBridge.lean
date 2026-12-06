import Mathlib

namespace R3H1Bridge

def DoubleCover (p : ℕ) (F : Finset (ℕ × ℤ)) : Prop :=
  p.Prime ∧ 3 ≤ p ∧
    (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
    (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
    (F.filter (fun c => c.1 = p)).card = 2 ∧
    (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
    (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)

private noncomputable def phase (F : Finset (ℕ × ℤ)) (m : ℕ) : ℤ := by
  classical
  exact if h : ∃ c ∈ F, c.1 = m then (Classical.choose h).2 else 0

private lemma phase_eq (F : Finset (ℕ × ℤ)) (m : ℕ)
    (unique : ∀ c ∈ F, ∀ d ∈ F, c.1 = m → d.1 = m → c = d)
    {c : ℕ × ℤ} (hc : c ∈ F) (hm : c.1 = m) :
    phase F m = c.2 := by
  classical
  unfold phase
  let witness : ∃ d ∈ F, d.1 = m := ⟨c, hc, hm⟩
  rw [dif_pos witness]
  rw [unique _ (Classical.choose_spec witness).1 c hc
    (Classical.choose_spec witness).2 hm]

private lemma avoid_two (r s : ℤ) : ∃ t : ℤ, t % 3 ≠ r % 3 ∧ t % 3 ≠ s % 3 := by
  by_cases h0 : 0 ≠ r % 3 ∧ 0 ≠ s % 3
  · exact ⟨0, by simpa using h0⟩
  by_cases h1 : 1 ≠ r % 3 ∧ 1 ≠ s % 3
  · exact ⟨1, by simpa using h1⟩
  exact ⟨2, by omega⟩

/-- Every squarefree doubled-prime cover would give one with repeated modulus 3. -/
theorem double_three_of_double_prime {p : ℕ} {F : Finset (ℕ × ℤ)}
    (h : DoubleCover p F) : ∃ G, DoubleCover 3 G := by
  classical
  by_cases hp3 : p = 3
  · subst p
    exact ⟨F, h⟩
  obtain ⟨hp, hsmall, hcover, hmods, hcnt, _, hunique⟩ := h
  have hpgt : 3 < p := by omega
  have hcop : Nat.Coprime 3 p :=
    (Nat.coprime_primes (by decide) hp).2 (Ne.symm hp3)
  obtain ⟨u, v, huv⟩ := hcop.isCoprime
  obtain ⟨t, ht3, ht3p⟩ := avoid_two (phase F 3) (phase F (3*p))
  have hex : (F.filter (fun c => c.1 = p)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hex
  obtain ⟨hbF, hbp⟩ := Finset.mem_filter.mp hb
  have hrest : ((F.filter (fun c => c.1 = p)).erase b).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hb, hcnt]
  let retained := F.filter (fun c => c.1 ≠ 3 ∧ c.1 ≠ 3*p ∧ c ≠ b)
  let shift : ℕ × ℤ → ℕ × ℤ := fun c => (c.1, c.2 - t)
  let r : ℤ := u * 3 * (b.2 - t)
  let bump : ℕ × ℤ := (3*p, r)
  let bare : Finset (ℕ × ℤ) := {(3,1), (3,2)}
  let G := retained.image shift ∪ (insert bump bare)
  have hsplit : ∀ {c : ℕ × ℤ}, c ∈ G →
      (∃ d ∈ retained, c = shift d) ∨ c = bump ∨ c ∈ bare := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      exact Or.inl ⟨d, hd, rfl⟩
    · exact Or.inr (Finset.mem_insert.mp hc)
  have hret : ∀ {c : ℕ × ℤ}, c ∈ retained →
      c ∈ F ∧ c.1 ≠ 3 ∧ c.1 ≠ 3*p ∧ c ≠ b := fun hc => Finset.mem_filter.mp hc
  have hbaremod : ∀ {c : ℕ × ℤ}, c ∈ bare → c.1 = 3 := by
    intro c hc
    simp [bare] at hc
    rcases hc with rfl | rfl <;> rfl
  have hbumpmod : bump.1 ≠ 3 := by dsimp [bump]; omega
  have hfilter : G.filter (fun c => c.1 = 3) = bare := by
    ext c
    constructor
    · intro hc
      obtain ⟨hcG, hc3⟩ := Finset.mem_filter.mp hc
      rcases hsplit hcG with ⟨d, hd, rfl⟩ | rfl | hc
      · exact ((hret hd).2.1 hc3).elim
      · exact (hbumpmod hc3).elim
      · exact hc
    · intro hc
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem hc), hbaremod hc⟩
  refine ⟨G, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : (3 : ℤ) ∣ x
    · obtain ⟨c, hc, hdvd⟩ := hcover (x+t)
      have noMod : ∀ m : ℕ, m ≠ p → 3 ∣ m →
          t % 3 ≠ phase F m % 3 → c.1 ≠ m := by
        intro m hmp hm hphase hcm
        have hcphase := phase_eq F m
          (fun a ha d hd ham hdm => hunique a ha d hd (ham.trans hdm.symm) (ham ▸ hmp)) hc hcm
        rw [hcphase] at hphase
        have hmZ : (3 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
        rw [hcm] at hdvd
        have hh : (3 : ℤ) ∣ x + t - c.2 := dvd_trans hmZ hdvd
        exact hphase (by omega)
      have hc3 : c.1 ≠ 3 := noMod 3 (Ne.symm hp3) (by decide) ht3
      have hc3p : c.1 ≠ 3*p := noMod (3*p) (by omega) (by exact dvd_mul_right _ _) ht3p
      by_cases hcb : c = b
      · subst c
        refine ⟨bump, Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
        change ((3*p : ℕ) : ℤ) ∣ x - r
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have h3r : (3 : ℤ) ∣ r := ⟨u * (b.2 - t), by dsimp [r]; ring⟩
        have hD : (p : ℤ) ∣ x - r := by
          rw [hbp] at hdvd
          obtain ⟨k, hk⟩ := hdvd
          refine ⟨k + v*(b.2-t), ?_⟩
          dsimp [r]
          linear_combination hk - (b.2-t)*huv
        exact hcop.isCoprime.mul_dvd (dvd_sub hx h3r) hD
      · refine ⟨shift c, Finset.mem_union_left _
          (Finset.mem_image_of_mem shift (Finset.mem_filter.mpr ⟨hc, hc3, hc3p, hcb⟩)), ?_⟩
        change (c.1 : ℤ) ∣ x - (c.2-t)
        convert hdvd using 1 <;> ring
    · have hm : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hm with hm | hm
      · exact ⟨(3,1), by simp [G, bare], by norm_num; omega⟩
      · exact ⟨(3,2), by simp [G, bare], by norm_num; omega⟩
  · intro c hc
    rcases hsplit hc with ⟨d, hd, rfl⟩ | rfl | hc
    · exact hmods d (hret hd).1
    · have hpmods := hmods b hbF
      rw [hbp] at hpmods
      change 1 < 3*p ∧ Odd (3*p) ∧ Squarefree (3*p)
      exact ⟨by omega, (show Odd (3 : ℕ) by decide).mul hpmods.2.1,
        Nat.squarefree_mul_iff.mpr ⟨hcop, (show Nat.Prime 3 by decide).squarefree, hpmods.2.2⟩⟩
    · rw [hbaremod hc]
      exact ⟨by decide, by decide, (show Nat.Prime 3 by decide).squarefree⟩
  · rw [hfilter]
    decide
  · intro c hc d hd hc3 hd3 hne
    have hc' : c ∈ bare := hfilter ▸ Finset.mem_filter.mpr ⟨hc, hc3⟩
    have hd' : d ∈ bare := hfilter ▸ Finset.mem_filter.mpr ⟨hd, hd3⟩
    simp [bare] at hc' hd'
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> first | contradiction | decide
  · intro c hc d hd hm hne
    have hnd : d.1 ≠ 3 := hm ▸ hne
    rcases hsplit hc with ⟨a, ha, rfl⟩ | rfl | hc
    · rcases hsplit hd with ⟨e, he, rfl⟩ | rfl | hd
      · change a.1 = e.1 at hm
        congr 1
        by_cases hap : a.1 = p
        · apply Finset.card_le_one.mp hrest a
            (Finset.mem_erase.mpr ⟨(hret ha).2.2.2, Finset.mem_filter.mpr ⟨(hret ha).1, hap⟩⟩)
            e
            (Finset.mem_erase.mpr ⟨(hret he).2.2.2, Finset.mem_filter.mpr
              ⟨(hret he).1, hm.symm.trans hap⟩⟩)
        · exact hunique a (hret ha).1 e (hret he).1 hm hap
      · exact ((hret ha).2.2.1 hm).elim
      · exact (hnd (hbaremod hd)).elim
    · rcases hsplit hd with ⟨e, he, rfl⟩ | rfl | hd
      · exact ((hret he).2.2.1 hm.symm).elim
      · rfl
      · exact (hnd (hbaremod hd)).elim
    · exact (hne (hbaremod hc)).elim

#print axioms double_three_of_double_prime

end R3H1Bridge
