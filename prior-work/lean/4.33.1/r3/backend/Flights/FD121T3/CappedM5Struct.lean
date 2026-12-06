module
public import Flights.FD121T3.CappedM5Height
@[expose] public section
namespace SchroederCovering.Capped.M5C
open Finset M5

def MJ (J : Finset ℕ) (K : ℕ → ℕ) : ℕ := ∏ x ∈ J, (1 + min (K x) 1)

lemma processed_split (h : ℕ → ℕ) (hh : CapOneFromFive h) {s m : ℕ}
    (hs : 5 ≤ s) (hsm : s ≤ m) : capProcessed h m = Jset s m ∪ capProcessed h s := by
  ext p
  simp only [capProcessed, Jset, mem_union, mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hp : p < s
    · exact Or.inr ⟨hp, h2, h3, h4⟩
    · exact Or.inl ⟨⟨by omega, h1⟩, h2⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h2, h3, by omega, by rw [hh p (by omega)]⟩
    · exact ⟨by omega, h2, h3, h4⟩

lemma processed_disj (h : ℕ → ℕ) (s m : ℕ) : Disjoint (Jset s m) (capProcessed h s) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [capProcessed, Jset, mem_filter, mem_range, mem_Ico] at h1 h2
  omega

lemma count_split (h : ℕ → ℕ) (hh : CapOneFromFive h) {s m : ℕ}
    (hs : 5 ≤ s) (hsm : s ≤ m) (K : ℕ → ℕ) :
    capCount h m K = capCount h s K * MJ (Jset s m) K := by
  unfold capCount
  rw [processed_split h hh hs hsm, prod_union (processed_disj h s m), mul_comm]
  congr 1
  unfold MJ
  refine prod_congr rfl fun p hp => ?_
  have hp5 : 5 ≤ p := by simp only [Jset, mem_filter, mem_Ico] at hp; omega
  rw [hh p hp5]

lemma count_congr (h : ℕ → ℕ) (q : ℕ) {K K' : ℕ → ℕ}
    (hk : ∀ p ∈ capProcessed h q, K p = K' p) : capCount h q K = capCount h q K' := by
  exact prod_congr rfl fun p hp => by rw [hk p hp]

lemma heightExpect_eq (h : ℕ → ℕ) (δ : ℕ → ℝ) (H q : ℕ) (g : (ℕ → ℕ) → ℝ) :
    capHeightExpect h δ H q g =
    Ex.pexp H (fun p a => truncHeightMass (capConstC h δ p) p H a) (capProcessed h q) g := rfl

lemma MJ_pos (J : Finset ℕ) (K : ℕ → ℕ) : 1 ≤ MJ J K := by
  unfold MJ
  exact Finset.one_le_prod' (fun x _ => by omega)

variable (H : ℕ) (m : ℕ → ℕ → ℝ)

/-- Adding one coordinate. -/
lemma pexp_insert {p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (G : (ℕ → ℕ) → ℝ) :
    Ex.pexp H m (insert p J) G =
      ∑ a : Fin (H + 1), m p a * Ex.pexp H m J (fun K => G ((fun x => if x = p then (a : ℕ) else 0) + K)) := by
  have hdisj : Disjoint ({p} : Finset ℕ) J := Finset.disjoint_singleton_left.2 hp
  rw [Finset.insert_eq, Ex.pexp_union _ _ _ _ hdisj, Ex.pexp_singleton]

/-- Multiplier recursion. -/
lemma pexp_MJ_insert {p : ℕ} {J : Finset ℕ} (hp : p ∉ J) (φ : ℕ → ℝ) :
    Ex.pexp H m (insert p J) (fun K => φ (MJ (insert p J) K)) =
      ∑ a : Fin (H + 1), m p a * Ex.pexp H m J (fun K => φ (MJ J K * (1 + min (a : ℕ) 1))) := by
  rw [pexp_insert H m hp]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Ex.pexp_congr _ _ _ fun K hK _ => ?_
  congr 1
  unfold MJ
  rw [prod_insert hp, mul_comm]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    have : x ≠ p := fun h => hp (h ▸ hx)
    simp [this]
  · simp [hK p hp]

lemma MJ_empty (K : ℕ → ℕ) : MJ ∅ K = 1 := by simp [MJ]

end SchroederCovering.Capped.M5C
