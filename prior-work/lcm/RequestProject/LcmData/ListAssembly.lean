module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem flatMap_bound_cases {α : Type} (v : ℕ → List α) :
    (List.range 29).flatMap (fun a => if 3 ^ (a + 1) ≤ bound - 1 then v (a + 1) else []) =
      (List.range 29).flatMap (fun a => v (a + 1)) := by
  apply List.flatMap_congr
  intro a ha
  have h : a + 1 ≤ 29 := by have := List.mem_range.1 ha; omega
  have hpow : 3 ^ (a + 1) ≤ bound - 1 :=
    le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 3) h) (by decide)
  exact if_pos hpow

theorem append_map_join {α β : Type} (f : α → β)
    (x y : List α) (a b : List β) (ha : a = x.map f) (hb : b = y.map f) :
    a ++ b = (x ++ y).map f := by rw [List.map_append, ha, hb]

theorem joinChecked_map {α β : Type} (xs : List α)
    (f : α → {cs : List Certificate // cs.all check = true}) (g : Certificate → β) :
    (joinChecked (xs.map f)).val.map g = xs.flatMap (fun a => (f a).val.map g) := by
  simp only [joinChecked, List.map_flatMap, List.flatMap_map]

#print axioms flatMap_bound_cases
#print axioms append_map_join
#print axioms joinChecked_map
end SchroederCovering.Capped.Lcm.Checker
