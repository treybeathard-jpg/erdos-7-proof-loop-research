module
public import RequestProject.LcmChecker
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker

def sliceChecked (cs : {cs : List Certificate // cs.all check = true}) (start len : ℕ) :
    {cs : List Certificate // cs.all check = true} :=
  ⟨(cs.val.drop start).take len, by
    apply List.all_eq_true.2
    intro c hc
    exact List.all_eq_true.1 cs.property c (List.mem_of_mem_drop (List.mem_of_mem_take hc))⟩

def joinChecked (css : List {cs : List Certificate // cs.all check = true}) :
    {cs : List Certificate // cs.all check = true} :=
  ⟨css.flatMap Subtype.val, by
    apply List.all_eq_true.2
    intro c hc
    obtain ⟨cs, _, hmem⟩ := List.mem_flatMap.1 hc
    exact List.all_eq_true.1 cs.property c hmem⟩

#print axioms sliceChecked
#print axioms joinChecked
end SchroederCovering.Capped.Lcm.Checker
