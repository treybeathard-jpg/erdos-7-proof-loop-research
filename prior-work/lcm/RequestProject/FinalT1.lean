module

public import RequestProject.M5S7.T1.Close

/-!
# Final wrapper for T1 (exact contract name and type)

`SchroederCovering.t1Statement_holds : RosserSchoenfeldThm1 →
  (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → T1Statement`.
No M5, run, numerical, seed or range hypothesis: those are all discharged in
`RequestProject/M5S7/T1/Close.lean`. The three Rosser–Schoenfeld predicates remain hypotheses.
-/

@[expose] public section

namespace SchroederCovering

theorem t1Statement_holds : RosserSchoenfeldThm1 →
    (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → T1Statement :=
  fun h1 h8 => targetConditional_of_m5Close .T1 M5.S7T1.m5Close_T1 h1 h8.1 h8.2

end SchroederCovering
