module
public import RequestProject.Q024Data.Close
public import RequestProject.CappedAssembly
@[expose] public section
namespace SchroederCovering
open Capped

theorem q024Statement_holds : RosserSchoenfeldThm1 →
    (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → q024Statement := by
  intro h1 h8
  apply Capped.q024_of_capTarget
  exact Capped.cappedTargetFromM4M5 q024Cap
    (Capped.cappedM4_tailHolds q024Cap Capped.q024Cap_capOneFromFive)
    Capped.Q024Data.cappedM5Close_q024 h1 h8.1 h8.2

#print axioms SchroederCovering.q024Statement_holds
end SchroederCovering
