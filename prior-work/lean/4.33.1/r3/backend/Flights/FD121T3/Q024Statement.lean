module

public import Flights.FD121T3.M4M5Proposals

@[expose] public section

namespace SchroederCovering

/-- Q024's proposed noncoverage statement, using the accepted covering definitions.
This is a proposition definition, not an asserted theorem. -/
def q024Statement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.DistinctModuli → F.OddModuli →
    F.NoModulusDivisibleBy 27 →
    (∀ p : ℕ, p.Prime → 5 ≤ p → F.NoModulusDivisibleBy (p ^ 2)) →
    ¬ F.Covers

/-- The exact final target, retaining precisely the accepted three RS62 hypotheses.
No head certificate, schedule, cutoff, or new analytic assumption is in the target. -/
def q024ConditionalStatement : Prop :=
  RosserSchoenfeldThm1 →
    (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → q024Statement

/- The coordinator's eventual theorem signature is:
theorem q024Statement_holds : RosserSchoenfeldThm1 →
    (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → q024Statement
No proof of that theorem is supplied or assumed in this file. -/

end SchroederCovering
