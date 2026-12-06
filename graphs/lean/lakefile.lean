import Lake
open Lake DSL

-- Proof Loop Lean project (created 2026-09-23). Pinned: Lean v4.34.0 + Mathlib tag v4.34.0.
-- See CHECKER_POLICY.md. Never bump either pin without re-running the smoke + external re-check.
package "proofloop" where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.34.0"

@[default_target]
lean_lib ProofLoopSmoke where
  roots := #[`ProofLoopSmoke]

-- Negative controls for the checker pipeline. NOT a default target: they are
-- deliberately unsound/forbidden and exist only to prove the checkers reject them.
lean_lib NegControls where
  roots := #[`NegControls]

-- Statement-fidelity fixtures for comparator (Challenge = trusted statement).
lean_lib Fidelity where
  roots := #[`Fidelity.SmokeChallenge, `Fidelity.SmokeSolution, `Fidelity.SmokeSolutionCheat]

-- Every flight's statement and proof live here; the checker builds them in a sandbox.
lean_lib Flights where
  globs := #[.submodules `Flights]
