module

public import Flights.FD121T3.SupportProposals

/-!
# Proposed primary M4-tail and M5 statements (PROPOSALS ONLY, review pending, nothing proved)

Every claim here is a `def … : Prop`. None is asserted, assumed or used anywhere. They are
returned for independent statement review before any proof work, as required.

Schematic chain they are designed to complete (each arrow is proof work still to do):
* `M4TailBound fam` (analytic tail, conditional on Rosser–Schoenfeld Theorems 1 and 8);
* `M5Close fam` (finite certificate: schedule, head bound, incoming third moment, closing
  inequality; contains no analytic hypothesis);
* `TargetFromM4M5 fam`: `M4TailBound fam → M5Close fam → fam.target`, via the proved
  `m3Criterion_holds`;
* final conditional targets `TargetConditional fam`: the three Rosser–Schoenfeld predicates
  imply `fam.target`.
-/

@[expose] public section

namespace SchroederCovering

open Finset

/-! ## Constants of the cubic prime tail (as in `stage2_packet/M5_GUIDE.md`) -/

/-- `c(ℓ) = (2ℓ² + 1)/(2ℓ² - 1)`, the Theorem 8 ratio correction at a lower bound `ℓ ≤ log B`. -/
noncomputable def ratioCorr (ℓ : ℝ) : ℝ := (2 * ℓ ^ 2 + 1) / (2 * ℓ ^ 2 - 1)

/-- `P3(ℓ) = 3/(2ℓ) + 5/ℓ² + (39/2) ∑_{j=0}^{11} 11!/((11-j)! 2^j ℓ^{j+3})`. -/
noncomputable def tailP3 (ℓ : ℝ) : ℝ :=
  3 / (2 * ℓ) + 5 / ℓ ^ 2 +
    39 / 2 * ∑ j ∈ range 12, (Nat.descFactorial 11 j : ℝ) / (2 ^ j * ℓ ^ (j + 3))

/-- Tail multiplier `(32/27) c(ℓ)^14 (B/(B-2))^3 (P3(ℓ)/B² - πB/B³)`, where `πB` is any
certified lower bound for `π(B)` (the exact value `π(B)` is allowed). -/
noncomputable def tailMultiplier (B : ℕ) (ℓ : ℝ) (πB : ℕ) : ℝ :=
  32 / 27 * ratioCorr ℓ ^ 14 * ((B : ℝ) / ((B : ℝ) - 2)) ^ 3 *
    (tailP3 ℓ / (B : ℝ) ^ 2 - (πB : ℝ) / (B : ℝ) ^ 3)

/-- The incoming complete third moment `E N_{B+1}^3` at truncation `H` (heights of all
processed primes `≤ B`, under the schedule's caps). -/
noncomputable def incomingCubic (fam : Family) (δ : ℕ → ℝ) (H B : ℕ) : ℝ :=
  heightExpect fam δ H (B + 1) (fun K => (cofactorCount fam (B + 1) K : ℝ) ^ 3)

/-! ## M4: the cubic prime tail (proposed, unproved) -/

/-- **M4 tail (proposed).** Assume Rosser–Schoenfeld Theorem 1 and both Theorem 8
inequalities. Let `δ` be a valid schedule with `δ_p = 1/2` for every `p > B`, where
`286 ≤ B`, and let `5 ≤ ℓ < log B`. If `M` bounds the incoming third moment at every
truncation, and `πB ≤ π(B)`, then for every `Q` and `H` the stage bounds at the stage
primes `q > B` sum to at most `M · tailMultiplier B ℓ πB`. -/
def M4TailBound (fam : Family) : Prop :=
  RosserSchoenfeldThm1 → RosserSchoenfeldThm8Lower → RosserSchoenfeldThm8Upper →
    ∀ (δ : ℕ → ℝ) (B πB : ℕ) (ℓ M : ℝ),
      ValidSchedule δ → 286 ≤ B → (∀ p, B < p → δ p = 1 / 2) →
      5 ≤ ℓ → ℓ < Real.log B → πB ≤ Nat.primeCounting B →
      (∀ H, incomingCubic fam δ H B ≤ M) →
      ∀ Q H, ∑ q ∈ (stagePrimes fam Q).filter (fun q => B < q), stageBound fam δ H q ≤
        M * tailMultiplier B ℓ πB

/-! ## M5: the finite certificate (proposed, unproved) -/

/-- **M5 head bound (proposed).** The stage bounds at stage primes `q ≤ B` sum to at most
`head`, for every `Q` and every truncation `H`. -/
def M5HeadBound (fam : Family) (δ : ℕ → ℝ) (B : ℕ) (head : ℝ) : Prop :=
  ∀ Q H, ∑ q ∈ (stagePrimes fam Q).filter (fun q => q ≤ B), stageBound fam δ H q ≤ head

/-- **M5 incoming moment (proposed).** `M` bounds the incoming third moment at every
truncation. -/
def M5IncomingMoment (fam : Family) (δ : ℕ → ℝ) (B : ℕ) (M : ℝ) : Prop :=
  ∀ H, incomingCubic fam δ H B ≤ M

/-- **M5 closing certificate (proposed).** There are a valid schedule `δ` with `δ_p = 1/2`
beyond `B ≥ 286`, a rational `ℓ` with `5 ≤ ℓ < log B`, a lower bound `πB ≤ π(B)`, a head bound
and an incoming-moment bound such that `head + M · tailMultiplier B ℓ πB < 1`.
In the intended instance, `δ` is the frozen schedule (`T1/selected_B1000000.tsv`,
`T2/no5_B1000000.tsv`, `T3/no15_h2_B1m.tsv`), `B = 10^6`, `ℓ = 69/5`; those data are not
encoded here and no numerical total is assumed. -/
def M5Close (fam : Family) : Prop :=
  ∃ (δ : ℕ → ℝ) (B πB : ℕ) (ℓ M head : ℝ),
    ValidSchedule δ ∧ 286 ≤ B ∧ (∀ p, B < p → δ p = 1 / 2) ∧
    5 ≤ ℓ ∧ ℓ < Real.log B ∧ πB ≤ Nat.primeCounting B ∧
    M5HeadBound fam δ B head ∧ M5IncomingMoment fam δ B M ∧
    head + M * tailMultiplier B ℓ πB < 1

/-- **Assembly (proposed).** The M4 tail and an M5 certificate give the target (through the
proved `M3Criterion`). The tail's analytic hypotheses stay hypotheses here. -/
def TargetFromM4M5 (fam : Family) : Prop :=
  M4TailBound fam → M5Close fam →
    (RosserSchoenfeldThm1 → RosserSchoenfeldThm8Lower → RosserSchoenfeldThm8Upper → fam.target)

/-- **Final conditional target (proposed form of the deliverable).** -/
def TargetConditional (fam : Family) : Prop :=
  RosserSchoenfeldThm1 → RosserSchoenfeldThm8Lower → RosserSchoenfeldThm8Upper → fam.target

end SchroederCovering
