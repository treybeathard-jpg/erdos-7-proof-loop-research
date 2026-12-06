module

public import Flights.FD121T3.Statements

/-!
# M1: proposed statements (STATEMENTS ONLY, review pending, nothing here is proved)

The CRT space, the pure-class removal, the normalised stage kernels and the final law are
given as concrete definitions below. Every claimed property is a `def … : Prop` and is
**unproved**. None of these propositions is assumed anywhere else in the project.
They are waiting for independent statement review. No proof work on them has started.

Construction (for a finite family `F` of congruence classes):
* Physical coordinates are the primes `p_0 < p_1 < … < p_{k-1}` dividing
  `Q = lcm (m i)`. Coordinate `j` is the residue modulo `p_j ^ e_j`, with `e_j = v_{p_j}(Q)`.
  It is encoded as `Fin (p_j ^ e_j)`.
* Class `i` is *pure at `j`* if `m i = p_j ^ a` with `a ≥ 1`. It is *mixed at `j`* if `p_j`
  is the largest prime factor of `m i` and `m i` is not a power of `p_j`.
* The base law `U_j` is uniform on the residues mod `p_j^{e_j}` that lie outside every pure class
  at `j`. It is deterministic and does not depend on earlier coordinates.
* The mixed load `α_j(ω)` is the `U_j` mass of the fibre over `ω_{<j}` that is covered by
  classes mixed at `j`.
* The kernel density relative to `U_j`, with `δ = δ(p_j)`, is:
  - if `α < δ`, it is `0` on covered points and `1/(1-α)` on uncovered points;
  - if `α ≥ δ`, it is `(α-δ)/(α(1-δ))` on covered points and `1/(1-δ)` on uncovered points.
* The final law is `μ(ω) = ∏_j U_j(ω_j) · k_j(ω_{<j}, ω_j)`.

No conditioning on survival of earlier mixed classes is used anywhere.
-/

@[expose] public section

namespace SchroederCovering

open Finset

namespace M1

variable (F : CongruenceFamily)

/-- `Q = lcm (m i)`. -/
def lcmModuli : ℕ := (Finset.univ : Finset (Fin F.size)).lcm F.m

/-- Number of physical coordinates: the number of distinct primes dividing `Q`. -/
def numCoords : ℕ := (lcmModuli F).primeFactors.card

/-- `p_j`, the `j`-th prime factor of `Q` in increasing order. -/
def coordPrime (j : Fin (numCoords F)) : ℕ :=
  (lcmModuli F).primeFactors.orderEmbOfFin rfl j

/-- `e_j = v_{p_j}(Q)`. -/
def coordExp (j : Fin (numCoords F)) : ℕ := (lcmModuli F).factorization (coordPrime F j)

/-- Coordinate `j`: residues modulo `p_j ^ e_j`. -/
abbrev Coord (j : Fin (numCoords F)) : Type := Fin (coordPrime F j ^ coordExp F j)

/-- The finite CRT space `∏_j ℤ/p_j^{e_j}` (≅ `ℤ/Q`). -/
abbrev CRTSpace : Type := ∀ j : Fin (numCoords F), Coord F j

/-- Membership of a CRT point in class `i`. For every coordinate `j`,
`ω_j ≡ a_i (mod p_j ^ v_{p_j}(m_i))`. -/
def ClassMem (i : Fin F.size) (ω : CRTSpace F) : Prop :=
  ∀ j, ((ω j : ℕ) : ℤ) ≡ F.a i [ZMOD ((coordPrime F j ^ (F.m i).factorization (coordPrime F j) : ℕ) : ℤ)]

/-- Class `i` is pure at coordinate `j`: `m i = p_j ^ a` with `a ≥ 1`. -/
def IsPureAt (i : Fin F.size) (j : Fin (numCoords F)) : Prop :=
  ∃ a, 1 ≤ a ∧ F.m i = coordPrime F j ^ a

/-- Class `i` is mixed and ends at coordinate `j`: `p_j ∣ m i`, every prime factor of `m i` is
`≤ p_j`, and `m i` is not a power of `p_j`. -/
def IsMixedAt (i : Fin F.size) (j : Fin (numCoords F)) : Prop :=
  coordPrime F j ∣ F.m i ∧ (∀ q, q.Prime → q ∣ F.m i → q ≤ coordPrime F j) ∧ ¬ IsPureAt F i j

open Classical in
/-- Residues at coordinate `j` that lie in some pure class at `j` (these are removed). -/
noncomputable def removedSet (j : Fin (numCoords F)) : Finset (Coord F j) :=
  univ.filter fun z => ∃ i, IsPureAt F i j ∧ ((z : ℕ) : ℤ) ≡ F.a i [ZMOD (F.m i : ℤ)]

open Classical in
/-- Base law `U_j`: uniform on the residues outside the removed set. -/
noncomputable def baseLaw (j : Fin (numCoords F)) (z : Coord F j) : ℝ :=
  if z ∈ removedSet F j then 0
  else 1 / (((coordPrime F j ^ coordExp F j : ℕ) : ℝ) - ((removedSet F j).card : ℝ))

/-- `ω` lies in some class that is mixed at `j`. -/
def MixedCovered (j : Fin (numCoords F)) (ω : CRTSpace F) : Prop :=
  ∃ i, IsMixedAt F i j ∧ ClassMem F i ω

open Classical in
/-- Mixed load `α_j(ω)`: the `U_j` mass of the fibre over `ω_{<j}` covered by classes mixed at
`j`. It depends only on `ω_{<j}` (proposition `KernelPrefixMeasurable`). -/
noncomputable def mixedLoad (j : Fin (numCoords F)) (ω : CRTSpace F) : ℝ :=
  ∑ y : Coord F j, baseLaw F j y * if MixedCovered F j (Function.update ω j y) then 1 else 0

open Classical in
/-- Stage-`j` kernel density, relative to `U_j`, at the earlier atom of `ω` and new value `y`. -/
noncomputable def kernel (δ : ℕ → ℝ) (j : Fin (numCoords F)) (ω : CRTSpace F)
    (y : Coord F j) : ℝ :=
  let α := mixedLoad F j ω
  let d := δ (coordPrime F j)
  if α < d then
    (if MixedCovered F j (Function.update ω j y) then 0 else 1 / (1 - α))
  else
    (if MixedCovered F j (Function.update ω j y) then (α - d) / (α * (1 - d)) else 1 / (1 - d))

/-- Final law `μ(ω) = ∏_j U_j(ω_j) · k_j(ω_{<j}, ω_j)`. -/
noncomputable def finalLaw (δ : ℕ → ℝ) (ω : CRTSpace F) : ℝ :=
  ∏ j, baseLaw F j (ω j) * kernel F δ j ω (ω j)

/-- Stage weight of the complete prefix `ω_{<j}`: `∏_{i<j} U_i(ω_i) k_i(ω_{<i}, ω_i)`. -/
noncomputable def stageWeight (δ : ℕ → ℝ) (j : Fin (numCoords F)) (ω : CRTSpace F) : ℝ :=
  ∏ i ∈ univ.filter (· < j), baseLaw F i (ω i) * kernel F δ i ω (ω i)

/-- Depth-`a` prefix event at coordinate `j`: `z ≡ t (mod p_j ^ a)`. -/
def depthEvent (j : Fin (numCoords F)) (a : ℕ) (t : Coord F j) : Finset (Coord F j) :=
  univ.filter fun z => (z : ℕ) % coordPrime F j ^ a = (t : ℕ) % coordPrime F j ^ a

/-- Mixed-stage charge `(α_j - δ_j)_+ / (1 - δ_j)`. -/
noncomputable def stageCharge (δ : ℕ → ℝ) (j : Fin (numCoords F)) (ω : CRTSpace F) : ℝ :=
  max 0 (mixedLoad F j ω - δ (coordPrime F j)) / (1 - δ (coordPrime F j))

end M1

namespace CongruenceFamily

variable (F : CongruenceFamily)

/-- Every modulus is square-free. (verbatim from flights/D121/terra_criterion_lean/statement/Tau3Challenge.lean) -/
def SquarefreeModuli : Prop := ∀ i, Squarefree (F.m i)

/-- Distinct moduli, except possibly the modulus `3`. -/
def DistinctExceptThree : Prop := ∀ i j, F.m i = F.m j → F.m i ≠ 3 → i = j

/-- The modulus `3` is used at most twice. -/
def AtMostTwoThrees : Prop := (Finset.univ.filter (fun i => F.m i = 3)).card ≤ 2

end CongruenceFamily

open CongruenceFamily in
/-- `τ₃ ≥ 3` (the target claim as a `Prop`). -/
def tau3Statement : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → F.OddModuli → F.SquarefreeModuli →
    F.DistinctExceptThree → F.AtMostTwoThrees → ¬ F.Covers

/-- FORK: `OddDistinct` now means odd, `> 1`, distinct except for the modulus `3`, which is used at most twice. -/
def OddDistinct (F : CongruenceFamily) : Prop :=
  F.ModuliGtOne ∧ (F.DistinctExceptThree ∧ F.AtMostTwoThrees) ∧ F.OddModuli

/-- A valid threshold schedule: `0 ≤ δ p < 1` for every `p`. -/
def ValidSchedule (δ : ℕ → ℝ) : Prop := ∀ p, 0 ≤ δ p ∧ δ p < 1

/-- The all-modulus restriction of each target family. -/
def Family.restriction : Family → CongruenceFamily → Prop
  | .T1, F => F.NoModulusDivisibleBy 9
  | .T2, F => F.NoModulusDivisibleBy 5
  | .T3, F => F.NoModulusDivisibleBy15Or27

/-- Hypotheses of the target for family `fam`. -/
def FamilyHyp (fam : Family) (F : CongruenceFamily) : Prop :=
  OddDistinct F ∧ fam.restriction F

open M1

/-! ## Proposed M1 propositions (all unproved; review pending) -/

/-- **M1.1 CRT lift (proposed).** A covering of `ℤ` covers every CRT point. No hypotheses. -/
def M1_CRTLift : Prop :=
  ∀ F : CongruenceFamily, F.Covers → ∀ ω : CRTSpace F, ∃ i, ClassMem F i ω

/-- **M1.2 Class decomposition (proposed).** Every class with modulus `> 1` is pure at some
coordinate or mixed at some coordinate. -/
def M1_ClassDecomposition : Prop :=
  ∀ F : CongruenceFamily, F.ModuliGtOne → ∀ i, ∃ j, IsPureAt F i j ∨ IsMixedAt F i j

/-- **M1.3 Pure removal is proper, and the base law is a law (proposed).** For odd distinct
moduli the removed set is a proper subset, and `U_j` is a probability vector vanishing on it. -/
def M1_BaseLawIsLaw : Prop :=
  ∀ F : CongruenceFamily, OddDistinct F → ∀ j : Fin (numCoords F),
    (removedSet F j).card < coordPrime F j ^ coordExp F j ∧
    (∀ z, 0 ≤ baseLaw F j z) ∧ (∑ z, baseLaw F j z = 1) ∧
    (∀ z ∈ removedSet F j, baseLaw F j z = 0)

/-- **M1.4 Deterministic base-law depth cap (proposed).** Under the target family's
hypotheses (applied to every modulus, pure classes included), every depth-`a` event with
`a ≤ e_j` has `U_j`-mass at most `c_p · p^{-a}`. Here `c_p = baseCap fam p`, which is
`(p-1)/(p-2)` for a free odd prime, `3/2` at `3` for T1 and `9/5` at `3` for T3. -/
def M1_BaseLawDepthCap (fam : Family) : Prop :=
  ∀ F : CongruenceFamily, FamilyHyp fam F → ∀ (j : Fin (numCoords F)) (a : ℕ) (t : Coord F j),
    a ≤ coordExp F j →
    ∑ z ∈ depthEvent F j a t, baseLaw F j z ≤
      baseCap fam (coordPrime F j) / (coordPrime F j : ℝ) ^ a

/-- **M1.5 The kernel depends only on the complete earlier prefix (proposed).** -/
def M1_KernelPrefixMeasurable : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ) (j : Fin (numCoords F)) (ω ω' : CRTSpace F)
    (y : Coord F j), AgreeBefore j ω ω' → kernel F δ j ω y = kernel F δ j ω' y

/-- **M1.6 Normalised, bounded kernels (proposed).** For every earlier atom, the kernel
integrates to `1` against `U_j` and its density lies in `[0, 1/(1-δ_j)]`. -/
def M1_KernelNormalized : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → ValidSchedule δ →
    ∀ (j : Fin (numCoords F)) (ω : CRTSpace F),
      (∑ y, baseLaw F j y * kernel F δ j ω y = 1) ∧
      ∀ y, 0 ≤ kernel F δ j ω y ∧ kernel F δ j ω y ≤ 1 / (1 - δ (coordPrime F j))

/-- **M1.7 The final law is a probability mass function (proposed).** -/
def M1_FinalLawIsPMF : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → ValidSchedule δ →
    IsPMF (finalLaw F δ)

/-- **M1.8 Preservation of the full joint earlier marginal (proposed).** The final-law mass
of every complete prefix atom `{ω_{<j} = y_{<j}}` equals the stage weight. Its one-step
form gives the joint law through coordinate `j`: for every `B`,
`μ(ω_{<j} = y_{<j}, ω_j ∈ B) = stageWeight_j(y) · ∑_{z∈B} U_j(z) k_j(y, z)`. -/
def M1_MarginalPreservation : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → ValidSchedule δ →
    ∀ (j : Fin (numCoords F)) (y : CRTSpace F),
      prefixMass (finalLaw F δ) j y = stageWeight F δ j y ∧
      ∀ B : Finset (Coord F j), prefixEventMass (finalLaw F δ) j y B =
        stageWeight F δ j y * ∑ z ∈ B, baseLaw F j z * kernel F δ j y z

/-- **M1.9 Final complete-past conditional caps (proposed).** In the final law, every depth
event `a ≤ e_j` at coordinate `j`, given every complete earlier atom (including atoms of
mass zero), has conditional probability at most `min(1, C_p p^{-a})`. Here
`C_p = capConst fam δ p = c_p/(1-δ_p)`. This is a conclusion about the constructed law; it is
not assumed. -/
def M1_FinalPrefixCaps (fam : Family) : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), FamilyHyp fam F → ValidSchedule δ →
    ∀ (j : Fin (numCoords F)) (y : CRTSpace F) (a : ℕ) (t : Coord F j),
      a ≤ coordExp F j →
      prefixEventMass (finalLaw F δ) j y (depthEvent F j a t) ≤
        min 1 (capConst fam δ (coordPrime F j) / (coordPrime F j : ℝ) ^ a) *
          prefixMass (finalLaw F δ) j y

/-- **M1.10 M1 supplies exactly M2's cap hypothesis (proposed).** For any finite label type
whose coordinate events are depth events (`depth c j ≤ e_j`), the final law satisfies the
accepted `ConditionalPrefixCaps` with caps `min(1, C_{p_j} p_j^{-depth})`, and those caps lie
in `[0,1]`. -/
def M1_SuppliesM2Caps (fam : Family) : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), FamilyHyp fam F → ValidSchedule δ →
    ∀ (L : Type) [Fintype L] (depth : L → Fin (numCoords F) → ℕ)
      (res : ∀ (_ : L) (j : Fin (numCoords F)), Coord F j),
      (∀ c j, depth c j ≤ coordExp F j) →
      ConditionalPrefixCaps (finalLaw F δ) (fun c j => depthEvent F j (depth c j) (res c j))
          (fun c j => min 1 (capConst fam δ (coordPrime F j) / (coordPrime F j : ℝ) ^ depth c j)) ∧
        ∀ c j, 0 ≤ min 1 (capConst fam δ (coordPrime F j) / (coordPrime F j : ℝ) ^ depth c j) ∧
          min 1 (capConst fam δ (coordPrime F j) / (coordPrime F j : ℝ) ^ depth c j) ≤ 1

open Classical in
/-- **M1.11 Pure classes have final mass zero (proposed).** -/
def M1_PureMassZero : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → ValidSchedule δ →
    ∀ i j, IsPureAt F i j → ∑ ω, finalLaw F δ ω * (if ClassMem F i ω then 1 else 0) = 0

open Classical in
/-- **M1.12 Mixed-stage mass identity (proposed).** The final mass of the points covered by
classes mixed at `j` equals `E_μ[(α_j - δ_j)_+ / (1 - δ_j)]`. -/
def M1_MixedStageMass : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → ValidSchedule δ →
    ∀ j, ∑ ω, finalLaw F δ ω * (if MixedCovered F j ω then 1 else 0) =
      ∑ ω, finalLaw F δ ω * stageCharge F δ j ω

/-- **M1.13 Non-covering criterion (proposed).** If the total expected mixed-stage charge
under the final law is `< 1`, the family does not cover `ℤ`. -/
def M1_NoncoverCriterion : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → ValidSchedule δ →
    ∑ j, ∑ ω, finalLaw F δ ω * stageCharge F δ j ω < 1 → ¬ F.Covers

end SchroederCovering
