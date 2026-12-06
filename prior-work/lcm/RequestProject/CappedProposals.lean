module

public import RequestProject.Q024Statement
public import RequestProject.CappedConstants

/-!
# Q024 stage Q1: capped-profile PRIMARY interfaces (PROPOSALS ONLY, review pending, nothing proved)

Every claim in this file is a `def … : Prop`. None is asserted, assumed, proved, or used by any
other module. They are returned for independent statement review before any proof work.
The definitions (`capConstC`, `capProcessed`, `capCount`, `capHeightExpect`, `capStageBound`,
`capStagePrimes`, `CapRestriction`, `capTarget`, …) are concrete and carry no claim.

The accepted development is not modified: `Statements.lean`, `M1Proposals.lean`,
`M4M5Proposals.lean` and every other earlier file are imported unchanged. The accepted
`Family` type (T1/T2/T3) is not extended; instead this file introduces a generic finite-cap
exponent profile `h : ℕ → ℕ` (`h p` = largest allowed exponent of `p` in any modulus).
The Q024 profile is `q024Cap` (`h 3 = 2`, `h p = 1` for `p ≠ 3`), from `CappedConstants.lean`.

Finite-cap constants (`CappedConstants.lean`):
`s_p = ∑_{a=1}^{h p} p^{-a}`, `c_p = (1 - s_p)⁻¹`, `d_p = (c_p s_p)⁻¹`, `C_p = c_p/(1 - δ_p)`.
For Q024: `c₃ = 9/5`, `d₃ = 5/4`; `c_p = p/(p-1)`, `d_p = p - 1` for `p ≥ 5`
(proved there as routine helper lemmas).

Intended dependency chain (each arrow is proof work still to do; nothing here is proved):
* capped M1: `CappedM1_PureRemoval`, `CappedM1_BaseLawDepthCap`, `CappedM1_FinalPrefixCaps`,
  `CappedM1_SuppliesM2Caps`;
* capped M3: `CappedM3_CofactorCount`, `CappedM3_MixedLoadBound`, `CappedM3_StageLe`, then
  `CappedM3Criterion` (via the accepted generic M2 comparison and `m1_noncoverCriterion`);
* capped tail: `CappedCubicMomentBoundTail`, `CappedTailStageBound`, `CappedM4TailBound`;
* capped M5: `CappedM5Close` (data side; checker interface in `CappedM5Proposal.lean`);
* assembly: `CappedTargetFromM4M5`, `Q024RestrictionBridge`, `Q024OfCapTarget`;
* final wrapper statement: `Q024FinalWrapperStatement` (literally the reviewed
  `q024ConditionalStatement`, written out).

STATUS: these files have NOT been elaborated by Lean (no toolchain was available for the
uploaded project in this session). Syntax and elaboration errors are possible and must be
fixed, without changing the mathematical content, before review sign-off.
-/

@[expose] public section

namespace SchroederCovering

namespace Capped

open Finset M1

/-! ## 1. The capped profile family (definitions) -/

/-- Exponent-profile restriction on a family, for **every** modulus and **every** prime:
`v_p(m i) ≤ h p`. -/
def CapRestriction (h : ℕ → ℕ) (F : CongruenceFamily) : Prop :=
  ∀ (i : Fin F.size) (p : ℕ), p.Prime → (F.m i).factorization p ≤ h p

/-- The capped-profile target: no odd distinct covering (moduli `> 1`) satisfies the profile. -/
def capTarget (h : ℕ → ℕ) : Prop :=
  ∀ F : CongruenceFamily, OddDistinct F → CapRestriction h F → ¬ F.Covers

/-- `C_p = c_p / (1 - δ_p)` with the finite-cap `c_p`. -/
noncomputable def capConstC (h : ℕ → ℕ) (δ : ℕ → ℝ) (p : ℕ) : ℝ := capBase h p / (1 - δ p)

/-- Processed primes before stage `q`: odd primes `p < q` that are allowed (`h p ≥ 1`). -/
def capProcessed (h : ℕ → ℕ) (q : ℕ) : Finset ℕ :=
  (range q).filter fun p => p.Prime ∧ 3 ≤ p ∧ 1 ≤ h p

/-- Capped cofactor count `D_q = ∏_{p processed, p < q} (1 + min(K_p, h_p))`
(the empty cofactor included). For Q024 and `q ≥ 5`:
`(1 + min(K₃,2)) · ∏_{5 ≤ p < q} (1 + min(K_p,1))`. No additive seed, no exclusion of `15`. -/
def capCount (h : ℕ → ℕ) (q : ℕ) (K : ℕ → ℕ) : ℕ :=
  ∏ p ∈ capProcessed h q, (1 + min (K p) (h p))

/-- Expectation of `f(K)` under independent heights `K_p`, `p ∈ capProcessed h q`, each truncated
at `H`, with `P(K_p ≥ a) = min(1, C_p p^{-a})` (`C_p = capConstC h δ p ≥ 1`, so the accepted
`truncHeightMass` has total mass `1`). Unprocessed coordinates are `0`. -/
noncomputable def capHeightExpect (h : ℕ → ℕ) (δ : ℕ → ℝ) (H q : ℕ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ K : (capProcessed h q) → Fin (H + 1),
    (∏ p : capProcessed h q, truncHeightMass (capConstC h δ p.1) p.1 H (K p)) *
      f (fun p => if hp : p ∈ capProcessed h q then ((K ⟨p, hp⟩ : Fin (H + 1)) : ℕ) else 0)

/-- `b_q = E(D_q - 1 - δ_q d_q)_+ / (d_q (1 - δ_q))` with the finite-cap `d_q = capD h q`
(for Q024, `d_q = q - 1` at every `q ≥ 5`), heights truncated at `H`. -/
noncomputable def capStageBound (h : ℕ → ℕ) (δ : ℕ → ℝ) (H q : ℕ) : ℝ :=
  capHeightExpect h δ H q (fun K => max 0 ((capCount h q K : ℝ) - 1 - δ q * capD h q)) /
    (capD h q * (1 - δ q))

/-- Stage primes `3 ≤ q ≤ Q` allowed by the profile. -/
def capStagePrimes (h : ℕ → ℕ) (Q : ℕ) : Finset ℕ :=
  (range (Q + 1)).filter fun q => q.Prime ∧ 3 ≤ q ∧ 1 ≤ h q

/-! ## 2. Q024 bridges (proposed, unproved) -/

/-- **Proposed.** For odd distinct families with moduli `> 1`, the Q024 exponent profile is
exactly the Q024 restriction (`27 ∤ m`, and `p² ∤ m` for every prime `p ≥ 5`). -/
def Q024RestrictionBridge : Prop :=
  ∀ F : CongruenceFamily, OddDistinct F →
    (CapRestriction q024Cap F ↔
      (F.NoModulusDivisibleBy 27 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → F.NoModulusDivisibleBy (p ^ 2)))

/-- **Proposed.** The capped-profile target for `q024Cap` gives the reviewed `q024Statement`. -/
def Q024OfCapTarget : Prop := capTarget q024Cap → q024Statement

/-! ## 3. Capped M1 (proposed, unproved) -/

/-- **Capped M1.a: pure removal (proposed).** Under the profile, the pure classes at coordinate
`j` remove at most the fraction `s_p` of the residues mod `p^{e}`:
`#removed ≤ p^e · s_p`. -/
def CappedM1_PureRemoval (h : ℕ → ℕ) : Prop :=
  ∀ F : CongruenceFamily, OddDistinct F → CapRestriction h F → ∀ j : Fin (numCoords F),
    ((removedSet F j).card : ℝ) ≤
      ((coordPrime F j ^ coordExp F j : ℕ) : ℝ) * capS h (coordPrime F j)

/-- **Capped M1.b: base-law depth cap (proposed).** Every depth-`a` event (`a ≤ e_j`) has
`U_j`-mass at most `c_p p^{-a}` with the finite-cap `c_p = capBase h p`. -/
def CappedM1_BaseLawDepthCap (h : ℕ → ℕ) : Prop :=
  ∀ F : CongruenceFamily, OddDistinct F → CapRestriction h F →
    ∀ (j : Fin (numCoords F)) (a : ℕ) (t : Coord F j), a ≤ coordExp F j →
      ∑ z ∈ depthEvent F j a t, baseLaw F j z ≤
        capBase h (coordPrime F j) / (coordPrime F j : ℝ) ^ a

/-- **Capped M1.c: final complete-past conditional caps (proposed).** In the accepted final law
(`finalLaw`, unchanged), each depth event `a ≤ e_j`, given every complete earlier atom, has
conditional probability at most `min(1, C_p p^{-a})` with `C_p = capConstC h δ p`. -/
def CappedM1_FinalPrefixCaps (h : ℕ → ℕ) : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → CapRestriction h F → ValidSchedule δ →
    ∀ (j : Fin (numCoords F)) (y : CRTSpace F) (a : ℕ) (t : Coord F j),
      a ≤ coordExp F j →
      prefixEventMass (finalLaw F δ) j y (depthEvent F j a t) ≤
        min 1 (capConstC h δ (coordPrime F j) / (coordPrime F j : ℝ) ^ a) *
          prefixMass (finalLaw F δ) j y

/-- **Capped M1.d: M1 supplies M2's cap hypothesis (proposed).** As the accepted
`M1_SuppliesM2Caps`, with caps `min(1, C_{p_j} p_j^{-depth})`, `C_p = capConstC h δ p`. -/
def CappedM1_SuppliesM2Caps (h : ℕ → ℕ) : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → CapRestriction h F → ValidSchedule δ →
    ∀ (L : Type) [Fintype L] (depth : L → Fin (numCoords F) → ℕ)
      (res : ∀ (_ : L) (j : Fin (numCoords F)), Coord F j),
      (∀ c j, depth c j ≤ coordExp F j) →
      ConditionalPrefixCaps (finalLaw F δ) (fun c j => depthEvent F j (depth c j) (res c j))
          (fun c j => min 1 (capConstC h δ (coordPrime F j) / (coordPrime F j : ℝ) ^ depth c j)) ∧
        ∀ c j, 0 ≤ min 1 (capConstC h δ (coordPrime F j) / (coordPrime F j : ℝ) ^ depth c j) ∧
          min 1 (capConstC h δ (coordPrime F j) / (coordPrime F j : ℝ) ^ depth c j) ≤ 1

/-! ## 4. Capped M3 (proposed, unproved) -/

/-- Cofactor of `m` at the prime `q`: `m / q^{v_q(m)}`. -/
def capCof (q m : ℕ) : ℕ := m / q ^ m.factorization q

/-- Class `i` agrees with `ω` at every coordinate before `j` (its earlier prefix event holds). -/
def ActiveBefore (F : CongruenceFamily) (j : Fin (numCoords F)) (i : Fin F.size)
    (ω : CRTSpace F) : Prop :=
  ∀ k, k < j → ((ω k : ℕ) : ℤ) ≡ F.a i
    [ZMOD ((coordPrime F k ^ (F.m i).factorization (coordPrime F k) : ℕ) : ℤ)]

open Classical in
/-- Active nonempty cofactor labels at stage `j`: cofactors at `q = p_j` of the classes mixed at
`j` whose earlier prefix event holds at `ω`. -/
noncomputable def activeCofactors (F : CongruenceFamily) (j : Fin (numCoords F))
    (ω : CRTSpace F) : Finset ℕ :=
  (univ.filter fun i => IsMixedAt F i j ∧ ActiveBefore F j i ω).image
    fun i => capCof (coordPrime F j) (F.m i)

/-- Eligible cofactor at stage `q` under exponent bounds `K` and the profile `h`. -/
def CapElig (h : ℕ → ℕ) (q : ℕ) (K : ℕ → ℕ) (d : ℕ) : Prop :=
  d ≠ 0 ∧ Odd d ∧ (∀ p : ℕ, p.Prime → p ∣ d → p < q) ∧
    ∀ p : ℕ, p.Prime → p < q → d.factorization p ≤ min (K p) (h p)

/-- **Capped M3.a: cofactor count (proposed).** Any finite set of eligible nonempty cofactors
has at most `D_q - 1` elements, `D_q = capCount h q K`. -/
def CappedM3_CofactorCount (h : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) (K : ℕ → ℕ) (D : Finset ℕ), (∀ d ∈ D, d ≠ 1 ∧ CapElig h q K d) →
    D.card + 1 ≤ capCount h q K

/-- **Capped M3.b: ending-prime load bound (proposed).** `α_q ≤ L_q / d_q`, where `α_q` is the
accepted mixed load `mixedLoad`, `L_q` the number of active nonempty cofactor labels, and
`d_q = capD h q` (`= q - 1` for Q024 at `q ≥ 5`). -/
def CappedM3_MixedLoadBound (h : ℕ → ℕ) : Prop :=
  ∀ F : CongruenceFamily, OddDistinct F → CapRestriction h F →
    ∀ (j : Fin (numCoords F)) (ω : CRTSpace F),
      mixedLoad F j ω ≤ ((activeCofactors F j ω).card : ℝ) / capD h (coordPrime F j)

/-- **Capped M3.c: per-stage estimate (proposed).** The expected stage charge under the accepted
final law is at most the capped stage bound, for any truncation `H ≥` every exponent. -/
def CappedM3_StageLe (h : ℕ → ℕ) : Prop :=
  ∀ (F : CongruenceFamily) (δ : ℕ → ℝ), OddDistinct F → CapRestriction h F → ValidSchedule δ →
    ∀ H : ℕ, (∀ k, coordExp F k ≤ H) → ∀ j : Fin (numCoords F),
      ∑ ω, finalLaw F δ ω * stageCharge F δ j ω ≤ capStageBound h δ H (coordPrime F j)

/-- **Capped M3 criterion (proposed).** For any valid schedule, if all truncated partial sums of
the capped stage bounds are bounded by some `s < 1`, the capped-profile target holds. -/
def CappedM3Criterion (h : ℕ → ℕ) : Prop :=
  ∀ δ : ℕ → ℝ, ValidSchedule δ →
    (∃ s < 1, ∀ Q H : ℕ, ∑ q ∈ capStagePrimes h Q, capStageBound h δ H q ≤ s) →
    capTarget h

/-! ## 5. Capped tail (proposed, unproved) -/

/-- **Capped tail factor (proposed).** For a profile with cap `1` from `5` on, at a prime
`p ≥ 5` with `δ_p = 1/2` (so `C_p = 2p/(p-1)`), for every truncation `H`:
`E(1 + min(K_p, h_p))^3 ≤ (p/(p-1))^14` (the exact value is `1 + 14/(p-1)` for `H ≥ 1`). -/
def CappedCubicMomentBoundTail : Prop :=
  ∀ (h : ℕ → ℕ), CapOneFromFive h → ∀ (δ : ℕ → ℝ) (p H : ℕ), p.Prime → 5 ≤ p → δ p = 1 / 2 →
    ∑ a ∈ range (H + 1), truncHeightMass (capConstC h δ p) p H a *
        (1 + ((min a (h p) : ℕ) : ℝ)) ^ 3 ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ 14

/-- **Capped tail stage comparison (proposed).** For an allowed prime `q ≥ 3` and `δ_q = 1/2`:
`b_q ≤ (32/27) E D_q^3 / (q-2)^3` (cubic hinge with `d_q`, then `d_q ≥ q - 2`). -/
def CappedTailStageBound (h : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ → ℝ) (H q : ℕ), q.Prime → 3 ≤ q → 1 ≤ h q → ValidSchedule δ → δ q = 1 / 2 →
    capStageBound h δ H q ≤
      32 / 27 * capHeightExpect h δ H q (fun K => (capCount h q K : ℝ) ^ 3) / ((q : ℝ) - 2) ^ 3

/-- The capped incoming complete third moment `E D_{B+1}^3` at truncation `H`. -/
noncomputable def capIncomingCubic (h : ℕ → ℕ) (δ : ℕ → ℝ) (H B : ℕ) : ℝ :=
  capHeightExpect h δ H (B + 1) (fun K => (capCount h (B + 1) K : ℝ) ^ 3)

/-- **Capped M4 tail bound (property).** Same form as the accepted `M4TailBound`, with the
capped stage bounds and incoming moment. The accepted `tailMultiplier` is unchanged. -/
def CappedM4TailBound (h : ℕ → ℕ) : Prop :=
  RosserSchoenfeldThm1 → RosserSchoenfeldThm8Lower → RosserSchoenfeldThm8Upper →
    ∀ (δ : ℕ → ℝ) (B πB : ℕ) (ℓ M : ℝ),
      ValidSchedule δ → 286 ≤ B → (∀ p, B < p → δ p = 1 / 2) →
      5 ≤ ℓ → ℓ < Real.log B → πB ≤ Nat.primeCounting B →
      (∀ H, capIncomingCubic h δ H B ≤ M) →
      ∀ Q H, ∑ q ∈ (capStagePrimes h Q).filter (fun q => B < q), capStageBound h δ H q ≤
        M * tailMultiplier B ℓ πB

/-- **Capped M4 tail (proposed claim).** Every profile with cap `1` from `5` on has the capped
tail bound. The three Rosser–Schoenfeld predicates stay hypotheses inside `CappedM4TailBound`. -/
def CappedM4TailHolds : Prop :=
  ∀ h : ℕ → ℕ, CapOneFromFive h → CappedM4TailBound h

/-! ## 6. Capped M5 certificate (property; checker interface in `CappedM5Proposal.lean`) -/

/-- Capped head bound: stage bounds at allowed stage primes `q ≤ B` sum to at most `head`,
for every `Q` and every truncation `H`. -/
def CappedM5HeadBound (h : ℕ → ℕ) (δ : ℕ → ℝ) (B : ℕ) (head : ℝ) : Prop :=
  ∀ Q H, ∑ q ∈ (capStagePrimes h Q).filter (fun q => q ≤ B), capStageBound h δ H q ≤ head

/-- Capped incoming moment: `M` bounds the incoming third moment at every truncation. -/
def CappedM5IncomingMoment (h : ℕ → ℕ) (δ : ℕ → ℝ) (B : ℕ) (M : ℝ) : Prop :=
  ∀ H, capIncomingCubic h δ H B ≤ M

/-- **Capped closing certificate (property).** Same shape as the accepted `M5Close`. No
numerical value is assumed here; the intended instance is the frozen Q024 integer-threshold
schedule with `B = 600000`, `ℓ = 12`, `πB = 0`. -/
def CappedM5Close (h : ℕ → ℕ) : Prop :=
  ∃ (δ : ℕ → ℝ) (B πB : ℕ) (ℓ M head : ℝ),
    ValidSchedule δ ∧ 286 ≤ B ∧ (∀ p, B < p → δ p = 1 / 2) ∧
    5 ≤ ℓ ∧ ℓ < Real.log B ∧ πB ≤ Nat.primeCounting B ∧
    CappedM5HeadBound h δ B head ∧ CappedM5IncomingMoment h δ B M ∧
    head + M * tailMultiplier B ℓ πB < 1

/-! ## 7. Assembly and the final wrapper statement (proposed, unproved) -/

/-- **Assembly (proposed).** The capped tail and a capped certificate give the capped target,
through `CappedM3Criterion`. The analytic hypotheses stay hypotheses. -/
def CappedTargetFromM4M5 (h : ℕ → ℕ) : Prop :=
  CappedM4TailBound h → CappedM5Close h →
    (RosserSchoenfeldThm1 → RosserSchoenfeldThm8Lower → RosserSchoenfeldThm8Upper → capTarget h)

/-- **Final wrapper statement (for review; not proved).** Written out literally; it is the
reviewed `q024ConditionalStatement`. The eventual theorem must be
`theorem q024Statement_holds : RosserSchoenfeldThm1 →
    (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → q024Statement`
with no M5, run, seed, range, numerical or extra analytic premise. -/
def Q024FinalWrapperStatement : Prop :=
  RosserSchoenfeldThm1 →
    (RosserSchoenfeldThm8Lower ∧ RosserSchoenfeldThm8Upper) → q024Statement

end Capped

end SchroederCovering
