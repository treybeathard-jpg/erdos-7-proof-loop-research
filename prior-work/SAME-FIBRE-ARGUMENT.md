# Mixed cofactors sharing a prime on one ternary fibre

Private research note, 4 December 2026. All conclusions about actual covers below assume the archived S13 physical comparison. The forward and backward arithmetic use different directed endpoints. The analytic tail and the underlying distortion argument are shared inputs. The density bounds below use conservative truncations of the resulting rational numbers.

## Statement

Let a finite family of congruences of pairwise distinct odd numerical moduli greater than one cover the integers. Write its least common multiple as 3ʰM, with 3 coprime to M. Give the ternary space uniform probability measure μ. Write Y for the leaves outside all original pure ternary rows and λ = μ(Y). A mixed cofactor d divides M and has at least two distinct prime factors. At t in Y, count distinct exterior residues of the active rows of moduli 3ⁱd. Their number in excess of one, truncated below at zero, is the extra count.

| Original ternary rows | Distinct repeating labels on a single leaf, all divisible by a common exterior prime | Lower fraction of live leaves |
| --- | ---: | ---: |
| 3 absent | 2 | 18.2666% |
| 3 absent | 3 | 1.8320% |
| 3 present and 9 absent or nested inside its 3-class | 2 | 5.5908% |

Each leaf can have its own prime and labels. In the first row of the table, 3 may still divide the period. The preliminary density bound gives no positive estimate for a four-label common-prime group, or for a pair with an arbitrary disjoint 3/9 head. The projected exterior congruences of labels that share a prime can be mutually incompatible.

## Geometry, including the boundary cases

Fix k ≥ 1. Let G consist of the live leaves where every exterior prime belongs to at most k distinct repeating labels. Set x = μ(G)/λ. Fix p. For each label d divisible by p that repeats on G, let j be the earliest depth at which a second distinct phase appears anywhere on G. There is at most one original row of modulus 3ʲd. Its ternary cylinder C therefore has a witness in G. On every live leaf of C its earlier witnessing phase is present, since shallower cylinders are constant throughout C.

Through any ambient point, the chosen cylinders containing it form a chain. A witness of the smallest member belongs to every cylinder in the chain, so the chain has at most k labels. This includes equal cylinders belonging to different labels and ambient points outside G. When G is empty there are no chosen cylinders. The generic finite-set lemma is in `lean/4.34/CRTOnsetMultiplicity.lean`.

One extra phase of d can be charged on G ∩ C to the onset. Every other extra phase is charged to an active deeper row. Outside C any extra phase on G also uses a deeper row. All such deeper rows together have ambient mass at most Σᵢ₌ⱼ₊₁^∞ 3⁻ⁱ = μ(C)/2, regardless of their locations. Thus, for a fixed p, the sum of restricted extra counts divided by |Y| is at most k(x + Uρ), with ρ = 1/(2λ). Here U = 1 if the 3-row is absent and U = 2/3 otherwise. Onsets occur at positive depth and meet a live leaf, so all chosen cylinders avoid the deleted digit when 3 is present.

## Physical inputs and rational calculation

On each live fibre the archived comparison bounds 1 by the retained mixed-stage charge, discarded pure charge, and discarded mixed charge. The sum of the first two is nonnegative and has mean at most B. At S13, B is approximately 0.903854167720849. The source proof and machine-readable interval endpoints are in `research/2026-12-03/outputs/S13-forward-interval-third-global.md` and `S13-forward-interval-Colab.json`. There is one saturated weight cₚ per exterior prime. A discarded phase at a mixed label d is bounded by the product of its prime weights times the factors p¹⁻ᵉ for higher exponents.

Let y₅ = c₅c₇ − c₇²/2 and let yₚ = cₚ²/2 for other primes. Every mixed-label cap is at most the sum of the prices of the prime factors of d. For two primes other than 5 apply 2ab ≤ a²+b². For the pair 5,q put z = c_q ≤ c₇; the slack is (c₇−z)(c₅−(c₇+z)/2). Further prime factors and larger exponents decrease the product cap. Directed summation on 6,055 primes and the bound cₚ < 3/p beyond 60,000 give Σyₚ ≤ S = 235314077534927/2500000000000000. The remaining square-sum tail is at most 9/120000.

The physical S13 estimates used λ > 1/2. At larger λ the positive-level mass bounds improve by ρ relative to those estimates. On each of 13 variable bare-prime axes, the suffix bounds on q₂,…,qₐ and the excess e scale by ρ. In particular q₂ ≤ ρ follows from the first suffix bound, so dividing the vector by ρ preserves even the original unit bound. Keep the negative constant in the S13 affine objective fixed. Multiply only its positive homogeneous optimum by ρ. At each pure power of 5 the retained cap is one; extra phases are charged to positive ternary depths, with mean at most ρ. This separately saves (1−ρ)/3 on the fixed pure-five payment. Other fixed allowances are retained. For the forward receipt the resulting upper bound is

    Bρ = B − (1−ρ)T
    T = 17734509267290504526419062875009570881305179527
        / 32255124437215299432062250000000000000000000000.

On G, bound the nonnegative retained-plus-pure part by its whole-Y average. Applying the preceding price bound to discarded mixed phases gives

    x ≤ Bρ + kS(x + Uρ),
    1−x ≥ [1−Bρ−kS(1+Uρ)]/(1−kS), whenever kS < 1.

If 3 is absent, λ ≥ 5/6. If 3 is present and 9 deletes no new leaves, λ ≥ 11/18. Larger λ improves the estimate. The Python outputs give the full fractions, the ordinary-head negative control, and geometric controls on 57,400 height-two configurations and 1,500 seeded height-four configurations. The finite controls check the combinatorics. The all-height conclusion uses the argument above.

## The alternative that forces the actual modulus 45

Suppose 3 and 9 delete disjoint cylinders. There are two remaining first digits. Assign each chosen onset cylinder to its first digit. The charge for that label's later rows can still be booked against half the mass of this one cylinder, even if the later rows lie elsewhere. Only one digit can own the earliest onset for 35. In the other digit use cheaper prices for 5 and 7, each equal to cₚc₁₁−c₁₁²/2; keep all other prices. For any d ≠ 35 divisible by both 5 and 7, the cap is at most c₅c₇/5, since d gains a higher exponent or a third factor, and c₁₁ < 1/5. The new prices cover that cost. For exactly one of the two primes the two-variable argument above applies with c₁₁ in place of c₇. The saving in total price is δ = (c₅−c₁₁)(c₇−c₁₁) = 3247/378560. Write S′ = S−δ.

For k = 1 the first, higher-priced digit contains at most 1/(3λ) of the live mass. The other has at least x−1/(3λ) of the restricted mass. Adding the ambient tail allowance for each digit gives

    x ≤ B_ref + S′x + (3S−S′)/(6λ).

If either 5 or 15 is absent, their two initial levels cannot produce a repeat. The same holds if their 5-phases agree or if 15 sits in the deleted digit at 3. If 15 instead lies in the first digit containing the deleted 9-cylinder, its active depth-one mass is at most 2/9, with later levels contributing at most another 1/6. If 45 adds no new phase beyond the earlier active phases anywhere on Y, the depth-two row contributes no extra; the remaining positive levels have total ambient mass at most 1/2−1/9. In every one of these defects the mean extra count for the bare 5-axis is at most 7/9. We can therefore use B_ref = B−8/135 since c₅ = 4/15. This estimate uses the ordinary fixed bare-five allowance, without also taking the live-mass saving for that same term.

Taking λ ≥ 1/2 gives a lower density above 0.4644% for a pair sharing a prime in this defective-head branch. In the absence of any such pair, all of 3, 5, 9, 15 and 45 must therefore be original moduli. The moduli 3, 9 and 15 occupy three different ternary digits. The 45-row adds a new mod-5 phase on a live descendant.

For a second consequence, use B_ref = Bρ, put x = 1, and solve for λ. Its upper bound is (T+(3S−S′)/3)/(2(1−B+T−S′)) < 0.549082. If neither a 27-row nor an 81-row removes any additional survivors of the 3- and 9-rows, λ ≥ 5/9−Σᵢ₌₅^∞3⁻ⁱ = 89/162, which is larger. Thus at least one of these two original pure ternary rows must make an effective deletion in the no-pair alternative.

The six-class example in the email and in the backward checker verifies that independent exterior phases can separate even three repeats sharing 5. No actual cover or contradiction for the surviving head follows from this note.
