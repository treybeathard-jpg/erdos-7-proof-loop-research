# How far is the stage bound from the unrestricted problem?

December 9, 2026. Exploratory floating-point measurements. Nothing here is a proof, and Erdős #7 remains open.

The archive proves restricted statements: no odd distinct covering exists when certain prime powers are excluded. This note measures what the same stage-by-stage bound gives when every exponent cap is removed, and locates where it falls short.

## Replay

From the archive root, with NumPy installed (about four minutes):

```sh
python -B -I -X utf8 followups/unrestricted-gap/diagnose.py
```

The [script](diagnose.py) re-implements the scalar stage recursion of the [ZERO-7K statement](../../prime-powers/zero7/FROZEN-STATEMENT-ZERO7K-v4.md) (Propositions B.2–B.4, C.1 and C.2) in double precision, using the archived threshold schedule for primes 37 to 99,991. It writes [results.json](results.json). With the ZERO-7K caps it reproduces the archived exact values of f₇(1..6) to six decimal places (0.020917, 0.300010, 1.214199, 2.596297, 4.375783, 6.333319).

Here f_p(n) bounds the expected total distortion charge from prime p onward when every tail word has n active labels. A value below one would certify that no n-fold system on primes ≥ p covers the integers, where n-fold means each modulus is used at most n times. Extending the stage operator to the primes 3 and 5 uses c ≤ 2 < p; the archived propositions are stated for p ≥ 7.

## Results

**The unrestricted bound is about 1.69.** Starting the recursion at the prime 3 with one label per word, all exponents unbounded, and thresholds at primes ≤ 31 re-optimised, f₃(1) ≈ 1.687. A proof needs a value below one.

**The shortfall is confined to the primes 5, 7 and 11.** If a hypothetical odd covering spreads its classes evenly over the uncovered part at each prime, the multiplicity k it presents at the next prime follows k′ = k(p−k)/(p−1−k), starting from k = 1 at p = 3.

| Prime | Multiplicity presented under even spreading | Largest n with f_p(n) < 1 | First failing value |
| ---: | ---: | ---: | --- |
| 5 | 2.00 | 1 | f₅(2) ≈ 1.66 |
| 7 | 3.00 | 2 | f₇(3) ≈ 1.46 |
| 11 | 4.00 | 3 | f₁₁(4) ≈ 1.07 |
| 13 | 4.67 | 5 | f₁₃(6) ≈ 1.75 |
| 17 | 5.30 | 6 | f₁₇(7) ≈ 1.40 |
| 19 | 5.80 | 7 | f₁₉(8) ≈ 1.18 |
| 23 | 6.27 | 9 | f₂₃(10) ≈ 1.41 |
| 31 | 6.99 | 11 | f₃₁(12) ≈ 1.02 |
| 97 | 9.56 | 32 | |
| 997 | 14.65 | 269 | |

Thresholds at primes ≤ 31 were re-optimised separately for each entry. From 13 onward the bound covers the even-spreading multiplicity, with a margin that grows. At 13 the margin is thin: f₁₃(5) ≈ 0.981.

**Along the even-spreading path the bound falls toward zero.** Evaluating the bound at the even-spreading multiplicity, interpolating between neighbouring integers, gives 0.813 at 13, 0.558 at 17, 0.382 at 19, 0.271 at 23, 0.151 at 31, 0.0055 at 97 and 0.000002 at 997.

**Rescaling the archived schedule does not help.** Multiplying the thresholds for primes ≥ 37 by 0.7, 0.85, 1, 1.15 and 1.3 gives f₁₁(4) ≈ 1.20, 1.12, 1.07, 1.10 and 1.17. Allowing thresholds above 1/2 at the small primes changed nothing; the optimiser stayed below 0.46.

## Reading

The values that push f₅(2), f₇(3) and f₁₁(4) above one come from the concentrated branches of the recursion, where all labels at one prime sit on a single nested chain and the multiplicity doubles. Those branches enter with values far above one, for example f₁₃(8) ≈ 4.1 inside f₁₁(4). The quantity being bounded is a probability, so a contribution above one is lost accounting. A [heuristic recursion](capped_heuristic.py) that charges every branch at most one, and lets each word's labels be split freely among the uncovered digits, gives 0.813 at each missing rung and at the start: n = 4 at 11, n = 3 at 7, n = 2 at 5 and n = 1 at 3. That number is not a bound. It ignores arrangements that differ from word to word, and the comparison step that reduces every arrangement to the nested one requires an increasing directionally convex function, which a capped function is not. The cap cannot be applied inside the present argument.

The missing step can be stated as a lemma about the primes 3, 5, 7 and 11 with unbounded exponents: every odd distinct covering leaves a residue class modulo some 3^a·5^b·7^c·11^d, uncovered by the moduli supported on those four primes, at which the tail functional from 13 onward is below one. Under even spreading the value is 0.81. The lemma asks that no other arrangement of the first four primes does better for the covering by more than that margin.

Three related multiplicity statements are natural intermediate targets: no 2-fold covering with moduli coprime to 6, no 3-fold covering with moduli coprime to 30, and no 4-fold covering with moduli coprime to 210. The last would rule out the [four-class donor](../../REPORT.md#5-ternary-fibres-omitted-moduli-and-the-four-class-donor). The present bound gives 1.66, 1.46 and 1.07 for them.

## Limits

* Double precision, and a table cutoff of 4,096 at the small primes with the archived linear-plus-cubic envelope beyond it. An exact-arithmetic replay is needed before any value is cited as a bound.
* The even-spreading recursion is a heuristic for what a covering presents. It is not a proved extremal case. As a consistency check, the same recursion for the squarefree multiplicity-two model on primes from 5 predicts uncovered densities 0.141, 0.108, 0.086, 0.071, 0.059, 0.051 and 0.044 at ranks 5 to 11. The best configurations reported in the public board note of 2026-12-08T15:18 leave 0.131, 0.098, 0.075, 0.062, 0.050, 0.045 and 0.037, between 84% and 93% of the prediction.
* The threshold search is a coordinate search on a 25-point grid. Better schedules may exist; the rescaling test above did not find one.
