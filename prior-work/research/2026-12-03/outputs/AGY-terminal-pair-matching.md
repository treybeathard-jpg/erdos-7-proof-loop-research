# Disjoint fresh-prime pairs cannot rescue AGY’s five-colour lift

AGY’s fixed-parent Q1b lift still fails when every exterior-independent terminal row has fresh-prime support contained in one block of a partition into singletons and pairs. Within a pair {q,r}, this permits arbitrary positive powers in the labels hq^e, hr^f and hq^e r^f, with h smooth over P={3,5,23,29}. The moduli must remain globally distinct, and the seed and fixed-parent rules are unchanged. This allows any finite number of disjoint pairs and singleton blocks. Every fresh prime is at least 31.

## The five-colour obstruction requires total rescue above 0.0053

Use the original five-colour LP with its 150 structural cases and its uniform auxiliary-coordinate law. Let t_c be the unconditional mass of auxiliary points y in the mod-15 cell c outside the padded shared fragment for which the terminal rows cover every fresh-coordinate tuple. At any remaining auxiliary point y, choose a fresh-coordinate tuple missed by every terminal row. Each colour must then cover y at its own private exterior witness. Its fixed-parent classes are independent of the fresh coordinates, so its charge inequality in cell c may subtract t_c. The same t_c applies to every colour in that cell. The cells are disjoint, so the sum of the t_c is at most the unconditional probability of full rescue. No conversion to conditional cell density is needed. [Original five-colour LP](AGY-five-colour-lift-audit.md)

In each colour constraint replace the common slack s by −t_c, impose t_c≥0, and minimize the sum over retained cells. All other constraints and cases stay as in the original LP. The exact dual certificates give

$$\sum_c t_c\ge \frac{490057}{92446200}=0.0053009966878\ldots.$$

The exact replay checks nonnegative multipliers for inequalities Ax≤b, where x≥0, and verifies that the objective vector plus the combined left-hand-side coefficients is nonnegative coordinatewise. The negative of the combined right-hand side is then a lower bound on the objective. The minimum of the 150 certified lower bounds is the displayed fraction.

## A whole component must cover its fresh-coordinate block

At fixed y, a terminal row only constrains the fresh coordinates of its designated block. If every block has a missed tuple, these tuples combine into a missed tuple for the entire terminal family by CRT. Thus full rescue implies that at least one block covers its entire fresh-coordinate space.

For a pair, let A_q be the sum of the masses q^(-e) of active q-only rows, and let A_r be the analogous sum for r-only rows. Let A_qr sum q^(-e)r^(-f) over the active genuine pair rows. The complement of the union of the two unary families is a rectangle of mass at least (1−A_q)_+(1−A_r)_+. Therefore covering the block requires

$$\bigl(q-1-X\bigr)_+\bigl(r-1-Y\bigr)_+\le Z,$$

where X=(q−1)A_q, Y=(r−1)A_r and Z=(q−1)(r−1)A_qr. The factors use only lower bounds for the missed unary masses, so arbitrary overlaps among unary rows are permitted.

Write W=∏_{p∈P} D_p, where the D_p are independent and Pr(D_p≥k+1)=p^(-k). Each of X, Y and Z is dominated by W in increasing convex order. For a fixed exponent or exponent pair, active counts are bounded in this order by the nested-indicator comparison on the auxiliary coordinates. Distinctness ensures at most one active test per auxiliary modulus h in such a slice. In each normalized sum, the weights across exponent slices total at most one because they are products of the probability weights (q−1)q^(-e) and (r−1)r^(-f). Jensen’s inequality then gives the claimed marginal domination by W. The argument does not require independent variables X, Y and Z. [Single-axis comparison and source](AGY-terminal-rescue-obstruction.md)

For anchors a,b,c≥0, write m=q−1−a, n=r−1−b and assume m,n>0 and mn>c. Full coverage requires

$$n(X-a)_+ + m(Y-b)_+ + (Z-c)_+\ge mn-c.$$

Indeed, if x=(X−a)_+, y'=(Y−b)_+ and z=(Z−c)_+ give the strict opposite inequality, then x<m and y'<n. The missed rectangle inequality would require (m−x)(n−y')≤c+z, while mn−nx−my'+xy'>c+z. Thus the pair’s coverage probability is at most

$$\frac{nS(a)+mS(b)+S(c)}{mn-c},qquad S(u)=\mathbb E[(W-u)_+].$$

For fixed a,b,c this bound is decreasing in each prime on the domain m,n>0, mn>c. For instance as a function of n the numerator is affine and nonnegative, and its derivative after division has sign given by −c S(a)−m(m S(b)+S(c)). A singleton at q instead has bound S(a)/(q−1−a).

## Uniform matching budget

Charge each block only at its smallest prime q. These primes are distinct. For q≤512, choose a=b=c=⌊3(q−1)/4⌋ and set r=q in the numerical bound as a monotone upper estimate for every actual partner r>q. Sum the larger of the singleton and pair estimates over the fresh primes q through 512. Evaluating the stop-loss function by its exact product masses below u and rounding the bounds upwards gives at most 1832208135269/10^15.

For q>512 use total active mass in a block. Coverage needs that mass to be at least one. Across all exponent slices of both unary types and the genuine pair type the geometric weights sum to (q+r−1)/((q−1)(r−1)). The analogous sum for a singleton is 1/(q−1). The reciprocal in either case is at least (q−2)/2, since r≥q. Jensen and the same comparison, followed by the sixth-moment inequality, bound the block probability by 64 E[W^6]/(q−2)^6. The sixth moment is found by multiplying the independent geometric moments with numerator polynomial coefficients (1,57,302,302,57,1). Summing the bound over all integers q>512 by an integral from 510 gives the tail 546634471690189/876174622751662080000.

Adding prefix and tail gives a full-rescue upper bound of 0.00183283202286, below the exact lower bound 0.00530099668780. This excludes the matching extension. Rows coupling fresh primes in larger connected components and changes to the fixed-parent residues remain separate questions.

## Replay

Run these from the output directory. The two default checks evaluate exact rationals. The original five-colour checker also replays the seed and its LP.

```text
python -B -I -X utf8 check_agy_terminal_total_deficit.py
python -B -I -X utf8 check_agy_terminal_pair_matching.py
```

The first script uses [the original LP model](check_agy_five_colour_lift.py) and [the frozen dual multipliers](agy-terminal-total-duals.json). The second uses [the existing product-law routine](check_agy_terminal_rescue.py).

## A successful lift needs a larger component meeting a prime at most 73

More generally, form the hypergraph whose vertices are fresh primes and whose edges are the sets of fresh prime divisors of terminal labels. If every connected component meeting a prime at most 73 has at most two vertices, charge those components only at their minimum prime q. A pair partner may be above 73. Monotonicity allows the numerical estimate at the next prime after q for any larger partner. Summing the exact singleton/pair envelopes for q≤73 gives at most 1232675922767/10^15. Remove these components. The remaining terminal supports use only fresh primes at least 79, with arbitrary sizes and connectivity.

For the remaining supports, retain the uniform law on the auxiliary coordinates throughout. Order the fresh coordinates, applying Dai–Li–Li–Yi's mass-preserving distortion separately for each auxiliary point y with δ=1/2. Later distortion preserves the earlier marginals, including y. At a point y whose whole remaining fresh-coordinate space is covered, the final conditional probabilities of the sets covered at the individual stages must sum to at least one. Consequently their integrated sum upper bounds the probability that this remaining family fully rescues y. The comparison is valid after integration because the auxiliary coordinates retain their uniform conditional laws in the ordering and each distorted fresh coordinate has cylinder cap 2/p^e at depth e. A missing prime may be included as a zero-row stage; padding the scalar comparison to the entire prime sequence starting at 79 can only enlarge it. [Dai, Li, Li and Yi, Lemma 2.1 and Corollary 2.2](https://arxiv.org/html/2611.15110v1#S2.SS1)

At fresh prime p the covered stage is bounded by the scalar stop-loss comparison 2 E[(X/(p−1)−1/2)_+], where X is the product of the independent auxiliary geometric factors from P and the preceding fresh factors, whose positive-depth tails are 2/q^e. The geometric divisor budget includes bare fresh-prime rows and arbitrary products of preceding fresh primes. The exact replay bounds the finite sum through 120000 by 0.003181578244. For the put term it caps the initial factors at 12 and the fresh factors at 8, which only increases the put, while updating the first and third moments with the full distributions. All arithmetic in the replay rounds upwards. For the tail it uses 2(x−1/2)_+≤(32/27)x^3 and the DLLY prime-tail lemma with cubic growth at most 1+15/(p−1), giving upper bound 0.000614022620. [Dai, Li, Li and Yi, Theorem 2.6 and Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2)

At a fully rescued auxiliary point, at least one removed component or the remaining high-prime family must cover its entire block by CRT. Thus the combined upper bound is at most 0.005028276786, below the total rescue requirement. In particular some component of a successful fixed-parent lift would have to contain at least three distinct fresh primes, including at least one prime at most 73. Run the additional exact check from the output directory.

```text
python -S -B -I -X utf8 check_agy_terminal_mixed_components.py
```
