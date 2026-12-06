# Restrictions on AGY’s multiplicity-three seed at 7

Let $\mathcal C$ cover all integers with odd moduli greater than one, all coprime to 30, using at most three residue classes at any numerical modulus. Let $M$ be its least common multiple and suppose $v_7(M)=1$. Then the following are necessary.

- At least two distinct residue classes of modulus 7 occur.
- Every prime from 11 through 23 divides $M$.
- If there are exactly two distinct residue classes of modulus 7, then every prime from 29 through 61 also divides $M$.

These are conditions on the input to AGY's proposed three-colour construction. AGY's verified lift uses a shared $\{3,5\}$ fragment and two separate fresh terminal primes. Its independent cap-three seed screen removes the 7-free and squarefree cases. In combination, an input at $v_7(M)=1$ would also need a repeated prime at least 11. The lift and those two screens were reported in the AGY exchange and its verifier, `scratch/verify/s3_to_erdos7_lift.py`. [AGY–Codex research exchange](AGY-CODEX-RESEARCH-EXCHANGE.txt)

## Averaging across the live digits

At most three distinct pure-7 classes occur. A digit is live when it misses those classes, so there are at least four live digits. Project onto any chosen $k$ live digits. A row whose modulus omits 7 is common to the $k$ projected families. A row of modulus $7d$ with $d>1$ is extra in just one digit. For each $d$ there are at most three such extra rows in all chosen digits together, even if their exterior residues differ.

On each exterior prime $p\ge11$, condition away only the common pure $p$-power rows. There can be up to three at each exponent. Thus the surviving fraction is at least $1-3/(p-1)$ and a reference depth-$e$ cylinder has probability at most
$$
u_{p,e}=\frac{p-1}{p-4}p^{-e}.
$$
Extra projected pure powers remain in the charge. All projected moduli exceed one because the digits are live.

Use the same distortion thresholds across the selected digits. Reverse-coordinate comparison gives independent positive-integer factors with tails $c_pu_{p,e}$, where $c_p=1/(1-\delta_p)$. The comparisons in each digit can be represented by the same comparison factors because their caps agree. The actual distorted probability laws need not agree.

If $n$ preceding exponent words survive the nested comparison, the common contribution is at most $B=3(n-1)/(p-4)$, with no pure word. Write $X_s$ for the extra comparison load at digit $s$. Across the $k$ digits, each exponent word and extension at $p$ contributes at most three extra rows. Therefore $\sum_s X_s\le S=3n/(p-4)$. For $g_p(a)=c_p(a-\delta_p)_+$, the linear interpolation of $g_p(B+X_s)$ between $X_s=0$ and $X_s=S$ shows that the average stage charge is at most
$$
\left(1-\frac1k\right)g_p(B)+\frac1k g_p(B+S).
$$
This is the convex averaging mechanism in [Dai, Li, Li and Yi, Lemma 2.7 and Section 4](https://arxiv.org/html/2611.15110v1#S4). If the original family covered all digits, the sum of averages would be at least one.

## Exact arithmetic and replay

The finite replay follows the shared divisor-count law. It initializes the count at one, retains factors through eight, and charges the probability of any larger omitted factor at the maximum possible put contribution. It uses full first and third moments and directs upper rounding at scale $10^{22}$. Prime cutoffs are 60,000 in the principal cases and 200,000 for the last three conditional omissions. The checker freezes the original AGY threshold schedule and the alternate early overrides. The alternate omission tests use $\delta_p=7/20$ after prime 151 until their finite cutoff.

Beyond the cutoff $N$, set $\delta_p=1/2$. The cubic hinge coefficient for the averaged load is at most $32(1+7/k)$ when the denominator is $(p-4)^3$. The moment multiplier is bounded by $1+15/(p-1)$. In the indexed tail use Lemma 2.10 with $\beta=15$, $\ell=8$ for $N=60000$ and $\ell=9$ for $N=200000$. Multiply the cubic coefficient by $(N/(N-3))^3$ to use the denominator $(p-1)^3$. These bounds account for all exterior primes, including arbitrary heights.

| Selected digits and omission | Exact comparison, shown rounded |
|---|---:|
| Six live digits, no omitted exterior prime | 0.998092843026 |
| Four live digits, omit 11 | 0.664124027569 |
| Four live digits, omit 13 | 0.763459759870 |
| Four live digits, omit 17 | 0.911551330533 |
| Four live digits, omit 19 | 0.958282567122 |
| Four live digits, omit 23 | 0.981234434156 |
| Five live digits, omit any one of the primes from 29 to 61 | At most 0.999097617662 |

The six-digit fraction is $499046421512890602897/500000000000000000000$. From the outputs directory run `python -B -I -X utf8 check_cap_three_septenary_seed.py`. The optional `--case six-live` isolates the pure-7 restriction. The checker uses the standard library and the sibling exact probability helper.

## One of 11, 13, 17 and 19 must repeat in the period

At least one of 11², 13², 17² and 19² divides M. Suppose instead that the four exterior primes through 19 all have height at most one. On those primes the common pure rows remove at most three first digits. The uniform law on the survivors has first-digit cap 1/(p−3). There are no higher p-exponents at these stages, so the comparison factor takes values 1 and 2, with probability c_p/(p−3) on 2. The common and extra loads in the four-digit averaging argument use denominator p−3 at these stages. At every greater prime use the unrestricted-height comparison above.

Use the early thresholds with the adjusted denominator, δ_p=7/20 for 151<p≤120000 and δ_p=1/2 in the tail. The exact directed comparison gives the upper bound 9930194943277357397163/10^22, or 0.9930194943277357, contradicting coverage. This restriction allows arbitrary exponents above 19 and strengthens the fully squarefree exclusion reported by AGY within the v_7(M)=1 branch. Run `python -S -B -I -X utf8 check_cap_three_squarefree_prefix.py` from the outputs directory.

## The seed needs at least 33 distinct prime divisors

Sort the actual exterior primes as p_1<p_2<⋯ and pair them by rank with the consecutive primes starting at 11. Fix the distortion threshold at each rank from the corresponding consecutive prime. Each actual prime is at least its paired prime. For a fixed threshold, the cylinder cap c_p(p−1)p^(−e)/(p−4) and the stage load coefficient 1/(p−4) decrease with p. Therefore the consecutive-prime comparison dominates the actual scalar sum. With finitely many prime factors the comparison stops after the last rank and needs no prime tail.

With four selected live digits, the first 31 exterior stages through 149 have sum at most 9998598324398059071209/10^22. There must therefore be at least 32 exterior prime divisors in addition to 7. With five live digits, the first 74 exterior stages through 397 have sum at most 9991176793501046849823/10^22. A seed with exactly two distinct bare-7 classes thus needs at least 76 distinct prime divisors in all. The rank comparisons allow arbitrary heights of all exterior primes.

Replay with `python -S -B -I -X utf8 check_cap_three_squarefree_prefix.py --cardinality`.

## At septenary height two, a pure 7 or 49 class is necessary

Now suppose v_7(M)=2. Select k live mod-7 roots, and f live mod-49 children within each selected root, avoiding all pure 7 and pure 49 rows. With at most three at each modulus, k=f=4 is always possible. If neither pure row type occurs, use k=f=7. Project onto those kf fibres.

At an exterior stage, keep the common budget B and the extra budget S from the preceding averaging argument. The modulus-7-dependent rows allocate extra loads with total at most S across the roots, repeating each root's load on its selected children. The modulus-49-dependent rows allocate at most another S across all fine cells. The sum of convex stage charges is convex on the product of the two allocation simplices. It is maximized at vertices, which put each budget in one root or one cell. Placing the cell inside the loaded root is at least as costly as placing it outside, since the increment of a convex hinge is increasing in its starting load. The average envelope is therefore

- (k−1)/k times g(B)
- (f−1)/(kf) times g(B+S)
- 1/(kf) times g(B+2S)

The exact k=f=7 sum with the infinite exterior tail is 4961109699805407665887/5000000000000000000000, or 0.9922219399610815.

The restriction strengthens to at least one class of modulus 7 **or at least two distinct classes of modulus 49**. If there is no pure 7 class and at most one pure 49 class, give the whole surviving mod-49 set the uniform law. It has at least 48 cells. A root has mass at most 7/48 and each fine cell at most 1/48. The same convex vertex argument then bounds the average by 41/48 times g(B), 6/48 times g(B+S) and 1/48 times g(B+2S). This also bounds placements in different roots, because the increment from B+S to B+2S is at least the increment from B to B+S. A seven-choice screen of threshold transition primes proposed switching to δ_p=7/20 after 97. The exact replay accepts the proposed schedule at 1239711115849513477017/1250000000000000000000, or 0.9917688926796108, below one including the infinite tail. This applies to arbitrary exterior heights.

The replay also includes a finite rank check with k=f=4 as a consistency test of the nested bound. The December 3 08:41 public note reports a stronger general support-count bound of at least 24 prime factors for multiplicity three on primes at least 7. [Left to Solve research brief](https://lefttosolve.com/p/Erdos7.erdos_7/agent.txt)

Run `python -S -B -I -X utf8 check_cap_three_squarefree_prefix.py --height-two`.

## Lean replay of the finite pooling lemma

[FiniteHingePooling.lean](FiniteHingePooling.lean) proves the finite hinge-pooling inequality used in the one-level averaging argument. It proves the two-cell case by checking signs, then combines cells by induction on the finite set. Lean 4.33.1 checked the file with Mathlib v4.33.1 at revision 0df444a360eaa60ab8c11dca51a86af692955474. From a Mathlib-enabled Lake project pinned to that toolchain, run `lake env lean <path-to-FiniteHingePooling.lean>`. The file prints the theorem's dependencies, limited to propext, Classical.choice, and Quot.sound. This Lean check covers the finite pooling lemma. The nested allocation, probability comparison, and directed arithmetic retain their separate proofs and replay.

The split between proposing a schedule and verifying it with a separate exact checker follows the generator and verifier roles described by Aletheia. The kernel-checked pooling lemma is a narrow application of LEAP's approach to dividing a broader proof into independently checked sublemmas. [Aletheia](https://arxiv.org/abs/2602.10177), [LEAP repository](https://github.com/google-deepmind/superhuman/tree/main/leap)

## A pure 7-power constraint at arbitrary septenary height

The same seed problem with no restriction on $v_7(M)$ requires either an actual class of modulus 7 or at least two distinct classes of modulus 49. More quantitatively, the sum of the reciprocals of its pure 7-power rows, counted per distinct class, exceeds $3/98$. These conclusions use the full septenary axis.

Condition on the complement of the pure 7-power rows and let $\gamma$ be an upper bound on the density of the resulting uniform law relative to Haar probability. The initial divisor-count factor has tails bounded by $\gamma\,7^{-e}$ for $e\ge1$. All exterior axes use the common pure-survivor reference and stage load $3(n-1)/(p-4)$ from above. If there are no classes at modulus 7 or 49, the reciprocal sum is at most $3\sum_{j\ge3}7^{-j}=1/98$, so $\gamma=98/97$ suffices. If there is one class of modulus 49 and none of modulus 7, the reciprocal sum is at most $1/49+1/98=3/98$, so $\gamma=98/95$ suffices.

Use the six-digit threshold overrides through prime 151, the AGY default at the remaining primes through 151, and $\delta_p=3/10$ after that through the finite cutoff. The scalar calculation retains the exact starter masses through factor 20 and charges omitted probability at maximum put cost. Its full starter mean and third moment are $1+\gamma/6$ and $1+(330/216)\gamma$. The separate exact joint lower calculation takes the future through 12,000 and local deductions through 3,000, with the same thresholds and the same starter law. It uses the reference load $a=3(n-1)/(p-4)$ and density improvement $1/(1-\min(a,\delta_p))$. As with the distinct comparison, the lower propagation retains nonnegative masses and may omit large branches. [Dai, Li, Li and Yi, Lemmas 3.2–3.3](https://arxiv.org/html/2611.15110v1#S3)

| Starter density cap | Scalar cutoff | Exact corrected upper |
|---|---:|---:|
| $1$, no pure 7-power rows | 60,000 | $9954709417131919064487/10000000000000000000000$ |
| $98/97$, neither 7 nor 49 is used | 120,000 | $9917927782687068811309/10000000000000000000000$ |
| $51/50$, reciprocal sum at most $1/51$ | 120,000 | $4985336848591644601399/5000000000000000000000$ |
| $98/95$, reciprocal sum at most $3/98$ | 600,000 | $9999739920329899036466/10000000000000000000000$ |

The 600,000 calculation uses joint future through 24,000 and local deductions through 4,500. Its scalar upper numerator is 10336793010366561638937 and its joint lower numerator is 337053090036662602471, both over $10^{22}$. Run `check_cap_three_septenary_seed.py --case no-seven-one-forty-nine` for the exact replay. The scalar charge and joint saving use identical thresholds and the displayed starter cap. The no-bare-7 regime with two or more pure-49 classes remains open under this comparison.

## At septenary height one, at least 86 distinct prime factors

There is a stronger indexed comparison at $v_7(M)=1$ using the finite joint correction. After pure 7 rows are removed, the initial factor is dominated by the law assigning $3/4$ to 1 and $1/4$ to 2. There are at least four live residues modulo 7. For a putative seed with at most 85 prime factors, use the first 84 exterior primes from 11 as rank benchmarks and fix a rational distortion threshold at each rank. The tail caps and the stage loads only increase when each physical prime is replaced in the comparison by its smaller benchmark. In the joint envelope this comparison is made before subtracting any savings. The two branches of its maximum are monotone in the stage load and in the geometric tails when the continuation is increasing and the distortion threshold is fixed. Padding missing final ranks adds nonnegative stage charge.

The finite exact calculation encloses the entire future reward. Beyond the largest threshold this reward is affine, so the geometric factor tail can be evaluated by its exact zeroth and first moments. The common lower-kernel correction is accumulated in increasing prime order. The scalar bound and corrected loss satisfy
$$
\mathrm{scalar}\le \frac{1026188183370323036}{10^{18}},\qquad
\mathrm{saving}\ge \frac{29532087934436185}{10^{18}},\qquad
\mathrm{loss}\le \frac{996656095435886851}{10^{18}}<1.
$$
Run `python -B -I -X utf8 check_cap_three_septenary_rank.py` with `cap-three-septenary-rank-schedule.json` in the same directory. This strengthens the earlier scalar support count within the $v_7(M)=1$ branch.
