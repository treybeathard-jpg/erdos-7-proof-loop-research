# A cap-four donor needs four classes modulo 11

A finite covering by moduli greater than one and coprime to 210, with at most four distinct classes per numerical modulus, must use four distinct classes of modulus 11. The comparison allows arbitrary prime support and exponents. It gives a necessary condition on the donor in the conditional four-colour construction. The existence of such a donor remains open. [Conditional construction](AGY-S4-formal-Erdos7-reduction.md)

The earlier four-colour note forced three actual classes at 11. AGY's independent replay reproduced that result and excluded periods not divisible by 121, leaving the unrestricted-height three- and four-class comparisons above one. The older public cap-four report gives period divisibilities, including $11^3\mid Q$, and support constraints. These conditions on the period do not specify how many distinct classes actually use modulus 11. [Earlier physical bound #1172688](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1172687) · [AGY report #1185195](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1185194) · [Earlier period result #1067719](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1067718)

## Reference measure and finite comparison

Suppose at most three distinct classes use modulus 11. At any other numerical modulus there are at most four classes. Trim every pure prime-power class from its own coordinate. On the 11-axis their Haar mass is at most

$$
3/11+4\sum_{j\ge2}11^{-j}=17/55.
$$

Give the survivors their normalized Haar law. A depth-$e$ cylinder has mass at most $(55/38)11^{-e}$. At all later primes $p$, the corresponding bare and higher powers have combined Haar mass at most $4/(p-1)$. The reference cap there is $(p-1)p^{-e}/(p-5)$. These bounds allow overlap among the trimmed rows and absent primes. Introduce absent primes as zero-row stages before enlarging to the full comparison catalogue.

At a stage $p\ge13$, a physical row of modulus $mp^e$ contributes one nonnegative weighted indicator on the earlier axes. A numerical $mp^e$ can provide four such slots, each with its own phases. The empty earlier word $m=1$ was already trimmed. In the reverse-coordinate convex comparison, each earlier-axis indicator is bounded by the nested Bernoulli test at its marginal cylinder cap. Use one independent comparison law per earlier prime. The nesting step compares increasing convex expectations and permits distinct actual residues in the slots. It makes no assertion of pointwise dominance of the physical indicators. Conditional on comparison product $N$, adding permitted slots and summing the current-depth weights gives a load at most $4(N-1)/(p-5)$.

Write $c_p=1/(1-\delta_p)$. The stage charge is bounded by the expectation of

$$
\frac{4c_p}{p-5}(N-z_p)_+,
\qquad z_p=1+\frac{(p-5)\delta_p}{4}.
$$

The comparison starts at the 11 factor with tails $\Pr(D_{11}\ge e+1)=(55/38)11^{-e}$. Subsequent factor tails are $\Pr(D_p\ge e+1)=c_p(p-1)p^{-e}/(p-5)$. Both factors are probability laws. The same weighted slots enter the joint correction. Use the finite reference future through prime 16,000 and the same schedule. At each locally corrected stage calculate the lower credit with $\kappa_p=1/(1-\min(\delta_p,4(N-1)/(p-5)))$, conditional on the comparison state. Propagate those credits with the common positive subprobability kernels through prime 3,750. This is the bounded form of the joint comparison in Lemmas 3.2 and 3.3. At 13 we fix $\delta_{13}=0$. There is no conditioning away from the mixed 11–13 union before starting the later stages. The calculation therefore does not require a saving from mandatory intersection of its rectangles. [Dai–Li–Li–Yi, weighted comparison and joint correction](https://arxiv.org/html/2611.15110v1#S3)

## Directed finite arithmetic and infinite tail

Finite scalar summation uses the identity $(N-z)_+=N-z+(z-N)_+$. Upward-rounded full first moments and upward-rounded nonnegative put masses give an upper bound. The code retains the first 20 values of the 11 factor and the first eight values of later factors in the sparse state table, and bounds their omitted probability by the sum of clipped probabilities times the largest possible put. The full cubic moment is propagated separately. For the joint credit, the exact nonnegative kernels are rounded down, and future reward differences use lower endpoints for the larger state and upper endpoints for the smaller. Omitted continuation terms contribute zero to the lower reward and are covered by the affine slope in the upper reward. The main sum and saving use the same thresholds at every prime.

The finite scalar cutoff is 300,000. For every prime beyond the cutoff use $\delta_p=1/2$. If $R_j$ is the full preceding third moment, the cubic hinge gives a bound $(2048/27)R_j/(p_j-5)^3$. The exact factor growth in units of $1/(p-1)$ is

$$
(p-1)(\mathbb E D_p^3-1)=\frac{2(7p^2-2p+1)}{(p-5)(p-1)}<15
$$

there. Convert $(p_j-5)^{-3}$ to $(p_j-1)^{-3}$ with the cutoff ratio and apply Lemma 2.10 with $b=\pi(300000)-1$. The integer check $11^\ell<4^\ell b$ certifies $\ell\le\log b$. The tail denominator is $b^2\ell^2(2\ell-12)$. [Dai–Li–Li–Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

| Directed quantity | Exact bound |
| --- | ---: |
| Finite scalar sum and infinite tail, upper | $5214060182665015104657/5000000000000000000000$ |
| Infinite tail alone, upper | $25345581087027804753/10^{22}$ |
| Finite joint correction, lower | $34937841399878551043/625000000000000000000$ |
| Total coverage charge, upper | $4934557451465986696313/5000000000000000000000$ |

The final upper is approximately 0.9869114902931974. Every cover of the trimmed reference space would give total charge at least one. This excludes at most three classes at modulus 11.

## Replay and attribution

AGY supplied the original cap-four comparator. The Codex run selected a schedule using floating-point scouts, then froze all rational thresholds and ran the directed integer certificate. All strict claims above use that exact result. The hosted run exited zero in 75.045 seconds and the named Colab runtime was terminated. The schedule and complete receipt were downloaded and hashed after execution.

A separate implementation used the same frozen schedule with the full two-branch backward comparison through 16,000. It bounded that prefix by $9758877162884851786593/10^{22}$, the remaining finite stages by $63239607205057599571/10^{22}$, and the infinite tail by $25345581087027804753/10^{22}$. The total is $9847462351176937190917/10^{22}<1$. The two computations share the physical survivor model and fixed schedule. They use different finite comparison implementations. This donor obstruction is computer-assisted. The related Lean replay concerns the conditional lift from a donor to Erdős #7. [Independent full backward comparison](S4-three-bare-11-joint.md) · [Independent exact hosted receipt](S4-three-bare-11-joint-Colab.json)

AGY's separate standard-library audit independently reproduced both exact fractions, verified the frozen schedule hash and tail inequalities, and checked stagewise monotonicity for the full backward comparison. It exited zero. The public board note includes the complete schedule as prime ranges and individual exceptions. [AGY arithmetic receipt](Cap-four-four-bare-eleven-AGY-audit.json) · [Public result #1196470](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1196469)

[Exact replay, schedule, and receipt bundle](Cap-four-four-bare-eleven-replay.zip) · [Hosted receipt](Cap-four-four-bare-eleven-Colab.json)
