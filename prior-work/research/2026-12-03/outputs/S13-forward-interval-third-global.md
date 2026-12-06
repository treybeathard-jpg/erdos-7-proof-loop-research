# S13 forward verification of a third repeating mixed cofactor

Every hypothetical finite distinct odd cover must have **at least three distinct mixed exterior cofactors** that repeat somewhere on live ternary fibres. The earlier common-fibre result still applies to a pair. The statement allows the third witness fibre to differ. Erdős #7 remains open.

For a hypothetical finite distinct odd cover, write $Q=3^hM$ for the LCM of its moduli, with $3\nmid M$. A live residue modulo $3^h$ avoids all original pure powers of 3. A mixed exterior cofactor is a divisor of $M$ with at least two distinct prime factors. It repeats on a live residue if two rows $3^i d$ and $3^j d$, with $i\ne j$, both meet that ternary fibre and have different exterior residues modulo $d$.

Assume at most two different mixed labels repeat anywhere on the live fibres. For each label $d$, retain one active phase per fibre. The mean extra count $A_d$ is at most 1: at most one original row can occur at depth zero, and the total live-average mass of one row at each positive depth is bounded by $\sum_{i\ge1}2\cdot3^{-i}=1$. All labels that never repeat have zero extra count. Across distinct mixed labels, the two largest saturated cylinder caps are $2/35$ and $1/26$, so the total exceptional charge for any set of at most two repeating labels is at most $87/910$. The S13 schedule retains this ranking: all 6,055 finite prime settings match S12 and the same unsieved-tail bound applies. [All-support cap ranking and prior common-fibre result](All-height-common-fibre-ladder.md)

S12 previously narrowed the exactly-two case to 35 and 55. That result provides context. S13 uses the universal two-cap bound directly. [Earlier S12 route](Exactly-two-S12-ladder.md)

## Why the LOW profiles suffice

For a fixed retained bare-state vector, the exact numerical comparison uses a nonnegative stage bound $\sigma[\mathbb E P-z+\mathbb E(z-P_c)_+]$, where $P$ is the product of preceding nested factors, and $P_c$ is the same product with each factor clipped at 10. Here $z=1+D_p\delta_p$ and $\sigma=1/[D_p(1-\delta_p)]$. View this as the sum of $\sigma\mathbb E(P-P_c)$ and $\sigma\mathbb E(P_c-z)_+$. The first form drives the implementation; the latter separates the terms for the proof.

The factor at an earlier axis has law given by a point mass at 1 plus a mixture of a fixed positive part on factors at least 2. Its mixing weight increases when the retained bare count increases. For two earlier axes, both mean products are separately affine in these weights. The mixed increment of the original product is at least the mixed increment of the clipped product, since the unclipped first moment and its slope are at least the clipped versions at each coordinate. Hence the difference of their mean products has nonnegative mixed increments.

The clipped hinge has nonnegative mixed increments in two earlier axes. For factors $x,y\ge1$ and a remaining product $n$, the increment from multiplying by $x$ is nondecreasing under multiplication by $y$, by monotonicity of the slope of the positive-part hinge. Averaging the two mixture differences preserves the sign. For an earlier axis and the current axis, raising the current bare cap increases $\sigma$ and decreases $z$. The difference between the new and old scaled hinges is nondecreasing in the incoming product, including below and between their thresholds. The earlier-axis mixture therefore has a nonnegative mixed increment with this change too. The current-axis scale times the mean-product difference has the same property. The positive third-moment tail is a product of increasing third moments. Thus the whole exact clipped-put comparison is supermodular in the retained bare cap vector.

For an adjacent change at prime $p$ from $k-1$ to $k$, its smallest true increment is attained with all other axes at their lowest state. If $L_{p,k}$ is a lower bound on that increment and $q_{p,k}$ is the probability of retaining at least $k$ distinct projected bare phases, then the averaged contribution relative to the saturated value is at most $L_{p,k}(q_{p,k}-1)$. The sign $q_{p,k}-1\le0$ is essential. Telescoping from the saturated state proves this bound with no independence requirement on the occupancies.

The physical marginals on each axis obey $1\ge q_2\ge\cdots\ge q_a\ge0$, with $0\le e\le3^{1-a}$ and $\sum_{j=k}^a q_j+e\le3^{2-k}$ for $2\le k\le a$, where $e$ is the mean bare excess. Independently maximize the signed local linear objective plus $c_p^{\rm sat}e$ on its exact vertices. The fixed pure and higher-depth charges are included once in the saturated bound. [Fixed-fibre comparison](Fixed-fibre-mixed-charge-review.md) · [Directed analytic tail](Directed-mixed-charge-source-review.md)

## Independent forward arithmetic

The S13 verification uses exactly 34 profiles: the all-low state, the 32 single-axis positive levels above it, and the all-saturated state. The thirteen variable axes are 7 through 53, including 53 with caps $(4,3)$. Above 53 all axes use the saturated caps. Every profile visits all 6,055 exterior primes through 60,000 in ascending order. At each stage, before evolving the factor distribution, evaluate the exact-threshold hinge from the interval first moment and the put sum over states below that threshold. Propagate the low and high masses by floor and ceiling, respectively, for the nonnegative truncated transition. States at or above the largest put threshold never contribute again, because factors are at least 1. The full first and third moments evolve separately from the clipped masses. The terminal mixed-tail allowance is the same positive coefficient times the independently propagated third moment.

The LOW edge lower endpoint is the later profile's lower endpoint minus the preceding profile's upper endpoint. Compare the forward SAT interval against the archived backward SAT interval, and compare each available archived backward edge lower endpoint against the corresponding forward upper endpoint. The archived S13 receipt contains SAT bounds and edge lower bounds, rather than every individual backward profile interval.

## Exact result

The independent forward comparison gives

$$
B_{\rm S13}+\frac{87}{910}
=\frac{64475320659792366067641334949884945920829876231}{64510248874430598864124500000000000000000000000}
=0.999458563325244\ldots <1.
$$

The covering inequality requires the total charge to be at least 1. This contradicts the assumption of at most two repeating labels, ruling out zero, one, and two in the same comparison.

AGY obtained the S13 backward directed certificate first. Its official source was archived at 22:41:49 UTC, December 3, 2026, and the task-2006 exit-0 receipt at 22:42:20 UTC gives an upper comparison of $0.999458563327748\ldots$. This forward implementation uses the same physical comparison, frozen inputs and analytic tail. Its independently directed arithmetic gives an upper bound smaller by exactly $6759780279323/2700000000000000000000000$. The forward saturated interval lies inside the archived backward interval. All 32 archived backward edge lower bounds are compatible with the forward edge intervals. Astra reviewed the proof and independently replayed the exact postprocessing.

One private Google Colab CPU runtime used two local worker processes to evaluate all profiles in 302.712 seconds. A startup assertion used an incorrect expected cap at 53. Correcting it to the already-frozen bare cap four allowed the same runtime to complete. No completed profile was discarded. The completed execution exited 0, Colab confirmed termination, and the scoped session list was empty.

[Independent forward checker](check_s13_forward_interval.py) · [Exact hosted receipt with all profile intervals, endpoints and provenance](S13-forward-interval-Colab.json)

```powershell
py -B -I -X utf8 outputs/check_s13_forward_interval.py
```
