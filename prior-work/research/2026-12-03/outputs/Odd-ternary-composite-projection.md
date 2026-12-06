# Odd distinct covers require repeated composite phases on ternary fibres

Suppose a distinct odd covering system has least common multiple $Q=3^hB$ with $3\nmid B$. There are a composite divisor $d$ of $B$ and distinct levels $i,j\ge0$ such that original rows of moduli $3^id,3^jd$ are active on a common ternary fibre and have distinct exterior residues modulo $d$. Composite here includes higher prime powers. At least $1/18$ of all ternary leaves witness such a collision. The ternary and exterior prime exponents are unrestricted.

In particular, the even-period counterexample’s arrangement with all repeated exterior phases at bare primes cannot occur in a hypothetical odd cover. [Even-period construction](Even-period-two-row-selection-counterexample.md)

## Choosing ternary fibres at arbitrary height

Use bare-prime caps $a_5=2$ and $a_7=a_{11}=a_{13}=3$. For the remaining primes in increasing order, use blocks of lengths $2,4,8,\ldots$ with caps $4,5,6,\ldots$, respectively. Delete the pure ternary projections and the ternary projections of every original row $3^ip$ with $i\ge a_p$. The former cover at most half the leaves. For each bare prime the latter cover at most $\sum_{i\ge a_p}3^{-i}=3^{1-a_p}/2$. The sum of the doubled prime contributions is

$$\sum_{p\ge5}3^{1-a_p}=\frac13+\frac39+\frac2{27}\sum_{k\ge0}(2/3)^k=\frac89.$$

At least $1/18$ of the leaves survive. Project the active original rows on any such leaf to $\mathbb Z/B\mathbb Z$. The bare prime $p$ can occur only from levels $0,\ldots,a_p-1$, so it obeys the cap $a_p$. Deduplicate equal exterior phases for a given numerical label. If all composite labels were then distinct, the scalar comparison below would give total covered mass at most

$$\frac{1582586094360761872629}{2000000000000000000000}<1.$$

This contradicts covering on that fibre. Two surviving projected rows with the same composite label $d$ therefore come from different original levels $i,j$ and prescribe distinct residues modulo $d$. They are simultaneously active as rows on the ternary fibre. Their exterior classes are disjoint.

## Stronger shallow-height consequences

In the coordinate modulo $3^h$, the union of the pure ternary rows and of the ternary projections of the positive-level $5$ rows has relative size at most

$$2\sum_{i=1}^h3^{-i}=1-3^{-h}<1.$$

There is at most one numerical row at each of the two labels $3^i$ and $3^i5$. Fix any surviving ternary leaf. After deduplication the projected bare modulus 5 occurs at most once. At height three the other bare primes occur at most four times. The resulting comparison bound $0.8065981321673794$ still forces a composite collision on every such leaf. At height at most two the other bare primes occur at most three times and the sharper bound is $0.6617629500603048$.

In the latter case there are at least three distinct repeated composite labels on every such leaf. Keep one projected phase per composite label and use the same comparison law. Each additional phase has probability at most the product of its prime-coordinate bounds. The first-digit bounds are $4/15$ at 5, $9/23$ at 7 and at most $45/308$ at every prime from 11 on. A higher digit divides the corresponding bound by the additional power of its prime. Thus modulus 35 has bound $12/115$ and every other composite modulus has bound at most $\max(4/75,9/161,(9/23)(45/308))$. Each repeated label adds at most two phases. Two such labels, even at these maxima, leave the total strictly below one. This estimate also allows additional phases of a pure prime-power row, since the distorted probability law bounds each such phase separately.

At height at most two we can require **at least four repeated labels involving two or more distinct primes** on every leaf that avoids the pure ternary rows and the positive-level rows over bare 5. Keep up to three phases at each pure prime-power label, and keep one phase per mixed label. On this fibre the bare modulus 5 occurs at most once. The reference law can use denominators $13/5$ at 5 and $p-4$ at every subsequent prime, since the pure survivor masses are at least $1-1/5-3/(5\cdot4)=13/20$ at 5 and $1-3/(p-1)$ elsewhere. With zero thresholds at 5 and 7 and the same later schedule, the exact covered-mass bound is $162274999588608420799/250000000000000000000$.

The first-digit cylinder bounds are $4/13$ at 5, $2/7$ at 7, $45/308$ at 11 and at most $44/351$ at all primes from 13 on. The largest three mixed-label bounds are the products for $35,55,77$, in that order. A mixed label with a prime from 13 on has bound at most $(4/13)(44/351)$, attained by the cap for $65$, and that is less than the cap for $77$. A mixed label with primes only from $\{5,7,11\}$ other than $35,55,77$ adds an exponent or a third prime, which puts it below $77$ as well. Each repeated mixed label adds at most two phases. Adding twice the sum of the three largest caps leaves the exact comparison below one, forcing four or more distinct repeated mixed labels. This quantitative shallow comparison is replayed by the primary checker.

## Comparison on the odd exterior

Throughout the comparisons all composite moduli, including higher prime powers, must be distinct. All moduli are greater than one and coprime to six. As a fixed-cap example, permitting two classes at modulus 5 and at most three at every bare prime $p\ge7$ gives the exact upper bound

$$\frac{223134370109162529703}{250000000000000000000}<1.$$

For each coordinate $p^e$, first delete all its pure-prime-power rows. If at most $a_p$ rows occur at the bare prime, the surviving Haar mass is at least

$$1-\frac{a_p}{p}-\sum_{j\ge2}p^{-j}
=\frac{d_p+(a_p-1)/p}{p-1}\ \ge\ \frac{d_p}{p-1},\qquad d_p=p-1-a_p.$$

The uniform reference law on these survivors bounds the mass of a residue modulo $p^j$ by $(p-1)/(d_pp^j)$. The arbitrary-height and height-three calculations use the sharper denominator $d_p+(a_p-1)/p$ in place of $d_p$. In increasing prime order, use the distortion threshold $\delta_p$ from the checker. Each distorted conditional law has the same cylinder bound with the additional factor $(1-\delta_p)^{-1}$. Earlier marginals are preserved. A mixed modulus at stage $p$ has a nonempty preceding-prime component. Applying the scalar convex comparison to that component and summing the current positive exponents gives stage charge at most

$$\frac1{1-\delta_p}\,\mathbb E\left[\frac{N-1}{d_p}-\delta_p\right]_+.$$

Here $N$ is the product of the preceding independent divisor-count factors. The factor at $p$ has first tail $\Pr(D_p\ge2)=(p-1)/(p d_p(1-\delta_p))$ and successive tails smaller by factors of $p$. This is the conditional-reference version of the distortion kernel and the scalar comparison. [Dai, Li, Li and Yi, Lemma 2.4 and Theorem 2.6](https://arxiv.org/html/2611.15110v1#S2.SS2)

The checker carries the finite comparison through $60{,}000$. It uses the full first and third moments. For the put term below the threshold, a path discarded because its factor exceeds eight costs at most the threshold times the sum of those factor-tail probabilities. Paths already above every future threshold cannot reenter. All charged quantities are rounded up in integer units of $10^{-22}$. After the cutoff take $\delta_p=1/2$ and use $2(u-1/2)_+\le(32/27)u^3$. In the arbitrary-height calculation, $a_p\le4+\lfloor\log_2p\rfloor$ and $a_p\le(p-1)/100$ past the cutoff. The second inequality follows from $100(m+4)\le2^m-1$ for $m\ge15$, by induction. Thus the denominator is at least $99(p-1)/100$. The third-moment factor is at most $1+15/(p-1)$, using $1400p^2<1485(p-1)^2$ there. Apply the prime-index tail bound with $\beta=15$ and with cubic coefficient $(32/27)(100/99)^3$. The shallow-height checkers use the corresponding tighter lower bound $p-1-a_p$. [Dai, Li, Li and Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

For all heights the finite charge is approximately $0.77119385$ and the tail allowance approximately $0.02009920$. A separate implementation of the same comparison uses a capped-factor recurrence and gives an upper bound of approximately $0.79082087$. The composite label witnessing the theorem may depend on the chosen fibre. [Portable exact replay](check_odd_bare_prime_multiplicity.py) · [Independent capped-factor replay](check_odd_bare_prime_multiplicity_capped.py)
