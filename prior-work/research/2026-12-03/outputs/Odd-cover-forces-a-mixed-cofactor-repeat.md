# An odd distinct cover needs a repeated mixed cofactor

Every finite covering of the integers by distinct odd moduli greater than one contains two rows with moduli $3^i d$ and $3^j d$, where $i\ne j$, $3\nmid d$, and $d$ has at least two distinct prime factors. The two rows have different residues modulo $d$ and their ternary cylinders intersect. There is no bound on the ternary height, on any other exponent, or on the total number of primes.

## Averaging over the ternary leaves

Let $t$ range uniformly over the ternary coordinate of the period after removing all pure powers of 3. At least half the ternary Haar mass remains, so any cylinder at depth $i\ge1$ has conditional probability at most $2\cdot3^{-i}$. On the fibre at $t$ an active original row $3^i d$ projects to an exterior class modulo $d$. Remove repeated copies of the same exterior class.

Suppose no two different exterior phases with the same mixed cofactor $d$ occur together on any such fibre. Then each fibre has at most one projected class per mixed numerical modulus. Keep that class. For a prime-power cofactor $p^f$, keep up to $a_p$ projected classes if $f=1$, or $b_p$ if $f\ge2$. Call the rest the excess. The retained family may depend on $t$.

For any cofactor and any positive integer cap $k$, the first $k$ possible original levels $i=0,\ldots,k-1$ can contribute at most $k$ phases. Therefore the number in excess of $k$ on the fibre is bounded by the number of active rows at levels $i\ge k$. Its expectation over the pure ternary survivors is at most $\sum_{i\ge k}2\cdot3^{-i}=3^{1-k}$. This bound does not require the phases at different levels to be independent.

## One exterior law per fibre

On each fibre condition away the retained pure projected powers at each prime $p\ge5$. The survivor Haar mass on the $p$-axis is at least

$$
S_p=1-a_p/p-b_p/[p(p-1)].
$$

Write $D_p=(p-1)S_p$. The depth-$e$ reference cap is $p^{-e}/S_p$. Apply the sequential distortion with the same fixed thresholds $\delta_p$ on every fibre, though its actual kernels depend on the retained classes. The cylinder cap after distortion is $\gamma_p p^{-e}$ with $\gamma_p=1/((1-\delta_p)S_p)$. Later kernels preserve the previously exposed marginals. This controls every excess class, without any independence assumption about retention.

For the retained mixed rows, use the nested comparison by original exterior exponent words. At prime $p$, if the product of the earlier comparison divisor counts is $P$, the available load is at most $(P-1)/D_p$. The empty word accounts only for pure powers already conditioned away. Each divisor-count factor at $p$ has tails $\gamma_p p^{-e}$ for positive depth $e$. Pure and mixed counts here are counts of numerical labels, not separate assumptions about the physical residues. Thus a single scalar upper applies to every fibre. [Dai, Li, Li and Yi, Theorem 2.6](https://arxiv.org/html/2611.15110v1#S2)

Averaging the union bound for the excess over $t$ adds at most

$$
\sum_{p\ge5}\gamma_p\left(\frac{3^{1-a_p}}p+\frac{3^{1-b_p}}{p(p-1)}\right).
$$

No disintegration of a simulated comparison variable is needed. The averaging is over the actual ternary coordinate, and the exterior loss bound is uniform in that coordinate.

## Exact inequality

The bare caps $a_p$ are $1$ at 5, $2$ at 7 and 11, $3$ from 13 through 23, $4$ from 29 through 61, $5$ from 67 through 113, and $6$ from 127 through 151. Above that use the binary bit length of $p$ minus two. The higher caps $b_p$ are $1$ at 5, $2$ at 7 and 11, $3$ from 13 through 151, and $1$ thereafter.

The scalar comparison through 60,000, with directed rounding and the cubic exterior tail, is below $0.463847$. The finite bare and higher excess charges are below $0.436104$ and $0.088273$. Beyond 60,000 use $D_p\ge0.99p$ and half-distortion, so $\gamma_p\le3$. This gives higher excess at most $3/60000$ by summing $1/[p(p-1)]$ over integers. In a binary bit-length block $j$ the sum of $1/p$ over the integers in the block is at most one and the bare overflow factor is $3^{3-j}$. The additional bare tail is thus at most $9/(2\cdot3^{13})$. The exact rounded upper for the whole comparison is $9882744425622004960937/10^{22}<1$, contradicting fibrewise coverage. [Dai, Li, Li and Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2)

The same calculation bounds the proportion of ternary fibres with a mixed collision. On every fibre without one, coverage would require $1\le J+E(t)$, with $J$ the uniform scalar upper and $E(t)$ that fibre's nonnegative excess charge. Integrating only over those fibres gives $(1-J)\Pr(\text{no collision})\le\mathbb E E(t)$. A separate directed replay gives $J\le463518456243271535802219/10^{24}$ and $\mathbb E E(t)\le524428221779569463079769/10^{24}$. Consequently more than $2.24\%$ of the pure ternary survivors, and more than $1.12\%$ of the entire ternary coordinate, must exhibit a simultaneous mixed collision.

## A finite window for the pair

The pair can be chosen with both ternary exponents at most 8, every exterior exponent of $d$ at most 5, and every exterior prime of $d$ at most 600,000. In particular this is a finite inventory of numerical pairs, even though larger moduli are unrestricted in the original cover.

First assume only that no simultaneous collision occurs for mixed $d$ with largest prime at most 600,000. Use the scalar comparison through that prime cutoff. For later primes allow every mixed row at every ternary depth. To bound their late charge, expand the cube of the reference fibre load as a sum over ordered triples of possible rows. At each exterior coordinate the three row conditions are either incompatible or specify a cylinder at the maximum of their depths. The uniform conditional exterior caps bound the expected product by the corresponding product of upper cylinder probabilities, even though the exterior law can depend on $t$. Averaging over $t$ gives the same maximum-depth rule for the ternary coordinate. It can therefore be charged by one extra independent nested divisor count $D_3$, with $\Pr(D_3\ge i+1)=2\cdot3^{-i}$ for $i\ge1$. In the cubic tail this multiplies the bound by $\mathbb E D_3^3=31/2$. The selected pure powers still have zero charge, and their excess budget is unchanged. This gives an upper below $0.989495$.

Now permit collisions even through 600,000 if at least one row of the pair exceeds the proposed exponent bounds. Treat every early mixed row with ternary exponent above 8 or any exterior exponent above 5 as an additional charge. Under the same fibre laws, the sum of exterior cylinder caps over all labels supported on the early primes is bounded by the Euler product $K=\prod_{5\le p\le600000}(1+\gamma_p/(p-1))<24.766$. Averaging over pure ternary survivors, the mass charged for all ternary indices above 8 is at most $K/3^8$. The mass charged for all exterior labels with some exponent above 5 is at most

$$
2K\sum_{5\le p\le600000}\frac{\gamma_p}{p^5(p-1)}.
$$

The factor two bounds the average number of active original levels per exterior cofactor, including level zero. The two added charges are below $0.003775$ and $0.006088$; using the exact values gives a total below $0.999357$. The bounds need only the absence of the asserted pair among the remaining eligible rows.

The December 1 archive bounds individual shallow rows, including a finite numerical roster via a Rankin surcharge. The statement here concerns two actual rows with the same mixed exterior cofactor, different exterior phases and a common live ternary fibre.

Run `python -B -I -X utf8 check_odd_mixed_cofactor_repeat.py` with the adjacent helper `check_odd_bare_prime_multiplicity.py`. The independent directed replay of the unrestricted existence and proportion result is `check_odd_mixed_cofactor_repeat_capped.py`. Run the first checker with `--bounded-pair` for the prime and exponent window. The finite-window comparison has one exact implementation so far.
