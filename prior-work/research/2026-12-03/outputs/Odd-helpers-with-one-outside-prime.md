# An odd covering constraint at ternary height two

Let a finite covering of the integers have distinct odd moduli greater than one and ternary height at most two. Write each modulus as $3^i d$ with $3\nmid d$. At least one of the following must occur.

- A composite $d$ with at least two distinct prime factors has the three actual rows $d,3d,9d$ in three different projected residues modulo $d$.
- Some actual modulus has at least two distinct prime factors outside $\{3,5,7,11,13,17\}$.

There is no bound on prime-power exponents away from 3, on the number of outside primes, or on how many of $5,7,11,13,17$ an individual row uses. Here a row with $d$ a pure prime power may have three projected phases. This distinguishes the result from an obstruction bounding the number of prime factors of each modulus. [Schroeder's three-prime-divisor preprint](https://michaelschroeder.ai/research/ThreePrimeDivisors/companion)

## Reduction to five ternary leaves

Pad pure 3 and 9 if needed. If the pure 9-row lies inside the pure 3-row, move the redundant 9-row to a surviving leaf. These operations preserve coverage and add no projected cofactor greater than one. There remain five live leaves modulo 9, in live mod-3 roots of sizes two and three.

Call $5,7,11,13,17$ the distinguished primes. Every other prime besides 3 is an outside prime and is at least 19. If the two conclusions fail, each projected row uses at most one outside prime and its remaining factors come from the distinguished primes. At any fixed live ternary leaf there are at most two different projected phases per numerical modulus with at least two prime factors. Remove repetitions of equal phases.

At a fixed leaf, on distinguished prime $p$ let $k_p$ bound the number of active phases of the bare projected modulus $p$. From each higher power $p^f$ remove up to two active phases. Their first-depth and higher-depth removals leave Haar mass at least $1-k_p/p-2/[p(p-1)]$. Thus uniform measure on the survivors has cylinder caps

$$
u_{p,f}=c_p p^{1-f},\qquad c_p=(p-k_p-2/(p-1))^{-1}.
$$

Take the product over the five distinguished primes. Rows supported on two or more distinguished primes charge at most $2(\prod_p(1+A_p)-1-\sum_pA_p)$, where $A_p=\sum_{f\ge1}u_{p,f}$. The remaining pure distinguished-prime rows above depth one are charged separately below.

## When one outside axis can cover

Fix a distinguished-coordinate point $y$. A row using an outside prime $r$ can restrict only that outside axis. Unless the point is handled by a row using only distinguished primes, coverage over every outside coordinate requires at least one $r$ whose entire axis is covered. Otherwise take one miss in each axis and combine them by CRT.

For each $r,e$, let $N_e(y)$ count the active projected classes whose $r$-valuation is $e$. At most one case beyond multiplicity two is allowed, namely a third pure $r^e$ phase. Set aside this one class if present to obtain $N'_e$. The random variable $N'_e/2$ is dominated for increasing convex expectations by $W=\prod_p(1+T_p)$ with independent $T_p$ satisfying $\Pr(T_p\ge f)=u_{p,f}$.

To verify that comparison, replace the physical indicators one coordinate at a time while fixing the other coordinates. The remaining sum on that coordinate is a nonnegative weighted sum of cylinder indicators. Order them by decreasing probability caps $u_i$, and write $s_j=\sum_{i\le j}w_i$ for the prefix weight. For a hinge threshold $a$ with $s_j\le a<s_{j+1}$, the hinge of the weighted sum is at most $(s_{j+1}-a)I_{j+1}+\sum_{i>j+1}w_iI_i$. The nested indicators using one uniform random number and caps $u_i$ attain equality for the comparator. This proves the hinge and increasing convex comparisons. Two occurrences per exponent word then give the product count $W$. The replacements are independent by axis and work for arbitrary exponent cutoffs.

Full coverage of the $r$-axis implies $\sum_{e\ge1}r^{-e}N_e\ge1$ by Haar measure. Since the set-aside classes add at most $\sum_{e\ge1}r^{-e}=1/(r-1)$, this implies

$$
X_r=\frac{r-1}{2}\sum_{e\ge1}r^{-e}N'_e\ge (r-2)/2.
$$

Jensen's inequality with weights $(r-1)r^{-e}$ gives $X_r$ the same increasing convex upper comparator $W$. No independence across $e$ is required. The checker bounds each rescue probability for $r\le251$ by minimizing $\mathbb E[(W-a)_+^j]/((r-2)/2-a)^j$ over tested integers $0\le a\le18$, $1\le j\le7$ with positive denominator. It computes the expectation from full product moments and exact atoms below $a$. For the sum beyond 251 it uses one tested $a$ and $j\ge2$, summing over all odd integers via the decreasing-function integral starting at 251. This bounds any finite set of outside primes.

## The remaining pure-power budget

The sum of the distinguished-prime mixed charge and the outside-axis rescue bound leaves a certified uncovered mass on each ternary leaf where it is below one. A third phase at a higher distinguished prime power $p^f$ can occur at only one ternary leaf. It requires the actual level-two row at modulus $9p^f$. Its total possible charge across all five leaves is therefore at most $\max_{\rm leaf}c_p\,p^{1-f}$. Summing over $f\ge2$ gives $\max_{\rm leaf}c_p/(p-1)$ for this prime.

A bare distinguished prime has at most one level-zero phase, one level-one phase on a root and one level-two phase on a leaf. For each prime the checker chooses the root and leaf independently, giving $10^5$ configurations. Missing phases and phases in pure-covered ternary roots or leaves are dominated by these choices. For every configuration the summed certified hole mass across the five leaves exceeds the remaining pure-power budget. The smallest exact excess is greater than $0.02818$. Hence at least one leaf retains a hole in the full product.

Run `python -B -I -X utf8 check_odd_sensor_repair.py` from the outputs directory. The optional `--one-tile` variant verifies an independent projected statement with arbitrary choices of five distinguished primes. It permits up to three bare phases on each distinguished prime and at most two projected phases on all other labels, with at most one distinguished and one outside prime in each row. Its worst exact upper is $98534227503031/101424691432350<1$.
