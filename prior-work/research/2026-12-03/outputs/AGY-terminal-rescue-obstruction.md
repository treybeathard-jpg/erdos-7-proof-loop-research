# Single-prime terminal families cannot rescue AGY’s five-colour lift

The fixed-parent lift of AGY’s 136-class Q1b seed remains impossible if it adds any finite number of exterior-independent terminal rows with distinct moduli $h q^e$. Here $h$ is smooth over $P=\{3,5,23,29\}$, $q$ is one fresh prime, and $e\ge1$. The result allows arbitrary powers and any number of rows at each terminal digit. Every fresh prime is at least 31 because the auxiliary and seed primes account for every smaller odd prime.

## Full rescue is necessary

Write $y$ for the auxiliary coordinates on $P$ and $z$ for all fresh terminal coordinates. Give both their uniform CRT laws in a common finite period. Call $y$ fully rescued if terminal rows cover every $z$ on its fibre.

If $y$ is outside the shared fragment and is not fully rescued, choose a $z$ missed by all terminal rows. At that $y,z$, the private exterior point for each of the five mod-4199 parents still has to be covered by its own fixed-parent palette. Those palettes do not depend on $z$. As a result, the terminal contribution to the existing deficit inequalities is the unconditional mass of fully rescued $y$ in each mod-15 cell outside the fragment. AGY’s linear-programming obstruction and the exact replay require at least one of these contributions to be $490057/708754200$ or more. [The original five-colour audit](AGY-five-colour-lift-audit.md)

At fixed $y$, rows involving a fresh prime $q$ constrain its coordinate alone. If no $q$ family covers its whole axis, choose a missed residue independently in each axis and combine them by CRT. Thus $y$ is fully rescued exactly when some $q$ family covers its whole axis. This allows a union bound over fresh primes on the auxiliary space.

## A uniform bound for each fresh prime

For fixed $q,e$, let $N_{q,e}(y)$ count active rows at labels $h q^e$. Each $h$ occurs at most once for this $q,e$. Covering the whole $q$-axis requires $\sum_{e\ge1}q^{-e}N_{q,e}(y)\ge1$ by the union bound. Put

$$A_q(y)=(q-1)\sum_{e\ge1}q^{-e}N_{q,e}(y).$$

Let $D_p$ be independent for $p\in P$, with $\Pr(D_p\ge j+1)=p^{-j}$ for $j\ge0$, and put $W=\prod_{p\in P}D_p$. For every increasing convex function $\Phi$, $\mathbb E\Phi(N_{q,e})\le\mathbb E\Phi(W)$. In each auxiliary coordinate, a depth-$j$ residue test has probability $p^{-j}$. Reverse conditioning and the nested-indicator comparison replace the tests on this coordinate with a common geometric depth variable. After all coordinates have been replaced, their total count is at most $W$, since each exponent tuple occurs at most once. [Dai, Li, Li and Yi, Lemma 2.5 and Theorem 2.6](https://arxiv.org/html/2611.15110v1#S2.SS2)

The weights $(q-1)q^{-e}$ sum to one, so Jensen’s inequality gives $\mathbb E\Phi(A_q)\le\mathbb E\Phi(W)$. No independence among the $N_{q,e}$ is required. Since full coverage of the axis requires $A_q\ge q-1$, each integer $1\le a<q-1$ gives the upper bound $\mathbb E[(W-a)_+]/(q-1-a)$ for that event.

## Exact certificate

For each prime from 31 through 256, evaluate the bound at all integer choices of $a$ and round its minimum upward at scale $10^{15}$. The checker retains exact product atoms of $W$ below the threshold and uses $\mathbb E[(W-a)_+]=\mathbb E W-a+\mathbb E[(a-W)_+]$. The finite prime sum is at most $549997223297/10^{15}$.

Above 256, use the fourth-moment bound $\mathbb EW^4/(q-1)^4$. For $r=1/p$, the fourth moment of $D_p$ equals $(1+11r+11r^2+r^3)/(1-r)^4$. Multiplying these moments and summing over all integers $q>256$ gives upper bound $340713605/22106481975424$, using the integral starting at 255. Thus over all fresh primes the total auxiliary mass that can be fully rescued is at most

$$
\frac{97650135221471714017601}{172706890433000000000000000}
\approx0.000565409608
<\frac{490057}{708754200}.
$$

Even the whole auxiliary space falls short of the required contribution in one cell. This excludes the stated terminal extension. A terminal row involving two fresh primes, or changing the lift’s fixed exterior residues, is outside the argument.

## Replay and simpler cases

Run `python -B -I -X utf8 check_agy_terminal_rescue.py`. The checker uses the Python standard library. An independent implementation reproduced the bound.

If only the first power of each fresh prime is allowed, the threshold is $q$ and the same calculation gives an upper bound of $0.000494007442$. With exactly one row per digit, the necessary intersection of the $q$ auxiliary classes has mass at most the reciprocal of their least common multiple. Since it has at least $q$ distinct divisors, the exact sum bound for this special case is below $0.00006359958$. For a pure 3-adic or 5-adic ladder, summing the individual bounds $p^{-(q-1)}$ gives at most $1/(2\cdot3^{29})$.
