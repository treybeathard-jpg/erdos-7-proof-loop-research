# Source scope of the private root-balanced comparator

At each selected prime $p$, there are at least $p-4$ live first digits, meaning digits avoided by the bare classes. Under the null hypothesis each such digit has at most one effective square class. Relative to the Haar mass of that digit, higher pure classes remove at most

$$
\frac1p+4\sum_{e\ge3}p^{-(e-1)}
=\frac1p+\frac4{p(p-1)}.
$$

This bound charges all exponents and allows overlap. Choose each live digit with equal probability, then use Haar conditioned on its pure survivors. The first-depth cap is $u_1=1/(p-4)$. The deeper caps are $u_e=\gamma p^{-e}$ for $e\ge2$, where

$$
\gamma=\frac{p^2(p-1)}{(p-4)(p-3)(p+1)}.
$$

The bound allows fewer than four bare classes at an axis, including 19. The depth-one probability then decreases because more live digits are available. Product reference laws on the different prime axes remain independent. For the actual finite cover, removing all pure rows leaves each of these coordinates supported, and every surviving reference point still belongs to a mixed row.

The one-coordinate nested-indicator proof in Dai–Li–Li–Yi uses arbitrary ordered marginal caps in $[0,1]$. Supply this decreasing cap sequence wherever the usual geometric law appears. Under the density multiplier $\rho$, use tails $\Pr(D_p\ge e+1)=\rho u_e$ for $e\ge1$. In particular both the actual conditional comparison and the upper normalized kernel use the same two-piece law. The first tail $\rho u_1$ is below one for every tested axis and pinned threshold.

For each eligible earlier word there are at most four slots per current exponent. The positive load therefore sums to $4(N-1)W_p$ where $W_p=\sum_{e\ge1}u_e$. The depth-two lower comparator uses the smaller $W_p^{(2)}=u_1+u_2$ and the law obtained by truncating $D_p$ to $D_p\wedge3$. The positive kernel remains linear in $\rho$, so the same two-branch comparison and $\beta_p/c_p$ allowance apply. At prime 19 this keeps its original positive threshold. Its changed comparison is propagated into the lower baselines at 17 and 13. Stages after 19 use the same original continuation arrays.

The scalar remainder uses the full laws with $\rho=c_p$. Its full mean multiplier is $1+c_pW_p$ and the full cubic multiplier is $1+c_p\sum_{e\ge1}((e+1)^3-e^3)u_e$. Both are evaluated rationally. Beyond 300,000 the original tail proof applies with the recomputed initial third moment, since the modified laws concern only primes through 19.

The input tests are only the saturated control and the two fixed clustering nulls. A strict upper would require some live root containing two effective square classes at one of the tested primes. The arithmetic provides the stated scope under the source comparison.
