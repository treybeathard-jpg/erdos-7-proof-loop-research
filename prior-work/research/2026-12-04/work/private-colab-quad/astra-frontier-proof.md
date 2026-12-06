# Exact comparison of finite scalar suffixes

All comparisons below use the same archived prime list, thresholds, scalar charge and analytic tail after prime 19. A reference row supplies numerical upper bounds on the scalar expectations for its four early probability laws. Their role here depends only on those laws and the common later schedule.

## Finite suffix and directed rounding

For a prime $q$ with $16000<q\le300000$, the unrounded charge is

$$
c_q\,\mathbb E\big[(4W_q N_{q-1}-(4W_q+\delta_q))_+\big],\qquad c_q=(1-\delta_q)^{-1}.
$$

$N_{q-1}$ is the product of the independent nested-law factors before $q$. Conditioning on their product through prime 19 writes the sum of the charges as a nonnegative linear functional of the probability distribution of that product.

In the archived implementation, the identity $\mathbb E[(aN-b)_+]=a\mathbb E[N]-b+\mathbb E[(b-aN)_+]$ gives two quantities to bound upwards. The rounded mean bounds the first. The low-state mass array bounds the put on retained paths. A path above the largest relevant threshold stays above it since every multiplier is at least one. Truncating the factor laws omits other paths with probability bounded by the sum of their omitted masses. Their contribution to the put is at most $b$ times that sum. Upward rounding of the component masses and the charges preserves the upper. [Archived scalar checker](../private-root-balance/hosted-root-balance.py)

## Comparing early laws

Fix an early prime $p$ with caps $(f,\gamma)$. Write $c=7/5$ for $p=19$ and $c=1$ for the other three primes. The masses at 1, at 2, and at all integers from 3 upward are

$$
1-cf,\qquad c(f-\gamma/p^2),\qquad c\gamma/p^2.
$$

Conditional on the third event, the factor has the same geometric residual for every cap pair. The largest target-to-reference ratio of these three masses therefore dominates every atom. Multiplying the four ratios bounds the target expectation of every nonnegative function of the early product by the corresponding reference expectation times this product.

For the scalar charges themselves one can compare the expectations of hinges. With $W=f+\gamma/[p(p-1)]$ the exact values are

$$
\begin{aligned}
\mathbb E[D]&=1+cW,\\
\mathbb E[(D-1)_+]&=cW,\\
\mathbb E[(D-k)_+]&=\frac{c\gamma}{p^{k-1}(p-1)}\quad(k\ge2).
\end{aligned}
$$

The largest target-to-reference ratio at $k=0,1,2$ thus bounds the ratio at every integer threshold. Linear interpolation between integer thresholds applies since $D$ is integer-valued. With all other factors fixed, the charge is a positive multiple of $(D-t)_+$ for some $t\ge0$. Replacing the four independent factors one at a time and summing over $q$ gives $F_{\rm target}\le(\prod_p R_p)F_{\rm ref}$. Replacing $F_{\rm ref}$ by its archived upper preserves this direction because $R_p>0$. This argument uses exact distributions throughout the comparisons.

## Third moment and output

The analytic bound before its final rounding is a common positive coefficient times the third moment of the product. Independence gives the exact target-to-reference multiplier $\prod_p \mathbb E[D_{p,\rm target}^3]/\mathbb E[D_{p,\rm ref}^3]$. The script takes the smallest certified finite upper and the smallest certified analytic upper separately for the same target laws, then adds the hosted rolling prefix for those laws.

The four-prime census and the occupancy interpretation retain the hypotheses of the archived rolling comparison. The machine-readable receipt identifies the exact target cap pairs, reference rows, scaling ratios, prefix and resulting upper at every maximal exclusion. [Native checker](astra-frontier.py)
