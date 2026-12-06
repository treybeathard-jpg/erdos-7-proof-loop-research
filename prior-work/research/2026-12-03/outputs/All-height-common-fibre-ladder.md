# Two mixed cofactors repeat on a common ternary fibre

Suppose a finite covering of the integers uses distinct odd moduli greater than one. Write the least common multiple of its moduli as $Q=3^h M$, with $3\nmid M$. There is a residue $t\bmod 3^h$ which avoids every original pure power of 3 and at which **two different mixed exterior cofactors repeat**.

A mixed exterior cofactor is a divisor $d$ of $M$ with at least two distinct prime factors. It repeats on $t$ if two original rows $3^i d$ and $3^j d$, $i\ne j$, meet that ternary fibre and prescribe different residues modulo $d$. The result applies at every ternary height and with arbitrary prime support. The two cofactors in the conclusion are unspecified. The shared fibre refers to the ternary coordinate of the rows. Erdős #7 remains open. [Earlier result, which allowed different fibres](Two-repeated-mixed-cofactors.md) · [Height-three result](H3-common-fibre-packing.md)

## Bounding discarded mixed phases

Let $Y$ be the set of live ternary leaves, and let $\lambda$ denote uniform mass on the full ternary space. Then $\lambda(Y)>1/2$. At each live leaf retain one active projected phase per mixed cofactor. For a label $d$, let $A_d$ be the average number of extra distinct active phases at live leaves. Each extra phase can be charged to an active positive level, since there is at most one level-zero row. Summing the available depth masses gives $A_d\le 1$.

Assume the repeat supports of different mixed cofactors are disjoint on $Y$. For each $d$, take the minimal ternary cylinders on whose paths two different exterior phases first become active, discarding cylinders with no live leaf. Let $C_d$ be their union. Different labels' cylinders are disjoint even in the full ternary space. If two intersect, one contains the other, and a live leaf in the smaller cylinder would witness both repeat labels. Each onset contributes one extra active phase, charged on $C_d\cap Y$. In an onset cylinder of depth $j$, later rows of this cofactor have total ambient mass at most half the cylinder, since at depth $i>j$ there is at most one such row and its relative mass is $3^{j-i}$. Thus

$$
A_d\le \frac{\lambda(C_d\cap Y)+\lambda(C_d)/2}{\lambda(Y)}.
$$

If the original modulus 3 occurs, no onset cylinder can intersect its excluded ternary digit. Indeed an onset is at positive depth and has a live descendant. Hence $\sum_d\lambda(C_d)\le2/3$. As the live portions are disjoint, $\sum_d A_d\le5/3$. If modulus 3 is absent, the higher pure powers remove at most $1/6$ of the ambient ternary space. Even with $\sum_d\lambda(C_d)\le1$, this gives $\sum_d A_d\le8/5$.

The largest two saturated mixed cylinder caps are $2/35$ and $1/26$, attained at labels 35 and 55. They price the two largest possible loads across different labels under $0\le A_d\le1$ and $\sum_d A_d\le5/3$. The total discarded mixed charge is therefore at most

$$
\frac{2}{35}+\frac23\frac1{26}=\frac{113}{1365}.
$$

For the cap ranking, a mixed cofactor with $p^e\parallel d$ contributes $[pS_p^{\rm sat}(1-\delta_p)]^{-1}p^{1-e}$ at that exterior coordinate. The checker enumerates all products with at least two primes and cap at least $1/26$. Appending a factor or increasing an exponent decreases the cap. Above 60,000, the logarithmic bare cap gives $S_p^{\rm sat}>4/5$ and $1-\delta_p=111/200$, so the first-depth factor is below $3/p<1/26$. The finite enumeration returns exactly the two labels above.

## The occupancy ladder

Use the fixed-fibre distorted law on the exterior axes after conditioning away retained pure phases. The pointwise covering inequality bounds 1 by the sum of retained mixed stage charges and discarded pure and mixed mass. The fixed schedule is the same as the previous exact occupancy comparison except that the bare cap at 11 is three. The higher-depth cap there stays two. The six variable bare axes are the primes $(7,11,13,17,19,23)$ with saturated caps $(2,3,3,3,3,3)$. [Fixed-fibre comparison](Fixed-fibre-mixed-charge-review.md) · [Directed recurrence and tail audit](Directed-mixed-charge-source-review.md)

For each variable prime, let $N$ count distinct active projected bare phases, let $a$ be the saturated cap, and use $A=\max(1,\min(N,a))$ as a bound on its retained bare count. Let $q_k=\Pr(N\ge k)$ and $e=\mathbb E(N-a)_+$. For $k\ge2$, any active distinct phases beyond the first $k-1$ can be charged to rows at depth at least $k-1$. The uniform live mass of a depth-$i$ cylinder is at most $2\cdot3^{-i}$, giving

$$
1\ge q_2\ge\cdots\ge q_a\ge0,\qquad
0\le e\le3^{1-a},\qquad
\sum_{j=k}^a q_j+e\le 3^{2-k}\quad(2\le k\le a).
$$

Write $U(A)$ for the directed upper bound on the retained-mixed stage sum plus fixed pure overflow at one of the 486 occupancy corners. For every $p,k$, compute the smallest adjacent difference $U(\ldots,k,\ldots)-U(\ldots,k-1,\ldots)$ across other coordinates. Telescoping down from the all-saturated corner makes these minima the slopes of an affine upper bound in the indicators $\mathbf1_{A_p\ge k}$. The checker verifies the inequality at every corner. After averaging, the six local objectives are sums of the resulting slopes times $q_k$ plus the saturated bare cylinder cap times $e$. Exact vertex enumeration includes all feasible vertices and allows coefficients of either sign.

For each corner the directed calculation writes every stage hinge as a linear term, a nonnegative put, and a subtracted constant. The reversed suffix propagates positive linear and cubic coefficients with the untruncated moments. It clips factors at ten only for the nonnegative, decreasing put, which increases that part. Positive components are rounded upward and the constant being subtracted is rounded downward. The comparison includes the previously reviewed mixed-tail allowance and saturated higher-depth pure overflow once. Results are in units of $10^{-24}$ before the rational local maximizations. [Exact checker](check_all_height_common_fibre_ladder.py)

The resulting upper bound for retained mixed and discarded pure charges is

$$
B_{\rm ladder}=\frac{30085200326468407090413838806007}{32855495400000000000000000000000}.
$$

Under disjoint repeat supports, the summed comparison is

$$
B_{\rm ladder}+\frac{113}{1365}
=\frac{32805105806468407090413838806007}{32855495400000000000000000000000}
<1.
$$

That contradicts the covering inequality and proves the common-fibre claim.

## Provenance and replay

AGY supplied the floating scout and its fixed input schedule in private tool steps 1786 and 1787. The directed exact implementation reuses those inputs and the previously reviewed tail argument. It checks the corner inequalities, marginal maximizations, and cap ranking with integer and rational arithmetic. One private standard Google Colab CPU runtime ran that checker in 14.428 seconds, exited 0, and was explicitly terminated. The receipt preserves all 486 corner entries, the exact marginal optima, and the original scout source and output digests. The local isolated replay used the same implementation and matched all 486 entries individually. Astra completed the source audit and same-family replay. AGY subsequently ran a separate standard-library implementation with the same frozen inputs. It reproduced all 486 backward corner values exactly and obtained a strict upper below one in a separate forward-head check. This adds arithmetic evidence at the stated scope. [Independent source and exit receipt](obsidian://open?vault=2735a148355918c8&file=Foundry%2FErdos7%2FResearch%20handoffs%2FAGY-Neon%2F2026-12-03%20All-height%20common-fibre%20ladder) [Hosted exact receipt](All-height-common-fibre-ladder-Colab.json)

```powershell
py -B -I -X utf8 outputs/check_all_height_common_fibre_ladder.py
```
