# How often two mixed cofactors share a live ternary fibre

In any hypothetical finite distinct odd cover, **at least 1.77% of the live ternary fibres** witness two or more distinct repeating mixed exterior cofactors, using the official S22 background certificate. The independently reproduced S13 background yields a lower bound of about **1.38964%**. The mixed labels may vary from fibre to fibre. These conclusions apply at all ternary heights. Erdős #7 remains open.

If $Q=3^h M$ is the LCM of the cover moduli, a residue modulo $3^h$ is live if it avoids all original pure powers of 3. An exterior label $d$ is mixed if $d\mid M$ has at least two different prime divisors. It repeats on a live fibre if two original rows with moduli $3^i d$ and $3^j d$ meet that fibre and prescribe distinct residues modulo $d$.

## Keep the original live-fibre average

Write $Y$ for the live fibres and $G\subseteq Y$ for those with at most one repeating mixed label. Put $x=|G|/|Y|$. On each live fibre use the existing distorted law after retaining one active phase per mixed label and applying the same pure conditioning and trim rules. Let $C(t)\ge0$ be the sum of the retained mixed stage masses and discarded pure charge in this law. Let $D(t)\ge0$ be the actual discarded mixed mass. The pointwise covering inequality gives $1\le C(t)+D(t)$.

The frozen proofs bound $\mathbb E_Y C\le B$ for either background certificate, independently of how many labels repeat. Their moment comparisons only use the retained one-phase catalogue, and their pure overflow applies on all live fibres. Both exact implementations include the full pure-five allowance $4/15+1/15=1/3$. Restricting the **physical** covering inequality by the indicator of $G$ gives

$$
x\le \mathbb E_Y[\mathbf 1_G C]+\mathbb E_Y[\mathbf 1_G D]
\le B+\mathbb E_Y[\mathbf 1_G D].
$$

All expectations still use the original uniform measure on $Y$. The second inequality uses $C\ge0$ before applying the unconditional background bound. [S13 proof and forward receipt](S13-forward-interval-third-global.md) · [Physical exterior law](Fixed-fibre-mixed-charge-review.md)

## Charge the onset cylinders on the restricted set

For each mixed label $d$ that repeats on $G$, take its earliest depth of a second distinct active phase on any fibre of $G$, and let $C_d$ be that row’s ternary cylinder. Every fibre in $C_d\cap G$ witnesses the repeat, since every earlier row is constant in activity throughout that cylinder. The cylinders are pairwise disjoint in the ambient ternary space: two intersecting cylinders would nest, and a witness in the smaller cylinder would lie in $G$ while witnessing two distinct labels.

Let $A_d(G)$ be the mean number of extra distinct active $d$-phases counted on $G$, still divided by $|Y|$. Each is at most 1 by charging to the positive-depth rows. At the onset depth, charge one extra phase on $C_d\cap G$. Every remaining charge is bounded by the ambient mass of its deeper row, whether inside or outside that cylinder. The sum of these deeper row masses is at most half the ambient mass of $C_d$. Thus, writing $\lambda$ for uniform ambient ternary measure,

$$
\sum_d A_d(G)\le x+\frac{\sum_d\lambda(C_d)}{2\lambda(Y)}\le x+\frac23.
$$

If the original modulus 3 is present, every chosen cylinder avoids its deleted digit, so their union has mass at most $2/3$ while $\lambda(Y)>1/2$. If 3 is absent, the higher pure powers leave mass at least $5/6$ and the second term is at most $3/5$.

The two highest distinct saturated cylinder caps are $c_1=2/35$ and $c_2=1/26$. All except the top-price label cost at most $c_2$ per unit, while the top-price label can use at most one unit. The discarded mixed charge on $G$ is therefore at most $c_1-c_2+c_2(x+2/3)$. Solving for the complementary density yields

$$
\Pr_Y(Y\setminus G)=1-x
\ge \frac{1-B-c_1-2c_2/3}{1-c_2}.
$$

The bound counts fibres with any pair of distinct repeating mixed labels. [All-support cap ranking](All-height-common-fibre-ladder.md)

## Exact bounds and provenance

| Background input | Live-fibre lower bound, approximately | Ambient strict lower threshold, rounded down |
| --- | ---: | ---: |
| Independently reproduced forward S13 | 1.3896427475079% | 0.69482% |
| Official AGY S22 | 1.7710745909877% | 0.88553% |

The ambient inequality uses $\lambda(Y)>1/2$. The exact rational thresholds, rather than rounded displayed decimals, are in the receipt. The S22 numerical input is AGY’s official certificate. The short Colab run only replays the corollary’s rational arithmetic on the pinned backgrounds. It exited 0 in 0.005 seconds. Termination was confirmed and the scoped session list was empty. [Exact checker](check_all_height_common_mixed_pair_density.py) · [Hosted receipt and source hashes](All-height-common-mixed-pair-density-Colab.json)

## Independent arithmetic check

AGY’s separate checker reproduced the exact live and ambient bounds at native step 2180 and recorded `LEM-2026-12-03-E7-18` as `CHECKED` in its private register. Its source SHA-256 is `88b3c43fba029c07a04984e2b23316b99effe60915ac49e71f33c42b3f067660`. The arithmetic shares the pinned forward S13 and official backward S22 inputs, whose hashes are recorded in the hosted receipt. The physical argument and ladder computations retain their existing evidence. AGY also corrected line 48 of its supermodular proof note to include the fixed bare-five term. Both archived backgrounds already include the full pure-five charge.
