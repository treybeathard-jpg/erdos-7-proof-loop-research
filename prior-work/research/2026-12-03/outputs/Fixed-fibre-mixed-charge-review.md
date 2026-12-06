# Fixed-fibre mixed-charge review

Fix a ternary point free of pure $3$-power rows. On its exterior prime-power axes, retain at most one active mixed projection per numerical exterior modulus $d$. At each prime $p$, condition Haar measure on avoiding the retained pure $p$-power rows. There are at most $a'_p$ such rows at depth $1$ and at most $b_p$ at each depth $e\ge2$. Write $S_p=1-a'_p/p-b_p/[p(p-1)]>0$, with these counts fixed on the fibre. Process the retained mixed rows by greatest exterior prime in increasing order, using distortion parameters $0\le\delta_p<1$.

## Conditional cylinder bound

Let $\nu_p$ be the conditioned Haar law on axis $p$. The union bound gives the conditioning event Haar mass at least $S_p$, so any cylinder $C$ at depth $e$ satisfies $\nu_p(C)\le p^{-e}/S_p$. The stage starts from $\mu_{p^-}\otimes\nu_p$, where $\mu_{p^-}$ is the distorted law of the preceding physical coordinates. For each physical prefix $x$ of positive mass, let $B_p(x)$ be the retained stage union on the $p$-axis above $x$, and put $\alpha=\alpha_p(x)=\nu_p(B_p(x))$. The kernel multiplies $\nu_p$ by

$$
\begin{cases}
\dfrac{(\alpha-\delta_p)_+}{\alpha(1-\delta_p)}, & y\in B_p(x),\\[4pt]
\dfrac{1}{1-\min(\alpha,\delta_p)}, & y\notin B_p(x),
\end{cases}
$$

with the first multiplier set to zero at $\alpha=0$. The two parts have total mass one. Both multipliers are bounded by $c_p=(1-\delta_p)^{-1}$. Therefore the earlier joint marginal is preserved and the conditional probability of $C$ given $x$ is at most $\min(1,c_pp^{-e}/S_p)$. Every later stage preserves the joint law through $p$, including this conditional bound and the stage union mass. With $g_p(a)=c_p(a-\delta_p)_+$, the exact retained stage mass is $L_p=\mathbb E_{\mu_{p^-}}g_p(\alpha_p(X))$.

## Convex comparison and hinge

Write each retained mixed modulus at stage $p$ uniquely as $mp^e$, where $e\ge1$ and $m>1$ is supported on the earlier primes. Let $C_{m,e}$ be this row's cylinder on the earlier axes. Different depths on the $p$-axis can specify different earlier residues. Distinct retained numerical moduli give at most one row per pair $(m,e)$. For each physical prefix $x$, the union bound gives

$$
\alpha_p(x)\le\sum_{mp^e\ \mathrm{retained}} \frac{p^{-e}}{S_p}\,\mathbf1_{C_{m,e}}(x).
$$

For the comparison, introduce independent nonnegative integer-valued $T_q$, also independent of the physical prefix, with $\Pr(T_q\ge j)=\min(1,c_q q^{-j}/S_q)$ for $j\ge1$ and $\Pr(T_q\ge0)=1$. Replace physical coordinates in reverse order. Condition at each step on the physical coordinates preceding $q$ and the auxiliary exponents for the replaced coordinates. The row weights are then fixed and nonnegative. The conditional mean of each physical indicator on $q$ is bounded by that of its replacement $\mathbf1_{\{T_q\ge v_q(m)\}}$. This uses the cylinder bound under the distorted prefix law, even when the reference axis was conditioned to avoid pure rows.

For any increasing convex function of the weighted sum, order the indicators by decreasing probability bounds. By convexity, adding an active indicator increases the function by at most the increment when all preceding indicators were active. These increments are nonnegative. Taking expectations bounds the resulting sum of increments by the sum weighted by the probability bounds. The nested replacement indicators attain that last sum because their active indices always form an initial segment. Iteration proves the convex expectation comparison. The same proof allows tails clipped at one when $c_q/S_q>q$.

Now set $R=\prod_{q<p}q^{T_q}$ and $P=\prod_{q<p}(1+T_q)$. On this auxiliary space, a retained label contributes $p^{-e}/S_p$ if $m\mid R$. Adding missing pairs increases the sum. Summing all depths $e\ge1$ contributes $1/[(p-1)S_p]$ per divisor $m>1$. The mixed-row condition excludes $m=1$, leaving exactly $P-1$ divisors. With $D_p=(p-1)S_p$, applying the comparison to $g_p$ gives

$$
L_p\le \mathbb E\,g_p\!\left(\frac{P-1}{D_p}\right)
=\frac{\mathbb E[(P-1-D_p\delta_p)_+]}{(1-\delta_p)D_p}.
$$

## Scope of the comparison

The cylinder union bound is pointwise on physical prefixes. The divisor sum bound is pointwise on the auxiliary space. The comparison between them is an inequality of convex expectations. For a counterexample to stronger stochastic domination, take only the earlier prime $q=5$ before $p=7$, with no pure exclusions on either axis. Choose $a'_5=b_5=0$, $S_5=1$, and $\delta_5=0$, so the $5$-axis is uniform and its cylinder bound is sharp. Use retained rows $35$ and $175$ prescribing $x_5\equiv0\pmod5$ and $x_5\equiv1\pmod{25}$, respectively, and both prescribing $y_7\equiv0\pmod7$. The two physical prefix events are disjoint, so $\Pr(\alpha_7>0)=1/5+1/25=6/25$, whereas $\Pr((P-1)/D_7>0)=\Pr(T_5\ge1)=1/5$. Thus no coupling can give pointwise domination in this fixed-fibre example. These two rows are used solely to compare the stage variables.

Sources. Dai–Li–Li–Yi, *On the moduli of distinct covering systems*, §2.1, equations (2)–(5) and Lemma 2.4 (nonuniform reference measure), and §2.2, Lemma 2.5, Theorem 2.6, and the paragraph following equation (12) (divisor comparison and the nonuniform weights). [arXiv:2611.15110v1](https://arxiv.org/html/2611.15110v1)
