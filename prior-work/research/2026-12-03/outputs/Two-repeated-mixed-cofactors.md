# Two repeating mixed cofactors in a hypothetical odd cover

**Statement.** Suppose a finite covering of the integers uses distinct odd moduli greater than one. Let $Q$ be the least common multiple of the original numerical moduli and write $Q=3^hM$, with $3\nmid M$. Call a residue modulo $3^h$ live if it avoids every original class whose modulus is a power of 3. For a mixed cofactor $d\mid M$ with at least two distinct prime factors, a repeat means that two original rows of moduli $3^i d$ and $3^j d$, with $i\ne j$, are active on a common live ternary fibre and have different residues modulo $d$. Then at least two different mixed cofactors repeat. Their witness fibres may differ. The argument concerns a hypothetical cover, whose existence remains the question in Erdős #7.

This private computer-assisted argument for `d41dbe2e` combines the source-reviewed mathematical comparisons with two separately implemented computations on shared frozen inputs.

## From an actual cover to occupancy data

Assume at most one mixed cofactor repeats. Denote the possible exception by $d_*$, or take any eligible exterior mixed label if there is none. With no eligible label the exceptional charge is zero. Give the live ternary fibres equal weight. Their Haar mass is at least $1-\sum_{i=1}^h3^{-i}>1/2$, so any original depth-$i$ ternary cylinder with $i\ge1$ has conditional mass at most $2\cdot3^{-i}$.

On a fixed live fibre $t$, merge identical exterior phases. Keep one phase per mixed cofactor. At prime $p\ge5$ keep up to $a_p$ phases of the bare $p$ label and up to $b_p$ phases at each higher depth. Use the caps and distortion schedule in the saved source. For each of $A=\{7,11,13,17,19,23\}$ let $N_p(t)$ count distinct active bare-$p$ phases, let $\sigma_p(t)=\mathbf1_{\{N_p(t)\ge a_p\}}$, and let $E_p(t)=(N_p(t)-a_p)_+$. The retained bare count is at most $a'_p=a_p-1+\sigma_p(t)$ for $p\in A$ and at most $a_p$ otherwise. For a cofactor and retention cap $k$, the excess phase count is at most the number of active original levels $i\ge k$, whose mean is at most $\sum_{i\ge k}2\cdot3^{-i}=3^{1-k}$. Also $\sigma_p+E_p=(N_p-a_p+1)_+$ is bounded by the active levels $i\ge a_p-1$. Therefore, with $q_p=\mathbb E_t\sigma_p$, $e_p=\mathbb E_t E_p$ and $u_p=3^{1-a_p}$,

$$
0\le q_p\le1,\qquad 0\le e_p\le u_p,\qquad q_p+e_p\le3u_p.
$$

For each $t$, condition the exterior Haar law on avoiding the retained pure powers, then apply the fixed prime-ordered distortion for the retained mixed rows. Retained pure rows have zero mass on this conditioned slice, including after distortion. Full coverage on the fibre gives

$$
1\le \sum_{p\ge5} L_p(t)+\mu_t(\text{union of discarded phases}),
$$

where $L_p(t)$ is the mass of the retained mixed rows with greatest exterior prime $p$ under the distorted law $\mu_t$.

## The averaged charge

**Retained mixed rows.** Put $S_p=1-a'_p/p-b_p/[p(p-1)]$, and $D_p=(p-1)S_p$. The distorted conditional cylinder cap at depth $k$ is $c_{p,1}p^{1-k}$, where $c_{p,1}=1/[pS_p(1-\delta_p)]$. Reverse-coordinate convex comparison uses independent nested divisor counts with these cylinder tails. If $P$ is the product of the preceding counts, the stage charge is at most

$$
\frac{\mathbb E[(P-1-D_p\delta_p)_+]}{(1-\delta_p)D_p}.
$$

The $-1$ omits the empty preceding word, because a retained mixed row contains an earlier prime. This is an inequality of expectations. The source review bounds all 64 occupancy corners by directed arithmetic. The first and third moments use the full geometric factors, while clipping the factors at 10 increases the decreasing put correction. The post-cutoff schedule uses $\delta=89/200$. Its direct cubic constant is larger than the half-distortion constant, but the smaller moment-growth coefficient $\beta=13$ in Lemma 2.10 makes the saved terminal coefficient an upper bound. [Physical fibre and hinge review](Fixed-fibre-mixed-charge-review.md) · [Directed recurrence and tail review](Directed-mixed-charge-source-review.md)

**Discarded pure phases.** Average the pointwise covering inequality over $t$. For higher powers in $A$, use the saturated cylinder cap uniformly over fibres and multiply it by the unconditional mean excess. A corner-dependent cap times an unconditional mean would not justify this step. Higher powers at every prime, all bare overflow outside $A$, and the pure-overflow tail are included once in the fixed part of $J(\sigma)$, the numerical corner cost for the retained mixed charge plus these averaged allowances. The retained-mixed infinite tail is included once as well. The remaining bare overflow at $p\in A$ costs at most $c_{p,1}^{\rm sat}e_p$.

For each $p\in A$, let $\alpha_p$ be the minimum difference $J(\sigma^{p=1})-J(\sigma^{p=0})$ over edges in coordinate $p$. Telescoping from a corner to the all-ones corner gives $J(\sigma)\le \alpha_0+\sum_{p\in A}\alpha_p\sigma_p$, where $\alpha_0=J(\mathbf1)-\sum_{p\in A}\alpha_p$. Averaging this affine upper bound uses only the marginal occupancies $q_p$. Maximize each $\alpha_p q_p+c_{p,1}^{\rm sat}e_p$ on the feasible region above. This yields the saved $B_{\rm occ}$.

**Discarded phases at $d_*$.** Multiply the saturated conditional cylinder caps along the distinct exterior prime coordinates of $d_*$ using conditional probability. The largest such product cap is $2/35$, from the first digits at 5 and 7, whose caps are $4/15$ and $3/14$. Higher depths decrease the caps, every other single-prime cap is smaller than those two, and added prime factors have caps below one. The finite cap comparison uses the saved schedule through $60{,}000$. Above that cutoff the logarithmic bare cap and the uniform survival estimate give a first-digit cap below $3/p$. The mean number of discarded $d_*$ phases is at most one, by the depth bound with $k=1$. Thus the exceptional mixed charge is at most $2/35$ after averaging, regardless of its occupancy correlations. [Schedule and mixed-cap checker](<C:/Users/researcher/code/worktrees/_swarm_erdos7/2026-12-03-mixed-separation/wave7/2026-12-03-mixed-separation/schedule_and_caps.py:146>)

## Exact contradiction and verification scope

The corrected AGY receipt gives

$$
B_{\rm occ}+\frac{2}{35}
=\frac{898565093396585294745611823716591}{903526123500000000000000000000000}
\approx 0.994509256595485 < 1,
$$

with $B_{\rm occ}=846935029196585294745611823716591/903526123500000000000000000000000$. The averaged covering inequality requires the total charge to be at least one. The earlier $0.993512740$ pilot has been superseded because it used an unconditional higher-power mean inside individual occupancy corners.

AGY’s task 1242 used exact rational arithmetic with directed rounding. Step 1246 records exit code 0, and the later worktree regression and CLI reproduce the same fraction. The three forward anchor checks in task 1242 share the helper and inputs with its backward calculation. [Preserved AGY source](agy-1242-occupancy-source.py) · [Native calculation receipt and hashes](AGY-task-1242-occupancy-receipt.txt)

The separate Codex implementation computes all 64 corners by a full forward recurrence and exited 0. It gives the following exact total and margin:

$$
\frac{898565093396504461524753593245961}{903526123500000000000000000000000}
\approx 0.9945092565953955,\qquad
1-\mathrm{total}=\frac{4961030103495538475246406754039}{903526123500000000000000000000000}.
$$

The totals differ slightly because the two implementations round outward along different recurrences. Both use the frozen schedule, the saturated pure-overflow allowances, and the same exceptional cylinder bound. The Codex run restores the pre-existing saturated all-ones baseline exactly at $246986669505710249720497/250000000000000000000000$ and takes the $2/35$ bound as a supplied mathematical input. The independent work covers implementation of the numerical comparison. Evidence grades in the statement bank remain as recorded. [Forward checker](check_mixed_separation_forward64.py) · [Exact 64-corner JSON receipt](Mixed-separation-forward64.json)

The Lean receipts cover the occupancy identities, the final rational inequality, and a contradiction **assuming** bounds on the occupancy sum and exceptional charge. The bridge from arbitrary covering rows to those bounds is the source-reviewed mathematical argument above. The full two-cofactor statement has no end-to-end Lean certificate in this packet. [Native mathematical review and Lean receipts](obsidian://open?vault=2735a148355918c8&file=Foundry%2FErdos7%2FResearch%20handoffs%2FAGY-Neon%2F2026-12-03%20Single%20mixed%20cofactor%20in%20a%20ternary%20projection)
