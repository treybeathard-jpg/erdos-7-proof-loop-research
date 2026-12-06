# A bounded crossing modulus is necessary in the squarefree donor-prime model

Let $P=\{3,5,23,29\}$ and $D=\{7,11,13,17,19\}$. In a finite odd cover with distinct moduli greater than one and valuations at most one at the primes in $D$, some actual modulus must involve both a prime in $D$ and a fresh prime outside $P\cup D$ (at least 31). Such a modulus has greatest prime at most $10^7$. The argument allows freely chosen residues, including off-parent residues in the Q1b model. The separate 31-component result below is an intermediate certificate. [Physical local crossing fixtures](AGY-private-crossing-fixtures.md)

## An unrestricted-residue bound on the nine-prime core

Remove the pure prime-power rows at each core prime by using its uniform survivor reference. For $p\in P$ the depth-$e$ cap before distortion is $(p-1)/((p-2)p^e)$. For $p\in D$ it is $1/(p-1)$ at depth one and zero beyond one. Follow the core order $(3,5,7,11,13,17,29,23,19)$ and the thresholds

$$
(0,0,1/6,3/10,5/12,7/16,7/27,1/3,11/18).
$$

Write $s_p=p-2$ on $P$ and $s_p=p-1$ on $D$. After padding the finite comparison catalogue, a prefix of $n$ words has load at most $(n-1)/s_p$, since the empty word was removed. A nested comparison factor $d$ at $p$ advances that count to $nd$. The conditional comparison of DLLY Lemma 3.2 applies to either family of decreasing tails. Its summation-by-parts expression uses the differences of those tails as the nonnegative probabilities. The exact replay computes a scalar upper bound, deducts the Lemma 3.3 common-kernel savings, and independently evaluates the full finite Lemma 3.2 recursion. For the calculations below it uses the slightly weaker common-kernel core bound, $U<0.938644931763$. [DLLY §3](https://arxiv.org/html/2611.15110v1#S3)

Let $\nu$ be the core law’s marginal on the auxiliary tuple $y$. Later distortions preserve all earlier marginals. At each auxiliary prime, conditioning on the earlier auxiliary coordinates alone preserves the cylinder bound by averaging over the earlier donor coordinates. Thus the conditional depth-$e$ caps for $\nu$ are $\gamma_p p^{-e}$ with $(\gamma_3,\gamma_5,\gamma_{23},\gamma_{29})=(2,4/3,11/7,7/5)$. Their product is $88/15$. At any $y$ with at least one uncovered donor tuple, a completion by donor-independent terminal rows must cover the whole fresh fibre. Consequently it needs at least $(1-U)/(88/15)>0.01045825$ Haar mass of fully rescued auxiliary points. The next estimates work directly with $\nu$.

## The fresh primes at least 37

For the fresh distortion, use the auxiliary marginal references above and then the increasing fresh-prime order. Condition each fresh prime on avoiding its pure powers. Keep the joint core draw fixed and choose the fresh tuple conditional only on $y$. This preserves the core law. The terminal comparison starts with four independent comparison factors of tails $\gamma_p p^{-e}$, since terminal rows do not involve donor coordinates. The finite calculation through 500,000 retains the full first and third moments, using capped factors only for the put terms. The scalar certified bound including the infinite tail is $0.0622874438762\ldots$. The same-schedule joint correction through 3,000 with future horizon 12,000 deducts $0.0124539862478\ldots$. Thus the core plus fresh union is bounded by $0.988478389391\ldots$ if all fresh primes are at least 37. Missing stages are zero rows before padding. [Fresh distortion and replay](AGY-terminal-large-fresh.md)

## Intermediate bound on the component containing 31

Suppose the component containing 31 is a block of size $k\le6$. At fixed $y$, for each nonempty support $S$ in that block let $Z_S$ be the sum of the uniform masses of active fresh rows with exactly support $S$, multiplied by $\prod_{i\in S}(q_i-1)$. A slice fixes the positive exponents on these fresh primes. For each auxiliary numerical label there is at most one row in the slice, and the normalized geometric weights of all slices sum to at most one. The nested indicator comparison and Jensen’s inequality therefore bound $\mathbb E_\nu(Z_S-b)_+$ by $H(b)=\mathbb E(W-b)_+$, where $W$ is the product of the four independent auxiliary comparison factors above. This only uses separate marginal stop-loss bounds on the $Z_S$.

For nonnegative singleton anchors $a_i<q_i-1$ put $m_i=q_i-1-a_i$ and $u_i=(Z_{\{i\}}-a_i)_+/m_i$. If any $u_i\ge1$, their sum is already at least one. Otherwise each unary miss fraction is at least $m_i(1-u_i)/(q_i-1)>0$. Removing all unary rows leaves a rectangle. A row of support $S$ covers at most its fresh mass on $S$ times the rectangle’s missed fractions on the complementary coordinates. Divide by the positive rectangle mass and replace the unary miss fractions by their lower bounds. If the block covers the whole fibre, this gives

$$
\prod_i(1-u_i)\le\sum_{|S|\ge2}\frac{Z_S}{\prod_{i\in S}m_i}\prod_{j\notin S}(1-u_j).
$$

Since the products on the right are at most one and the product on the left is at least $1-\sum_i u_i$, full block rescue requires

$$
\sum_i u_i+\sum_{|S|\ge2}\frac{Z_S}{\prod_{i\in S}m_i}\ge1.
$$

Use a common anchor $b$ for the nonsingleton terms and put $A=\prod_i(1+1/m_i)-1-\sum_i1/m_i$. Their anchor contribution is $bA$ and their expected excess is at most $H(b)A$. The stop-loss bound is therefore

$$
\nu(\text{full block rescue})\le\frac{\sum_i H(a_i)/m_i+H(b)A}{1-bA}.
$$

The expression decreases when any prime increases with the chosen anchors fixed. Pad a smaller block with inactive coordinates. For the first six possible fresh primes $(31,37,41,43,47,53)$, choose $a=(16,16,18,18,18,20)$ and $b=12$. The exact bound is $0.011507218082\ldots$. Outside this exceptional auxiliary event, a missed block tuple can be chosen for each $y$, without changing the joint core law or the distorted law on the other fresh coordinates. All remaining fresh primes are at least 37 and belong to different components. Summing the core, remaining fresh and block bounds gives **$0.999985607473\ldots<1$**. Thus the component containing 31 cannot have size at most six.

## Coupling the core and fresh continuation excludes all separated supports

Use core order $(3,5,7,11,13,17,23,19,29)$ with thresholds

$$
(0,0,1/6,3/10,5/12,7/16,1/3,4/9,5/9).
$$

Then process all fresh primes at least 31 in increasing order. Pure prime powers are removed as before. For a fixed finite ambient exponent cutoff, retain a nonnegative column for each allowed exponent word. Before a core stage, core words can use all preceding core primes. Fresh words use only earlier auxiliary and fresh primes, and have no donor exponent. Assign zero to every missing row and keep these masks throughout the full backward comparison. The stage hit-mass upper bound and the remaining column vectors are nonnegative linear functions of the current columns. The two branches in DLLY Lemma 3.2 preserve increasing directional convexity. Their derivative check at the hinge uses $\vartheta\le1/c$ and the inequality $\kappa'(a)\le c^2$ on the left. It applies here to all of the selected thresholds, including the finitely many above $1/2$, since $0\le\delta<1$ and each first nested tail times $c$ is at most one. The decreasing conditioning tails only change the positive coefficients in the summation by parts. Thus the complete allowed catalogue can replace the coefficients of absent rows by nonnegative padding, keeping the support mask. [DLLY §3.1–3.2](https://arxiv.org/html/2611.15110v1#S3.SS2)

In the padded catalogue the core state has two counts. Let $n$ count the auxiliary words and $m$ count the donor words. An auxiliary factor multiplies $n$, a donor factor multiplies $m$ by at most two, and the current core load is bounded by $(nm-1)/s_p$. At the end of the core, fresh stages see only the $n$ auxiliary words and their later fresh extensions. The complete recursive comparison with a fresh continuation therefore keeps $(n,m)$ within the core and only $n$ in the fresh suffix. At each stage, with $a$ its comparison load, $V$ the future, and $B$ its increment averaged with the positive differences of the undistorted depth tails, the recursion is

$$
g(a)+V+cB-(c-\kappa(a))\min(B,1/c).
$$

Here $V$ is evaluated at the same prefix counts, and $B$ averages the increment over the corresponding auxiliary, donor or fresh multiplier. This retains both branches of the lemma, with continuation values from the later stages in this same calculation. Taking increasing finite coordinate and exponent cutoffs gives the upper envelope for the infinite comparison. Every actual system uses only finitely many rows and exponent words.

Through 20,000, the numerical replay encloses this coupled continuation by directed integers. For fixed donor state, beyond the largest comparison threshold the continuation is affine in $n$. Below that threshold it stores a signed correction to the affine function. Factors through 24 contribute individually to the correction. All other factors contribute their exact affine mean and an interval bounded by the extrema of the correction, which includes zero above the cutoff. The resulting upper for the coupled finite sum is

$$
\frac{248950268126741187629209}{250000000000000000000000}=0.9958010725069647\ldots.
$$

For primes beyond 20,000, bound the charges by the ordinary scalar comparison on the same distorted law. Its four auxiliary factors have density constants $(2,4/3,11/7,7/3)$, and it propagates every preceding fresh factor on the same frozen schedule before charging any late stage. Neither donor factors nor an independent copy of the core charges enter this late scalar sum. Through 1,200,000 plus the cubic infinite tail, the late upper is $277755953421407200416607/10^{26}$. Summing the two exact bounds gives **$0.9985786320411788\ldots<1$**. An independent backward replay uses a direct reward enclosure in place of the affine correction. Its finite upper is $0.9958010728162552\ldots$ and suffices even with the older late bound through 500,000. [Independent direct reward checker](check_agy_off_parent_direct_reward.py)

## The crossing is needed by prime $10^7$

Suppose no modulus whose largest prime is at most $10^7$ contains both a donor and a fresh prime. Follow the same schedule and bound those stages by the preceding coupled and late scalar comparison. For stages above $10^7$, allow every preceding donor word in the fresh load, even in labels that do not cross. The new comparison third moment acquires the full squarefree donor multiplier $\prod_{p\in D}(1+7c_p/(p-1))$. Propagate the full third moment through $10^7$ with this multiplier and the same auxiliary and fresh laws. For the remaining primes take $\delta_p=1/2$ and use the cubic tail bound with coefficient $32/27$, the correction from $(p-2)^{-3}$ to $(p-1)^{-3}$, and growth coefficient $14.0001$. The latter is valid because the exact growth coefficient in units of $1/(p-1)$ is $14+(38p-26)/((p-2)(p-1))$. The certified logarithm lower bound is obtained in fifths by comparing powers of $271829/100000>e$ with powers of $\pi(10^7)-1$. This gives an upper bound of $122384355223146189031337/10^{26}$ for all stages after $10^7$.

The earlier separated comparison already includes a tail above 1,200,000 and so safely pays all separated charges through $10^7$. Adding the unrestricted tail separately gives $12497530944917628555141443/12500000000000000000000000=0.9998024755934103\ldots<1$. Therefore a distinct odd cover with donor-prime valuations at most one requires an actual crossing modulus whose greatest prime is at most $10^7$. The conclusion is independent of phases and of fixed-parent palette rules. [DLLY, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

## Replay

Run `python -B -I -X utf8 check_agy_off_parent_core.py --fresh37` beside `check_agy_terminal_large_fresh.py`, `agy-off-parent-fresh37-schedule.json` and the latter checker’s arithmetic dependencies. The core and block calculations use exact fractions. The 500,000-prime-cutoff calculation uses directed integers. The assertion compares the exact fractions against one. [Core and component checker](check_agy_off_parent_core.py) · [Frozen fresh thresholds](agy-off-parent-fresh37-schedule.json)

Run `python -B -I -X utf8 check_agy_off_parent_all_fresh.py` for the stronger coupled comparison, with `agy-off-parent-fresh31-schedule.json` beside it. [Coupled exact checker](check_agy_off_parent_all_fresh.py) · [Frozen coupled thresholds](agy-off-parent-fresh31-schedule.json)
