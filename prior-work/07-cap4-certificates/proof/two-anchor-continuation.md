# Keeping below-threshold histories in the two-anchor bound

Use the already audited 11 and 13 extraction on the same nested product law and at the same cutoff. Fix the anchor factor $d\ge2$, and let $M_q$ denote the product of the later independent factors strictly before prime $q$, with $M_{19}=1$. With the existing notation, the extracted word count at $q$ is at least

$$
r_q(m)=\max\{0,\min\{(d-1)m,\; dm-N_q\}\}.
$$

The rounded variant uses $\lceil N_q\rceil$. Either reward is nonnegative and nondecreasing in the positive integer $m$. The same two masks and the same directed $\beta_q$ coefficients multiply this reward. If $dm\le N_q$ at one stage, that stage earns zero. Its next factor can still multiply $m$, and it may earn a positive amount at a later stage. The full-$c_q$ calculation on those recovered paths is exploratory. The Bellman comparison requires a lower continuation kernel for those paths.

For a two-stage check, use $d=2$, initial state 1, first break $N=3$, and deterministic factor 2 at the first stage. The first reward is zero. The second reward at $N=3$ equals 1 because the new state is 2. Deleting the path at the first stage gives zero for both rewards. With factor 1 instead, both rewards are zero. Exact rewards at the break itself are zero.

## Lower continuation kernel

Fix an anchor and its earlier mask. For fixed current load and baseline, the two Bellman continuation choices are linear expectation operators with density multipliers $\kappa$ and $c_q$, plus constants independent of the continuation. Let $S_{q+1}$ be our nonnegative and nondecreasing proposed lower saving of the continuation. The difference between two maxima is at least the minimum of the differences between corresponding choices. Consequently that continuation gains at least the expectation of $S_{q+1}$ under the smaller multiplier $\kappa$. This follows because raising the multiplier moves probability from factor 1 to factors at least 2.

After the local extraction the reference load retains at least $\delta_q$ wherever either anchor extracts. Elsewhere the comparison uses its full load $4W_q(n-1)$ with $n\ge dm$. Thus at every state we may replace $\kappa$ by $\lambda_q(m)=[1-\min\{\delta_q,4W_q(dm-1)\}]^{-1}$. The proposed lower saving is the local reward times $4\beta_q c_q W_q$ plus the expectation of the next saving under $\lambda_q(m)$. Both the local reward and $\lambda_q(m)$ are nondecreasing, so backward induction gives the monotonicity hypothesis. For two anchors the minimum of a sum of continuation differences is bounded below by the sum of their individual minima. The existing mask independence applies to each lower saving because it depends only on its own anchor and the later factors. The baseline continuations at 13 and 17 retain their original values by the existing two-anchor theorem.

The replay clips factors to a fixed maximum, which lowers the continuation expectation of the increasing saving. The finite computations round probability masses and extracted reward downwards. Above the largest stage break, $r_q(m)=(d-1)m$ and $\lambda_q(m)=c_q$ at all stages. A single first moment therefore suffices for those states. The saved comparison subtracts this lower bound from the directed upper for the same cutoff and scalar suffix.

The result requires the archived ordinary rolling bound and the two-anchor physical extraction under four effective classes at 221. The previously checked one-anchor exclusions handle the smaller 221 counts. The construction keeps the same two masks and stage threshold rule.
