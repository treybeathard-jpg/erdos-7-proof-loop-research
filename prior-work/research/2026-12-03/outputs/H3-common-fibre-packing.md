# Two mixed cofactors on one live ternary fibre at height three

The private comparison gives the upper bound **0.988534** (rounded) for a hypothetical finite odd distinct cover with $v_3(Q)=3$ in which repeat supports of the mixed exterior cofactors are pairwise disjoint. Here $Q$ is the least common multiple of the original moduli. It follows that two distinct mixed cofactors must repeat on the same live residue modulo 27. The argument uses the previously audited occupancy comparison and one exact packing implementation. Erdős #7 remains open.

An exterior cofactor $d$ is mixed if it is coprime to 6 and has at least two distinct prime factors. It repeats at $t$ when at least two original rows with moduli $3^i d$, $0\leq i\leq 3$, are active at $t$ and have distinct residues modulo $d$. The leaf $t$ is live if it avoids every original pure ternary row.

## Saved background charge

On each live leaf, trim the pure exterior projections to the existing per-depth caps and retain one active residue per mixed exterior cofactor. Apply the fixed-fibre distortion to these retained projections. The pointwise coverage inequality bounds 1 by retained mixed stage mass plus discarded pure and mixed mass. Averaging over live leaves bounds the retained mixed and discarded pure charges by the previously reviewed $B_{\mathrm{occ}}$, before the improvement below. Use the saturated cylinder caps for discarded terms. The prior comparison already includes both its higher-depth pure and infinite-tail allowances. [Occupancy arithmetic](AGY-task-1242-occupancy-receipt.txt) · [Coverage inequality and corner envelope](Two-repeated-mixed-cofactors.md)

Write $Y$ for the live leaf set, and let $M_i$ be the largest number of its leaves in any residue class modulo $3^i$, for $i=1,2,3$. Set $s_1=(M_1+M_2+M_3)/|Y|$. At any fixed exterior depth $e$, the cap for retained pure powers of 5 is one. There is at most one original row $5^e$. The number of discarded projected phases is therefore at most the number of active rows $3^i5^e$ with $i>0$, whose mean over $Y$ is at most $s_1$. The saturated cap of a single projected phase at this depth is $(4/15)5^{1-e}$. Summing over depths replaces the old pure-five charge $1/3$ by $s_1/3$. The retained laws, the six-prime occupancy envelope, and all other allowances are unchanged.

The earlier 35/55 case on the 14-leaf profile with $(M_1,M_2,M_3)=(9,3,1)$ saves $1/42$. Even charging both labels their individual maximum extra counts of 13, the hosted exact bound is

$$
B_{\mathrm{occ}}-\frac1{42}+\frac{13}{14}\left(\frac2{35}+\frac3{88}\right)
=\frac{6313766109519847063219282766016137}{6324682864500000000000000000000000}<1.
$$

## Exact cap roster and packing

For $p^e\parallel d$, the saturated cylinder factor is $c_1(p)p^{1-e}$ with $c_1(p)=1/[pS_p^{\mathrm{sat}}(1-\delta_p)]$. Iterated conditional probability bounds a mixed cylinder by the product $c(d)$ of these factors. At most 27 disjoint nonempty repeat supports can occur. We assign the cap values of the 27 highest-ranked numerical cofactors, with one entry per label. Every prime above 60,000 has $c_1(p)<3/p<1/500$. The dyadic bound on the bare cap gives $S_p^{\mathrm{sat}}>4/5$, and $1-\delta_p=111/200$. The checker verifies at least 27 labels of the form $5q$ above $1/500$. Its ascending-prime recursion enumerates all products at least $1/500$, since appending a prime or increasing an exponent decreases the cap. It finds 184 mixed labels at or above this threshold.

For a repeat support $R$, the number of extra phases at each leaf of $R$ is at most the number of active positive ternary levels there, since there is at most one level-zero row. The total extra count on $R$ is therefore at most $\sum_{i=1}^3\min(|R|,M_i)$. For eight of the nine live profiles, the checker uses this size bound. It tests every integer partition of $|Y|$, allowing unused leaves to pad the parts or to form dummy groups, and orders both parts and distinct cofactor caps in decreasing order to maximize their pairing.

The remaining profile is $(|Y|,M_1,M_2,M_3)=(14,9,3,1)$. All three pure rows have disjoint supports since their union removes $9+3+1$ leaves. The first two deletions leave roots of sizes 9 and 6. The last deletion lies in the size-six root to preserve $M_1=9$. Permuting children independently at each node maps every such configuration to deleting $0\bmod3$, $1\bmod9$, and $4\bmod27$. These permutations preserve all available cylinders.

On this tree the checker enumerates 33,600 configurations, allowing each level to be absent and all 15 equality patterns on the four exterior phases. For each of the 119 nonempty repeat masks it keeps the largest incidence count. The exact recursion chooses a mask from the available leaves, charges the number of extra incidences times the next ranked cap, and removes those leaves. It can stop at any point. Permitting every order tests the best distinct-label assignment. It visits 43,791 states. The maximum weighted count before division by $|Y|$ is $3233/3080$, attained in this relaxation by 13 extra incidences at cofactor 35 and nine at 55 on disjoint roots. The eight size-only upper bounds are smaller than the final critical bound

$$
B_{\mathrm{occ}}-\frac1{42}+\frac{3233}{43120}
=\frac{6252162055644847063219282766016137}{6324682864500000000000000000000000}.
$$

## Replay

Both computations exited 0 on the same private standard Google Colab CPU runtime. The roster and profile pass took 0.587 seconds and the critical exact packing pass took 0.804 seconds inside Colab. The roster checkpoint SHA-256 is **6074dd093e14e93e78b4ca9856b7850ad68f771231b3ca0b25c30be02e32be8d**. Colab confirmed termination, and the scoped session list showed no active sessions.

The local standalone checker combines the two hosted passes. Run it from the workspace with Python and the standard library. The isolated local replay exited 0 and reproduces the exact output. Astra reviewed the bound and its applicability. The hosted and local replays use the same packing implementation. [Standalone exact checker](check_h3_common_fibre_packing.py) · [Hosted transcript excerpts, roster and runtime receipt](H3-common-fibre-packing-Colab.json)
