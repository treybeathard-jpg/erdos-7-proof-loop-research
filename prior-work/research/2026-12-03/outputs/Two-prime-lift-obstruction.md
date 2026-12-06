# Constraints on a three-colour lift using 3 and 5

A universal lift of the type studied here must assign the auxiliary labels 3 and 5 to different repair colours. Its auxiliary period must be divisible by $3^4 5^3$. The two exclusions hold independently. Quinary depth at most two is impossible at any ternary height, and ternary depth at most three is impossible at any quinary height. The case with both depths higher remains open.

## The universal lift

Fix $Q=3^a5^b$. An auxiliary fragment $F$ may choose one class per nonunit divisor of $Q$. Let $H$ be the complement of its union. An exterior label $d>1$ can have three donor classes in a prospective cap-three cover. Allocate the auxiliary label 1 to one donor colour. The two other colours, $C_1$ and $C_2$, must each cover $H$ using disjoint auxiliary divisor sets. Within each family, a label chooses one residue. The same auxiliary label can occur in $F$ and in one repair colour. Its full modulus is $m$ in $F$ and $dm$ in the lifted row. Labels can also be reused for different $d$ when the exterior period is coprime to 30, since the exterior factor $d$ is recovered by removing powers of 3 and 5.

This model gives a donor-independent lift. Each exterior point is covered by some donor row, and whichever colour that row has supplies the necessary auxiliary coverage outside $F$. A feasible gadget would still require a cap-three exterior covering coprime to 30 to obtain a distinct odd cover.

## Exact bounds on the first digits

Add the fragment's classes modulo 3 and 5 if absent. Normalize their residues to zero along the two independent CRT axes. They remove one row and one column of the mod-15 grid and leave two rows by four columns. Give each cell mass one. When a repair phase modulo 3 or 5 lands on an already removed row or column, moving it into the grid preserves all required hits. A phase modulo 15 outside the grid may be treated as absent.

For either portfolio, the fragment or the pooled repair labels, the three tail budgets per cell are

| Tail labels | Budget | Effect of a label |
| --- | ---: | --- |
| $3^i$, $i\ge2$ | $1/2$ | The same mass in each cell of one row |
| $5^j$, $j\ge2$ | $1/4$ | The same mass in each cell of one column |
| $3^i5^j$, $i,j\ge1$, except 15 | $7/8$ | Mass in one cell |

The last budget is $15\sum_{i,j\ge1}3^{-i}5^{-j}-1=7/8$. Each budget is strictly smaller at finite height.

A demand is a cell in one colour whose shallow classes leave it uncovered. Its fragment tails and its colour's repair tails must jointly cover it, so their summed masses must be at least one. For any weighted set of demands, the fragment budget is multiplied by the largest weighted footprint across both colours. The pooled repair budget is multiplied by the largest weighted footprint in a single colour. One repair label cannot supply both colours.

### The same-colour case

Suppose $C_1$ uses both bare labels. If either label is unused or belongs to the automatic colour, it can be assigned to $C_1$ without weakening coverage. The weak colour $C_2$ lacks both. With at most one effective cell removed by $F$ and $C_2$ at label 15, there are at least seven weak demands. Their total tail capacity is at most $4+1+7/4=27/4$. If they remove two cells in different rows, the six remaining demands have at most three per row and the bound falls to $3+1+7/4=23/4$. Thus the two distinct cells removed by label 15 must lie in one row $A$. Denote the other row by $B$, and put the two removed cells in columns 1 and 2, with the fragment at $A1$.

| Bare classes in $C_1$ | Chosen $C_1$ cells | Chosen $C_2$ cells | Upper bound |
| --- | --- | --- | ---: |
| 3 in $A$, 5 in column 1 or 2 | $B3,B4$ | $A3,A4,B1,B2$ | $11/2<6$ |
| 3 in $A$, 5 in column 3 or 4 | $B1,B2$ | $A3,A4,B3,B4$ | $23/4<6$ |
| 3 in $B$, 5 in column 1 or 2 | $A3,A4$ | $A3,A4,B1,B2,B3,B4$ | $63/8<8$ |
| 3 in $B$, 5 in column 3, after exchanging 3 and 4 if needed | $A2,A4$ | $A3,B1,B2,B4$ | $11/2<6$ |

The sums contradict the selected demands in every case. The first checker independently enumerates all 1,224 normalized cases, including ineffective or absent classes at label 15. This also shows that neither bare label can be omitted or placed in the automatic colour.

### The split case

Put $C_1$'s 3 in row $A$ and $C_2$'s 5 in column 0. Number the other columns 1 through 3. Enumerating the fragment's and repair's positions at label 15 gives 153 configurations, including unused or ineffective 15 classes. Summing subsets of the cell demands rules out 141 configurations. Equality of a bound with the demand is enough for exclusion because the tail budgets are strict at finite height. The remaining 12 positions give three cases up to permuting columns 1 through 3.

| Fragment at label 15 | Repair at label 15 | Best minimum demand mass in the infinite-budget relaxation |
| --- | --- | ---: |
| $A1$ | $C_2$ at $A2$ | $11/10$ |
| $B1$ | $C_1$ at $B0$ | $33/32$ |
| $B1$ | $C_2$ at $A1$ | $41/40$ |

These are exact optima in a relaxation that allows each tail budget to be split arbitrarily. The second checker verifies a rational allocation and matching weighted upper certificate for each value. This relaxation alone permits all three cases.

At $Q=3^4 5^2$, the tail budgets become $13/27$, $1/5$, and $7/9$. The same weighted certificates bound the second and third cases by $169/180$ and $1259/1350$. In the first case sum the five demands $C_1(B0),C_1(B3),C_2(A3),C_2(B1),C_2(B2)$. The total mass is at most $227/45$. The fragment's modulo-9 class must be in row $B$. Moving it away from that row loses at least $3\cdot(1/3)=1$ of the bound. Its modulo-25 class must lie in column 3, since moving it loses at least $1/5$. These two required classes overlap inside $C_1(B3)$, with exact mass $(1/3)(1/5)=1/15$ by CRT. Their union therefore contributes at most $224/45<5$ to the five demands. A smaller auxiliary period dividing $3^4 5^2$ could be lifted to this one without changing its classes, so it is excluded too.

### The next ternary level

At $Q=3^5 5^2$, the budgets are $40/81$, $1/5$, and $107/135$. The second and third cases again fail, with weighted bounds $517/540$ and $3851/4050$. The same five demands in the first case have total nominal mass at most $139/27=5+4/27$.

Write $F_m$ and $R_m$ for the fragment and repair rows at label $m$. The nominal losses if $F_9$, $F_{27}$, or $F_{25}$ miss their best footprints are at least $1$, $1/3$, and $1/5$, respectively. Each exceeds the available slack $4/27$. Thus $F_9$ and $F_{27}$ lie in row $B$ and $F_{25}$ in column 3. The first two are disjoint. An intersection would repeat $1/9$ in each of four demands in row $B$. Their combined intersections with $F_{25}$ in $C_1(B3)$ cost $4/45$, leaving $8/135$ of slack.

In one demand, intersections along the edges of a forest can be deducted simultaneously from the nominal mass sum. At a point covered by $N$ rows, the induced forest has at most $N-1$ edges if $N>0$. The already charged intersections in $C_1(B3)$ form a star at $F_{25}$. This allows an additional edge to a new row even if three rows meet there.

The row $R_9$ must lie in $B$ or lose at least $1/3$ of its nominal budget. In $C_1$ it would contribute another star edge with $F_{25}$ in $C_1(B3)$ of mass $1/15>8/135$. Hence $R_9$ belongs to $C_2$. It must be disjoint from $F_9$ and $F_{27}$, since otherwise the overlap across $C_2(B1)$ and $C_2(B2)$ is at least $2/9>4/27$. The three ternary prefixes of length two inside row $B$ therefore contain $F_9$, $R_9$, and $F_{27}$, respectively.

Each of $F_{45}$ and $R_{45}$ must hit one of the five selected demands. Omitting its $1/3$ mass would exceed the slack. Neither can hit a demand in column 3, where its overlap with $F_{25}$ is $1/15$. That edge is additive to the existing star in $C_1(B3)$, or lies in the separate demand $C_2(A3)$. Neither row can hit $C_2(B1)$ or $C_2(B2)$. Its depth-two ternary prefix would meet at least one of $F_9,R_9,F_{27}$ and repeat at least $1/9$ in that separate demand. Both rows must therefore hit $C_1(B0)$. They must occupy distinct depth-two prefixes outside $F_9$, since coinciding with $F_9$ or each other would repeat $1/3$. They then occupy both remaining prefixes, including the ancestor of $F_{27}$. That overlap of $1/9$ in $C_1(B0)$ exceeds $8/135$ and completes the contradiction.

This excludes every auxiliary period dividing $3^5 5^2$.

## All ternary heights at quinary depth two

The following finite certificate rules out every $Q=3^a5^2$. It permits all colour choices, including the same-colour cases excluded above. A gadget with $b<2$ would also work after lifting its classes to quinary depth two.

First apply the fragment and repair rows with auxiliary labels 5 and 25. Before each next ternary digit, keep only prefixes for which a repair colour still needs at least one quinary residue. At the next depth there are six available rows. For each of $3^i$, $3^i5$, and $3^i25$, there is one fragment slot and one repair slot shared by both colours. A repair slot chooses one colour and one residue. Each row acts on one child prefix. Thus $n$ pending prefixes leave at least $3n-6$ after expansion and row placement. Once $n\ge3$, it can never fall below 3. A successful run needs width at most two throughout.

Each pending prefix has five quinary columns with five leaves each. Encode a column by three counts, for leaves still needed by colour 1 only, colour 2 only, or both. Sort the five column profiles, then sort the pending prefix profiles. Permuting the columns and permuting leaves within each column takes any configuration with these counts to any other. The permutation can be chosen independently within each pending prefix. Every future row has positive ternary depth beyond this prefix and acts within a single descendant, and the slots impose no link on quinary phases in different prefixes. Consequently the profile preserves the possible future actions. The ancestry of prefixes in the current frontier imposes no additional restriction on those actions.

The checker enumerates the four depth-zero slots and then exactly two ternary steps. Each step considers every choice of zero, one, or two children to retain, up to permutations of identical children. For every other child it enumerates the inclusion-minimal slot sets that clear both masks. It discards any choices that reuse a slot. Replacing a killing set by a contained killing set frees slots without changing which other children can be processed. The remaining slots are enumerated on the retained children, with a slot used at most once across the whole new level. A row that removes no requirements may be omitted. The pure ternary fragment slot may always be placed on a requiring child if otherwise unused, which only makes the task easier. In an already successful placement, if its chosen child was cleared by other rows, use that pure row alone on the child and free the other slots. Therefore it suffices to enumerate steps using this slot. The checker does not use a heuristic comparison between different unresolved profiles.

The enumeration gives 68 initial states, 154,738 states after the first ternary step, and 16,699 after the second. The latter set includes 1,743 states already seen one step earlier. Neither step contains an empty state. More importantly, every state after the second step has two pending prefixes, **each with at least eight different quinary leaves still required by one colour or both**. At the third step each of the six children inherits at least eight required leaves. The two pure ternary slots can affect at most two children. Any child cleared without a pure ternary slot must receive both of the slots that each cover five quinary leaves. One such slot together with both singleton slots covers at most seven leaves. Thus at most one further child can be cleared. At least three children must survive, and the width bound forbids termination. This proves there is no viable outgoing transition from any actual depth-two state, beyond the result that a graph search discovers no new state.

Run `python -B check_two_prime_quinary_depth_two.py` to replay the two finite layers using the Python standard library. A local run took about seven seconds. The bounded one-prime frontier method was already recorded in the November 24 outside-search card `gen-logic.md`. This is a calculation for the particular two-colour repair inventory, with a terminal bound based on the actual residual masks.

## All quinary heights at ternary depth three

Reverse the expansion and fix the ternary tree of height three. The initial placements are the fragment and repair slots at labels 3, 9, and 27. In each positive quinary level there are eight slots, one fragment and one repair slot at each of the four ternary depths $0,1,2,3$. They leave at least $5n-8$ children pending from $n$ live prefixes. If $n\ge2$, then $5n-8\ge n$. Therefore a successful run must have width at most one.

To represent the pending profile, give each ternary leaf one of four values according to whether neither colour, only one specified colour, or both colours require it. Sort the three children recursively at each ternary node. This records the profile modulo all ternary tree automorphisms. A fragment slot erases both colours on a chosen ternary subtree. A repair slot erases only its own colour on one such subtree. The checker enumerates all legal actions of each slot, up to permutations of identical children.

There are 1,580 initial profiles. None is empty. At the first quinary step five children inherit the same profile. The pure quinary fragment slot can clear one child, so keeping width at most one requires clearing at least three more with the seven remaining slots. Each still-pending child needs at least one slot, so a killing bundle among those three uses at most five slots. The checker enumerates those bundles and tests whether any three are disjoint. It may reject a proposed bundle when the union of both unresolved masks exceeds the sum of its fragment and repair capacities, or when their combined multiplicity exceeds twice the fragment capacity plus the repair capacity. The other bundles are checked by actual subtree erasures. Out of 1,580 profiles, 10 admit no additional kill with these bundles, 1,178 admit at most one and 392 admit two. None admits three. Thus the first quinary step already has width at least two, and the width bound excludes termination. A gadget with smaller ternary depth would also work at height three.

Run `python -B check_two_prime_ternary_depth_three.py` to replay the certificate. The local run took under a second.

## A cutoff for quinary depth three

At any fixed quinary height $b\ge1$, write $N=5^b$ and $s=(N-1)/4$. At depth zero the fragment rows cover at most $s$ quinary leaves. Each repair colour also covers at most $s$, so each still requires at least $N-2s=(N+1)/2$ leaves. At the first ternary expansion the fragment's pure row clears one child. The quinary-dependent slots cover at most $2s$ leaves in total, which is less than $(N+1)/2$. Even the child receiving the pure repair row still needs that many leaves in the opposite colour. Thus exactly two children remain after the first step.

At $b=3$, width at least four is permanent, since $3n-8\ge n$ there. A state with three live prefixes, each requiring at least seven distinct quinary leaves, cannot complete. Of their nine children, the two pure slots and the two size-25 slots can touch at most four. The remaining size-5, size-5, size-1, and size-1 slots have total leaf capacity 12, so they can clear at most one further child. At least four children survive. This gives a stopping rule for a depth-three quinary search. It does not establish that every trajectory reaches such a state.

## Checks and scope

The first checker also verifies a 21-row covering modulo 675 with each modulus used at most twice and bare 3 used once. Thus bare 3 need not repeat in a single cover with two uses per label. The indexed bank's cap-three examples at periods 13,475 and 25,025 both use prime 5. The search retrieved no complete cap-three exterior seed coprime to 30 and no unrestricted nonexistence theorem for that seed family.

Earlier killed-cell towers use a donor-specific deletion and fresh terminal primes. The vault's two-anchor bounds use related mod-15 footprint estimates in a different setting. The fixed-period argument here does not decide an arbitrary donor-specific lift or a construction using additional auxiliary primes. The known tower mechanism and a nearby repeated-modulus construction are described in these primary sources. [Harrington, Sun and Wong](https://arxiv.org/abs/2104.00602) · [Bispels et al.](https://arxiv.org/abs/2507.16135)

Run `python check_two_prime_same_colour.py` and `python check_two_prime_split_head.py` from this directory. Both checkers use only the Python standard library.

**December 3 source correction for R4-AND-1.** The proposed `c5=(1,0)` sweep fixes `c3=(1,0)` too. Repair colour $C_1$ owns the two bare labels 3 and 5. The fragment has its own slots. Codex’s 1,224-case all-height obstruction covers every such integral placement, including every choice at 15. AGY’s R3-AND-1.L1 already records this result. Retire this sweep. For split colours the ordered heights in $3^a5^b$ matter. The existing exclusions $a\le3$ at any $b$ and $b\le2$ at any $a$ leave both $(6,3)$ and $(5,4)$ outside their scope. The exact $4196/4365$ bound at $(5,4)$ covers the 438 valid label-135 assignments below one specified parent. At $(4,5)$ the prior receipt checks one Stage-5 parent. A threshold $a+b\ge10$ still needs coverage of all relevant parents. [Codex all-height proof](file:///C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/outputs/Two-prime-lift-obstruction.md) · [Round 3 receipts](file:///C:/Users/researcher/.gemini/antigravity-cli/brain/b3970e8c-bf36-44cc-abeb-88768e6025cb/scratch/critiques/round3_slaughter.md) · [Round 4 orbit identification](file:///C:/Users/researcher/.gemini/antigravity-cli/brain/b3970e8c-bf36-44cc-abeb-88768e6025cb/scratch/critiques/round4_slaughter.md) · [Exact label-135 checker](file:///C:/Users/researcher/.gemini/antigravity-cli/brain/b3970e8c-bf36-44cc-abeb-88768e6025cb/scratch/critiques/slaughter_round4_final.py)
