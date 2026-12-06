# Two shared labels can realize any nonempty ternary prefix spectrum

For every height $h\ge1$ and every nonempty $L\subseteq\{0,\ldots,h-1\}$, there is a family of selected ternary fibres whose feasible assignments give two distinguished labels $a,b$ exactly the longest common prefix lengths in $L$. The fibre scopes have a star as a join tree, with exactly two shared labels on each edge. All scopes can be realized by distinct odd numerical moduli with fixed exterior phases.

Here a label of depth $j$ has one globally chosen residue modulo $3^j$. It covers the corresponding ternary prefix in every fibre where it is active, with the least significant ternary digit read first. Each selected fibre must cover all $3^h$ addresses. The construction concerns feasibility on those selected fibres.

## A fibre that forces a shared prefix

Take two distinct depth-$h$ labels $u,v$ from the hub. For $1\le t\le h-1$, add a selected fibre containing $u,v$, two new private labels at each depth $1,\ldots,t$, and $3^{h-t}-2$ new private depth-$h$ labels.

The capacities sum to $2\sum_{j=1}^t3^{-j}+3^{-t}=1$, so a cover must be disjoint. The two depth-one labels leave one first-digit branch. Inductively the two labels at depth $j$ must cover two of the three children of the unique surviving $(j-1)$-prefix. At depth $t$, both $u,v$ must be inside the surviving prefix. Conversely, if they have distinct depth-$h$ addresses under one depth-$t$ prefix, the private labels fill both siblings at each step and all remaining addresses under that prefix. This fibre therefore imposes exactly the constraint $\operatorname{LCP}(u,v)\ge t$ on distinct addresses from the hub.

## Excluding exactly the prohibited lengths

Give the hub all $3^h$ distinct depth-$h$ labels, including $a,b$. Its coverage forces their addresses to form a bijection with the ternary words of length $h$.

For each forbidden $k\notin L$, reserve two groups of $3^{h-k-1}$ hub labels each, disjoint from $a,b$ and from all other groups. A group with more than one label is linked in a chain using the shared-prefix fibre at depth $k+1$ for each consecutive pair. A singleton already occupies one full depth-$h$ prefix and needs no chain. Each group must fill an entire depth-$(k+1)$ prefix. For $k>0$, add a depth-$k$ shared-prefix fibre between $a$ and one representative of each group. For $k=0$, the two group prefixes automatically have the same root ancestor as $a$.

The two filled prefixes are distinct children of the depth-$k$ ancestor of $a$. Neither contains $a$, so the two groups occupy both children outside the child of $a$. Thus $b$ cannot have longest common prefix of length exactly $k$ with $a$.

The total number of reserved labels is $2\sum_{k\notin L}3^{h-k-1}\le3^h-3$, because at least one length belongs to $L$. This leaves room for $a,b$ and at least one filler. For any $k_0\in L$, place $a$ at the all-zero word and $b$ at a word with exactly $k_0$ leading zeroes. For each forbidden $k$, place the two groups in the full depth-$(k+1)$ prefixes beginning $0^k1$ and $0^k2$. These groups are disjoint across lengths and avoid $a,b$. Assign fillers to the remaining addresses and fill the private labels as above. This realizes every length in $L$.

Every private label occurs in one fibre. Every shared label occurs in the hub and some leaves, so its scopes form a connected subtree of the star. The join-tree property allows leaves to intersect one another through hub labels.

## Distinct odd moduli and test contexts

Choose a different prime $r_\ell>3$ for each label $\ell$ of depth $j_\ell$. Give it modulus $3^{j_\ell}r_\ell$ and fix its exterior phase to zero modulo $r_\ell$. At a selected exterior site, specify its coordinate modulo $r_\ell$ to be zero when $\ell$ belongs to that fibre and one otherwise. The Chinese remainder theorem realizes these sites modulo $\prod_\ell r_\ell$. The sites are distinct because each leaf has private labels. Each label now acts on precisely the desired selected sites, with one shared ternary phase. The construction imposes no coverage requirement at the other exterior sites.

An extra fibre can attach to the hub through $a,b$ alone. Using $3^h-2$ private depth-$h$ labels makes this a neutral parent, since it can be filled for every pair of distinct $a,b$ addresses. For a test that checks membership of $k$, instead attach the hub of an independent copy of the construction for the singleton spectrum $\{k\}$. Identify only $a,b$. The two stars form a join tree with two shared labels on their connecting edge. Any ordered pair of distinct addresses with a given longest common prefix length can be mapped to any other such pair by permuting children of ternary tree nodes. Applying that permutation throughout one copy aligns the shared phases. The joined instance is therefore feasible exactly when $k\in L$.

For fixed $h$, exact interface summaries that preserve feasibility under these joins need at least $2^h-1$ distinguishable states, one for each nonempty spectrum. For $h\ge2$, a fixed-width binary encoding therefore needs at least $h$ bits. The same bound applies to the worst-case length of a prefix-free binary encoding. The state lower bound leaves room for variable-length or symbolic representations. For example, at $h=3$, replacing $\{0,2\}$ by its interval hull falsely accepts the singleton test $\{1\}$.

## Related work and replay

Join trees and the running-intersection property are established in acyclic database theory. Rooted-phylogeny constraints also use common ancestors to encode relations. The construction here gives arbitrary nonempty pair spectra using selected congruence fibres, an explicit two-label interface, and physical odd moduli. The related sources and vault searches do not establish priority for the construction. [Beeri, Fagin, Maier and Yannakakis](https://research.ibm.com/publications/on-the-desirability-of-acyclic-database-schemes) · [Bodirsky, Jonsson and Pham](https://arxiv.org/abs/1503.07310)

The Python checker independently enumerates the small shared-prefix fibres and all requested spectra through height three. It also generates the physical congruences for the height-three spectrum $\{0,2\}$ and checks selected-fibre coverage for lengths zero and two. The result concerns phase synthesis on these selected fibres. Erdős #7 remains open.

## A check on the Bispels donor

In the archived terminal-prime-31 replay of the threefold-9 donor, 65 sampled exterior sites are tight, meaning their active ternary capacities sum to one. Their active scopes have only three distinct forms, occurring at 63, one, and one sites. Each form contains the same 34 row instances and a disjoint block of 29 other labels, with one label at each ternary depth from 2 through 30. Conditional on any assignment to the common rows, the three private blocks have identical feasibility. A packing for one block can be copied depth by depth to the other two. Thus the exact phase test for these 65 sites reduces to one representative fibre. [Bispels et al., Theorem 2.5 and Figures 7–9](https://faculty.kutztown.edu/wong/DM349%282026%29.pdf)

The reduced test has a direct description. The common rows have one label at depth 1, four instances at depth 2, one each at depths 3 through 29, and two at depth 30. Assume their prefixes are pairwise disjoint. After placing the common shallow rows, two depth-two prefixes remain. All deeper common rows must lie in one of them, since the private depth-two row fills the other. At each following depth through 29, the common row occupies one child and all deeper common rows must lie in one of the two other children. The private row occupies the remaining child. At depth 30 the two common rows and one private row fill the last three children. This gives an exact conditional test. The replay verifies it on the archived phases and rejects a change that moves one deep common row into the initially empty depth-two branch while preserving disjointness of all common rows.

The 121 active row instances have 119 distinct numerical moduli. Three instances at numerical modulus 9 have phases 0, 3 and 6 and are counted separately throughout the donor replay. Among the common rows other than these three, permuting true labels of equal depth with identical incidence leaves 30 groups. Removing two of the three modulus-9 rows leaves load $7/9$ on every one of these sites even with arbitrary ternary phases. Adding all unused pure powers of three raises this by less than $1/18$. The reduction therefore cannot repair the unchanged distinct inventory.

### All tight sites with nonzero exterior first digits

The one-fibre reduction does not apply to all tight sites. For example, take the residues $(4,6,3,12,7,4,4,14,30)$ at $(5,7,11,13,17,19,23,29,31)$. This site is tight. It retains all 29 rows of cofactor $11$ that were private to the largest sampled group, but pairs them with the chain of cofactor $455$ instead of the sampled chain of cofactor $5$.

There is a different exact reduction on the exterior box where every first digit is nonzero. The archived templates on this box depend only on the first digits. In addition to the four pure instances, they have:

- 55 direct exterior-only templates and 53 direct templates covering ternary digit 2 modulo 3.
- Six chains of type 1 and 47 of type 2, each with labels $3^e d$ for $e=2,\ldots,30$ and original ternary phase $2+i3^{e-1}$ for type $i$.
- One terminal instance at each site whose exterior residue modulo 31 is $s\ne0$. Its numerical modulus is $31\cdot3^s$ and its ternary phase is 2.

At a tight site all active rows must be pairwise disjoint. A direct exterior-only row would overlap the pure rows. A direct ternary row would overlap the terminal. Two active chains of the same type would overlap each other. The checker verifies directly from the finite templates that at a site avoiding all direct footprints there is at least one chain of each type. Thus a tight site has exactly one chain of each type. For $s<30$, the terminal overlaps their deeper rows, so $s=30$ is necessary. Conversely these four pure instances, the terminal at $s=30$, and one chain of each type give a disjoint full packing if no direct row is active. This classification uses the archived transcription, whose source is the published tree construction. [Bispels et al., Theorem 2.5 and Figures 7–9](https://faculty.kutztown.edu/wong/DM349%282026%29.pdf)

Now fix the phases of the four pure instances and the common terminal, with their cylinders pairwise disjoint. At depth two the pure rows occupy six of nine addresses, and the terminal's ancestor reserves one of the remaining three addresses. Each site's two chain labels at depth two must take the other two. At every depth from three through 30 they must take the two siblings off the terminal path at that depth. This is necessary by disjointness and sufficient because those siblings and the terminal partition the unused branch. Each depth therefore asks for a proper two-colouring of the graph whose vertices are chains and whose edges join chains active together at a tight site.

Exactly 165 of the $6\cdot47$ opposite-type pairs have compatible exterior requirements. Of those, 77 can be activated while excluding all direct templates and all other chains. The graph contains all 53 chains and is connected. Fixing the common phases leaves exactly two chain colourings per depth, with choices independent across depths. This gives $2^{29}$ assignments to the participating chain phases. It does not require separate phase search for each tight site. The checker uses finite digit constraints to test the edges and replays an actual tight fibre for each of them. It also verifies from the template exponent intervals that 9 is the sole numerical modulus with multiple phases.

### Consequence for rephasing the unchanged donor

The same phase rigidity holds on the full set of tight exterior sites of this transcription. In particular, rephasing only the chains while retaining the original common phases and covering every tight site cannot improve the donor's defect after the same two modulus-9 instances are removed.

For the extension, the raw templates show that each nonterminal exterior condition is either a first-nonzero digit with freely chosen level $1$ through $30$, or a terminal cap. The pure modulus-31 row rules out tightness at residue zero modulo 31. At any other residue $s$, the cap of modulus $31p^s$ covers the whole ternary fibre when $p^s$ divides the corresponding exterior coordinate, so such a fibre cannot be tight either. In particular, each exterior coordinate in a tight site has a first nonzero digit. Applying the same template classification to the first nonzero digit values forces $s=30$. At $s=30$, no cap is active and the nonzero digit levels can be chosen independently from $1$ through $30$.

A chain of cofactor $d$ now has one copy for each tuple of levels on the prime support of $d$. An edge in the 53-vertex graph yields every pair of copies whose level indices agree on shared primes. There are 29,690,340 copied vertices and 217,038,600 edges. The larger graph is connected. To change a level at prime $p$, follow a path in the original connected graph to a chain omitting $p$, keeping a consistent vector of levels. Return along the same path with the vector changed only at $p$. The change is permitted at the turning vertex because that vertex omits $p$. There is a vertex omitting each prime, since the intersection of the supports is empty. This changes any chosen levels and connects all copies. As before, the two colourings at each of the 29 depths are independent.

With the original common phases fixed, every one of these $2^{29}$ phase assignments comes from a single rooted ternary-tree automorphism. On the path ending at ternary residue 2, exchange the two sibling subtrees at each depth where the colour is swapped. These exchanges fix the pure rows, the direct depth-one ternary rows, and every terminal prefix. All other ternary phase choices in the original templates are chain rows. The automorphism therefore sends the entire donor to the rephased donor, preserving coverage multiplicity up to a permutation within each exterior fibre. It also fixes the two removed modulus-9 rows individually, so the same invariance holds after their deletion. Adding new labels or changing exterior phases can change the constraints used here.

Run **check_bispels_selected_fibres.py** with **bispels-donor-31-templates.json** in the same folder. It verifies the full template classification, checks a nontrivial choice of levels for every base edge, and checks the action of every individual sibling swap on the ternary templates.

### Allowing every original ternary phase to move

For the archived transcription the conclusion also holds with the common phases free, provided that the rephased donor covers every exterior fibre before the same two modulus-9 instances are deleted. With its exterior phases fixed, **every such full rephasing is a common rooted ternary-tree automorphism of the archived donor**. It therefore preserves the density and fibrewise size of the defect after deletion.

At the original tight sites, the four pure rows and terminal must be pairwise disjoint. The pure 3 uses one whole first-digit branch, the three pure 9 instances use three of the other six depth-two slots, and the terminal reserves one of the remaining three slots. The two chain types fill the other two slots. The depth-two chain slots can both lie in the terminal's first-digit branch, both lie outside it, or split across the two remaining first-digit branches. In the split case either chain type can share the terminal branch. These are the four placements up to permuting the tree and ignoring the identities of the three repeated rows. When one modulus-9 instance is distinguished as the retained row, this gives seven orbits. It may lie in either branch whenever some of the three modulus-9 instances lie in each.

Two non-tight fibres rule out the other placements. Use the prime order $(5,7,11,13,17,19,23,29,31)$.

- At $(2,5,3,7,13,11,11,25,30)$ there is no exterior-only row, there is only the type-2 chain, and the only other direct ternary row is modulus 15.
- At $(3,5,2,7,13,11,11,25,30)$ there is no exterior-only row, there is only the type-1 chain, and the only other direct ternary row is modulus 33.

In each fibre the absent chain leaves its depth-two slot empty and also leaves its depth-three sibling inside the terminal's depth-two slot empty. The lone direct row can cover both holes only if they are in the same first-digit branch. The two fibres force both chain slots into the terminal's branch. Consequently all three pure modulus-9 instances fill the third first-digit branch.

Now choose a single tree automorphism carrying the common phases and every chain phase to the archived choices. At the root it maps the pure-3 branch, the pure-9 branch, and the terminal branch individually. In the pure-9 branch it maps each of the three specified instances to its own archived phase. It preserves their identities even when their assigned residues were permuted. In the terminal branch it maps the terminal path and at each depth maps the two chain slots according to that depth's globally consistent two-colouring. The connected graph guarantees the two slot assignments are uniform across all physical copies at each depth.

After this normalization, the rest of the donor is forced as follows.

- To force the phase of $31\cdot3^s$, start at the archived tight witness with all eight other exterior levels equal to one and vary only the digit modulo 31 to $s\ge1$. No terminal cap activates, and the same whole chains at every depth from 2 to 30 and the same pure rows are active. No direct or exterior-only row is active. Those rows leave exactly the fine ternary address 2 uncovered. Thus the terminal must cover that address, forcing the phase $2\bmod3^s$, including $s=1$.
- For each of the 53 direct ternary footprints the checker finds a site at terminal digit 30 where that footprint is the only active direct ternary row, no exterior-only row is active, and at least one chain type is absent. This witness works for each physical copy by prescribing its exterior levels on its support. At digit 30 all corresponding levels from 1 to 30 avoid the caps. The missing chain's depth-two slot has to be covered by the direct row, so its first-digit phase is forced to the archived terminal branch.
- The remaining direct exterior-only rows, the pure modulus-31 row, and the $31p^s$ caps have ternary exponent zero. They have no ternary phase choice.

This accounts for all 436 template families in the archive. Since the automorphism tracks each modulus-9 instance individually, deletion of the same two instances commutes with it. This rules out improvements from rephasing the full original donor with unchanged exterior phases and then deleting those two instances. It places no restriction on donors with other numerical labels or exterior phases, or on a search imposing only a post-deletion objective.

### Post-deletion obstructions with exterior phase edits

Delete two modulus-9 instances and let all remaining ternary phases vary freely. Full coverage is still impossible if exterior phase edits are confined to one prime coordinate, even if arbitrarily many rows are edited on that coordinate. It is also impossible if only one retained row is edited on the exterior, even if that row changes its phases on several prime coordinates. These two conclusions impose no pre-deletion coverage requirement.

For a single varying exterior coordinate $p$, fix the other exterior coordinates and average total row capacity over the $p$-coordinate and ternary coordinate. A row with ternary depth $j$ and exponent $e$ at $p$ contributes $3^{-j}p^{-e}$ if all its fixed exterior requirements hold. This contribution is independent of its ternary phase and its phase at $p$. Summing over the templates gives the following witnesses, with exact rational bounds checked by the script. The entries of each tuple follow prime order $(5,7,11,13,17,19,23,29,31)$ and the entry on the varying axis can be ignored.

| Varying prime | Fixed-coordinate witness | Capacity less than |
| --- | --- | --- |
| 5 | $(3,6,7,12,7,5,22,12,30)$ | $987/1000$ |
| 7 | $(3,5,7,11,12,18,13,26,30)$ | $973/1000$ |
| 11 | $(2,5,3,12,4,9,20,4,30)$ | $945/1000$ |
| 13 | $(3,5,3,7,13,11,11,25,30)$ | $917/1000$ |
| 17 | $(3,5,3,7,13,11,11,25,30)$ | $966/1000$ |
| 19 | $(4,6,10,12,9,11,4,13,30)$ | $862/1000$ |
| 23 | $(3,5,3,7,13,11,11,25,30)$ | $915/1000$ |
| 29 | $(3,5,3,7,13,11,11,25,30)$ | $832/1000$ |
| 31 | $(3,5,3,7,13,11,11,25,30)$ | $827/1000$ |

At prime 31, all exterior caps miss the witness and the remaining pure rows and two chains supply $7/9-3^{-30}$. The pure modulus-31 row and all 30 terminals contribute $\bigl(1+\sum_{s=1}^{30}3^{-s}\bigr)/31$ on average. The exact total is $461/558-63/(62\cdot3^{30})$.

For a single exterior-row edit, every originally tight site has load $7/9$ after deletion. The edited row must newly activate at every such site and have ternary depth at most one. For every exterior prime other than 31, some original tight sites have different residues modulo that prime: take the same base tight site and use first-nonzero levels one and two on that axis. A single row with any such prime in its exterior modulus cannot act at both sites. The only editable candidates left are moduli 31 and 93, already covered by the prime-31 averaging obstruction.

The global reciprocal sum after deletion is strictly between $2.11$ and $2.12$. Thus unrestricted phase edits cannot be ruled out by summing reciprocals over the whole period. The strict bounds above instead average over selected coordinate fibres. The checker obtains the global sum and all nine marginal bounds by geometric summation over the archived exponent boxes, and verifies that distinct boxes share numerical labels only at the three modulus-9 instances.

The same averaging over several coordinates rules out 18 of the 36 two-prime edit sets. They are $(7,31)$, $(11,p)$ for $p\in\{29,31\}$, $(13,p)$ for $p\in\{17,19,23,29,31\}$, $(17,p)$ for $p\in\{19,23,29,31\}$, $(19,p)$ for $p\in\{23,29,31\}$, $(23,p)$ for $p\in\{29,31\}$, and $(29,31)$. Six triples are also excluded: $\{17,23,29\}$, $\{17,23,31\}$, $\{17,29,31\}$, $\{19,23,31\}$, $\{19,29,31\}$, and $\{23,29,31\}$. The checker records a literal fixed-coordinate witness for each set and verifies an average capacity strictly below $999/1000$. If exactly two coordinates suffice, they must come from the other 18 pairs. No completion on any of them has been established.
