# Where the separate-charge comparison stops

The uniform-live-fibre comparison used at height three cannot prove the same common-fibre statement at every ternary height by tightening only its standard fibre marginals. At height five, a legal partial head with disjoint repeat supports at exterior cofactors 35 and 55 gives the refined frozen numerical envelope a value of at least

$$
\frac{42838733467919432813796757349291}{42824470500000000000000000000000}
=1.000333056492\ldots .
$$

This is a lower bound on the **value of the upper-bound algorithm**, whose intended contradiction needs a value below 1. The fixture makes no claim about actual covering mass or the existence of an odd distinct cover. [Earlier height-three result](H3-common-fibre-packing.md)

## The explicit family

At height $h$, remove $0\bmod 3$ and the cylinders $1+3^{i-1}\bmod 3^i$ for $2\le i\le h$. The later cylinders have a nonzero digit at different locations in their ternary expansions, and each has only zeros between this digit and the first digit 1. They are pairwise disjoint, leaving $L=(3^h+1)/2$ live leaves with digit 2 entirely intact. The maximum total uniform live-fibre mass of one cylinder at each depth from $k$ onward is

$$
s_k=\frac{3^{h-k+1}-1}{3^h+1}\quad (1\le k\le h),\qquad
s_k=0\quad(k>h).
$$

For fixed $k$, this tends to $3^{1-k}$. Every maximum is attained by taking the residue 2 at the corresponding depth.

Each of 35 and 55 has a global level-zero row. Through level $\min(h,7)$, give its rows distinct exterior phases $0,1,2,\ldots$. At positive levels give 35 ternary residue 2. Give 55 ternary residue 1 at level one and residue 7 at every later level. The 55 repeat support lies in the shorter root, which has $(3^{h-1}+1)/2$ surviving leaves. Its mod-9 child 7 is fully intact. The repeat supports are disjoint. At height five there are 122 live ternary leaves and the two towers have 121 and 81 extra incidences, respectively. Their assigned mixed cylinder charge is $(121\cdot2/35+81\cdot3/88)/122=29801/375760$. The checker generates and verifies the original CRT rows.

The simpler envelope that tightens only the pure-five charge already crosses 1 at height four for this family: subtract $(1-s_1)/3$ from the saved $B_{\rm occ}$ and add the two mixed charges. Its limit, with the mixed towers stopping at level seven, is $8271558775481767652710506413449319/8131735111500000000000000000000000>1$. [Frozen occupancy bound](AGY-task-1242-occupancy-receipt.txt)

## Why the refined numerical comparison also crosses 1

For a retained pure cap $k$, the discarded phase count averaged over live leaves is at most $s_k$. In each of the six variable bare-prime columns, occupancy $q$ and excess $e$ satisfy $e\le s_a$ and $q+e\le s_{a-1}$, where $a$ is the saturated bare cap. To evaluate a feasible allocation at height five, take the level-zero row and distinct exterior phases at every level along one nested branch of the intact ternary root for all six columns. These columns have primes at least 7, so six distinct residues on each exterior axis are available. This attains $q+e=s_{a-1}$ and $e=s_a$ simultaneously. In prime order $(7,11,13,17,19,23)$ the three occupancy corners are $000000$, $110000$, and $111111$, with weights $41/122$, $54/122$, and $27/122$.

The checker evaluates a lower bound for this one feasible allocation. It replaces all fixed finite-prime pure overflow factors by their $s_k$ refinements, pays the six bare overflows separately, and drops both nonnegative pure-tail terms. The retained mixed comparison keeps its frozen schedule and its analytic mixed-tail allowance. The stage identity is $(P-z)_+=P-z+(z-P)_+$. Thus keeping lower first moments and dropping all paths with a factor greater than 10 in the nonnegative put term gives a lower calculation of the fixed comparison. All arithmetic is rounded down, including its third-moment contribution to the prescribed mixed-tail formula. These directions concern the comparison's numerical value, not the physical union or the true tail. Even optimizing the occupancy envelope over feasible corner mixtures cannot lower it below the value of this allocation. [Original corner comparison and cylinder charges](Two-repeated-mixed-cofactors.md)

## Receipt

One private standard Google Colab CPU runtime completed the exact checks at heights one through seven and exited 0. Colab confirmed termination, and the scoped session list showed no active sessions. The first crossing in the refined lower calculation was at height five. The higher finite witnesses were 1.007315852573 at height six and 1.009614262787 at height seven. One exact implementation. [Standalone checker](check_height_limit_35_55.py) · [Hosted receipt and exact CRT rows](Height-limit-35-55-Colab.json)
