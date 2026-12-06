# Repeated cofactors on ternary fibres

Suppose a finite distinct odd covering has period $Q$ with $v_3(Q)\leq 2$. Enlarge the ambient period to a multiple of 9 if needed. Write an original modulus as $3^j d$ with $3\nmid d$. For a fixed residue modulo 9, retain the classes whose ternary condition holds and project them to the exterior CRT factors. Merge identical projected classes. A cofactor is repeated on this fibre when at least two **different** classes with that cofactor survive. Every fibre avoiding all pure 3-power classes must still be fully covered by its projected rows.

There are two surviving mod-3 roots with respectively two and three mod-9 leaves, after disregarding unused leaves if necessary. Choose a root fixed by bare 3 if present, or choose one different from the pure 9 root. Discard this root. In the remaining two roots discard one leaf, namely the leaf of pure 9 if it is effective there. All selected leaves avoid the original pure ternary rows.

## A common upper bound for the distinct baseline

On each selected fibre keep one representative of every cofactor. The remaining coprime-to-6 rows have distinct moduli. Condition each prime coordinate away from its representative pure powers, leaving Haar measure at least $(p-2)/(p-1)$ before normalization. At successive primes use the measure-preserving distortion of Dai, Li, Li and Yi with threshold $\delta_p$. The conditional cylinder cap at depth $e$ is
$$
c_{p,e}=\frac{p-1}{(p-2)(1-\delta_p)p^e}.
$$
The largest-prime-$p$ load is bounded by $(n-1)/(p-2)$ in the nested comparison, where $n$ is the product of the earlier independent divisor-count factors. The $-1$ omits the pure rows already avoided. Use $\delta_5=\delta_7=0$. The 5-stage charge is zero and the 7-stage charge is $(\mathbb E D_5-1)/5=1/15$. From 11 through 100,000 use the bundled frozen thresholds. After 100,000 use $1/2$ and the unmasked cubic prime-index tail. These bounds apply even if some primes or pure rows are absent, using an enlarged finite ambient period and giving the absent labels zero charge before comparison. Later distortions preserve all earlier marginals. [Dai–Li–Li–Yi, Theorem 2.6 and Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

The exact upper bound on the baseline's covered probability is
$$
\frac{3978015493471522600459}{15000000000000000000000},
$$
so the omitted phases must cover probability at least
$$
g=\frac{11021984506528477399541}{15000000000000000000000}>0.7347989671.
$$
The checker uses a finite geometric-state forward calculation with upward rounding for the scalar hinge. Discarded initial atoms and factor tails are charged via their maximal put, while full first and third moments are propagated. Each omitted class at cofactor $d$ has cap $c_d=\prod_{p^e\parallel d}c_{p,e}$ under the same probability measure. The different fibres may use different measures and representatives. The constants are uniform.

## Counts on individual fibres

There are at most three different projected classes per cofactor. Count each class beyond the first as an extra.

- A fibre whose multiplicities are all at most two needs at least five repeated cofactors. The four largest distinct cofactor caps sum to less than $g$.
- Every selected fibre needs at least four extras. The three largest caps with two uses per cofactor sum to less than $g$.
- If a selected fibre has four extras, two of them must be at $d=5$. The largest four caps allowing only one extra at 5 occur at $5,7,7,13$ and still sum to less than $g$. Thus the original rows with moduli 5, 15 and 45 must all be active there in three different exterior residues. At most one selected fibre has four extras, since 45 is active on only one leaf.
- A fibre with no extra at 5 needs at least six extras. The largest five caps excluding 5 occur at $7,7,13,13,11$. At least one selected fibre has no extra at 5, because 15 acts in only one root and 45 can reach only one leaf of the other root.

In particular the sum of the extra counts over the five selected fibres is at least 25. A projected family with one triple-active cofactor and otherwise at most one repeated pair cannot cover its fibre.

## Distinct repeated cofactors across the fibres

Give the two selected roots weight $1/2$ each and divide that weight uniformly among their two or three leaves. A cofactor contributes one extra only when a positive ternary level is active, and contributes at most as many extras as there are active positive levels. The row with modulus $3d$ contributes at most $c_d/2$ and the row with modulus $9d$ contributes at most $c_d/4$ to the averaged extra capacity. If a cofactor is never repeated among the selected fibres it contributes zero. Therefore their set $R$ of distinct repeated cofactors satisfies
$$
\frac34\sum_{d\in R}c_d\geq g.
$$

The eight largest distinct caps occur at $5,7,13,11,19,17,23,25$. Their sum times $3/4$ is below $g$, so there are **at least nine distinct repeated cofactors**. If there are exactly nine on these five fibres, they include all eight listed cofactors and one of $29,35,31$. This follows by comparing the most favorable replacement of any of the first eight and by ranking each possible ninth cap. In particular 25 must then repeat with distinct exterior residues.

The caps are ranked exactly for $d<1000$. For $p\geq11$, the density multiplier is at most $2(p-1)/(p-2)\leq p^{1/3}$, and the same upper bound holds at 5 and 7 with their zero thresholds. Thus $c_d\leq d^{-2/3}$ and every omitted cap is at most $1/100$.

Run `python -B -I -X utf8 check_ternary_fibre_duplicate_capacity.py` from the outputs directory with the sibling probability checker and schedule JSON. An earlier November 24 analysis used a related retain-and-charge argument on the 11-adic fibres of a cap-four family. The bounds here concern the numerical cofactors of the actual ternary projections at height at most two.

## A count at arbitrary ternary height

Without the bound on $v_3(Q)$, choose the uniform ternary law on the complement of all pure powers of 3. Its Haar density is at most 2. Apply the same distinct-baseline comparison on every surviving ternary coordinate. For a fixed exterior cofactor $d$, the averaged number of extra classes is at most the summed mass of its surviving positive ternary levels. This mass is at most $2\sum_{j\geq 1}3^{-j}=1$. Consequently the sum of $c_d$ over the distinct cofactors repeated on some surviving fibre is at least $g$. The top four sum to less than $g$, so **at least five distinct cofactors repeat on some surviving fibre**, at arbitrary ternary height.

## Two distinct composite cofactors at arbitrary height

The growing bare-prime caps and the reference comparison in [Odd ternary composite projection](Odd-ternary-composite-projection.md) leave at least $1/18$ of the ternary axis on which all bare multiplicities are within their caps. Suppose there is only one composite cofactor $d$ with distinct projected phases simultaneously present on any pure-ternary-surviving fibre. Also avoid the ternary projections of its rows with moduli $3^j d$ for $j\geq3$. Their total mass is strictly less than $\sum_{j\geq3}3^{-j}=1/18$ because the original family is finite, so at least one of the selected fibres remains. In that fibre there are at most two extra phases of $d$ beyond one representative. All other composite labels already have at most one phase.

The independent capped-factor probability comparison gives baseline upper $61782880398806618142447/78125000000000000000000$. It bounds a cylinder at the bare prime 5 by $4/11$, at 7 by $6/23$, and at all larger primes by at most $6/23$. At higher depths the caps decrease by powers of their respective primes. The maximum composite cylinder cap is therefore $24/253$, attained by the cap for 35. Indeed this is larger than the caps at 25 and 49, and adding more factors only reduces caps. The two extra phases leave total covered probability at most
$$
\frac{19381068740898074390039091}{19765625000000000000000000}<0.981.
$$
Thus there must be **at least two different composite cofactors that repeat**, each in a pure-ternary-surviving fibre. The two fibres may differ. Composite here includes higher prime powers.

Run `python -B -I -X utf8 check_odd_bare_prime_multiplicity_capped.py all` to verify the capped reference calculation, the maximum composite cylinder cap and the debit. This comparison uses the same thresholds and full moments as the primary all-height replay while capping the product factors for the lower part of each hinge.
