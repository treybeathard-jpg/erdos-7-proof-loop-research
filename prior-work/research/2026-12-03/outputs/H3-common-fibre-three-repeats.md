# Three mixed cofactors on a common live fibre at height three

In any hypothetical finite distinct odd cover whose moduli have LCM $Q$ with $v_3(Q)=3$, **three distinct mixed exterior cofactors repeat on the same live residue modulo 27**. Here a leaf is live if it avoids the original pure powers of 3, and $d$ is mixed if it is coprime to 6 and has at least two distinct prime factors. A repeat of $d$ consists of two original rows with moduli $3^i d$ and $3^j d$, where $i\ne j$, whose ternary projections meet that leaf and whose residues modulo $d$ differ. Erdős #7 remains open.

## Incidence bounds

Assume at most two mixed labels repeat at any live leaf. Put $Y$ for the set of live leaves and $L=|Y|$. For each repeating label $d$, choose its earliest depth $j_d$ at which a second distinct phase becomes active on any live leaf, and let $C_d$ be the unique ternary cylinder of the row at that depth. Since lower-depth rows are constant in activity throughout $C_d$, every live leaf in $C_d$ witnesses a repeat of $d$. Every other additional phase comes from a deeper row. Let $n_d$ be the sum over live leaves of the number of distinct active $d$-phases beyond the first. Counting cylinder sizes in the full mod-27 tree gives

$$
n_d\le |C_d\cap Y|+\sum_{i=j_d+1}^{3}3^{3-i}
=|C_d\cap Y|+\frac{|C_d|-1}{2}.
$$

The later rows in this bound can lie anywhere in the tree. The onset cylinders form a laminar family with multiplicity at most two on the full tree. If three chosen cylinders shared a leaf, the smallest would contain a live witness, which would then witness all three repeats. The live parts therefore sum to at most $2L$. In a full nine-leaf root with at least two chosen cylinders, the sum of $|C_d|-1$ is at most $18-2=16$ by the same multiplicity bound. With one cylinder it is at most 8. If $R$ is the number of live first-digit roots, this gives $\sum_d n_d\le 2L+8R$.

If $R=2$, let $r_1\ge r_2$ be their live sizes. Then $L=r_1+r_2\ge14$ and $r_1\le9$. A depth-one onset has at most its root's live size plus four extra incidences. A deeper onset contributes at most four in total. At most two labels can have the entire larger root as their onset cylinder. Consequently the largest incidence is at most $r_1+4$, and the three largest sum to at most $2(r_1+4)+(r_2+4)$. After dividing by $L$, the bounds on the largest one, two, three and all entries are respectively $13/14$, $26/14$, $35/14$ and $44/14$. If $R=3$, then $L\ge23$; the individual bound $13/23$ and total bound $2+24/23$ give the same partial-sum ceilings. The companion checker independently verifies the numerical layout ceilings on all 1,120 optional-pure-row choices.

Thus $(13,13,9,9)/14$ weakly majorizes the list of normalized extra incidences. Pair nonincreasing incidences with nonincreasing distinct cylinder caps and sum by parts. The highest four caps are $2/35$, $1/26$, $176/5265$ and $45/1456$, attained at 35, 55, 65 and 77. The exact finite roster check covers all exponents by monotone pruning. For primes above 60,000 the first-depth cap is below $3/p$, already below the fourth cap. The entire mixed exceptional charge is consequently at most $119369/917280$.

## Background savings on the same live set

The S13 and S22 occupancy comparisons give the original background bounds $B_{\rm S13}$ and $B_{\rm S22}$. On this same uniform live set, the sum of the largest single-cylinder fractions at ternary depths 1, 2 and 3 is at most $(9+3+1)/14=13/14$. Thus at each exterior depth the mean number of discarded pure-five phases beyond its retained cap one is at most $13/14$. The old pure-five charge $1/3$ decreases by at least $1/42$.

At exterior prime 7 the saturated retained bare cap is two. Let $q=\Pr(N_7\ge2)$ and $e=\mathbb E(N_7-2)_+$, with $N_7$ the number of distinct active bare phases. Charging extra phases to rows at the requisite positive ternary depths gives $q+e\le13/14$ and $e\le(3+1)/14=2/7$. For the archived LOW-edge slope $d$ and saturated cylinder cap $c=3/14$, both inputs have $0\le d\le c$. Their old signed affine payment, expressed relative to the low state, is $2d/3+c/3$. The new payment is bounded by

$$
dq+ce=d(q+e)+(c-d)e\le13d/14+2(c-d)/7.
$$

The difference is $1/98+d/42$. This adjustment affects only bare-seven overflow and occupancy. Both savings and the incidence charge use the same $Y$.

| Frozen background | Refined total | With the smaller seven-saving $1/98$ |
| --- | ---: | ---: |
| Independent forward S13 | 0.998924472108936 | 0.999974218305185 |
| Official AGY S22 | 0.995275988825312 | 0.996306604425572 |

The exact fractions in the receipt are strictly below 1, contradicting full coverage under the assumption of at most two repeats per live leaf. The earlier fixed-head obstruction tested the old separate allowance before these background refinements. [Earlier masked control](H3-three-label-masked-S22.md) · [Independent S13 background](S13-forward-interval-third-global.md)

## Provenance and replay

AGY supplied the finite pure-five and four-price lead and the official S22 comparison. Astra derived the bare-seven refinement, reviewed the geometry, and replayed the exact checker. The private Colab CPU check exited 0 in 0.223 seconds and confirmed termination. The local replay matches checkpoint SHA-256 $\texttt{250efab287c90cda73d8b89da9ca7a736e6d6143d8dec656bd3e21c36700b9b3}$. One source comment about the size of onset cylinders was clarified after the hosted run. The receipt preserves both source hashes.

[Exact checker](check_h3_common_fibre_three_repeats.py) · [Hosted receipt with exact totals and layout census](H3-common-fibre-three-repeats-Colab.json)

## Independent corroboration and lower heights

AGY’s independent Pareto tree checker reproduced all 1,120 tagged height-three layouts (598 distinct live sets), their incidence bounds, and the exact endpoint arithmetic using the archived S13 and S22 inputs. It exited 0 at native step 2148 and AGY recorded the result as `LEM-2026-12-03-E7-17` (`CHECKED`) in its private register. The separate Lean core passed six declarations for conditional majorization and bare-seven inequalities, exact price and endpoint arithmetic, and a contradiction given bounds on covered mass. The link from a covering system to those inequalities follows from the source-reviewed argument above.

The checker also confirmed the finite bounds at heights one and two. The earlier projection theorem already guarantees four repeated mixed cofactors on a suitable live fibre at height at most two. A fibre at either lower positive height lifts to mod 27, and height zero is impossible by the all-height repeat theorem. Consequently, any hypothetical finite distinct odd cover either has $81\mid Q$ or has three distinct mixed cofactors repeating on one surviving mod-27 fibre. [Earlier projection theorem](Odd-ternary-composite-projection.md) · [All-height repeat theorem](All-height-common-fibre-ladder.md)
