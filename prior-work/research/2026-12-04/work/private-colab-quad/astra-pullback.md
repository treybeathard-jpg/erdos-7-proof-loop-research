# Overflow on clean 11-adic fibres

Assume an original cap-four donor with three bare 17 classes. On the $(3,1)$ branch at 121 there are at least five clean live 11 digits. On the $(4)$ branch there are at least six. A clean digit $r$ has no lifted 121 class, so the pullback along $x=r+11k$ has zero bare 11 classes. The following implications use Agy’s two archived, source-conditional rolling estimates for such a pullback.

* At most four clean digits can have all their overflow supplied by original moduli $143,187,209$. The $(3,1)$ branch requires another source on at least one digit. The $(4)$ branch requires another source on at least two distinct digits.
* At most five clean digits can have all their overflow supplied by $143,187,209$ and one further specified source $11m$. The $(4)$ branch therefore requires **at least two distinct original source moduli outside $\{143,187,209\}$** among its clean digits. The choice $11m=253$ is one instance.

Here overflow means more than four distinct induced residues at a numerical modulus. Several digits can use the same additional original modulus.

## Two choices of pruned family

Fix $Q=\{13,17,19\}$ or $Q=\{13,17,19,23\}$. Suppose a given clean digit has no overflow outside induced moduli in $Q$. Let $e_q$ count all original $11q$ rows active on this digit. The pullback retains at most four rows at each other numerical modulus, after merging duplicate residues. For each $q$ there are at most four original $11q$ rows across all digits. Thus $\sum_r e_{r,q}\le4$.

First remove every lifted row at the listed primes, retaining the original rows at those primes. The resulting family has cap four and at most three bare 17 classes. Its uncovered mass under its final rolling measure is at least $\Delta_3=1-U_3$, with

$$U_3=2100706559824782834466148997/2645230000000000000000000000.$$

For a second family retain one active lifted 17 row, when available. Its 17 multiplicity is at most four. Duplications only improve the estimate. It leaves at most $(e_{17}-1)_+$ distinct removed 17 rows. All other removal counts stay bounded by $e_q$. Its own final rolling measure gives uncovered mass at least $\Delta_4=1-U_4$, with

$$U_4=1079660531831097690477936207/1322615000000000000000000000.$$

The removed rows must cover the uncovered set of each family under its respective measure. This gives two necessary inequalities on the same tuple of integer counts.

## Conditional probabilities on each digit

In prime order $13,17,19,23$, the cap on the conditional probability of an individual removed row is $(3/26,4/55,9/95,11/161)$ for the first family and $(3/26,4/51,9/95,11/161)$ for the second. At 19 and 23 these use $\delta=2/7$ and $2/9$. Each cap applies at every history before its prime. Subsequent normalized kernels preserve the probability of earlier events. This follows from the local density bound and the history rectangle identity. [Distortion kernel](../../outputs/PhysicalDistortion.lean) · [History rectangles](../../outputs/CRTAdaptiveLaw.lean)

If $n_q$ removed rows have conditional cap $u_q$ each, the conditional chance of avoiding them is at least $1-n_qu_q$ on *every* earlier history. Induction over the primes gives a final union upper of $1-\prod_{q\in Q}(1-n_qu_q)$. Every factor used here is nonnegative. Consequently each clean digit supported only by $Q$ must meet this union bound at level $\Delta_3$ with the first caps and the original counts, and at level $\Delta_4$ with the second caps and the reduced 17 count.

For the three-prime case, $\Delta_3>1/5$. One 143 row and one 209 row have union at most $3/26+(1-3/26)9/95=246/1235=1/5-1/1235$. All other pairs apart from two 143 rows also have mass below $1/5$. Therefore every clean digit needs at least three source rows unless it takes two 143 rows. At most two digits can take such a pair. Serving five digits would require at least thirteen rows, exceeding the twelve available.

For four primes the checker enumerates the $5^4$ possible count vectors and keeps those satisfying both inequalities. It calculates the maximum number of qualifying digits by two independent finite recurrences, one subtracting qualifying patterns from the remaining inventory and one adding them from zero. The exact maximum is five. Retaining only the first family permits six in this numerical relaxation. The result concerns necessary placement conditions. Donor existence remains open.

## Any one additional modulus

An overflow modulus satisfies $m>1$ and $11\nmid m$, since an induced modulus divisible by 11 has only one original source. Suppose $m\notin\{13,17,19\}$. Every residue at $m$ has final mass at most $1/12$ on either pruned law. A factor 17 gives the bound $4/51$, and a factor 23 gives $11/161$. For a prime factor $p\ge29$, the archived $\delta_p\le1/2$ gives

$$\frac{2(p-1)}{p(p-5)}=\frac{2}{p}\left(1+\frac4{p-5}\right)\le\frac7{87}<\frac1{12}.$$

The remaining $m$ have a divisor $13^2$, $19^2$ or $13\cdot19$. The depth-two or sequential rectangle caps for these are at most $(3/26)/13$, $(9/95)/19$ and $(3/26)(9/95)$ respectively. Each is below $1/12$.

Assume six clean digits can be served. Adding the fourth source gives at most sixteen rows. A two-row digit still requires two 143 rows, since $3/26+1/12<1/5$. Six digits therefore require exactly two such pairs and four triples. They exhaust all sixteen rows. The pairs consume all four 143 rows. In a remaining triple with two or more lifted 17 rows, retain one in the second pruned family. The two removed rows have mass at most $4/51+9/95<\Delta_4$. Each triple thus contains at most one lifted 17 row. All four available lifted 17 rows must be used, so each triple contains exactly one. Retain it. The other two removed rows must both come from 209, because $9/95+1/12<\Delta_4$. Four triples would use eight 209 rows, exceeding their cap of four. The uniform checker tests the same inequalities using an additive allowance for the extra modulus, which permits arbitrary overlap with the three named primes. [Uniform checker](astra-pullback-uniform.py) · [Uniform receipt](astra-pullback-uniform.json)

## Native receipt

`python -B -I -X utf8 work/private-colab-quad/astra-pullback.py` exited `0`. The script SHA-256 is `00c1efe72f46f6ee1fa88ee7f41ed412d2f4c93ec1a770d4e3b809b269bb63f2`. The output SHA-256 is `88ba2292e3135292a6fad41e29e8fb87b1b4f45dd513ebe4169bf124b91d7933`. The receipt includes exact fractions, input hashes and extremal allocations for the numerical relaxations. [Checker](astra-pullback.py) · [Exact receipt](astra-pullback.json)
