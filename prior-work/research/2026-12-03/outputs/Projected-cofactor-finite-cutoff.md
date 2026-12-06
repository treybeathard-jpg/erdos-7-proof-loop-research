# Repeated labels forced in low-height seven-free projections

# A finite cutoff for repeated projected cofactors

If a finite odd cover with every modulus greater than one contains each modulus at most twice, and $7\nmid Q$ with $v_3(Q)\le3$, some numerical modulus has two distinct phases, has largest prime at most 9,772,811, and has quinary exponent at most eight and each exterior exponent at most six.

Merge identical copies. Let $N=1,200,000$, $J=\pi(N)=92,938$, and $J_*=7J=650,566$. A direct sieve gives $B=p_{J_*}=9,772,811$. Suppose there is no duplicate within the stated prime and exponent bounds. For each repeated label with greatest prime at most $B$, mark one of its rows and omit that marked row from the distortion procedure. This leaves distinct-label inventories through $p_{J_*}$, and every marked row exceeds at least one exponent bound. The head, the 45-avoidance and 15-placement computations, and every early stage retain the same bounds as in the fully distinct comparison. The final conditional head bound for unmarked rows remains $17/154$. [Ternary-height proof](Seven-free-forces-81.md)

The marked rows are charged separately under the final distortion measure. In any of the three comparisons, write the positive-depth conditional cap at $q$ as $\gamma_q/q^e$. Take $\gamma_3=4$, $\gamma_5=20/11$, and $\gamma_q=2(q-1)/(q-2)$ for $11\le q\le B$. Iterating these caps gives a product upper for a marked row's probability. There is at most one marked row for each numerical label. Sum product weights over all exponent vectors supported below the cutoff. The complete geometric product is bounded by

$$
W=\frac{48}{11}\prod_{11\le q\le B\ \mathrm{prime}}\frac{q}{q-2}<194.003.
$$

Union-bound over the coordinate that exceeds its allowed exponent. The tail at 5 costs $5/(11\cdot5^8)$. At exterior primes the tails sum to at most $(22/9)(11^{-7}+11^{-6}/6)$ by replacing primes by all integers at least 11 and using the decreasing integral for $x^{-7}$. This gives total marked mass less than $0.000295$ after multiplication by $W$.

For $p>p_{J_*}$ at most two pure rows per depth are removed. The pure survivor fraction is at least $(p-3)/(p-1)$ and the distorted depth-$e$ cylinder cap is bounded by $2(p-1)p^{-e}/(p-3)$, using threshold $1/2$. Allowing two rows for each preceding nonempty exponent word and current exponent upper bounds the load by $2(P-1)/(p-3)$ for the product $P$ of the preceding comparison factors. The cubic hinge gives stage charge at most $(256/27)\mathbb E P^3/(p-3)^3$. The moment factor still grows by at most $1+15/(p-1)$, since the increase times $p-1$ is at most $14p^2/[(p-3)(p-1)]\le15$ for $p>N$. Expressing the stage bound over $(p-1)^3$ costs at most nine times the original cubic constant, since $8((N-1)/(N-3))^3\le9$.

The lower joint credits at the early primes are unchanged. Their finite continuation and common positive kernels run entirely below $p_{J_*}$, with the same caps and distinct catalogues. Every later scalar stage is increasing in its input word count, even with multiplicity two, so its omitted contribution to the joint future difference $V(nd)-V(n)$ is nonnegative for $d\ge1$. Actual absent primes may be padded with zero-row stages. The monotone comparison enlarges their zero labelled weights to the appropriate catalogue capacities only after bounding the coordinate indicators.

Put $b=J-1$ and $b_*=J_*-1$. The prime lower bound used in Lemma 2.10 and a decreasing integral give

$$
R_{J_*+1}\le R_{J+1}\left(\frac{\log b_*}{\log b}\right)^{15}
<R_{J+1}(13/11)^{15}.
$$

Here $R_j$ is the third moment before prime $p_j$. We have $\log b>11$ by the prime count and $e<11/4$, and $\log(b_*/b)<2$ because $b_*/b<64/9<e^2$. With $b_*>7b$, use the same lower log bound 11 in both applications of the prime-index tail bound. If $T$ is the original cubic tail bound beyond $N$, the duplicated tail beyond $p_{J_*}$ costs at most

$$
T\,\frac9{49}\left(\frac{13}{11}\right)^{15}.
$$

It is safe to add this to the whole original upper, which already pays for all the undoubled stages through $p_{J_*}$. With the three original schedules and their own starter distributions, after adding the marked rows, the exact inequalities give upper totals below 0.987918 for the 45-avoidance case, 0.968993 for 15 in the wrong branch, and 0.999763 after those phases are fixed. Replay these tail additions with check_projection_tail.py. This uses the long-cutoff fully distinct bound and its exact third-moment tail. [Dai, Li, Li and Yi, Lemma 2.10 and Section 3](https://arxiv.org/html/2611.15110v1)

Run `python -B -I -X utf8 check_projection_tail.py` from the output directory. The checker uses the adjacent `check_seven_free_small_exponents.py` and `seven-free-unbounded-five-inputs.json`. The preceding finite bounds replay as `--arbitrary-five-avoid-45`, `--arbitrary-five-phase-case 15-short`, and `--exclude-ternary-height-three --cutoff 1200000` on the adjacent checker. [Tail replay](check_projection_tail.py) · [Preceding finite comparisons](Seven-free-small-exponents.md)

**Projection consequences.** If an odd distinct cover has $7\nmid Q$ and $v_3(Q)\le4$, restrict to each residue $s$ modulo 3 outside any pure modulus-3 class by setting $x=3t+s$. The projected cover is seven-free and has ternary height at most three. A repeated reduced label must come from original $d$ and $3d$, with $3\nmid d$, because reduction is injective on original labels divisible by 9. The two reduced residues are distinct precisely when the two original residues disagree modulo $d$. Every such fibre therefore needs this type of pair under the same prime and exponent cutoffs. The cofactors required by two different first digits cannot be the same because $3d$ has just one phase modulo 3.

If instead $v_7(Q)=1$ and $v_3(Q)\le3$, restrict to each residue modulo 7 outside any pure modulus-7 class. Every projected cover is seven-free with ternary height at most three. The repeated reduced label must come from $d$ and $7d$, with $7\nmid d$, again with different residues modulo $d$. Each live mod-7 fibre needs such a cofactor under the same prime and exponent cutoffs, and its cofactor is distinct from those required by the other fibres.

## Exact local maximization for a pair of projected fibres

Fix a stage $p$ and a state of the comparison. Let $A_r$ be the load from common original 3-free labels in live branch $r$, for $r=1,2$. Let $w_{\ell r}$ be the optional contribution of one original label with a 3-factor if assigned to branch $r$, with zero encoding ineligibility. Each such label can be assigned to only one branch. Absorb the averaging weights and the distortion multiplier into those contributions and write $a_r$ for the correspondingly scaled value of $A_r-\delta_r$. Then the exact maximum of the two weighted hinges under only the allocation constraints is

$$
\max_{S\subseteq\{1,2\}}\left[
  \sum_{r\in S}a_r+
  \sum_\ell \max\bigl(0,\max_{r\in S}w_{\ell r}\bigr)
\right].
$$

The positive parts are a maximum over the set of active hinges. When that set is fixed, the best placement of each label is independent. In the symmetric case with a common initial load, equal hinge parameters and nested eligibility, all shared labels can be assigned to the branch that also receives the exclusively eligible labels. Increasing differences make this at least as good as placing shared mass in the smaller branch. Thus this local comparison realizes the concentrated endpoint, even with several ternary depths. The earlier application with no residual ternary depths is DLLY's two-branch average. [Dai, Li, Li and Yi, Section 4.1](https://arxiv.org/html/2611.15110v1#S4.SS1)

Requiring a repeated projected label of bounded greatest prime in both branches does not by itself give a uniform positive slack in that endpoint. For example, take the common original row with label $5p$ and additional rows with labels $3^{e+1}5p$, $e=0,\ldots,h$, in one first-digit branch. On a selected matching earlier ternary prefix and mod-5 residue their distinct p-phases attain the union-sum load, if $p>h+2$. Make the pair at $5p,3\cdot5p$ use different reduced p-phases. To provide a repeated label in the opposite branch, add $5p^M$ and $3\cdot5p^M$ with different reduced residues and the latter's first digit in that branch. The extra label has greatest prime $p$ fixed while its per-fibre marginal is at most a fixed multiple of $p^{-M}$. Therefore the required opposite-branch contribution can be arbitrarily small under a greatest-prime cutoff. These are local inventory controls. They do not describe a complete cover or rule out a comparison using a size bound or actual simultaneous phases.
