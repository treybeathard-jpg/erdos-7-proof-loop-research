# A small-exponent exclusion for seven-free odd covers

**Theorem.** Let $Q$ be the least common multiple of a finite covering system with distinct odd numerical moduli greater than one. If $7\nmid Q$, then $81\mid Q$ or $625\mid Q$. The proof uses exact arithmetic and the distortion method. It allows arbitrary exponents at the other primes and arbitrary finite prime support.

The first part independently replays the weaker disjunction with $125$ in place of $625$, already stated by Asim Gökalp in Theorem 4(c). The phase restrictions and the final conditional reference then rule out quinary height three. [Gökalp, Theorem 4 and Section 5](https://doi.org/10.5281/zenodo.24587641)

The accompanying [seven-free ternary-height theorem](Seven-free-forces-81.md) removes the quinary bound altogether and proves $7\mid Q$ or $81\mid Q$. Its phase prerequisites and an alternate numerical replay are given below.

Gökalp's Theorem 4(a) and the ternary-height theorem give the corollary $315\mid Q$ or $2025\mid Q$. If $7\mid Q$, the DLLY divisibility $45\mid Q$ gives $315\mid Q$. Otherwise Gökalp gives $25\mid Q$ and the ternary-height theorem gives $81\mid Q$. Gökalp's theorem uses the same published DLLY distortion framework, and its numerical certificate is not used in the proof of the ternary-height theorem. [Gökalp, Theorem 4](https://doi.org/10.5281/zenodo.24587641) · [Dai, Li, Li and Yi, Theorem 1.1](https://arxiv.org/html/2611.15110v1#S1)

## Conditional laws and the loss inequality

Suppose $7\nmid Q$, $v_3(Q)\le 3$, and $v_5(Q)\le 2$. Enlarge the working period to a multiple with head $27\cdot25$. This repeats the covered pattern and permits both axes even if the corresponding prime was absent. On each prime coordinate delete the residues hit by pure powers of that prime and take uniform probability on its survivor set. Pure rows can then be dropped. Distinctness leaves at most one pure row at each depth. The respective surviving Haar fractions at 3, at 5, and at $p\ge 11$ are at least $14/27$, $19/25$, and $1-1/(p-1)=(p-2)/(p-1)$. Thus any specified cylinder at positive depth $e$ has reference probability at most

$$
u_{3,e}=\frac{3^{3-e}}{14}\quad(e=1,2,3),\qquad
u_{5,e}=\frac{5^{2-e}}{19}\quad(e=1,2),\qquad
u_{p,e}=\frac{p-1}{p-2}p^{-e}\quad(p\ge11).
$$

Set each head cap to zero beyond its padded height. Use the product of the two head references, with distortion parameter zero at the head. At each subsequent prime $p$, extend by its pure-survivor reference. In the fibre over the preceding coordinates, let $\alpha_p$ be the reference probability hit by rows whose largest prime is $p$. With $c_p=(1-\delta_p)^{-1}$, the distortion kernel preserves earlier marginals, has conditional density at most $c_p$ relative to the reference, and assigns mass $c_p(\alpha_p-\delta_p)_+$ to that hit set. For $0<\alpha_p<1$ give the hit set mass $\lambda=c_p(\alpha_p-\delta_p)_+$ and its complement mass $1-\lambda$, using the reference proportions within each. This gives both density bounds directly. Zero and full hit sets use the reference itself. Consequently an actual cover must have the sum of the measured head loss and all later losses at least one. [Dai, Li, Li and Yi, Lemmas 2.1 and 2.4](https://arxiv.org/html/2611.15110v1#S2.SS1)

For the head the mixed row $3^i5^j$ has probability at most $u_{3,i}u_{5,j}$. There is at most one such row for $1\le i\le3,1\le j\le2$. Thus head loss is at most $(13/14)(6/19)=39/133$.

Define independent positive-integer factors $D_r$ by $\mathbb P(D_r\ge e+1)=u_{r,e}$ at $r=3,5$ and $\mathbb P(D_r\ge e+1)=c_ru_{r,e}$ at exterior primes $r\ge11$. Each sequence decreases, starts below one, and tends to zero. These tails bound the actual conditional probabilities by the density inequality. Under the final law, the bound also holds when conditioning on the earlier coordinates alone because later kernels preserve their joint marginals.

For a fixed stage, replace the preceding coordinates in reverse order. Conditional on actual earlier coordinates and independent comparison factors for later coordinates, the contribution is an increasing convex function of a sum of nonnegative weights times indicators on the current coordinate. Lemma 2.5 bounds it by the nested indicators with the indicated marginal upper probabilities. The factor $D_r$ generates precisely those indicators. Repeating proves the required version of Theorem 2.6 with these cap sequences, including the zero tails at the head. [Dai, Li, Li and Yi, Lemma 2.5 and Theorem 2.6](https://arxiv.org/html/2611.15110v1#S2.SS2)

With $P_p=D_3D_5\prod_{11\le r<p}D_r$, the resulting load upper bound is $(P_p-1)/(p-2)$. Indeed the product counts all preceding exponent words that fit the independent factors, with one occurrence per numerical divisor. The empty word has no row because pure powers were removed. Each nonempty word has total capacity at most $\sum_{e\ge1}u_{p,e}=1/(p-2)$ at $p$. Include *all* exterior primes in the comparison, even when absent from $Q$. Each added term is nonnegative and its independent factor is at least one, increasing all future hinge expectations. Thus the required total is bounded above by

$$
\frac{39}{133}+\sum_{p\ge11}\frac{c_p}{p-2}\mathbb E(P_p-1-(p-2)\delta_p)_+.
$$

## Exact replay and the infinite tail

The checker fixes all thresholds. For the primes from 11 through 97 the numerator of $\delta_p$ over $p-2$ is listed in order below. The rest are $31/100$ through 3,000, $89/200$ through 60,000, and $1/2$ thereafter.

```text
1, 2, 3, 3, 5, 7, 7, 7, 11, 11, 11, 15, 15, 15, 15, 15, 17, 23, 23, 23, 23
```

At 3 and 5 the factor laws are $(5,6,2,1)/14$ on 1 through 4 and $(14,4,1)/19$ on 1 through 3. At $p\ge11$, $\mathbb E D_p=1+c_p/(p-2)$ and

$$
\mathbb E D_p^3=1+c_p\frac{p-1}{p-2}\frac{7/p-2/p^2+1/p^3}{(1-1/p)^3}.
$$

These follow by summing the stated tails. The checker retains both moments of the full product and the distribution of a coupled product $Y\le P_p$. It starts $Y=D_3D_5$. When the next factor is at most eight it multiplies $Y$ by that factor. Otherwise it resets $Y=1$, including when the previous value lay outside the retained range. When $a=1+(p-2)\delta_p$, evaluate the hinge using 
$\mathbb E(P_p-a)_+=\mathbb E P_p-a+\mathbb E(a-P_p)_+\le\mathbb E P_p-a+\mathbb E(a-Y)_+$.
Only integer values below the largest finite $a$ are needed, since multiplication cannot bring larger states back into range. The exact reset probability contributes to state one. Approximations are upward at scale $10^{27}$. Each update uses nonnegative exact coefficients before ceiling, and the sole subtracted term $a$ is exact. [Dai, Li, Li and Yi, equations (14)–(16) and Lemma 2.8](https://arxiv.org/html/2611.15110v1#S2.SS3)

For $p>600000=N$, take $c_p=2$. The cubic hinge bound gives a stage charge at most $(64/27)\mathbb E(P_p^3)/(p-2)^3$. The third moment grows by a factor at most $1+15/(p-1)$, since
$$
(p-1)(\mathbb E D_p^3-1)\le\frac{14p^2}{(p-2)(p-1)}\le 15.
$$
The tail is indexed by the full sequence of ordinary primes. All missing or uncharged primes lie below the cutoff or were already added to the comparison. The sieve gives $J=\pi(N)=49{,}098$. Put $b=J-1$ and $C=(64/27)(N/(N-1))^3$. Take $\ell=10$, since $11^\ell<b4^\ell$ and $e<11/4$ imply $\log b>\ell$. The factor $N/(N-1)$ accounts for replacing $(p-2)^{-1}$ by $(p-1)^{-1}$. Lemma 2.10 bounds the tail by $C R_{J+1}/[b^2\ell^2(2\ell-15+3)]$, with $R_{J+1}$ the upper bound on the product's third moment after the finite stages. [Dai, Li, Li and Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

The exact upper bound obtained is
$$
\frac{66084899988347783639510390513}{66500000000000000000000000000}
<\frac{497}{500}<1.
$$
It includes the finite exterior contribution (about 0.6980425242), the infinite tail (about 0.002482287655), and the head. This contradicts coverage.

Run `python -B -I -X utf8 check_seven_free_small_exponents.py` alongside this note. The checker uses the Python standard library and performs no network access.

A second directed-integer replay uses the same prime schedule and a different truncation. It drops paths at factors greater than eight, bounds the omitted probability by the sum of the omitted-factor probabilities, and charges that bound times the put threshold. It also uses the smaller valid cubic-tail coefficient $32/27$. It gives the independent upper bound $660023693404941007352449/665000000000000000000000<497/500$. Run `python -B -I -X utf8 check_seven_free_height_3_2_independent.py` for that replay.

## The quinary height-three case

Suppose $7\nmid Q$, $v_3(Q)\le3$, and $v_5(Q)\le3$. Pad the head to $27\cdot125$ and let $B$ be the number of quinary residues modulo 125 that survive all pure quinary rows. When there is no modulus-25 class surviving the modulus-5 class, the pure modulus-5 and modulus-125 rows remove at most 26 quinary residues, so $B\ge99$. Even if no modulus-5 row is present, the same lower bound holds in the absence of a modulus-25 row.

The calculation above applies with quinary caps $(25,5,1)/B$. The head charge is at most $403/(14B)$ because $(9+3+1)(25+5+1)=403$. With $B\ge99$, the same schedule and the $32/27$ cubic-tail coefficient give

$$
\frac{692662865037626473843108041161}{693000000000000000000000000000}<1.
$$

Thus this branch requires a modulus-25 class. The absence of a modulus-5 class leaves at least 119 quinary survivors, since the modulus-25 and modulus-125 rows remove at most six residues. The $B\ge99$ calculation therefore forces a modulus-5 class as well, and the modulus-25 class survives it.

Let $C$ be the number of cells in the $27$ by $125$ grid hit by the union of the mixed head rows, after the pure heads have been removed. Each mixed modulus is $3^i5^j$ with $1\le i,j\le3$. The head charge is at most $C/(14B)$, since at least 14 ternary cells survive and exterior distortion preserves the head marginal. The exterior replay therefore requires $C\ge351$ when $B=94$ and $C\ge362$ when $B=95$. If the 15-class shares its modulus-5 residue with the surviving 25-class, the 15-class hits at most $9\cdot20$ cells in place of its separate bound $9\cdot25$. Consequently $C\le403-45=358$, which excludes $B=95$ in that alignment. The alignment must therefore have $B=94$ and an effective 125-class. If that 125-class shares the same modulus-5 residue as the 25-class, the pure cuts in that column are disjoint and remove six quinary leaves, giving $C\le403-54=349$. This contradicts $C\ge351$. The 125-class must lie in a different modulus-5 residue from the shared phase of the 15- and 25-classes.

For these bounds, run the first checker with `--height5-three --floor5 99`, `--height5-three --floor5 94`, or `--height5-three --floor5 95`. The second checker independently reaches the same strict exclusion and occupancy thresholds with `--five-survivors 99`, `--five-survivors 94`, or `--five-survivors 95`.

In the same 15–25 alignment, $C\ge351$ allows at most 52 lost cells relative to the independent head maximum of 403. The 15-class already accounts for at least 45 lost cells. Each of the moduli 45, 75, 135, 225, and 375 has a separate upper count above seven, respectively 75, 45, 25, 15, and 9 cells. Every one of these classes must therefore meet the pure survivors. In particular, the 45-class must use a different modulus-5 residue from the shared 15–25 phase. Otherwise the pure 25-class takes away an additional five quinary leaves from its capacity, decreasing its upper count from 75 to 60 and contradicting $C\ge351$.

The raw maximum of 403 is attained in the other phase geometry. Normalize the pure ternary classes to residues 0, 1, and 4 at depths one, two, and three. Every mixed ternary prefix can use the phase of residue 2, giving widths 9, 3, and 1. At the quinary depths one, two, and three, give the class $3^i5^j$ with $0\le i\le3$ the phase $i$, $4+5i$, or $24+25i$, respectively. These twelve quinary cylinders are pairwise disjoint. The three with $i=0$ are the pure quinary rows, so $B=94$ and every mixed rectangle attains its separate upper count. The weighted comparison below excludes extension of this specific placement to a cover.

## A phase restriction from an eight-leaf reference

Assume $7\nmid Q$, $v_3(Q)\le3$, and $v_5(Q)\le3$. Then the classes modulo 3, 9 and 45 all occur. The residues of 9 and 45 agree modulo 3 and differ modulo 9, and their common residue modulo 3 is outside the class modulo 3. The 45-class must also meet the pure-quinary survivors.

To prove this, consider the three mod-3 branches in the padded period. Avoid the pure modulus-3 branch if present. In each of two chosen branches, seek two distinct mod-9 children that avoid the modulus-9 row and the ternary projection of the modulus-45 row. An absent row imposes no exclusion, and a modulus-45 row that misses the pure-quinary survivors already has zero mass. A branch can fail to provide two choices only when both effective exclusions occur and their mod-9 residues are distinct children of that branch. If the modulus-3 row is absent, discard that branch if there is one. If it is present, discard its branch. The only obstruction to choosing children in the two remaining branches is therefore the phase configuration claimed above.

Whenever the choice exists, take two leaves modulo 27 in each selected child. This can avoid any pure modulus-27 row because at most one of the three leaves in any child is removed. Give the eight leaves equal probability, and keep the uniform reference on the pure quinary survivors. The three ternary cylinder caps are $1/2,1/4,1/8$, and the modulus-45 row has zero mass. The mixed head contributes at most

$$
\frac{\tfrac{31}{2}+\tfrac64+\tfrac{31}{8}}{94}.
$$

Here the numerators use the three quinary widths 25, 5 and 1, and omit width 25 at ternary depth two for the avoided row. The exterior upper bound for these ternary caps is $0.7737008450403$ rounded up, giving a total below $0.996$. This contradicts coverage and proves the phase restriction.

For the explicit 403-cell placement, take the eight leaves $5,7,8,13,14,17,22,25$. They all avoid the common mixed depth-two prefix, so every mixed row of ternary depth at least two has zero mass. The exact head charge is $31/188$ and the total is below $0.939$. Run `python -B -I -X utf8 check_seven_free_small_exponents.py --eight-leaf-reference` for both replays.

## Where the ternary phase of 135 must lie

Keep $7\nmid Q$ and both head heights at most three. The modulus-27 row must remove a leaf in the branch shared by 9 and 45. Without an effective 27-class, at least 15 ternary leaves survive and the uniform caps $(9,3,1)/15$ give a total below $0.976$. If the 27-class punctures the opposite branch, the largest branch has eight of the 14 surviving leaves, and caps $(8,3,1)/14$ give a total below $0.980$.

With the 27-class in the branch of 9, the two live branches have nine and five leaves. The latter has one mod-9 child with three leaves and one child with two. The modulus-15 class must act in the nine-leaf branch. If it is missing or on the other side, its separate bound drops by at least $100/(14\cdot94)$, and the uniform scalar comparison gives a total below $0.964$.

For the remaining comparison take two leaves from each of the five live mod-9 children and weight the ten leaves equally. Its caps are $(3/5,1/5,1/10)$. Unless the ternary phase of 135 is in the two-leaf child, this reference can omit that phase. If 135 cannot be omitted and 45 uses the three-leaf child, their ternary supports are disjoint. If both use the two-leaf child and their quinary digits agree, their joint contribution on any selected ternary leaf still occupies at most a single quinary column. The modulus-15 row occupies the other ternary branch. In every one of these cases, the rows of quinary depth one have covered proportion at most $25/94$ on any ternary leaf, and act on at most $9/10$ of the ternary probability mass by the three cylinder caps.

Use $\delta_5=13/50$. The stage-5 kernel inflates quinary caps to $(50/37)(25,5,1)/94$. Let $A$ bound the depth-one quinary contribution on a ternary leaf and let $S$ be the sum of the bounds for depth-two and depth-three rows. Then $(A+S-\delta_5)_+\le(A-\delta_5)_++S$. Those smaller rows cost at most $(9/10)(6/94)$ before multiplying by $50/37$. The total with the exterior comparison is at most

$$
\frac{863489218350882679261583039061}{869500000000000000000000000000}<0.994.
$$

Consequently both the 45-class and the 135-class must use the two-leaf ternary child, and their residues modulo 5 must differ. In particular 135 must be present and its ternary phase shares mod 9 with 27 while differing mod 27. Use `--phase-case 27-ineffective`, `--phase-case 27-opposite`, `--phase-case 15-short`, and `--phase-case ten-leaf` on the first checker to reproduce the four bounds. An independent calculation also rules out absence of an effective modulus-135 phase in that ternary child, via the DLLY joint discount and the flags in `check_seven_free_height_3_2_independent.py` and `check_seven_free_joint_discount.py`.

## The final exclusion through quinary height three

Suppose $7\nmid Q$ and $v_3(Q),v_5(Q)\le3$. The eight-leaf restriction forces the 3-, 9- and 45-classes and their stated residues. The uniform comparison forces an effective 27-class. Thus exactly fourteen ternary leaves remain. The modulus-9 branch contains at most six. If 15 is absent, ineffective, or in that branch, its separate bound drops by at least $(9-6)25/(14\cdot94)$, which takes the original uniform scalar total below $0.984$. Thus 15 and 45 have disjoint ternary branches. The first uses at most nine leaves, the second at most three, and 135 at most one. The final bound uses only these facts.

Use uniform reference on the fourteen ternary leaves. For each ternary leaf $x$, choose a conditional quinary probability on the $B\ge94$ pure survivors modulo 125, with every leaf assigned mass at most $7/500$. First fill leaves outside the union of the mixed rows at $x$ to the cap until either all such leaves are filled or the required total mass one is reached. Then fill any remaining mass within the union. This is possible because $B(7/500)>1$. If the union has $M_x$ quinary leaves, its mass under this law is exactly $[1-(7/500)(B-M_x)]_+$. Conditional quinary cylinder caps are thus $(25,5,1)(7/500)$ at each ternary leaf. The reverse comparison uses only those conditional bounds when replacing the quinary coordinate, so its random factors $D_3,D_5$ may still be taken independent. Subsequent distortion preserves the joint head marginal.

The three heavy rows 15, 45 and 135 each reach at most 25 quinary leaves. If $k$ of them meet $x$, their joint capacity bound contributes at most $[1-(7/500)(94-25k)]_+$, with values $0$, $17/500$, and $48/125$ for $k=0,1,2$. The first two rows are on different ternary branches, so no triple occurs and at most one leaf has two heavy hits. The total heavy hit count is at most $9+3+1=13$. The three heavy rows therefore contribute at most $(11(17/500)+48/125)/14$. The other six mixed head rows contribute at most $(13/14)(5+1)(7/500)$ by the one-Lipschitz positive part and the sum of the ternary caps. Adding gives $37/280$.

### The joint exterior discount

In the suffix use the capped pure-survivor references described above. For $p\ge11$, put $u_{p,e}=(p-1)p^{-e}/(p-2)$ for positive depths and $c_p=1/(1-\delta_p)$. If the hit proportion on the current fibre is at most $a$, the conditional density is at most $\kappa_p(a)=1/(1-\min(a,\delta_p))$ relative to that reference. This follows from the two densities of the hit-set kernel. DLLY Lemma 3.2 applies with $u_{p,e}$ in place of $p^{-e}$ in the continuation coefficient $B$. Its proof uses positivity and the decreasing sequence in the summation by parts for $B$, and the two density branches with the same derivative bound in $a$. The envelope remains increasing and directionally convex in the current load and the future weight columns. DLLY Lemma 3.3 then uses common lower masses $1-c_p u_{p,1}$ at factor 1 and $\kappa_p(a)(u_{p,d-1}-u_{p,d})$ at each factor $d\ge2$. [Dai, Li, Li and Yi, Section 3](https://arxiv.org/html/2611.15110v1#S3)

To apply the envelope, use the finite catalogue of exponent words up to any chosen exterior exponent and prime cutoffs. Each original numerical label owns a column and its own conditional indicator. Missing labels start with weight zero. After the nested indicator comparison the monotonicity permits padding these zero coefficients up to the full catalogue capacities. Pure rows remain deleted. If $n$ earlier words fit the comparison factors, the current stage has $n-1$ nonempty words, giving $a=(n-1)/(p-2)$. After the prime realizes factor $d$, there are $nd$ words for the next stage. A word using this new prime can supply a future row even if the earlier part of the word was empty. Taking larger finite catalogues and monotone convergence gives the scalar total and the joint-discount envelope on the unrestricted catalogue.

For the exact discount calculation, apply the common positive kernels through prime 1259. Bound each local decrease below using the reference continuation through prime 6000. Every omitted future stage has a nonnegative reward difference when its incoming word count increases, so the truncated continuation gives a lower bound on the coefficient of the local decrease. The independent checker encloses the direct future reward and its affine tail using directed rounding. Large nonnegative contributions in the common lower kernel can be dropped. The scalar upper and the joint lower use the same frozen rational thresholds, given by the base schedule above with only the 32 substitutions in `seven-free-nonproduct-schedule.json`.

The scalar exterior contribution is at most $0.88100292318$ and the separate joint discount is at least $0.02586892242$ with the displayed directions rounded outward. The exact independent total including the head is

$$
\frac{34554690026278262862887}{35000000000000000000000}<0.988.
$$

An alternative directed calculation using reset paths for the scalar contribution and the put transform for the joint calculation gives $3455468676157955507885083981/3500000000000000000000000000<0.988$. Thus an odd distinct covering period must be divisible by at least one of $7,81,625$.

Run these from the directory containing the checkers and schedule.

```text
python -B -I -X utf8 check_seven_free_small_exponents.py --all-height-three
python -B -I -X utf8 check_seven_free_height_3_2_independent.py --nonproduct-worst --schedule-json seven-free-nonproduct-schedule.json
python -B -I -X utf8 check_seven_free_joint_discount.py --nonproduct-worst --schedule-json seven-free-nonproduct-schedule.json
```

The first command includes the put-transform replay from `check_seven_free_put_discount.py` and prints the full strict bound. For the independent combination, add $37/280$ to the exterior upper bound from the second command and subtract the lower bound from the third.

## The 45 phase restriction at arbitrary quinary height

The eight-leaf reference argument also forces actual 3, 9 and 45 with the stated phase alignment when $v_3(Q)\le3$ and $7\nmid Q$, with no restriction on $v_5(Q)$. The pure quinary classes leave at least $3/4$ of the quinary residues. Thus the caps can be taken as $u_{5,e}=4/(3\cdot5^e)$, with sum $1/3$. Avoiding 45 in the eight-leaf reference makes the head charge at most

$$
\frac12\frac13+\frac14\left(\frac13-\frac4{15}\right)+\frac18\frac13=\frac9{40}.
$$

With these quinary tails, the same tuned exterior schedule has scalar upper contribution $391801991264590953552846173/500000000000000000000000000$ and joint discount at least $570070162758185625917/25000000000000000000000$. The resulting total is below $0.986$. The upper comparison restarts large quinary factors at one only for the put term. The lower discount retains the exact masses through factor eight and omits larger factors. Run `python -B -I -X utf8 check_seven_free_small_exponents.py --arbitrary-five-avoid-45` to reproduce the comparison.

The 15-class must be effective and in the opposite ternary branch from 9 and 45, also at arbitrary quinary height. At least fourteen ternary leaves survive the pure ternary rows and the live root of 9 has at most six. Use the uniform ternary law with the three caps $(9,3,1)/14$. If 15 is absent, ineffective, or in the root of 9, its upper charge drops by at least $(9-6)(4/15)/14=2/35$ from the separate head upper $13/42$. With the same finite and joint exterior schedule as for the preceding 45 restriction, the exact total bound is

$$
\frac{20308976359004843110080950051}{21000000000000000000000000000}<0.968.
$$

Run `python -B -I -X utf8 check_seven_free_small_exponents.py --arbitrary-five-phase-case 15-short`. The same checker gives totals below $0.961$ and $0.966$ for absence of an effective 27-class and for its placement opposite 9, respectively, via flags `--arbitrary-five-phase-case 27-ineffective` and `--arbitrary-five-phase-case 27-opposite`. These use uniform caps $(9,3,1)/15$ and $(8,3,1)/14$, respectively. The main ternary-height theorem can instead adjoin a missing pure-27 row or move a redundant one to a surviving ternary residue.

### Alternate replay of the ternary-height theorem

Run `python -B -I -X utf8 check_seven_free_small_exponents.py --exclude-ternary-height-three` with `check_seven_free_put_discount.py` and `seven-free-unbounded-five-inputs.json` beside it. This uses the full quinary factor moments in the exterior upper, retaining exact masses through factor eight in the coupled put calculation. The joint lower retains exact starter masses through factor sixteen and drops the remaining quinary tail. The total, with the head bound $17/154$ and the same frozen exterior schedule for both estimates, is

$$
\frac{76947500057772714461466716063}{77000000000000000000000000000}
=0.9993181825684768\ldots<1.
$$

This last command verifies the final numerical comparison in the companion theorem. The phase-case flags verify its separate prerequisites.

The same command with `--cutoff 1200000` keeps all thresholds unchanged and extends the finite exterior sum. In its upper put calculation, factors exceeding eight are capped at eight instead of restarting the product at one. The full moments stay untruncated and the lower joint discount is identical. This gives the stronger certified upper total $76700306492633267994965385539/77000000000000000000000000000<0.997$.

The independent checker tests every pure-row and effective-45 presence and prefix configuration in the eight-leaf argument. With **--avoid-45** it gives the exact loss bound $117003608863014273587333/117500000000000000000000<1$. With **--tilt-403** it verifies the finite fixture and gives $110284858863014273587333/117500000000000000000000<0.939$.

## Relation to the existing work

The December 3 live brief reports $27\cdot25\cdot11\cdot13\cdot17\cdot19\mid Q$ when $7\nmid Q$, and finer conditional phase constraints at ternary height three. Its 14:24 UTC entry also reports a required row modulo $3d$ in the live mod-3 residue opposite the 15-class when $v_3(Q)\le3$, with $3\nmid d$ and the largest prime factor of $d$ between 11 and 1,200. The proof above uses the head sizes and needs neither the reported phase comparison nor the additional row condition. [Left to Solve live brief](https://lefttosolve.com/p/Erdos7.erdos_7/agent.txt)

The vault's f(11) entry is graded CLAIMED and gives $27\mid Q$ or $25\mid Q$ or $49\mid Q$ or $121\mid Q$. Q024 is graded LEAN and forces $27\mid Q$ or $p^2\mid Q$ for some $p\ge5$. The cutoff-43 certificate has smaller exponents at 3 and 5 and caps early exterior exponents through 43. The archived DLLY joint seven-free screen (MEASURED) treats unrestricted small-prime heights and records a total above one. A second worker reconstructed the proof and reproduced the strict bound with the alternative truncation above.
