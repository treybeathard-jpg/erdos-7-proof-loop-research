# Seven-free distinct odd covers require 81 in the period

Let a finite covering system have distinct odd moduli greater than one and least common multiple $Q$. Then

$$
7\mid Q\quad\text{or}\quad81\mid Q.
$$

The argument excludes $7\nmid Q$ and $v_3(Q)\le3$ at every quinary height, with no bound on exterior exponents or the number of exterior primes. The final contradiction uses the actual ternary locations of the rows at moduli 15 and 45, a quinary reference that can vary with the ternary point, and an exact same-schedule exterior comparison.

## The ternary locations of 15 and 45

Suppose $7\nmid Q$ and $v_3(Q)\le3$. Pad the ternary head to modulus 27. There is an eight-leaf ternary reference that keeps two first digits, two children at the second digit of each retained first digit, and two leaves in each retained depth-two prefix. The support can avoid the pure ternary rows at moduli 3, 9, and 27.

This support can also avoid the ternary projection of modulus 45 unless the classes at 3, 9 and 45 all exist and 9 and 45 specify different depth-two prefixes in the same first-digit branch surviving 3. If 3 is absent, omit the first digit of 45 and retain the other two. With 3 present, a 45 phase in its excluded root is already avoided. If the two depth-two rows are in different live roots, omit one child in each. If the depth-two phases agree, a single omission avoids both. An absent 9 or 45 imposes no extra constraint. The pure 27 class can always be omitted at leaf level.

On the eight leaves the ternary caps are $(1/2,1/4,1/8)$. At 5, condition uniform measure on the complement of all pure powers of 5. Its density relative to uniform is at most $4/3$, since the omitted fraction is at most $\sum_{j\ge1}5^{-j}=1/4$. If 45 is avoided, the mixed head loss is at most $(7/8)(1/3)-(1/4)(4/15)=9/40$. The standalone replay gives the strict upper bound $244768439466515961708273931/250000000000000000000000000<0.980$. Thus the exceptional arrangement for 9 and 45 must hold.

Call the live root containing 9 and 45 the short root. It has at most six pure-surviving ternary leaves. At least 14 ternary leaves survive overall, since the three pure rows remove at most $9+3+1$. Uniform measure on these leaves has caps $(9/14,3/14,1/14)$. If 15 is absent, ineffective, or in the short root, replacing its nominal ternary factor $9/14$ by $6/14$ makes the head loss at most $13/42-2/35$. The standalone replay gives $252047643950712092311065991/262500000000000000000000000<0.961$. Consequently 15 exists in the other live root and its ternary support is disjoint from that of 45. These two numerical exclusions use the same directed arithmetic method described below. The earlier replays with their original schedule are documented in [A small-exponent exclusion for seven-free odd covers](Seven-free-small-exponents.md).

## The conditional quinary reference

Keep uniform probability on the pure-surviving ternary leaves. For each such leaf, choose a quinary law supported on the complement of the pure 5-power classes, with density at most $L=20/11$ relative to the uniform quinary coordinate. It may depend on the ternary leaf. There is enough mass for a probability law because the pure-surviving fraction is at least $3/4$.

At the chosen ternary point, first fill this law outside all active rows with quinary depth one. These rows are 15, 45 and 135. If their active quinary phases occupy $k$ different roots modulo 5, the available pure-surviving fraction outside the roots is at least $3/4-k/5$. The probability of the heavy head union can therefore be made at most $[1-L(3/4-k/5)]_+$. For $k=0$ or $1$ this is zero. For $k=2$ it is $4/11$. At most one ternary leaf can have $k=2$, since 15 and 45 are in disjoint ternary roots and 135 is active on at most one ternary leaf.

For higher quinary depths the conditional probability of any specified depth-$e$ prefix is at most $u_{5,e}=L5^{-e}$. This holds for every ternary leaf, so the total charge of the remaining head rows is at most

$$
\left(\frac9{14}+\frac3{14}+\frac1{14}\right)L\sum_{e\ge2}5^{-e}=\frac{13}{154}.
$$

Adding the possible two-root loss gives the head upper bound $17/154$. The conditional reference also furnishes the quinary caps for the exterior comparison. Unrestricted quinary height is accounted for by all positive depths in these caps.

## Exterior comparison and arithmetic

For every exterior prime $p\ge11$, first use its pure-survivor reference. A depth-$e$ cylinder then has conditional probability at most $(p-1)p^{-e}/(p-2)$. Apply the hit-set distortion kernel with threshold $\delta_p$ and density multiplier $c_p=(1-\delta_p)^{-1}$. This preserves the preceding marginals. Its stage charge is $c_p\mathbb E(\alpha_p-\delta_p)_+$, where $\alpha_p$ is the hit fraction in the current reference fibre. Later kernels preserve the conditional cap statements on the earlier coordinates. [Dai, Li, Li and Yi, Lemmas 2.1, 2.4 and 2.5 and Theorem 2.6](https://arxiv.org/html/2611.15110v1)

Let comparison factors $D_r$ have depth tails equal to the ternary caps at 3, $L5^{-e}$ at 5, and $c_r(r-1)r^{-e}/(r-2)$ at the exterior primes. Nested indicators with these tails can replace the coordinate indicators in reverse order in the increasing convex comparison, including when the quinary law depends on the preceding ternary point. For $P_p=D_3D_5\prod_{11\le r<p}D_r$, the exterior comparison charge at stage $p$ is

$$
\frac{c_p}{p-2}\,\mathbb E\big(P_p-1-(p-2)\delta_p\big)_+.
$$

There is at most one row per preceding exponent word and current exponent. Pure rows are removed, so the empty word contributes zero. Adding exterior primes only increases the independent scalar comparison.

The finite calculation through 600,000 tracks the mean and third moment of the full product. For $r=1/5$ the initial quinary mean is $1+Lr/(1-r)$, and the third moment is $1+L(7r-2r^2+r^3)/(1-r)^3$. These are the full geometric sums. For the finite put, the calculation couples the product to a lower product that resets to one whenever a comparison factor exceeds eight, including at the initial quinary factor. It uses $\mathbb E(X-a)_+=\mathbb E X-a+\mathbb E(a-X)_+$; replacing $X$ by a lower product in the last term only increases the bound. Arithmetic rounds these nonnegative contributions upward.

Above 600,000 set $\delta_p=1/2$. The cubic hinge coefficient is $32/27$, and the third-moment growth is at most $1+15/(p-1)$. The number of primes through the cutoff is 49,098. The indexed tail bound uses the certified logarithm lower bound 10 and the correction for $(p-2)^{-3}$ in place of $(p-1)^{-3}$. [Dai, Li, Li and Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

The same-schedule joint correction accounts for dependence between each distortion multiplier and its hit fraction. For a prefix comparison count $n$, the fibre proportion is at most $a=(n-1)/(p-2)$. The smaller density cap $\kappa_p(a)=1/(1-\min(a,\delta_p))$ follows from the distortion kernel. Write $u_{p,e}=(p-1)p^{-e}/(p-2)$. If $V$ is the independent comparison for future stages, put

$$
B_p(n)=\sum_{d\ge2}(u_{p,d-1}-u_{p,d})[V(nd)-V(n)].
$$

The Section 3 bound deducts at least $(c_p-\kappa_p(a))\min(B_p(n),1/c_p)$ at $n$. It accumulates the deductions with a common lower kernel having mass $1-c_pu_{p,1}$ at factor 1 and $\kappa_p(a)(u_{p,d-1}-u_{p,d})$ at factor $d\ge2$. The summation-by-parts proof of the comparison uses the decreasing depth tails and applies to these conditioned caps.

For the joint comparison, pad the ambient finite period by absent primes as zero-row stages. Adding an independent coordinate there leaves every actual hit set and its mass unchanged. In the reverse-coordinate proof, assign coefficient zero to each missing mixed label before applying the monotone column enlargement to the joint functional. Pure labels remain excluded throughout. Each enlarged comparison word has one nonnegative column per permitted numerical divisor and depth. The empty word stays deleted at each stage, so the state after a factor $d$ is $nd$ with the next live count $nd-1$. Apply the replacement with finite prime and exponent cutoffs, then pass to the limit using the convergent exterior majorant. The monotonicity used here is that of the joint comparison in its labelled columns, without a separate monotonicity claim for the final corrected numerical bound as the prime cutoff changes. The conditioned-cap derivation is also developed in [A small-exponent exclusion for seven-free odd covers](Seven-free-small-exponents.md). [Dai, Li, Li and Yi, Lemmas 3.2–3.3](https://arxiv.org/html/2611.15110v1#S3)

Using only the future comparison through 12,000 lowers $B_p(n)$ because every omitted stage makes a nonnegative contribution to $V(nd)-V(n)$. Writing the finite future as an affine term plus a put, its contribution to $B_p(n)$ is the affine slope times $n/(p-2)$, minus $u_{p,1}\mathrm{Put}(n)$, plus the sum of the nonnegative coefficients times $\mathrm{Put}(nd)$. The checker rounds the slope and the positive put terms down and rounds the subtracted put term up. Through prime 3,000 it propagates the common positive transition kernel downward, discarding products beyond its retained range. The quinary initial factors contributing in that range use their exact infinite-law masses.

| Term | Exact bound |
| --- | ---: |
| Head, upper | $17/154$ |
| Finite exterior sum, upper | $91245647479904000386956879/100000000000000000000000000$ |
| Infinite exterior tail, upper | $3974251199019075838671029/1000000000000000000000000000$ |
| Same-schedule joint saving, lower | $2750215382147629028771/100000000000000000000000000$ |
| Total, upper | $76947500057596874785380796063/77000000000000000000000000000$ |

The last number is about 0.999318183. An actual covering would have total charge at least one. This gives the contradiction.

## Replay

Keep `check_seven_free_unbounded_five.py` and `seven-free-unbounded-five-inputs.json` in the same directory. The script uses the Python standard library and has no network dependency.

```text
python -B -I -X utf8 check_seven_free_unbounded_five.py --head-prerequisites
python -B -I -X utf8 check_seven_free_unbounded_five.py
```

The JSON file freezes the early threshold overrides, the later prime-bin thresholds, and both cutoffs. Its SHA-256 is `fed788936b78cd3cf284194eb7e44bea29676690fcdf932ed10c1ca847a5295d`. The finite upper sum and the joint lower saving use that same schedule. The threshold search only selected inputs. The displayed replay verifies the selected inputs with rational arithmetic.

## Independent replay without resetting probabilities

The scalar replay tracks exact quinary starter masses through factor 20 and uses the true infinite first and third moments. In the put bound it charges the omitted probability at the maximum possible put contribution, without placing it at a smaller comparison state. It also charges discarded exterior factors in this way. The separate backward calculation encloses the finite future reward directly and drops the omitted quinary mass in the common lower kernel. Its local savings use only nonnegative lower bounds on reward increments. Both calculations read the same frozen settings.

| Term | Exact independent bound |
| --- | ---: |
| Exterior finite sum and tail, upper | $2288674956995452244177/2500000000000000000000$ |
| Joint saving, lower | $275021478299829406449/10000000000000000000000$ |
| Total with head $17/154$, upper | $768735232925512426909943/770000000000000000000000$ |

The independent upper bound is about $0.9983574454$. The difference from the first replay comes mainly from that replay's conservative restart of the missing quinary initial mass at product one.

Run both commands in the outputs directory:

~~~text
python -B -I -X utf8 check_seven_free_height_3_2_independent.py --unbounded-five --unbounded-inputs seven-free-unbounded-five-inputs.json
python -B -I -X utf8 check_seven_free_joint_discount.py --unbounded-inputs seven-free-unbounded-five-inputs.json
~~~

## Related public result

The December 3 entry at 14:49 UTC reports an exclusion when both 7 and 23 are absent, with unrestricted exponents. That report treats omission of a second prime. The present replay treats every seven-free period at ternary height at most three, allowing 23 throughout the comparison. [Left to Solve live brief](https://lefttosolve.com/p/Erdos7.erdos_7/agent.txt)

At 15:53 UTC the same day, @final-boss-from-wish independently reported the identical period condition $7\mid Q$ or $81\mid Q$ for finite covers by distinct odd moduli greater than one. The post reports an exact upper bound displayed as `0.9974446420` from a stopped-union comparison over 220 phase layouts of 45, 75 and 135, with unrestricted exponents away from 3 and unrestricted prime count. It names `check_ternary_phases.py`, `check_stopped_ternary.py`, `ternary-stopped-weights.json` and `stopped-ternary-proof.md`. This is public corroboration from the board report. Our replay instructions above cover our separate certificate. [Left to Solve board note #1107589](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1107588)

Gökalp’s Theorem 4(c) already establishes the weaker alternative $7\mid Q$ or $81\mid Q$ or $125\mid Q$. Section 5 of that preprint leaves the seven-free case with $v_3(Q)\le3$ and $v_5(Q)\le3$ open under its comparison. The separate small-exponent replay gives an independent check of the earlier alternative. [Gökalp, Theorem 4 and Section 5](https://doi.org/10.5281/zenodo.24587641)

Combining the result here with Gökalp’s Theorem 4(a) and Dai, Li, Li and Yi’s Theorem 1.1 gives $315\mid Q$ or $2025\mid Q$. If $7\mid Q$, the known condition $45\mid Q$ gives $315\mid Q$. If $7\nmid Q$, Gökalp’s result gives $25\mid Q$ and the present result gives $81\mid Q$, yielding $2025\mid Q$. [Gökalp, Theorem 4(a)](https://doi.org/10.5281/zenodo.24587641) · [Dai, Li, Li and Yi, Theorem 1.1](https://arxiv.org/html/2611.15110v1#Thmtheorem1)
