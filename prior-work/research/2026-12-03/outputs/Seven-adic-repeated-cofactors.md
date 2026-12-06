# A repeated-cofactor restriction on the 7-adic fibres

Assume a finite distinct odd covering has period $Q$ with $v_3(Q)\le3$. The [seven-free exclusion](Seven-free-forces-81.md) rules out such a system when $7\nmid Q$. It also gives restrictions on how the moduli divisible by 7 must interact with the other moduli.

Write each modulus as $7^j d$ with $7\nmid d$. Fix a 7-adic fibre $y$ in the finite period. A row at modulus $7^j d$ is active if its 7-adic phase agrees with $y$ modulo $7^j$. Projection of every active row to its residue class modulo $d$ covers the entire complementary CRT coordinate. If no pure 7-power row is active, every projected modulus is greater than one. If all active rows at any one cofactor $d$ had the same residue modulo $d$, one could discard their projected repetitions. This would yield a distinct 7-free odd cover whose ternary height is at most three.

Consequently the pure 7-power cylinders and the following selected cylinders cover the whole 7-adic coordinate. Select the cylinder of $7^j d$ for $j\ge1$ and $d>1$ if some $7^i d$ with $i<j$ has a compatible 7-adic phase and differs in its residue modulo $d$. Each selected cylinder is counted once even if several lower levels qualify. The sum of $7^{-j}$ across all the pure and selected cylinders is at least one by the union bound.

When $v_7(Q)=1$, every digit missed by the pure-7 row therefore requires a cofactor $d>1$ carrying both $d$ and $7d$ at different residues modulo $d$. These cofactors are different for different digits because the numerical modulus $7d$ can occur once. The system needs six such pairs if pure 7 occurs and seven otherwise.

At arbitrary 7-adic height, one can still match six different first digits to six distinct cofactors. Choose any six digits outside a bare-7 row and join a digit to a cofactor if a selected cylinder at that cofactor lies in the digit. A set of $k\le6$ digits has mass $k/7$. All higher pure rows together have mass below $1/42$, and the selected cylinders for a single cofactor have mass below $1/6$. If the digits had at most $k-1$ neighboring cofactors, their mass would then be less than $(k-1)/6+1/42\le k/7$. Hall's theorem gives the matching. When there are no pure 7-power rows of any depth, the same calculation without the $1/42$ term matches all seven digits. This is the same matching mechanism as the November 26 archive's four-pair result at prime 5, with the new seven-free exclusion as input here.

## Quantitative locality

The seven-free comparison gives more than noncoverage. For every distinct 7-free base of ternary height at most three, its phase-case proof provides a measure under which the union of the base rows has mass at most $1-1/1500$. Use the same CRT period for the chosen base and all proposed extra rows. The proof's actual marginal-preserving distortion kernels satisfy bounds on every cylinder, including the classes introduced as extras. The independent comparison factors and the joint discount are upper estimates for this law's loss.

At a positive depth $e$, the largest reference caps needed across the phase cases are $(27/8)3^{-e}$ at 3, $(20/11)5^{-e}$ at 5, and $2(p-1)p^{-e}/(p-2)$ at exterior primes $p\ge11$. These hold conditional on all earlier coordinates. The exterior constant is at most $p^{1/3}$, since it decreases with $p$ and the inequality at 11 follows by cubing. Replacing $p^{1/3-e}$ by $p^{-2e/3}$ is valid for $e\ge1$. For the first two axes the remaining constants are at most $(27/8)3^{-1/3}$ and $(20/11)5^{-1/3}$, both greater than one and with product below $5/2$. Thus a cylinder of modulus $d$ has mass at most $(5/2)d^{-2/3}$.

In a fibre with no active pure 7-power, choose one residue class per cofactor to form a distinct base. Include as extras only the other genuinely different residue classes at each cofactor. If the extras have cofactors $d_1,\dots,d_m$, counted once per extra residue class, they must cover the missed mass. Hence
$$
\sum_{i=1}^m d_i^{-2/3}\ge\frac{1}{3750},\qquad
\min_i d_i\le (3750m)^{3/2}.
$$
For a fibre with exactly one extra residue class the cofactor is at most 229639. In particular, in the minimum six-pair case at $v_7(Q)=1$ with pure 7 present, each of those six live fibres has a distinct cofactor within this finite bound. This uses the established coordinate-restriction method plus the quantitative margin of the seven-free proof.

## Seven-free covers of ternary height four

Suppose instead that $7\nmid Q$ and $v_3(Q)=4$. Restrict to $x=3t+s$ for a first ternary digit $s$ outside the pure-3 row, or use all three digits if that row is absent. A modulus divisible by 3 reaches this digit only when its residue agrees with $s$, and then reduces by a factor of 3. A modulus coprime to 3 keeps its modulus because 3 is invertible there. No reduced modulus is one. The induced cover has ternary height at most three and still excludes 7.

Two induced rows can have the same modulus only if their original moduli were $d$ and $3d$ with $3\nmid d$. Their induced residues differ exactly when their original residues modulo $d$ differ. Each live digit therefore requires at least one such pair, and the cofactors differ across live digits because the row of modulus $3d$ is active in just one first digit. Apply the same extra-residue mass inequality on each induced cover after choosing one row per reduced cofactor. In the case of exactly one extra residue in a digit its cofactor is again at most 229639.

## Three compatible upper rows at ternary height four

There is a stronger restriction using the map from residues modulo 81 to residues modulo 27, keeping all nonternary coordinates intact. Suppose again that $7\nmid Q$ and $v_3(Q)=4$. Keep every original row of ternary depth at most three. Project all the depth-four rows, so a row of modulus $81d$ projects to a row of modulus $27d$ with $3\nmid d$. Keep this projected row if $27d$ was absent. If $27d$ was present and the projected residues agree, keep only the original row. Otherwise keep the original row at $27d$ and set aside the original upper row at $81d$. Call these last rows conflicting upper rows. The kept projected rows form a distinct seven-free system of ternary height at most three, called the base.

At any hole of the base, none of the three fine preimages is covered by an original base row or by an upper row whose projection was kept. The covering property requires a conflicting upper row at each fine preimage. Consequently some live mod-27 parent has a triple of conflicting rows, one on each child, whose exterior residues are simultaneously compatible. The cofactors $d_0,d_1,d_2$ are distinct because the original numerical moduli $81d_i$ are distinct. The cofactor 1 is allowed here. It occurs when a pure 81-row projects to a residue different from an existing pure 27-row.

An exterior-compatible triple projects in common to a single cylinder modulo $27\,\operatorname{lcm}(d_0,d_1,d_2)$. These cylinders cover all base holes. Applying the quantitative margin and cylinder cap above, and using a union bound, gives
$$
\sum_{\text{compatible triples}}
\big(27\,\operatorname{lcm}(d_0,d_1,d_2)\big)^{-2/3}\ \ge\ \frac{1}{3750}.
$$
In particular, if there is only one compatible triple, its exterior least common multiple is at most $8505$.

### The single-triple case

The exact cylinder caps improve this last bound. Write $D=\operatorname{lcm}(d_0,d_1,d_2)$. Since its three cofactors are distinct divisors, $D$ either has two different prime divisors or contains a prime square. In the seven-free proof's two preliminary phase cases, the ternary depth-three cap is at most $1/8$, the quinary cap at depth $e$ is $(4/3)5^{-e}$, and an exterior cap is at most $2(p-1)p^{-e}/(p-2)$. The largest bound for such a cylinder is therefore at most
$$
\frac{1}{8}\max\!\left\{\frac{4}{15}\frac{2}{9},\frac{4}{3\cdot25},\frac{2}{11\cdot9}\right\}
= \frac{1}{135}.
$$
The preliminary cases give a gap greater than $0.020$, so neither can apply. Thus the base has the 45 and 15 placements used in the final comparison.

In that final comparison, the ternary depth-three cap is $1/14$, the quinary cap is $(20/11)5^{-e}$, and the exterior cap is $c_p(p-1)p^{-e}/(p-2)$ with the frozen thresholds. The longer replay in [the small-exponent comparison](Seven-free-small-exponents.md) gives an exact gap above $0.003892$ with those same thresholds. Applying the actual caps to the unique cylinder leaves only $D=25$. The cofactors are thus exactly $\{1,5,25\}$, and the pure 27 and 81 rows occupy different mod-27 parents. Run the longer replay with `--exclude-ternary-height-three --cutoff 1200000` and then `python -B -I -X utf8 check_unique_height4_triple.py` from the outputs directory to check the bound and the finite comparison.

The remaining cylinder $D=25$ can also be excluded. More generally, a seven-free distinct family of ternary height at most three cannot cover even with one additional class modulo $675=27\cdot25$. If the distinct family fails either preliminary phase test, the extra class increases the bound by at most $(1/8)(4/75)=1/150$, smaller than either strict margin. Otherwise use the final conditional quinary law and charge the extra class separately. The ternary coordinate of that cylinder has mass at most $1/14$, and its conditional mod-25 mass is at most $(20/11)/25$. The added row costs at most $2/385$ and does not enter any exterior catalogue.

Keeping the same exterior threshold schedule, extend the finite scalar bound to 5,000,000 and the joint lower credit to horizon 24,000, with deductions through 4,500. The scalar state caps comparison factors at eight for the put and retains their full moments. The upper bound including the extra cylinder is

$$
\frac{182366360628559099975590811}{200000000000000000000000000}
+\frac{144584542679698936241663}{500000000000000000000000000}
+\frac{17}{154}+\frac2{385}
-\frac{2795522043562584349381}{10^{23}}
=\frac{76980762888024737177760308337}{77000000000000000000000000000}<1.
$$

Run `python -B -I -X utf8 check_seven_free_small_exponents.py --extra-675` from the outputs directory. The long finite replay uses the adjacent threshold JSON and joint checker. This excludes a single compatible projected cylinder covering all base holes. The argument applies at any original ternary height where the Hall projection to depth three yields such a single cylinder. The selected upper rows can lie at different depths and still have the three distinct cofactors required by the argument. [Height-three comparison](Seven-free-forces-81.md) · [Long replay](check_seven_free_small_exponents.py)

A separate backward replay encloses the full future reward directly. Its lower credit is $69888035439703348421/2500000000000000000000$. Using the same scalar upper and head charges gives $76980763370025063995416878337/77000000000000000000000000000<1$. Run `python -B -I -X utf8 check_seven_free_joint_discount.py --unbounded-inputs seven-free-unbounded-five-inputs.json --unbounded-joint-future 24000 --unbounded-joint-end 4500`. [Direct reward replay](check_seven_free_joint_discount.py)

Equivalently, the holes of any distinct seven-free family of ternary height at most three cannot be contained in a single cylinder modulo $27D$ with $\gcd(D,42)=1$ and at least three divisors of $D$. The cylinder caps exclude $D\ne25$, and the strengthened comparison excludes $D=25$. Hence every hypothetical seven-free cover has at least two incomparable witness cylinders after the depth-three projection. A finite collection without incomparable maximal cylinders would have one cylinder containing all its members, and thus all base holes.


### Four adjacent conflicting pairs

At ternary height exactly four, each conflicting cofactor corresponds to one pair $27d,81d$ and one upper row. At least four such pairs are required. With at most three rows there is at most one compatible projected cylinder, which the preceding argument excludes. More generally the holes cannot all lie in any one cylinder modulo $27D$ with $\gcd(D,42)=1$ and at least three divisors of $D$.

If there are exactly four pairs, only one mod-27 parent can have a row in each of its three children. The child counts must be $2,1,1$. Every hole lies in the common cylinder of the two singleton rows. The least common multiple of their cofactors must have at most two divisors, or the single-cylinder exclusion would apply. The two different singleton cofactors therefore equal 1 and a prime $p$. Both pure rows 27 and 81 occur in this case, so a system missing either row requires at least five conflicting adjacent pairs.

The two possible witness cylinders are incompatible with either preliminary head case, since $2/135$ is below its gap. For the final head case, the long replay gives the hole gap after removing the separately charged $2/385$ from its upper bound. That gap is greater than $0.00544463$. An individual compatible cylinder has mass at most $2/385$ by the same cylinder-cap calculation. The other must carry the remaining gap, and the uniform cap therefore bounds each exterior least common multiple by 37,074. At the double child, a cofactor $d$ gives $D=\operatorname{lcm}(p,d)$. The same exact checker enumerates the two eligible labels by summing the two actual cylinder caps and comparing with the long gap.

The only possible singleton prime larger than 5 is 11 or 13. In either case the double-child cofactors must be $5,5p$. Their common cylinders modulo $27\cdot5p$ must have different residues modulo 5, because the ternary prefix and the residue modulo $p$ are fixed by the singleton rows and identical cylinders cannot suffice. When $p=5$, the two double-child cofactors must either include 25 or both belong to $\{11,13,55,65\}$. These tests only give necessary conditions for the four-pair family.

The projection argument applies to overlapping covers. The closest archived methods were the P2 quantitative fibre-deletion argument and the November 19 Neon maximal-modulus test on exact coverage.

## Averaging when 11 and 13 are both absent

If $v_7(Q)=1$ and $v_3(Q)\le3$, at least one of 11 and 13 divides $Q$. This excludes the whole support family where both primes are absent, regardless of the number of conflicting cofactors at each digit or of the other exponents.

Use six live 7-adic digits. If the row of modulus 7 is missing, choose any six. Below, a common row is one whose numerical modulus omits 7. Any row at $7d$ projects into at most one of the six digits. On each projected fibre, condition away only the pure common rows. The uniform ternary survivor law has caps $(9,3,1)/14$. The quinary pure common rows leave at least $3/4$ of the quinary period, so its caps are $(4/3)5^{-e}$. At any exterior prime $p\ge17$, use the uniform survivors of the pure common rows, giving caps
$$
u_{p,e}=\frac{p-1}{p-2}p^{-e}.
$$
The extra projected rows at pure powers are retained and charged.

The common mixed head rows cost at most $(13/14)(1/3)=13/42$ per fibre. Across the six fibres each possible numerical extra head label appears at most once. Including the pure extra head labels gives combined head cost at most $(1+13/14)(1+1/3)-1=11/7$. The average head charge is thus at most $4/7$.

Use the same exterior distortion parameter at each prime in each fibre. The cross-fibre arithmetic only couples the independent nested comparison factors, so the actual six distorted measures may differ. Fix their shared comparison count $n$ before $p$. The complete common exterior catalogue costs at most $B=(n-1)/(p-2)$, because common pure powers were removed. If $X_s$ bounds the extra charge in digit $s$ after the nested replacement, then $\sum_s X_s\le n/(p-2)$. For each previous exponent word and exponent at $p$, at most one row $7d$ could supply that extension, and distinctness assigns it to at most one digit.

For $g_p(t)=c_p(t-\delta_p)_+$, convexity bounds the sum of the six charges at fixed $n$ by
$$
5g_p(B)+g_p\!\left(B+\frac{n}{p-2}\right).
$$
Indeed, for $0\le X_s\le S=n/(p-2)$, bound each $g_p(B+X_s)$ by its linear interpolation between $0$ and $S$ in $X_s$, then use $\sum_s X_s\le S$. The nested replacements can be done on the six fibres separately. The caps are identical, so their comparison factors can afterwards be coupled identically for this averaging step. This is the convex averaging mechanism in [Dai, Li, Li and Yi, Lemma 2.7 and Section 4](https://arxiv.org/html/2611.15110v1#S4).

The finite exterior replay through 60,000 uses the early thresholds and prime bins in the sibling file `seven-free-unbounded-five-inputs.json`. It includes prime 59,999 and pads with any missing primes at or above 17. For $p>60000$ take $\delta_p=1/2$. The first hinge has cubic coefficient at most $32/27$, and the second has at most eight times that bound. Thus the average multiplies the ordinary cubic constant by at most $13/6$. The third-moment growth is at most $1+15/(p-1)$. There are 6,057 primes through the cutoff, giving $b=6056$ and $\log b>8$ from $e<11/4$. Apply Lemma 2.10 with $\beta=15$, $\ell=8$, and cubic coefficient $(32/27)(13/6)(60000/59999)^3$, where the last factor replaces $(p-2)^{-3}$ by a bound in terms of $(p-1)^{-3}$. The exact upper bound on the average, including the head and the infinite tail, is
$$
\frac{17341004009942755451159}{17500000000000000000000}<0.991.
$$
If the original covered every live digit, the average charge would be at least one. From the outputs directory run `python -B -I -X utf8 check_seven_free_low_exterior_average.py`.

An independent replay caps the initial quinary and exterior comparison factors at eight only for the put terms and retains the full first and third moments. Its upper bound is $693676160413370433662719/700000000000000000000000<0.991$. Run `python -B -I -X utf8 check_seven_free_low_exterior_capped.py`. [Independent replay](check_seven_free_low_exterior_capped.py)
