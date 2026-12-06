# Two fresh primes cannot complete the frozen AGY near-cover

Keep the 675-core, the two unary crossing packets at 31 and 37, and the 498-row packet whose moduli contain both 31 and 37. Their integer residue classes leave a fraction $235982473918/5757469242525$ of the full period uncovered. No extension using only new rows with prime factors in the existing auxiliary and donor sets and at least one of 31 or 37 can cover the remainder. This holds with arbitrary powers at 31 and 37, arbitrary powers of the four auxiliary primes, and the fixed squarefree donor period $M=323323$.

The full replay groups auxiliary residues by their exact set of active rows. On each group it checks all $31\cdot37$ fresh-digit pairs with bitsets for the complete donor period. It counts 318 auxiliary patterns and checks distinctness of all numerical labels. This is a count of all uncovered points, including nonprivate donor points.

## Counting available mass outside the shared fragment

Let $H=675$, let $Y$ be the residues modulo $H$ missed by the fixed shared fragment, and write $g=\gcd(a,H)$ for an auxiliary row modulus $a$. In the uniform law, conditioning on a residue class modulo $a$ makes its reduction modulo $H$ uniform among the $H/g$ compatible residues. The fraction of the class that survives the fragment is therefore at most

$$
G_g=\frac{g}{H}\max_b\#\{y\in Y:y\equiv b\pmod g\}.
$$

Consequently a new row with numerical label $ad\,31^i37^j$ has usable mass at most $G_g/(ad\,31^i37^j)$. Here $a$ is supported on $P=\{3,5,23,29\}$, $d\mid M$, and $i+j>0$. CRT makes the auxiliary, donor, and two fresh components independent. The per-label cap is unconditional Haar mass, as is the measured residual. It applies even to new rows with donor phases outside the fixed-parent palettes.

For a fixed $g\mid H$, the sum of $1/a$ over $P$-smooth $a$ with $\gcd(a,H)=g$ is $g^{-1}\prod_{p\in P,\,p\nmid H/g}p/(p-1)$. At primes where $g$ contains the full exponent of $H$, this collects the geometric tail above that exponent. At other primes the exponent is fixed. Multiplying the resulting weighted auxiliary sum by the donor reciprocal sum and the 31/37 geometric series accounts for all candidate labels, including both fresh primes in one row. Subtract the envelope term for each already used fresh label because distinctness makes it unavailable. The exact result is

$$
\frac{36985049}{1181592225}=0.0313010260\ldots
\;<\;
\frac{235982473918}{5757469242525}=0.0409871879\ldots.
$$

Even allowing one more fresh prime $r$ with arbitrary powers and arbitrary crossings with 31 and 37, the same bound excludes $r>88024969036186/613445571747$, about $143.49$. The added labels receive the full existing auxiliary, donor, and 31/37 reciprocal factors times $1/(r-1)$. Thus a one-prime extension needs an available prime at most 139. These bounds constrain this frozen candidate. Changing its existing rows, allowing new nonfresh rows, or increasing donor exponents changes the test.

## Any number of new primes still needs a prime below 251

Preserve the joint Haar law on the old coordinates, including 31 and 37, allowing those exponents to increase. Condition away all pure powers on the new axes. Apply half-distortion only to the new axes, in increasing prime order. These kernels preserve the joint law on the old axes, so the old residual and old extension capacity above are unchanged. Mixed rows may contain any number of new primes. At each new prime $p$, the full preceding exponent catalogue bounds the loss by

$$
\frac{2}{p-2}\mathbb E(U_p-p/2)_+\le \frac{32}{27(p-2)p^2}\mathbb E U_p^3.
$$

Here $U_p$ is the product of the independent nested count factors for earlier primes. This uses the removal of pure $p$-powers to subtract one from the allowed prefix count. The old starter has exact cubic moment $10912377995471269/14825376276480$. At each unrestricted old axis $p$ the count factor has tail $p^{-e}$ at positive exponent $e$, and its third moment is $1+(7p^2-2p+1)/(p-1)^3$. At each squarefree donor prime the factor has third moment $1+7/p$. At an earlier new axis half-distortion modifies the multiplier to $1+2(7p^2-2p+1)/((p-2)(p-1)^2)$.

Pad the comparison with all primes at least 251, increasing the bound by nonnegative charges and multipliers at least one. Through 100,000 the checker sums the cubic stage charges by a backward recurrence with directed rational rounding. The indexed tail beyond 100,000 uses $\ell=9$ and moment growth bounded by $1+15/(p-1)$. The exact upper bound on new-prime charges is $4810584371826775803756660206939/499170918400000000000000000000000<0.009638$. It is below the residual gap $22720206361/2345635617325>0.009686$. Any extension of the fixed candidate by new rows involving fresh primes therefore needs at least one new prime at most 241. This is a global bound from the measured hole mass. The separately reported Left to Solve bound $3\tau(M)^2+421$ applies at each old hole, using the divisor count of its entire starting period. [Dai, Li, Li and Yi, Theorem 2.6 and Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2) · [Left to Solve research brief](https://lefttosolve.com/p/Erdos7.erdos_7/agent.txt)

Run `python -B -I -S -X utf8 outputs/check_q1b_fixed_core_extension.py` from the workspace. [Exact independent checker](check_q1b_fixed_core_extension.py) · [Frozen 675-core](agy-physical-candidate-core.json) · [Paired fresh fixture](agy-4199-mixed-product-fixture.json) · [The earlier unary crossing packets](AGY-private-crossing-fixtures.md)
