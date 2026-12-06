# Audit of the Gemini geometry report for Erdős problem 7

The public report’s CRT box argument gives valid elementary exclusions for its three example periods and for arbitrary exponents on any four odd primes. The numerical exclusions already follow from stronger results. A smaller survivor box gives a precise reading of the report’s absolute point count. [Reframing Erdős Problem 7 as Geometry and Designing an AlphaGeometry 2–Inspired Attack](https://share.gemini.google/1kDeOuBw7DCh)

## What the arithmetic certifies

On a $p^e$ coordinate, remove the pure $p$-power rows. At least $p^e-\sum_{j=1}^e p^{e-j}$ points remain. A row with $p$-exponent $j$ covers at most $p^{e-j}$ of them. The sum of the bounds for positive exponents, relative to the minimum number of survivors, is

$$s_p=\frac{p^e-1}{(p-2)p^e+1}.$$

The pure survivors form a Cartesian product. The distinct mixed labels cover at most the fraction $R=\prod_p(1+s_p)-1-\sum_p s_p$ of that product by the union bound. If $R<1$, multiply the minimum pure-survivor count by $1-R$ to bound the number of uncovered residues in the full period.

| Period | Minimum pure survivors | Upper bound on mixed fraction | Guaranteed uncovered residues |
| --- | ---: | ---: | ---: |
| $10395=3^3\cdot5\cdot7\cdot11$ | 3,360 | $2179/3360$ | 1,181 |
| $12285=3^3\cdot5\cdot7\cdot13$ | 4,032 | $277/448$ | 1,539 |
| $17325=3^2\cdot5^2\cdot7\cdot11$ | 5,700 | $749/1140$ | 1,955 |

At period 10,395, keep the pure rows $0\pmod3$, $0\pmod9$ and $0\pmod{27}$, with no other pure rows. The eight mixed rows $(m,r)=(15,1),(21,2),(33,2),(35,0),(45,4),(55,3),(63,5),(77,1)$ cover 2,220 of the 6,930 actual pure survivors. Thus 2,179 is an absolute cap on a **chosen Cartesian subset of 3,360 survivors** obtained by taking the minimum survivor count on each axis. On the entire actual survivor set, the upper bound is the fraction $2179/3360$.

At arbitrary heights, use $s_p\le1/(p-2)$ and monotonicity of $R$ in each coordinate. The first four odd primes give $41/45$ and a uniform full-period uncovered fraction of at least $1/40$. The first five give $566/495>1$, where this comparison is inconclusive. The November vault records `Erdos7-Library/Own/Values.md` and `Erdos7-Library/Statements/S-lemma-anchor-tower-four-prime-floor.md` already contain $41/45$ and the equivalent CRT face bound with the $1/40$ margin. Schroeder’s stronger preprint excludes every support of at most eight odd primes, with unrestricted exponents. The author records a Lean formalization. The vault records an independent full source build and axiom audit, with the separate local kernel replay incomplete at 509 of 24,633 modules. [Schroeder’s paper and proof materials](https://michaelschroeder.ai/research/NinePrimeSupport/companion)

## Squarefree witnesses and a test of adaptive choices

The public squarefree cap-two obstruction rules out the squarefree single-repeat witness proposed in the report. A system with exactly two classes modulo one odd prime $p$ and every other numerical label distinct can be restricted to a ternary fibre. If $p=3$, take the third digit. If $p\ne3$, avoid the possible bare-3 and $3p$ digits. The projected squarefree family has moduli coprime to 6 and at most two classes per numerical label, using the original choices $d$ and $3d$. The original public arithmetic gives a bound below $0.920$ for that broader family. The registered R3.H1 statement asks for the existence of the witness. The later Lean reports verify the projection and components of the squarefree comparison model, with the general covering-to-model step still open in Lean. Prime-power seeds with one repeated modulus fall outside this squarefree argument. [Original public arithmetic, note #1080267](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1080266) · [Left to Solve, R3.H1 note #1113919](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7.R3.H1&since=1113918) · [Formal-scope audit](Erdos7-vault-review.md#december-3--squarefree-r3h1-and-the-stage-load-bridge)

The report suggests choosing later comparison parameters using earlier CRT information. We tried one concrete version on the remaining seven-free two-cell geometry for the combined 45/75 row support. At ternary survivor masses $1/3$ and $1/6$, choose $\delta_{11}$ independently on the two roots from $\{0,1/9,2/9,3/9,4/9\}$ while retaining the shared numerical-label budget through the coupled exterior comparison. On this floating-point grid the best pair was $(2/9,2/9)$. The comparison through prime cutoff 8,000 was about $1.0436575$, so this trial supplies no exclusion.

A next finite test would freeze $\delta_{11}=2/9$, retain the ternary root plus one bit recording whether the actual stage-11 conditional load of the earlier prefix exceeds a fixed threshold, and screen $\delta_{13}$ choices on those four states. Evaluate it on the points still missed at stage 11. A hit bit alone would cease to distinguish histories on that set. The same constant choice on all states is the control. An improvement would require conditional kernels that preserve the earlier law and a shared budget for physical labels across states. Treat any floating-point improvement as a candidate until the finite and infinite charges pass a directed exact check.

Run `python -B -I -S -X utf8 outputs/check_gemini_geometry_audit.py` for the exact fractions and the eight-row count. [Arithmetic checker](check_gemini_geometry_audit.py)
