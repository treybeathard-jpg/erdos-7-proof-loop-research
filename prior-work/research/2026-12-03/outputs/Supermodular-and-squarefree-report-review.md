# Review of the supermodular and squarefree report

The elementary safe-fibre bounds and the doubled-3 reduction check out. A separately derived exact certificate establishes at least 22 distinct prime divisors when actual modulus 3 is absent. The two branches with additional omissions have also passed source review and exact replay. Their bounds force at least 46 and 86 distinct prime divisors, respectively. Schroeder’s existing rank-nine proof already attains the proposed rank target, and the proposed squarefree two-copy construction is already excluded.

## Track A · Safe fibres, branch ranks and the proposed coupling

**A1, elementary calculation.** At an odd prime $p$, the union of pure prime-power rows removes at most $\sum_{e\ge1}p^{-e}=1/(p-1)$ of its coordinate. If the actual numerical modulus $p$ is absent, the sum starts at $e=2$, giving $1/[p(p-1)]$. Multiplying the corresponding survival lower bound by $p-1$ gives $q_p=p-2$, or $q_p=(p^2-p-1)/p$ when the bare row is absent. The improvement uses omission of an actual row even when $p\mid N$.

Condition independently on the surviving coordinates. The total cylinder allowance on one axis is at most $s_p=1/q_p$. Summing the product bounds for rows supported on at least two primes gives $R=\prod_p(1+s_p)-1-\sum_p s_p$. On the first odd primes the four reported elementary bounds reproduce exactly.

| Omitted actual moduli | Number of prime axes | Exact $R$ |
|---|---:|---:|
| None assumed | 4 | $41/45$ |
| 3 | 6 | $749/825$ |
| 3 and 5 | 7 | $743048/799425$ |
| 3, 5 and 7 | 8 | $45170891/45886995$ |

Smaller supports can be padded with unused axes. The bound is increasing in the $s_p$, so using the smallest possible odd prime at each sorted position is conservative. The four-axis $41/45$ comparison already appears in the earlier geometry audit. [Earlier calculation and vault provenance](Gemini-geometry-audit.md)

**A1, larger rank claims.** The report’s $V=0.998777$ is close to Schroeder’s independently sourced seven-prime root certificate $124847/125000=0.998776$. His Proposition 9.2 also provides a separate exact witness $V<0.998419$ for the stated seven-prime schedule. These establish $\omega(N)\ge8$ by that method. The no-bare-3 branch has since been verified with a separate schedule, explicit prime replacement and padding, exact geometric completion, and directed rounding. Its upper bound is $993568050649228033/10^{18}<1$ through 21 prime axes, so an odd distinct cover with no actual modulus 3 needs at least 22 distinct prime divisors. Astra reviewed the reduction and replayed the exact arithmetic. The certificate establishes the rank conclusion using its own witness. The report’s $0.995616$ is a different, unreplayed decimal. With $45\mid N$, the rank gives $N\ge3$ times the product of the first 22 odd primes, or $400596773533913777033436026989185$. [Schroeder, rank-eight paper, §8 and Proposition 9.2](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf) · [Bare-3-absent certificate](Bare3-absent-rank21.md) · [Fixed schedule and exact receipt](Bare3-absent-rank21.json) · [Checker](check_bare3_absent_rank21.py)

Sol produced separate schedules and directed exact witnesses for the two additional branches. Astra independently checked the source reduction, including transfer to the enhanced reference-7 block when 7 is absent from the period, and reproduced all stages of both exact results with the shared checker. The bounds apply to the omission of actual rows and allow arbitrary prime-power exponents. [Physical reduction and replay instructions](Bare-small-absent-rank45-and-85.md)

| Omitted actual moduli | Tested prime axes | Sol exact upper | Necessary prime count |
|---|---:|---:|---:|
| 3 and 5 | 45 | $999988478208401587/10^{18}$ | At least 46 |
| 3, 5 and 7 | 85 | $31078461110923373/31250000000000000$ | At least 86 |

The supplied decimals $0.996322$ and $0.979777$ remain unreplayed. [45-axis schedule and exact receipt](Bare-small-absent-rank45.json) · [85-axis schedule and exact receipt](Bare-small-absent-rank85.json) · [Common directed checker](check_bare_small_absent_rank.py)

A separately implemented positive-mixture replay on the same frozen schedules matched all three exact roots and all 151 stage summaries, including the affine tail coefficients. This adds an independent arithmetic implementation. It adds neither an independent vendor review nor a new end-to-end proof of the passage from actual covers to the scalar model. The notebook was replayed locally in Python. [CPU-only replay notebook](Erdos7-independent-certificate-replay.ipynb)

**A2–A3, scope and prior work.** The two-moment benchmark supplies sample outputs. Reproducing them requires the same retained rows and prime order, the exact distortion schedule, safe directions for rounding the Scarf square root, and exact truncation and tail data. The $q_3=1.10$ result is a sensitivity input. No supplied argument derives that gain from physical 3- and 5-coordinate fibres, or identifies $1.10$ as an exact threshold. For an explicit pure-row control, $1\bmod3$, $3\bmod9$ and $9\bmod27$ are disjoint and remove $13$ of $27$ points. The normalized survivor parameter is then $2(14/27)=28/27<1.10$. This tests pure-row conditioning alone. A proof using joint mixed-row geometry can have different bounds. Schroeder’s Theorem 1.3 gives $V\ge1001/1000$ on the first eight odd primes for the specified scalar architecture, over all admissible real thresholds and block orders. This is a lower bound on that comparator. His subsequent rank-nine preprint conditions jointly on the two smallest coordinates and uses two deletion budgets plus a mixed-modulus projection to exclude all supports of at most eight primes, with unrestricted exponents. Its Corollary 1.3 also gives the stronger general LCM bound $N\ge9{,}704{,}539{,}845$. That is the prior result to reuse for the proposed rank target. Dai–Li–Li–Yi Theorems 1.1 and 1.2 give $45\mid N$ and **an actual modulus at most 9**. Thus the report’s separate benchmark omitting all actual moduli $3,5,7,9$ is already excluded without a rank bound. Omitting bare 3 alone remains a different scope from omitting the prime 3 from the period. [Scalar ceiling](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf) · [Rank-nine proof and companion](https://michaelschroeder.ai/research/NinePrimeSupport/companion) · [Dai–Li–Li–Yi, §§4–5](https://arxiv.org/html/2611.15110v1#S4)

## Track B · Squarefree two-copy construction

Harrington–Sun–Wong Theorem 3.2 is conditional on a finite squarefree odd cover with exactly two original rows at modulus $p$, every other modulus greater than one and distinct. Its lift raises powers only of $p$ and adds a fresh prime to exponent one. At $p=3$, restrict to the ternary digit missed by the two original rows. An exterior divisor $d>1$ of the squarefree $M$ coprime to six can receive at most one row each from $d$ and $3d$. Conversely, lift each second exterior phase by CRT to that ternary digit modulo $3d$, keep the first at $d$, and add the other two classes modulo 3. The report’s equivalence therefore holds for the proposed existence test. The public comparison #1080267/#1082031 already excludes every squarefree family of moduli greater than one coprime to six with multiplicity at most two and unrestricted prime support, with a reported bound below $0.920$. The separate local Lean theorem excludes the physical doubled-3 family directly. Three bare 3 classes realize $\tau_3=3$. For $p\ne3$ the HSW lift would have $v_3(N)\le1$, contrary to $9\mid N$. HSW’s $t_3$ allows nonsquarefree moduli. [HSW Theorem 3.2 and Remark 3.3](https://arxiv.org/pdf/2104.00602#page=7) · [Public comparison and generalization](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1080266) · [Local finite-family proof](<C:/Users/researcher/code/erdos7-odd-coverings/lean/tau3/Flights/FD121T3/Solution.lean:14>) · [Prior formal-scope audit](Erdos7-vault-review.md#december-3--squarefree-r3h1-and-the-stage-load-bridge)

Each sampled period also has a short proof of impossibility. Avoid the at most two bare classes at each $p\mid M$. The remaining product has at least $p-2$ available points on axis $p$. A mixed row of support $S$ occupies at most $\prod_{p\in S}1/(p-2)$ of that product. Sum this over all $|S|\ge2$ and double it for the two-copy allowance.

| $M$ | Raw reciprocal allowance $2\sum_{d\mid M,\ d>1}1/d$ | Mixed allowance on the surviving product |
|---:|---:|---:|
| 385 | $382/385$ | $4/15$ |
| 5,005 | $874/715$ | $202/495$ |
| 85,085 | $17162/12155$ | $8/15$ |

The three two-copy simulation percentages round consistently from the stated hole counts. They measure the reported assignments and supply no optimum by themselves. For the separate ordinary $N=945$ example, Theorem 1 of Fang proves that 191 holes is optimal and credits earlier records. [Exact deficit theorem](https://hexagonmath.org/pdf/2611.01337v1) The five ordinary divisor sums in the report agree at the shown precision: $65/63,\ 281/231,\ 139/117,\ 7121/5775,\ 73/55$, in its period order. The two-copy sums for 5,005 and 85,085 are about $1.22238$ and $1.41193$, respectively. These arithmetic and source checks required no repeat search or large replay. The unrestricted odd-covering question stays open.
