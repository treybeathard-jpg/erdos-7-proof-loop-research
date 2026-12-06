# Modulus-13 classes after the four-class modulus-11 requirement

Consider a finite cover of the integers by residue classes with moduli
greater than one and coprime to 210. Suppose each numerical modulus
has at most four distinct classes. The earlier result requires exactly
four distinct classes of modulus 11. This test concerns the actual
number of classes of modulus 13, with all prime exponents and every
mixed modulus still allowed. [Earlier modulus-11 result #1196470](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1196469)

The verified fixed-schedule screen forces **at least 3 distinct modulus-13 classes** in every such donor. The higher caps whose upper bounds stay above one remain unresolved by these calculations. Donor existence and Erdős #7 remain open.

| Cap on modulus-13 classes | Common-kernel upper | Full two-branch upper |
| ---: | ---: | ---: |
| 0 | `4523423045633530356683/5000000000000000000000` | — |
| 1 | `4673974112234160845401/5000000000000000000000` | — |
| 2 | `9705507007644801557849/10000000000000000000000` | `4841945569955088728879/5000000000000000000000` |
| 3 | `126713043376238696679/125000000000000000000` | `79025760857403085999/78125000000000000000` |
| 4 | `5334082635021461253313/5000000000000000000000` | — |

A strict upper below one excludes that cap. The approximation is omitted from the table, and the machine-readable receipt includes it beside the exact rational values.

## Shared conditioning

Trim all pure prime powers on their own prime coordinates. At 11 the
union bound for pure rows is $4/11+4/(11\cdot10)=2/5$. Thus on the
survivors the cylinder cap at depth $e$ is $(5/3)11^{-e}$. The nested
11-factor starts with tails $\Pr(X_{11}\ge e+1)=(5/3)11^{-e}$ for
$e\ge1$. Its exact first moment is $7/6$, and its exact third moment
is $713/300$.

If at most $k$ bare modulus-13 classes occur, its pure-row Haar mass
is at most $k/13+4/(13\cdot12)$. This yields
$D_{13}=(152-12k)/13$ and cylinder cap $(12/D_{13})13^{-e}$.
At each later prime $p$ take $D_p=p-5$ and cylinder cap
$((p-1)/D_p)p^{-e}$. A preceding divisor count $n$ gives load at
most $4(n-1)/D_p$. Excluding the empty divisor word accounts for the
removed pure rows. Summing over positive depths retains every mixed row.
The same $D_p$ is used for that stage's loss and in all subsequent
geometric factors, including the full first and third moments.
[Dai, Li, Li and Yi, Theorem 2.6 and Section 3](https://arxiv.org/html/2611.15110v1#S3)

The fixed schedule is the exact schedule from the earlier result, with
$\delta_{13}=0$ and missing-prime default $1/2$. Its SHA-256 is
**1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a**.
The scalar calculation runs through 300,000. The same-schedule directed
lower saving uses continuation through 16,000 and local terms through
3,750. The infinite tail uses the full cubic moment, the half-distortion
hinge bound for multiplicity four, and prime-index growth coefficient
15. The tail coefficient is unchanged from the earlier test.
[Prime tail lemma](https://arxiv.org/html/2611.15110v1#S2.SS3)

## Actual mixed head classes

At 13 and 17 the frozen thresholds are both zero. Their stage losses are linear and both continuation kernels coincide with the unadjusted law. Removing a padded row here subtracts its exact contribution to the comparison and leaves every later term and joint credit unchanged. A missing slot at a mixed modulus $d$ in these stages subtracts $1/d$ times the product of the conditional cylinder multipliers at the primes dividing $d$. The cap is uniformly four slots per numerical modulus. For example, if the modulus-13 count is four, a missing modulus-143 slot subtracts $5/286$.

Write $b_d$ for the actual class count at modulus $d$. For each remaining modulus-13 count the four integers below multiply $(4-b_d)$ in the indicated order. Their sum must not exceed the displayed budget.

| Actual $b_{13}$ | Weights for 143, 187, 221, 2431 | Budget | Separate lower bounds in that order |
| ---: | --- | ---: | --- |
| 3 | 765, 580, 396, 60 | 562 | 4, 4, 3, 0 |
| 4 | 765, 520, 396, 60 | 2923 | 1, 0, 0, 0 |

These are necessary inventory inequalities. The exact receipt gives the full minimal profiles for this four-label relaxation.

## Replay

Extract the replay archive and run the standard-library Python scripts together with the supplied schedule and core. The screen evaluates all five caps. The second implementation uses the full normalized two-branch comparison through 16,000 and streams only post-prefix scalar costs through 300,000. The scalar and tail regressions agree exactly with the first implementation for each replayed cap. Both were run on hosted Google Colab CPU and released.

[Replay bundle](S4-bare13-after-four-bare11-replay.zip) · [Exact hosted receipt](S4-bare13-after-four-bare11-Colab.json) · [Two-branch recurrence](S4-three-bare-11-joint.md)
