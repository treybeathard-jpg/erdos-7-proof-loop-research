# A partial odd covering with canonical masked union greater than one

There is an irredundant finite family of congruence classes with distinct odd moduli and ternary height one for which the canonical masked-union quantity is strictly greater than one. Every class has a private point, and there are uncovered points. This disproves the proposed uniform strict comparison on partial families, even with irredundancy imposed. The existence of an odd distinct covering system remains open.

## A finite family

Write a residue in Chinese remainder coordinates, and use the notation `p=r` for residue `r` on the prime axis `p`. Use bare rows `3=0` and `5=0`, and the following three mixed rows.

| Modulus | Coordinates |
| --- | --- |
| 35 | 5=1, 7=1 |
| 55 | 5=1, 11=1 |
| 77 | 7=1, 11=2 |

For each of the eight pairs `(t,s)` with `t∈{1,2}` and `s∈{1,2,3,4}`, choose a nonempty finite block of primes greater than 11. Use disjoint blocks, each satisfying

$$
\prod_{p\text{ in the block}}(1-1/p)<1/704.
$$

Such blocks exist because the reciprocals of the primes have divergent sum and `1−1/p ≤ exp(−1/p)`. For definiteness, take successive primes in increasing order, ending each block at the first strict crossing. For each prime `p` in the block for `(t,s)`, add a row at `5p` with coordinates `5=1,p=1` and a row at `15p` with coordinates `3=t,5=s,p=0`. All original moduli are distinct. The family is finite, even though the proof uses no tight bound on its size.

## Canonical law and overlap

Apply the earliest-active-phase convention of the 191-row test. On either surviving ternary fibre, the retained pure exterior row is `5=0`. The initial law is uniform on the other four 5-digits. The rows at 35, 55, 77 and all rows at `5p` are retained, and the active rows at `15p` are discarded. Use the same thresholds `δ₇=0, δ₁₁=1/9` and any thresholds `0≤δₚ<1` at the fresh primes.

The retained stage at 7 has mass `1/28`, coming from `5=1,7=1`. On this prefix, the stage at 11 sees two distinct hit digits out of 11. The stage kernel gives those digits conditional mass

$$
\frac{2/11-1/9}{1-1/9}=\frac7{88}.
$$

The intersection of the retained stage unions at 7 and 11 therefore has mass `(1/28)(7/88)=1/352`. Later kernels preserve that joint marginal. In particular the retained-stage overlap correction `Σₚ μ_t(Rₚ)−μ_t(∪ₚRₚ)` is at least `1/352` on each live fibre. At points in both of these unions the integrand counts at least one unit of overlap.

## Hole bound and irredundancy

On the cell `(t,s)`, each fresh stage in that cell's block hits `p=1` if `s=1` and has no retained hit if `s≠1`. When there is a hit, the distortion lowers its mass to at most `1/p` and spreads the complement uniformly. The discarded phase `p=0` thus always has conditional mass at least `1/p`, even given the full earlier prefix. Missing all of these discarded classes has conditional probability at most the block product. This follows by multiplying conditional upper bounds and requires no independence. Every uncovered point must miss these classes. Averaging over the four 5-digits yields `μ_t(H)<1/704` on each live fibre.

For clarity, a witness can set all fresh digits to 2 except for the one explicitly specified. The five core rows, ordered as 3, 5, 35, 55, 77, have private points with core coordinates `(x₃,x₅,x₇,x₁₁)` respectively

$$
(0,2,0,0),\ (1,0,0,0),\ (1,1,1,0),\ (1,1,0,1),\ (1,2,1,2).
$$

Each `5p` has a private point at `x₃=1,x₅=1,x₇=x₁₁=0,xₚ=1`; each `15p` has one at `x₃=t,x₅=s,x₇=x₁₁=0,xₚ=0` for its own cell. All other fresh axes remain at 2. Taking core coordinates `(1,2,0,0)` and all fresh digits 2 gives an uncovered point.

Finally, on the support of the canonical law the original covered set is exactly `R∪D`, where `R` is the retained mixed union and `D` the discarded union. Retained pure rows have zero mass. So the exact holes-plus-overlap identity gives

$$
\begin{aligned}
J_t&=\sum_p\mu_t(R_p)+\mu_t(D\setminus R)\\
&=1-\mu_t(H)+\bigl[\textstyle\sum_p\mu_t(R_p)-\mu_t(R)\bigr]
>1+\frac1{704}.
\end{aligned}
$$

The bound holds on both live fibres and hence on their average. The construction concerns this specific sum of stage masses plus masked discarded mass. It leaves open stricter comparisons that use the retained union itself or retain an explicit credit for overlap. [Canonical comparison on the 191-row fixture](191-canonical-masked-union-review.md) · [Dai, Li, Li and Yi, distortion kernel](https://arxiv.org/html/2611.15110v1#S2.SS1)
