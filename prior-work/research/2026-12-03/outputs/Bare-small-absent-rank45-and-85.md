# Rank bounds when bare small moduli are absent

For any finite covering by distinct odd moduli greater than one, let $Q$ be the least common multiple of its original moduli. Two fixed schedules give the following necessary conditions. The hypotheses concern actual numerical rows, so the primes can still divide $Q$.

| Original rows absent | Reference support excluded | Exact upper comparison | Necessary prime count |
| --- | ---: | ---: | ---: |
| 3, 5 | At most 45 primes | $999988478208401587/10^{18}$ | At least 46 |
| 3, 5, 7 | At most 85 primes | $31078461110923373/31250000000000000$ | At least 86 |

The least possible products furnished by these rank bounds and $45\mid Q$ are $3$ times the products of the first 46 and first 86 odd primes, respectively. They are approximately $2.46867532619281558\times10^{84}$ and $7.19293620791942036\times10^{184}$. These are lower bounds on $Q$. [Dai–Li–Li–Yi, Theorem 1.1](https://arxiv.org/html/2611.15110v1#Thmtheorem1)

## Hypotheses of the comparison

Use Schroeder’s conditional safe-fibre law on the complement of all pure powers of an actual alphabet prime $P$. The mass of that complement, multiplied by $P-1$, is $\theta$. If the bare row at $P$ is absent, the omitted pure powers can remove at most $1/[P(P-1)]$ of the original Haar mass. Thus $\theta\ge P-1-1/P$. The first two actual axes are 3 and 5 by $45\mid Q$. Their enhanced reference values are $q_3=5/3$ and $q_5=19/5$. In the second case, the reference axis at 7 has $q_7=41/7$ when the actual prime there is 7.

If 7 is absent from the period in the second case, the third actual prime $P$ is at least 11. The ordinary bound $\theta\ge P-2$ can still feed the enhanced reference at 7. In fact $(P-2)/(1-1/P)=P-1-1/(P-1)\ge99/10>41/6=q_7/(1-1/7)$. For $z=\min(t,L)\ge0$, subtracting $z$ inside both numerators preserves the comparison because $1/(1-1/P)\le1/(1-1/7)$. The remaining factor $P^{1-j}$ for depth $j\ge1$ is at most $7^{1-j}$. Hence the actual conditional-prefix bound $\beta_P(j)/(\theta-z)$ is at most the enhanced reference bound $\beta_7(j)/(q_7-z)$. The paid term is controlled by $\theta\ge q_7$. At all other reference primes use the ordinary $q_p=p-2$ and Schroeder’s sorted-prime comparison.

Keep the actual weights on ending labels until the scalar envelope bounds their load by $K-1$. The finite full-type comparison permits zero-height padding for shorter support. Its normalized stage inequality and capped-gain lift apply to these rational $q_p$ with $q_p-t_p\ge1$, and coverage requires scalar value at least one. [Schroeder’s operator, §§4–5, 7 and 9](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf) · [Same reasoning for absence of bare 3 alone](Bare3-absent-rank21.md)

## Exact replay

Both schedules use ascending prime order with the leftmost operator outermost. The checker evaluates the gain exactly, using geometric completion once both depth states lie on the affine tail. The operator’s nonnegative mixture identity justifies rounding all finite states and both affine coefficients upward in units of $10^{-18}$. The affine starts are 111 and 147. The strict margins are $11521791598413/10^{18}$ and $171538889076627/31250000000000000$ respectively. The rank-45 schedule came from the first bounded coordinate sweep. The rank-85 schedule was a simple start with $t_p=\lfloor(q_p-1)/3\rfloor$. Floating selection chose the schedules. The displayed bounds are the directed exact replays. [Rank-45 schedule and result](Bare-small-absent-rank45.json) · [Rank-85 schedule and result](Bare-small-absent-rank85.json)

```powershell
python -B -I -X utf8 outputs/check_bare_small_absent_rank.py outputs/Bare-small-absent-rank45.json
python -B -I -X utf8 outputs/check_bare_small_absent_rank.py outputs/Bare-small-absent-rank85.json
```

Both exact runs exited `0`. The shared checker uses only the Python standard library and gives one implementation for each branch. [Portable checker](check_bare_small_absent_rank.py)
