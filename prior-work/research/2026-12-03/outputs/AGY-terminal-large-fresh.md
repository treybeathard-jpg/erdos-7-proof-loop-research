# Large fresh primes cannot rescue AGY’s five-colour lift

In AGY’s fixed-parent Q1b model, exterior-independent terminal rows cannot complete the lift if all their fresh primes are at least 53. Each terminal modulus may involve several fresh primes at arbitrary finite exponents. The shared fragment and repair palettes use the original auxiliary primes $P=\{3,5,23,29\}$, and the moduli remain globally distinct.

## Full-fibre rescue

Write $y$ for the auxiliary coordinates and $z$ for the fresh coordinates in a common finite CRT period. Let $R$ be the set of auxiliary points $y$ for which the terminal rows cover every $z$. At every $y\notin R$ outside the padded shared fragment, a fresh tuple missed by all terminals leaves each of the four remaining repair palettes responsible for covering $y$ at its private exterior witness. The five-colour LP uses the unconditional mass $t_c$ of $R$ outside the fragment in each live mod-15 cell $c$. Exact duals in all 150 cases give

$$
\Pr_y(R)\;\ge\;\sum_c t_c\;\ge\;\frac{490057}{92446200}=0.0053009966878\ldots.
$$

[Fixed-parent LP and total-rescue replay](AGY-terminal-pair-matching.md)

## Distortion upper bound

For each fresh prime $p$, restrict its coordinate to the complement of the pure terminal rows $p^e$. Their uniform total mass is at most $1/(p-1)$, so the product of these complements is nonempty and is independent of $y$. Full rescue still requires coverage of this restricted product. The uniform law on each complement gives every depth-$e$ cylinder mass at most $u_{p,e}=(p-1)p^{-e}/(p-2)$. Deleting the pure rows from the subsequent bookkeeping deletes the empty preceding word, while terminal rows with no auxiliary factor and a nonempty word of earlier fresh primes remain in the count.

Run the DLLY prime-ordered distortion on the fresh coordinates, preserving the uniform $y$ marginal. The four auxiliary coordinates stay uniform, so the corresponding independent comparison factors have tails $\Pr(D_a\ge e+1)=a^{-e}$ for $a\in P$. The fresh-prime inflated factors have tails $c_pu_{p,e}$, where $c_p=(1-\delta_p)^{-1}$. Let $N_p$ be the product of the auxiliary comparison factors and the earlier fresh factors. Distinctness gives at most one row per word and current exponent. After the pure-row deletion, the scalar charge at $p$ is bounded by

$$
\frac{c_p}{p-2}\,\mathbb E(N_p-1-(p-2)\delta_p)_+.
$$

There is no terminal head charge because every remaining terminal row contains a fresh prime. The final law still gives the full fibre over each $y\in R$ to the terminal union, so the total charge bounds $\Pr_y(R)$. Absent primes can be included as zero-row stages before monotonically padding the comparison catalogue. [DLLY distortion and comparison](https://arxiv.org/html/2611.15110v1)

The finite scalar replay through 500,000 uses the full first and third moments and writes each call as its affine part plus a put. Capping the four auxiliary factors at 16 and later factors at eight in the put alone gives an upper bound. Above the cutoff, all thresholds equal $1/2$, the cubic hinge coefficient is $32/27$, and the third-moment growth is bounded by $1+15/(p-1)$. The indexed prime-tail bound uses $\log(\pi(500000)-1)>10$ and the correction from $(p-1)^{-3}$ to $(p-2)^{-3}$. [DLLY, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

For the joint correction, the maximum hit fraction at comparison state $n$ is $(n-1)/(p-2)$, so the true local inflation cap is $\kappa_p=1/(1-\min((n-1)/(p-2),\delta_p))$. With the decreasing tails $u_{p,e}$, the summation-by-parts comparison and the positive common lower kernel give the finite joint discount for this same schedule. The replay retains corrections through 3,000, using the future through 12,000 to lower-bound their values. The formula for the correction and its conditioned-cap proof are the same as in the seven-free comparison, with the four uniform auxiliary factors as the initial law. [Joint correction and conditioned caps](Seven-free-forces-81.md) · [DLLY §3](https://arxiv.org/html/2611.15110v1#S3)

| Directed bound | Fresh primes at least 53 | Fresh primes at least 59 |
| --- | ---: | ---: |
| Scalar finite sum and infinite tail, upper | $834114284094123803983093/10^{26}$ | $248274322883310014738583/25000000000000000000000000$ |
| Same-schedule joint discount, lower | $326644535359500964233/10^{23}$ | $518975609724741751067/10^{23}$ |
| Total terminal rescue, upper | $507469748734622839750093/10^{26}$ | $118530420452124576971833/25000000000000000000000000$ |

The respective totals are about $0.005074697$ and $0.004741217$, both strictly below the LP requirement. Hence an arbitrary-support terminal completion in this model needs at least one fresh prime below 53.

## Replay

Run from the output directory. The checker uses the Python standard library and the frozen threshold schedule. It imports arithmetic routines from `check_seven_free_unbounded_five.py`, `check_seven_free_put_discount.py`, and `check_seven_free_small_exponents.py` in the same directory.

```text
python -B -I -X utf8 check_agy_terminal_total_deficit.py
python -B -I -X utf8 check_agy_terminal_large_fresh.py
python -B -I -X utf8 check_agy_terminal_large_fresh.py --least-prime 59
```

[Full-support checker](check_agy_terminal_large_fresh.py) · [53 thresholds](agy-terminal-fresh53-schedule.json) · [59 thresholds](agy-terminal-fresh59-schedule.json)
