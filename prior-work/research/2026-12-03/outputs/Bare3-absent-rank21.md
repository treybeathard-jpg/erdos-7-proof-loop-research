# Excluding rank at most 21 when bare modulus 3 is absent

If a finite covering by distinct odd moduli greater than one contains no original modulus 3, its least common multiple $Q$ must have **at least 22 distinct prime divisors**. A new fixed schedule gives a directed exact upper bound of $993568050649228033/10^{18}<1$ for the 21-block comparison. This uses absence of the bare row even though $3\mid Q$. [Exact checker](check_bare3_absent_rank21.py) · [Machine-readable schedule and receipt](Bare3-absent-rank21.json)

## From the cover to the scalar comparison

Dai, Li, Li and Yi give $45\mid Q$, so the first actual prime is 3. In Schroeder’s safe-fibre normalization the alphabet of an actual prime $P$ has $\theta=(P-1)$ times the Haar mass surviving the pure $P$-power rows. A depth-$j$ prefix then has conditional probability at most $\beta_P(j)/\theta$, where $\beta_P(j)=(P-1)P^{-j}$. The missing bare modulus 3 means the pure rows remove at most $\sum_{j\ge2}3^{-j}=1/6$ of that axis. Thus $\theta\ge5/3$ there, and both denominator bounds in the normalized one-fibre inequality can use $q_3=5/3$. No prime-base weights change. [Dai–Li–Li–Yi, Theorem 1.1](https://arxiv.org/html/2611.15110v1#Thmtheorem1) · [Schroeder, Lemmas 2.2 and 5.1](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf)

For each later sorted actual prime $P$ use its reference prime $p\le P$ and the usual $q_p=p-2$. The normalized prefix bound uses the decreasing ratio $\beta_P(j)/(P-2-z)$ for $z=\min(t,L)$, while the ending load $L$ keeps the actual $\beta_P$ weights. The capped-gain lift allows real $q$ and $t$ with $0\le t$ and $q-t\ge1$. The full-type injection still gives ending load at most $K-1$ for $K$ preceding types, and the continuation after retaining depths through $j$ uses at most $K(j+1)$ types. These are the inputs to the scalar envelope. A cover forces value at least one. Supports shorter than 21 can be padded by zero-height axes. [Schroeder, Theorem 4.1, Propositions 6.2 and 7.2, and equation (26)](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf)

## Fixed schedule and exact replay

Use the first 21 odd primes in increasing order, with the leftmost operator outermost. The thresholds in order are

```text
0, 0, 1, 2, 3, 5, 5, 7, 11, 11, 15, 15, 15, 19, 23, 23, 31, 31, 31, 35, 47
```

The checker starts at zero and represents each continuation by its values below $K=48$ and an affine function $aK+b$ from 48 onward. At each small state it sums the full gain using the exact geometric completion $aK/p^D$, with $D=\lfloor47/K\rfloor$. At $K\ge48$ both branches use denominator $c=q-t$, so the new affine coefficients are $a+(1+a)/c$ and $b-(1+t)/c$. Each small value and each affine coefficient is rounded separately toward $+\infty$ in units of $10^{-18}$. Schroeder’s nonnegative mixture for each branch preserves pointwise upper bounds and applies with $q_3=5/3$, since $c\ge1$. Therefore the finite table and affine tails bound the infinite-depth composition at every stage. [Schroeder, equations (26) and (29)–(31)](https://michaelschroeder.ai/research/EightPrimeSupport/eight_prime_support_zenodo_v6.1.pdf)

The exact margin is $6431949350771967/10^{18}$. The rank conclusion and $45\mid Q$ imply $Q\ge3\prod_{p\text{ among the first 22 odd primes}}p=400596773533913777033436026989185$. The bounded search used floating point to select one schedule. The proof relies on the exact replay, which uses Python’s standard library and exits 0. This receipt covers one exact implementation and the single bare-3-absent branch. [Machine-readable receipt](Bare3-absent-rank21.json)

```powershell
python -B -I -X utf8 outputs/check_bare3_absent_rank21.py
```

Checker SHA-256 `c5258fa6dfc0fe8423aad1821d4a65d9a8e5ec65a687899a84439a4d8a6dfada`. JSON SHA-256 `f8be2331f55b5a1dadb2c54dceceba3c7dc8bcd438facb9bff4d099ab8ae53c0`.
