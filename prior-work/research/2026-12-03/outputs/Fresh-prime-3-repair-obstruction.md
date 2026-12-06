# A fractional repair that cannot be made integral

There is a partial odd covering whose holes admit fractional repair with the full depth-five inventory, even though no integral repair works at any finite depth. The depth-five period is divisible by 45 and has nine distinct prime factors. The obstruction follows from a forced overlap among four labels.

## The capacity test

Let $H\ne\varnothing$ be the holes modulo $M$, where $3\nmid M$. For a probability weight $w$ on $H$, write $c_d(w)$ for the maximum $w$-mass of a residue class modulo $d$. Put $\kappa(H)=\min_w\sum_{d\mid M}c_d(w)$. The minimum exists because $H$ is finite.

On $H\times\mathbb Z/3^J\mathbb Z$, equip the second coordinate with uniform measure. A residue class with label $3^j d$ has product mass at most $c_d(w)/3^j$. If at most one residue per label covers all holes, the union bound gives

$$
1\le \kappa(H)\sum_{j=1}^J3^{-j}
  =\kappa(H)\frac{1-3^{-J}}2.
$$

Thus every finite repair requires $\kappa(H)>2$.

## A fractional repair at depth five

Let $M=15{,}372{,}392{,}035=5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot37\cdot257$. Fix the old row $0\bmod d$ for every divisor $d>1$ of $M$. The holes are exactly the units modulo $M$, and no repair label $3^j d$ occurs among the old labels. For each $d\mid M$, the $\varphi(d)$ unit residue classes partition $H$. Their largest $w$-mass is at least $1/\varphi(d)$, and uniform measure attains that bound simultaneously. Thus

$$
\kappa(H)=\prod_{q\mid M}\frac{q}{q-1}
  =\frac{3074478407}{1528823808}
  \quad\text{and}\quad
  2<\kappa(H)<2+\frac1{90}.
$$

At every label $3^j d$, assign weight $1/(\varphi(d)3^j)$ to each CRT phase with a unit residue modulo $d$ and any residue modulo $3^j$. Each label has total weight one. Each point of $H\times\mathbb Z/243\mathbb Z$ receives total weight

$$
\kappa(H)\frac{121}{243}
  =\frac{372011887247}{371504185344}>1.
$$

Depth five is minimal for fractional repair. Under uniform $H\times\mathbb Z/3^J\mathbb Z$, each phase at label $3^j d$ covers mass at most $1/(\varphi(d)3^j)$. Averaging any fractional assignment bounds its minimum point load by $\kappa(H)(1-3^{-J})/2$. At $J=4$, that is less than $(2+1/90)40/81<1$, and the bound decreases at shallower depths.

## Why every integral repair fails

At any depth $J\ge1$, the total mass budget of all labels is $\kappa(H)(1-3^{-J})/2$. Consider the labels $3,15,21,33$. If any is unused or uses a nonunit exterior phase, it contributes zero and wastes at least $1/(3\cdot10)=1/30$ of that budget. Otherwise, two of these four rows must share the same residue modulo three. Their exterior labels are coprime, so on the units their conditions are independent. Their intersection has mass at least $1/(3\cdot6\cdot10)=1/180$. The union bound can subtract that one intersection even when the other rows overlap it.

In either case every finite integral repair covers mass at most

$$
\frac{\kappa(H)}2-\frac1{180}
  =\frac{15287457379}{15288238080}
  =1-\frac{780701}{15288238080}<1.
$$

Adding any finite number of sufficiently large exterior primes preserves the example. It suffices to choose new primes with reciprocal sum less than $1-\kappa(H)/(2+1/90)$. The inequality $\prod_q(1-1/q)\ge1-\sum_q1/q$ then keeps the new capacity in the required interval. The same proof applies to the old rows at the enlarged period, with every new residue class defined by $0\bmod d$ as before.

## Independent example with prime five absent

Let $M=3{,}909{,}612{,}711{,}980{,}232{,}366{,}109$ be the product of the primes from 7 through 61. Fix the old row $0\bmod d$ for every divisor $d>1$ of $M$. The holes are precisely the units modulo $M$, and all the proposed repair labels are unused. For each $d\mid M$, the $\varphi(d)$ unit residue classes partition $H$. Uniform measure attains the lower bound $c_d(w)\ge1/\varphi(d)$ simultaneously, so

$$
\kappa(H)=\prod_{q\mid M}\frac{q}{q-1}
  =\frac{5855632691117327}{2889476997120000}>2.
$$

For each repair label $3^j d$, assign weight $1/(\varphi(d)3^j)$ to each CRT residue with a unit residue modulo $d$ and any residue modulo $3^j$. Each label uses total weight one. At each point of $H\times\mathbb Z/81\mathbb Z$, this assignment gives weight

$$
\kappa(H)\frac{40}{81}
  =\frac{5855632691117327}{5851190919168000}>1.
$$

Depth four is minimal for fractional repair. Averaging any fractional assignment over uniform $H\times\mathbb Z/3^J\mathbb Z$ bounds the minimum point load by $\kappa(H)(1-3^{-J})/2$, since each label has total phase weight at most one. At depth three that bound is $76123224984525251/78015878922240000<1$. The same bound decreases at shallower depths.

An integral repair would combine with the fixed old rows to give a finite covering by distinct odd moduli greater than one. Every modulus would divide $3^J M$, so their least common multiple would be coprime to five. Dai, Li, Li and Yi prove that the least common multiple of any finite distinct odd covering must be divisible by 45. This rules out an integral repair using the depth-four labels and at every other finite depth. [Dai, Li, Li and Yi, Theorem 1.1](https://arxiv.org/html/2611.15110v1#Thmtheorem1)

An independent finite calculation also rules out every family with distinct moduli greater than one dividing $3^J M$. Condition away the pure powers of three, then apply distortion with threshold $3/10$ along the fifteen remaining coordinates. The squarefree coordinate $q$ gives at most one stage row per preceding divisor and each row occupies $1/q$ of the fibre. The increasing convex comparison bounds the sum of stage charges by $31170668260251313272672906487087528/94622807407007753505730569222218061<0.33$, so some mass survives. [Lemma 2.1, Theorem 2.6 and Corollary 2.13](https://arxiv.org/html/2611.15110v1)

These examples refute sufficiency of the scalar capacity test for prescribed old covers with full repair inventories. Odd distinct covering existence remains open. The accompanying Python checker verifies the arithmetic with exact rational operations. The December 1 vault notes already document fractional gaps for selected physical repair palettes.
