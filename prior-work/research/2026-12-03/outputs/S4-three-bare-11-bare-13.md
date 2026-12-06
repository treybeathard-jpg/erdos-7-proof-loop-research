# Bare modulus 13 when a cap-four donor has three modulus-11 classes

The fixed-schedule calculation excludes all cases with at most three
distinct modulus-11 classes and at most three distinct modulus-13 classes.
The class count is by numerical modulus. The hypothesis is a finite covering
by moduli greater than one and coprime to 210, with at most four distinct
residue classes per modulus. All prime exponents and mixed moduli are allowed.

| Cap on modulus-13 classes | Exact upper bound | Excluded by this calculation |
| ---: | ---: | :---: |
| 0 | $273641486324637984121/312500000000000000000$ | Yes |
| 1 | $9040457727754562949773/10^{22}$ | Yes |
| 2 | $1875524959825360877121/2000000000000000000000$ | Yes |
| 3 | $9784550574920897709277/10^{22}$ | Yes |
| 4 | $1028538229897520779473/10^{21}$ | Inconclusive |

The cap-three upper is approximately $0.9784550574920898$, with positive
margin $215449425079102290723/10^{22}$. Thus the fixed schedule already
forces four actual modulus-13 classes whenever the modulus-11 count is
at most three. This uses the same upper mass budget even if fewer than
three modulus-11 classes occur.
This receipt records the fixed schedule only.

## Comparison

Condition independently on avoiding all pure prime-power rows. At 11 their
union has Haar mass at most $3/11+4/(11\cdot10)=17/55$, so the cylinder
caps are $(55/38)11^{-e}$. At 13, under the hypothesis of at most $k$
bare classes, the analogous Haar mass is at most
$k/13+4/(13\cdot12)$. Thus use the denominator
$D_{13}=(152-12k)/13$, and $D_p=p-5$ for $p\ge17$.
The cylinder bounds at these axes are
$\eta_p p^{-e}$ with $\eta_p=(p-1)/D_p$.

If the preceding nested comparison has $n$ divisor words, the padded
one-stage load is $4(n-1)/D_p$. The empty word corresponds to pure
powers already removed. The other words have up to four rows at each
positive $p$-depth, so summing the cap over all depths is safe. The
nested $p$-factor has tails
$\Pr(X_p\ge e+1)=c_p\eta_p p^{-e}$ for $e\ge1$,
where $c_p=(1-\delta_p)^{-1}$. The 11 starter uses $c_{11}=1$.
These tails give the full first and third moments. The same $D_p$
also determines the pointwise density factor
$[1-\min(\delta_p,4(n-1)/D_p)]^{-1}$ for the forward
joint-saving calculation. [Dai, Li, Li and Yi, Theorem 2.6 and Section
3](https://arxiv.org/html/2611.15110v1#S3)

The numerical calculation preserves the reported AGY threshold schedule.
It rounds the finite scalar charge up through 300,000 and rounds the
continuation-based saving down through 3,000, using backward continuations
through 12,000. The scalar put charges omitted factor mass at the maximum
possible put. The saving keeps only terms whose contribution is safely
bounded below. Both calculations use the same starter, transition law
and schedule in each case. After 300,000, use $\delta_p=1/2$, the cubic
hinge coefficient $2048/27$, and third-moment growth at most
$1+15/(p-1)$. Lemma 2.10 bounds the entire infinite tail from the
rounded full third moment, with the same coefficient as in the prior
AGY certificate. [Dai, Li, Li and Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

The $k=4$ endpoint restores $D_{13}=8$. The checker requires the
original scalar, joint saving, tail, and corrected upper to match
exactly before reporting the smaller caps. [AGY public record
#1185195](https://lefttosolve.com/api/desk/board?problem=Erdos7.erdos_7&since=1185194)

## Replay

Run the standalone Python checker. The attached receipt is the completed
Google Colab CPU run. It reproduces the original cap-four value before
the four smaller caps and exited 0 after 335.333 seconds in Python 3.13.18.
The runtime was released. Astra reviewed the changed parameter and the
directed arithmetic. [Standalone exact checker](check_s4_three_bare_11_bare_13.py) · [Hosted receipt](S4-three-bare-11-bare-13-Colab.json)
