# A full two-branch replay forces four classes modulo 11

Every finite covering with moduli greater than one and coprime to 210
and at most four distinct classes per numerical modulus must use four
distinct classes of modulus 11. With at most three such classes, a
direct two-branch bound on the optimized schedule is

$$
\frac{9758877162884851786593
      +63239607205057599571
      +25345581087027804753}{10^{22}}
= \frac{9847462351176937190917}{10^{22}} < 1.
$$

The three terms pay the joint prefix through 16,000, the remaining
scalar stages through 300,000, and the infinite tail. This assumes no
restriction on the number of modulus-13 classes beyond the donor's
cap-four hypothesis, and allows all higher prime powers. It gives a
necessary condition on the proposed donor. Erdős #7 and existence of
such a donor remain open.

The primary replay on the optimized schedule gives
$4934557451465986696313/(5\cdot10^{21})<1$ using a lower bound on the
joint credit. This replay evaluates the two branches directly backward
on the same frozen schedule. The scalar upper and infinite tail are
shared regression values. [Primary comparison and schedule](Cap-four-four-bare-eleven.md)

| Threshold schedule | Full joint prefix | Exact total upper |
| --- | ---: | ---: |
| Original | 12,000 | $10263436275516710948243/10^{22}$ |
| Original | 30,000 | $1281878242664524468433/(125\cdot10^{19})$ |
| Optimized | 16,000 | $9847462351176937190917/10^{22}$ |

## Positive continuation and exact overflow

Let $n$ be the preceding divisor count, $D=p-5$, $\eta=(p-1)/D$,
$c=(1-\delta)^{-1}$ and $a=4(n-1)/D$. The reference charge is
$g(a)=c(a-\delta)_+$. For a continuation value $f$ the normalized kernel is

$$
K_\rho f(n)=\left(1-\frac{\rho\eta}{p}\right)f(n)
 +\frac{\rho}{D}\sum_{m=2}^{\infty}
       \frac{(p-1)^2}{p^m}f(nm).
$$

Put $\kappa=[1-\min(a,\delta)]^{-1}$. In the backward recursion take

$$
g(a)+\max\{K_\kappa f(n),\ K_c f(n)-(c-\kappa)/c\}.
$$

This is the two-branch comparison in Lemma 3.2 with
$\vartheta=1/c$. Replacing $p^{-e}$ by $\eta p^{-e}$ preserves the proof:
the continuation coefficient in the affine kernel is multiplied by the
positive constant $\eta$, and the kernel weights still sum to one.
The proof uses increasing, directionally convex continuations before the
finite scalar evaluation. Every padded weight column in this case is a
nonnegative multiple of the preceding divisor count. [Dai, Li, Li and Yi,
Theorem 2.6 and Lemma 3.2](https://arxiv.org/html/2611.15110v1#S3.SS2)

Once $n$ exceeds every hinge threshold in the chosen prefix, all current
and subsequent hinges are affine and all factors leave $n$ in that
region. For a finite state $n$ let $j$ be the first multiplier, at least
two, entering that affine region. The checker sums the multipliers
$2,\ldots,j-1$ explicitly. For $m\ge j$ their weights proportional to
$(p-1)^2p^{-m}$ have total $(p-1)p^{-(j-1)}$ and conditional mean
$j+1/(p-1)$. These two exact terms evaluate the full affine remainder.
The tail calculation at the 11 starter uses its own $\eta=55/38$.

Finite states, affine coefficients, and the starter expectation round
upward at scale $10^{22}$. Each branch is monotone in the supplied
continuation values. The affine comparison weights are nonnegative in
both branches, including their coefficient at multiplier 1. The
unconditional scalar remainder only sums stage payments beyond the
chosen split, while preserving the full starter and all preceding factor
transitions. The original infinite-tail coefficient is unchanged.

## Varying only the threshold at 13

Write $c=1/(1-\delta_{13})\in[1,2]$. At $n\ge2$ the load
$(n-1)/2$ is at least $1/2$, so $\kappa=c$ and the entire 13-stage
comparison is affine in $c$. At $n=1$, let $B$ be the coefficient of
$\rho$ in $K_\rho f(1)$. The only nonlinear contribution at 13 is
$\max(B,cB-1+1/c)$, weighted by the starter mass at 1. The remaining
scalar suffix and cubic moment are affine in $c$ before rounding, because
the law at 13 is a mixture of the two endpoint laws. The endpoint
upper bounds therefore give a valid upper line on the whole interval.

Combining these expressions yields a convex upper envelope. Its affine
supporting lines bound its minimum from below. Evaluating the actual
envelope at $c=1$ provides an upper for the minimum. With the old
schedule from 17 onward and prefix cutoff 12,000, the minimum lies in

$$
\left[
\frac{10263436275516710948241}{10^{22}},
\frac{10263436275516710948242}{10^{22}}
\right].
$$

The selected threshold is $\delta_{13}=0$. The lower endpoint concerns
this computed upper envelope. This comparison leaves the saturated
case open on the old schedule.

## Reproduction

All three recorded comparisons completed on hosted Google Colab CPU
runtimes and the runtimes were released. For the optimized replay,
extract the independent checker and the schedule file
**s4-k4-late-refined.json** from the primary packet into the same
directory. Pass the schedule filename as the checker's sole argument.
It must match SHA-256
**1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a**.
The missing-prime default is exactly $1/2$. The original and
threshold-13 checkers need no schedule input.
[Independent replay files](S4-three-bare-11-joint-replay.zip) ·
[Hosted exact receipts](S4-three-bare-11-joint-Colab.json) ·
[Primary schedule archive](Cap-four-four-bare-eleven-replay.zip)
