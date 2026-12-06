# Rolling coverage comparison for the cap-four donor

Every finite covering by moduli greater than one and coprime to 210,
with at most four distinct classes per numerical modulus, must use
**four distinct actual classes at each of moduli 11 and 13**. The earlier
comparison already forced four at modulus 11. Two new exact comparisons
exclude at most three at modulus 13, even after allowing four at 11.
All mixed moduli and prime exponents are allowed. Donor existence and
Erdős #7 remain open. [Earlier modulus-11 result](Cap-four-four-bare-eleven.md)

## A single cut at 13 already suffices

Assume at most three modulus-13 classes. The pure-coordinate conditioning
gives starter first moment $7/6$ and $D_{13}=116/13$. On the pinned
schedule $\delta_{13}=0$. Therefore the exact padded linear charge at 13
is $4(7/6-1)/D_{13}=13/174$. The ordinary two-branch upper through
16,000 with its independently charged remainder is
$U=79025760857403085999/78125000000000000000$.

Keep all later stages unscaled. An independent exact downward replay of
the ordinary, unscaled continuation, limited to powers at most two and
primes from 17 through 3,000, yields the no-past lower bound
$v=1830538003974632442591/10^{22}$. Allowing the omitted positive columns
and stages increases the ordinary continuation function. The lower value
therefore applies to every child at 13 in the padded upper comparison
through 16,000. The cut at 13 replaces the linear contribution by
$(1-v)13/174$. The updated upper is

$$
U-\frac{13}{174}v
= \frac{115750983450960753974403}{116000000000000000000000} < 1.
$$

This calculation uses no recursively scaled continuation. The
independent lower checker evaluates each of the two normalized branches
directly and rounds each result downward. [Standalone earlier comparison and inputs](S4-bare13-after-four-bare11.md)

## Why the baseline can be used at every stage

Fix a finite prefix of exterior primes. Work on the genuine measure that
conditions away pure powers and applies the prescribed distortion to the
remaining current-prime rows. At any physical prefix history, bound the
conditional probability of a hit at a later stage by its padded
continuation value. The padding retains all admissible mixed labels, using
four slots per numerical modulus. In every history, the padded continuation
contains the slots having zero exponents in every already processed
coordinate. Those slots give the same deterministic lower baseline for the
continuation value on every child. The baseline is a bound on the
comparison function, and expresses no lower bound on physical coverage.

Let $H_p$ indicate a hit at this stage, let $\Phi$ be the next-stage
continuation, and let $v_p\in[0,1]$ be a certified lower bound for $\Phi$
on every child. The conditional union bound uses

$$
\mathbb E[H_p+(1-H_p)\Phi]
\ \le\ \mathbb E[\Phi]+(1-v_p)\mathbb E[H_p].
$$

Thus the current hinge is scaled by $\beta_p=1-v_p$. The physical
distortion and its improved density $\kappa$ stay the same. In
Lemma 3.2, scale the compensation allowance to $\beta_p/c$. With
$g(a)=c(a-\delta)_+$ the resulting comparison is

$$
\beta_p g(a)+\max\{K_\kappa\Phi,\
 K_c\Phi-(c-\kappa)\beta_p/c\}.
$$

The monotonicity and directional convexity proof of the lemma applies
with this nonnegative allowance. The left derivative in the stage-load
variable is at most $\beta_p c$, which matches the upper-side slope.
The normalized kernels are positive. Taking the physical conditional
expectation at each stage therefore propagates the bound. [Dai, Li, Li
and Yi, Lemma 3.2](https://arxiv.org/html/2611.15110v1#S3.SS2)

## Directed recurrences

Use a lower comparison with every virtual exponent limited to $E$ and
the same later-stage weights already fixed in the infinite upper
comparison. The lower load is
$4(n-1)(1-p^{-E})/(p-5)$ and the truncated positive geometric law puts
all remaining mass at factor $E+1$. This only deletes nonnegative
columns from the no-past catalogue. It thus gives a valid directed
lower bound for the next-stage comparison at $n=1$. Taking the value
rounded down and clipped into $[0,1]$ produces the single $\beta_p$
used by both recurrences at the current stage.

The infinite upper keeps all exponent columns, uses the actual
comparison load $4(n-1)/(p-5)$, and sums the full geometric mass and
first moment beyond the last finite state. At states above every
remaining hinge threshold the continuations are affine. Both affine
coefficients round outward, down in the finite lower and up in the
infinite upper. The starter at 11 has its full geometric law. The
scalar sum strictly beyond the chosen prefix is charged independently
once, from the same starter and threshold schedule, along with the
unconditional infinite cubic-moment tail. [Earlier recurrence and tail](S4-three-bare-11-joint.md)

## Hosted results

| Cap at 13 | Prefix | Rolling exact upper |
| ---: | ---: | ---: |
| 3 | 3,000 | 9893114476218345805877/10000000000000000000000 |
| 4 | 3,000 | 5201123603799692870813/5000000000000000000000 |
| 4 | 6,000 | 10369876951838128061739/10000000000000000000000 |
| 4 | 16,000 | 2586034510858107796779/2500000000000000000000 |

The rolling calculation excludes three or fewer classes at 13 and leaves the saturated case open. It independently checks the same class-count implication as the single-cut calculation, using a different treatment of the early-stage coverage union.

## Mixed classes in the saturated case

The four tested mixed moduli are 143, 187, 221, and 2431. None appears in a selected no-past baseline, since each uses 11 or 13. Thresholds at 13 and 17 both equal zero. Therefore removing a padded slot ending at one of those primes changes its linear charge by the unscaled slot cost times that stage's rolling coefficient $\beta_p$, with the later-law and baseline values preserved. The resulting necessary counts are at least **two actual classes modulo 143** and at least **one actual class modulo 187** whose prime-coordinate digits survive the bare classes. Any row with a digit occupied by a bare class is already empty after pure conditioning and counts as a missing slot. Conversely, the higher pure powers have total Haar mass at most $4/[p(p-1)]<1/p$ on an axis, so a first digit missed by the bare classes has positive remaining mass. If there are exactly two effective 143 classes, all four slots at both 187 and 221 must be effective. If there is exactly one effective 187 class, all four slots at 143 and 221 must be effective, as well as at least three at 2431. The exact receipt gives the conditional four-label inequalities.

## Replay

The three exact Python checkers and pinned schedule are included in the replay archive. Pass the schedule JSON filename as the first argument. To reproduce the shorter rolling result, give the k=3 checker the options --depth 2 --prefixes 3000. The k=4 checker defaults to the three reported cutoffs. All three checks ran on the authorized Google Colab CPU runtime.

[Replay archive](S4-saturated-rolling-replay.zip) · [Exact hosted receipt](S4-saturated-rolling-Colab.json)
