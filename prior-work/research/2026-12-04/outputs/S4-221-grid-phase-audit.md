# Integrated phase debit on the three pure-17 caps

This check keeps four effective classes at each of 187 and 221. It permits up to four effective classes at 143 and 2431. Let $a_r,b_r$ count the 187 and 221 classes supported on first digit $r$ modulo 17. Write $K=\sum_r a_rb_r$ and $c=K+4-b_{2431}$. The cutoff, thresholds and continuation law are those of the anchored 16,000 rolling comparison.

## The debit applies to the physical union integral

On a digit $r$, the union of the selected families has probability $(x_r+y_r-x_ry_r)z_r$, where $x_r,y_r,z_r$ are its physical 11-strip, 13-strip and 17-slice probabilities after product pure conditioning. This expression is increasing in the three arguments on $[0,1]$. The respective caps $a_ru_{11},b_ru_{13},u_{17}$ also lie in that cube. Substitution and then summation give

$$
\nu(E_{187}\cup E_{221})
\le 4u_{11}u_{17}+4u_{13}u_{17}-K u_{11}u_{13}u_{17}.
$$

Every other stage-17 row can use its ordinary positive cylinder bound. Leaving out absent effective 2431 slots removes a further $(4-b_{2431})u_{11}u_{13}u_{17}$ from that linear padding.

At zero distortion the physical stage-17 union integral enters the upper with coefficient $\beta_{17}$. The earlier stage uses the corrected pointwise floor $J\ge v_{13}$ on the positive compared continuation, with all padded head-free columns. Substituting the union integral preserves those columns. Thus the exact unrounded comparator differs from its full-count version by at least $c w_{2431}$, where $w_{2431}=\beta_{17}u_{11}u_{13}u_{17}$. The archived directed ordinary upper bounds that exact comparator. Alternatively, starting from the already-directed branch with the 2431 count reduced, subtract only $K w_{2431}$.

The phase debit is a geometric bound on the integrated physical union. A genuine missing 2431 slot is an inventory change with two active virtual triggers. The argument never identifies each crossing pair with a fictitious missing slot inside a virtual stage history. There is no hinge clipping in this phase substitution because $\delta_{17}=0$. [Corrected baseline and coupled union](S4-coupled-slice-audit.md) · [Branch-native slot recurrence](S4-221-branch-native-audit.md)

## Exact boundary checks

| Pure 17 union cap | First excluded $c$ | Last retained upper | First excluded upper |
| ---: | ---: | ---: | ---: |
| $13/68$ | 7 | $3936258874589898893407121/3932500000000000000000000$ | $982929185080447301457271/983125000000000000000000$ |
| $217/1156$ | 6 | $167962847233117680790502873/167846250000000000000000000$ | $111846537684482012712290867/111897500000000000000000000$ |
| $3741/19652$ | 7 | $11383449017271241498573434671/11376365000000000000000000000$ | $1624331749890914928781843963/1625195000000000000000000000$ |

The closest decision gap is over $0.00019$. Rounding differences on the scale $10^{-22}$ cannot change these classifications. For the three caps in order, the number of unexcluded multisets of 17-slice count pairs at $b_{2431}=0,1,2,3,4$ is

| Cap | 0 | 1 | 2 | 3 | 4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $13/68$ | 50 | 61 | 83 | 87 | 95 |
| $217/1156$ | 34 | 50 | 61 | 83 | 87 |
| $3741/19652$ | 50 | 61 | 83 | 87 | 95 |

The phase counts come from the 109 multisets of pairs summing to four in each coordinate. The bound concerns the same 4-by-4 family throughout, and does not require fixed 187/221 row phases beyond their 17 digits. The remaining profiles require a covering completion.
