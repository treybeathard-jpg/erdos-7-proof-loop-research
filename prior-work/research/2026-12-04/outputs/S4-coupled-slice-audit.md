# Coupled 17-slice comparison with the corrected continuation baseline

The independently blinded AGY derivation supplied a stronger product-measure estimate for the 187 and 221 classes of the cap-four donor. With two effective classes at 143 and four at each of 187 and 221, let $a_r,b_r$ count the classes of the latter two families on first digit $r$ modulo 17, and set $K=\sum_r a_rb_r$. Under the corrected archived comparison, the necessary placement condition is

$$K\le b_{2431},$$

where $b_{2431}$ is the number of effective 2431 classes. The condition allows every higher mixed and pure power. The archived rolling certificate and the corrected pointwise comparison remain premises. [Blind AGY derivation](../work/donor-blind-agy/blind-report.md)

## Why the compared continuation is needed

The lower $v_{13}$ comes from a virtual no-past law on 17. The physical expected following reward can be smaller. For example, consider the reward $1/2$ times the indicator of one effective first digit. With four bare classes and no deeper pure classes, the selected digit has physical probability $1/13$, yielding reward expectation $1/26$. The virtual tail probability cap $4/51$ yields expectation $2/51$, which is strictly larger. Truncating the virtual exponent at two retains its depth-one probability. This is a counterexample to making the physical expectation inherit a lower bound from that virtual comparison.

Fix the physical 11–13 history $x$. Apply the positive weighted-column comparison to the following reward $\Phi_{19}$ over the 17 coordinate, obtaining the upper $J(x)\ge\mathbb E_{\rm physical}[\Phi_{19}\mid x]$. Keep the archive's full padding of the head-free suffix words. Those columns remain present in $J(x)$ for every physical history and dominate the no-past continuation used at $n=1$ after 13. At that virtual state the 17-stage hinge is zero, because there are no stage-17 mixed rows with both earlier exponents zero. The lower finite-depth recurrence for $v_{13}$ therefore lower-bounds $J(x)$ itself. Both arguments use the same frozen zero thresholds at 13 and 17. [Pointwise continuation derivation](S4-head-deficit-three-bare17.md)

Consequently the rolling prefix can be bounded by $\mathbb E[J]+\beta_{13}\nu(H_{13})+\beta_{17}\nu(H_{17})$, with the two head hit probabilities evaluated on the physical pure-survivor law and $J$ evaluated by the upper comparison. Every exterior continuation and tail term stays in the archived calculation.

## Coupling mass loss and overlap

On a surviving first-digit 17 slice, let $x_r$ be the physical 11-strip mass selected by the 187 classes, $y_r$ the 13-strip mass selected by the 221 classes, and $z_r$ the slice's 17 mass. Their union on this slice has probability $(x_r+y_r-x_ry_r)z_r$. The strip caps are $a_r u_{11}$ and $b_r u_{13}$, and the slice cap is $u_{17}$. The union expression is increasing in each argument on $[0,1]^3$ and all three caps lie in $[0,1]$. Applying the caps directly to this expression keeps the reduction in linear charge when the overlap loses physical mass. It gives the actual upper

$$
\nu(E_{187}\cup E_{221})
\le 4u_{11}u_{17}+4u_{13}u_{17}-K u_{11}u_{13}u_{17}.
$$

Here $E_{187}$ and $E_{221}$ are the physical unions on the three pure-survivor axes. Summing over the remaining stage-17 rows by the usual cylinder caps then gives

$$
1\le
\frac{130781226504295195534543}{130000000000000000000000}
-(K+4-b_{2431})\frac{4542134268109687578037}{3646500000000000000000000}.
$$

The upper is below one when $K+4-b_{2431}\ge5$. At the boundary $K=5$ with all four 2431 slots, it is $72914054642098635937074923/72930000000000000000000000$. For all eight classes on the same 17 digit it is $71914785103114504669906783/72930000000000000000000000$.

## Remaining phase profiles

The independent replay enumerates all 4,140 partitions of the eight labeled rows by their 17 digits, then collapses each partition to a multiset of pairs $(a_r,b_r)$. All 109 resulting multisets fit within the number of surviving 17 digits, since they use at most eight. The arithmetic excludes the following counts for each effective 2431 inventory.

| Effective 2431 classes | Largest remaining $K$ | Remaining profiles | Excluded profiles |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 25 | 84 |
| 1 | 1 | 34 | 75 |
| 2 | 2 | 50 | 59 |
| 3 | 3 | 61 | 48 |
| 4 | 4 | 83 | 26 |

These are restrictions on phase profiles. In particular, no common 17 digit at all between the two families gives $K=0$ and remains possible. A profile passing the inequality still needs a covering completion.

## Receipts

Native command from the workspace, exit 0.

```powershell
$archive = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply'
python -B -I -X utf8 work/check-donor-coupled-slice.py "$archive/outputs/S4-saturated-rolling-Colab.json" "$archive/work/sol_analytic/s4-four-11/s4-k4-late-refined.json"
```

- [Exact native replay](S4-coupled-slice-native.json), SHA-256 `260abfd0767bf7dbec3a366cd58cf5565ce77511f9b926eb80844f4b9d7071a1`
- [Independent exact checker](../work/check-donor-coupled-slice.py), SHA-256 `6722b5b110e0ba01e571373162b759d6eb3fa5d75dd57300b88a079db925b37f`
- [Frozen rolling receipt](../../2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S4-saturated-rolling-Colab.json), SHA-256 `7076fb9d495f20015a5090e268cda3a380b0001e1f39015e23b346f65ee7606b`
- [Frozen schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`

The replay checks 9,261 rational monotonicity instances and the physical-expectation counterexample. The donor and Erdős #7 remain open.
