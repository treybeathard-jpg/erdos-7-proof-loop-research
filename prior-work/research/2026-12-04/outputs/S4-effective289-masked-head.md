# Masked head placement with three effective classes at 289

Assume a cap-four donor has four bare classes at 17, exactly three effective classes at 289 and no effective square-class cluster at 121 or 169. The fixed rolling comparison then needs four effective classes at each of 143, 187, 221 and 2431, and those sixteen squarefree classes must be pairwise disjoint. It also limits what these rows can cover on the three square roots at 17. A square root here is a live first digit used by an actual class modulo 289, with multiplicity if several classes use the same digit.

For each live first digit $r$ at 17, let $t_r$ be the number of effective classes at 289 on that digit. Let $V_r$ be the union of the effective 187, 221 and 2431 classes on the $7\times9$ plane of live 11 and 13 digits at $r$, with every cell hit by a class at 143 removed. The placement condition is

$$\sum_r t_r |V_r|\le13.$$

In particular, a digit with two or more effective classes at 289 can support neither a row at 187 nor one at 221, since the corresponding strip has 9 or 7 cells. Across the digits used by the three square rows, at most one effective 187 or 221 row can occur. The count-three branch still has head placements satisfying both conditions.

## Physical bound and earlier hit mask

The archived comparison forces exactly four bare classes at both 11 and 13. Their balanced laws give each live first-digit pair probability exactly $1/63$. At 17 the ordinary reference is normalized Haar on the pure survivors, so its mass $z_r$ on a live digit satisfies

$$z_r\le \frac{1/17-t_r/17^2}{1-285/1156}=\frac{68}{871}(1-t_r/17).$$

The three classes at 289 are distinct and lie in live digits. Each deletes $1/17^2$ inside its own digit. Higher pure deletions, including shadows of the square rows, only improve the numerator bound. The total denominator floor still permits the full inventory of higher pure powers. [Four-bare-11-and-13 comparison](../../2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S4-saturated-rolling.md) · [Pure count comparison and input](S4-balanced11-13-effective289.md)

The pinned thresholds at 13 and 17 are zero. Use the same positive padded comparison $J$ of the post-17 reward. Its no-past lower floor $v_{13}$ stays valid because none of its columns are removed. If $H_{13}$ is the physical earlier hit and $H_{17}$ is the physical hit at 17, the original two-stage expression allows the charge $\beta_{13}\nu(H_{13})+\beta_{17}\nu((1-H_{13})H_{17})$ alongside the same compared continuation. Retain the earlier mask for the selected squarefree rows ending at 17. All other rows ending there use their ordinary positive padded bounds and all exterior terms remain the same. [Continuation-only baseline and earlier hit mask](S4-head-deficit-three-bare17.md)

Let $B$ be the set of effective 143 cells in the plane. The selected stage-13 charge is at most $\beta_{13}|B|/63$. The masked selected stage-17 charge is at most $\beta_{17}\sum_r z_r|V_r|/63$. The stage-17 part of the ordinary padded comparison for these exact three labels uses $4(9+7+1)=68$ cells at caps $1/7,1/9,68/871$. Thus an upper for the modified comparison is

$$U - \frac{\beta_{13}}{63}(4-|B|)
-w\left(68-\sum_r|V_r|+\frac{1}{17}\sum_r t_r|V_r|\right),
\qquad w=\frac{\beta_{17}}{63}\frac{68}{871},$$

where $U=10008973680575535634771/10^{22}$ is the directed count-three upper. The deductions compare two integrated expressions. In the exact comparison the selected padded linear charges contribute the displayed constants independently of $J$. Since their coefficients and the physical union cap are fixed before rounding, the same difference bounds the modified exact expression using the recorded directed $U$.

## Boundary and controls

Both $U-\beta_{13}/63$ and $U-w$ are strictly less than one. Therefore $|B|=4$ and $\sum_r|V_r|=68$. There are at most four rows per modulus, giving a total of at most 68 cell incidences with multiplicity. Equality requires all rows to be effective, and every such incidence to survive both the union and the earlier mask. This forces the pairwise disjointness. The remaining weighted cell loss is integral, and the two adjacent endpoints are

$$U-\frac{13}{17}w=\frac{8442308166312891682748819}{8442000000000000000000000}>1,$$
$$U-\frac{14}{17}w=\frac{78387670533741868839721277}{78390000000000000000000000}<1.$$

For a retained literal head, take $t_0=t_1=t_2=1$, each 143 row with 11 digit 0 and one of the 13 digits 0 through 3, four 187 rows with 11 digit 1 on 17 digits $0,3,4,5$, and four 221 rows with 13 digit 4 on 17 digits $6,7,8,9$. Put the four 2431 rows on 17 digit 0, with 11 digit 2 and 13 digits 5 through 8. The rows are pairwise disjoint and the weighted count is 13. The control at 14 uses two 221 strips at one square root, with all other squarefree head rows placed on the other live digits. The literal CRT checks also include one overlap between 187 and 2431, one between 143 and 2431, and higher pure 17 rows with bare and square shadows.

## Receipt and scope

```powershell
python -B -I -X utf8 work/private-root-balance/check-effective289-phase.py outputs/S4-balanced11-13-289-native.json outputs/S4-balanced11-13-289-phase-native.json
```

- Exit code `0` on Windows Python `3.13.17`. The checker passed 1,204 literal plane comparisons and tested four head configurations against finite physical 17-axis rosters.
- [Checker](../work/private-root-balance/check-effective289-phase.py), SHA-256 `52cb7156726913532f862b5598c918ade5108fd348d50fd4726b5d3ea2c9f7f8`.
- [Receipt](S4-balanced11-13-289-phase-native.json), SHA-256 `b7bff1055b8ea48f79932888eb52ac9ead0287dcd41ce34b277c349972075ddf`.

The arithmetic and finite geometry are exact. The covering implication is conditional on the fixed weighted comparison with its corrected padded continuation bridge. A legal allocation of these head rows still leaves the mixed exterior covering problem open.
