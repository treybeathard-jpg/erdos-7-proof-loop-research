# Disjointness of the mixed head with three bare classes at 17

Consider a cap-four donor with all moduli greater than one and coprime to 210. The pure-17 calculation forces at least three bare residue classes modulo 17. This note concerns the branch with exactly three. A squarefree class is called effective if all its first digits survive the bare classes. A class modulo 289 is effective if its first digit at 17 survives the bare classes.

The archived linear slot comparison, replayed with this pure-17 cap, forces the following inventory on this branch.

- There are four effective classes at each of 143 and 187.
- There are at least three effective classes at 221.
- If there are three effective classes at 221, there are four effective classes at 2431.

There is a further placement constraint conditional on the pointwise continuation comparison below. In the case with three effective classes at 221, the resulting 15 effective classes at 143, 187, 221 and 2431 must be pairwise disjoint. With four effective classes at 221, the four at 187 and four at 221 cannot all share a residue modulo 17. Both results allow arbitrary higher mixed and pure powers. A source-aware audit of the pointwise argument is pending. [Pure-17 comparison](S4-pure17-mass.md) · [Previous masked phase test](S4-saturated-phase-overlap.md)

## Continuation baseline at the two undistorted stages

The pinned thresholds satisfy $\delta_{13}=\delta_{17}=0$. Fix the actual 11–13 history $x$ under the product pure-survivor law. Let $H(x)$ indicate a hit by the mixed classes supported on 11 and 13. Let $I(x,z)$ indicate a hit by any mixed class ending at 17, where $z$ is the 17 coordinate. Let $K(x,z)$ count those same classes with multiplicity. Write $\Phi_{19}$ for the positive padded comparison for the remaining finite prefix, $v_i$ for the archived deterministic lower baselines and $\beta_i=1-v_i$.

Define $J(x)$ to be the positive weighted-column comparison of the post-17 reward $\Phi_{19}$ over the 17 coordinate, with the 11–13 history held fixed. The stage-17 hinge and the count term $K$ are excluded from $J$. At $\delta_{17}=0$ the two continuation branches coincide, so $J$ is the same expected continuation in the ordinary padded recurrence. It bounds $\mathbb E[\Phi_{19}\mid x]$ from above.

The key additional assertion is $J(x)\ge v_{13}$ for every history $x$. The no-past catalogue for $v_{13}$ uses all comparison slots with zero exponents at both 11 and 13. Those slots remain present in $J$ for every $x$. Deleting all other continuation columns and truncating future exponents at two can only decrease the positive, increasing comparison. In the resulting no-past calculation there are no mixed stage-17 classes, because a pure 17-power row has already been trimmed and a mixed stage-17 row must use 11 or 13. Its hinge at 17 is therefore zero. The remaining continuation is exactly the no-past quantity used for the lower $v_{13}$, before downward rounding and clipping into $[0,1]$. This establishes the asserted floor on $J$ within the archived comparison. It depends on padding the head-free suffix inventory, even if some physical suffix rows do not occur. [Dai–Li–Li–Yi, weight-column comparison](https://arxiv.org/html/2611.15110v1#S3.SS2)

At 17, the physical future hit bound is at most $J(x)+\beta_{17}\mathbb E[I\mid x]$. At 13, the combined bound is at most

$$
\begin{aligned}
H+(1-H)\bigl(J+\beta_{17}\mathbb E[I\mid x]\bigr)
&\le J+\beta_{13}H+\beta_{17}(1-H)\mathbb E[I\mid x].
\end{aligned}
$$

The ordinary clipped-prefix comparison charges $\beta_{17}\mathbb E[K]$ before applying its padded slot upper. Hence the extra physical debit is

$$
\beta_{17}\,\mathbb E[K-(1-H)I].
$$

This expression counts both repeat hits within stage 17 and hits in a 17-row already covered by stage 13. Its indicator is at least one wherever two distinct stage-17 rows intersect, or where a stage-17 row intersects a stage-13 row. This step uses the continuation-only baseline on $J$. Simply removing the mask in the earlier generic two-stage inequality can fail. The actual distorted measure and the exterior tail bound are unchanged.

## First-digit mass and exact thresholds

For $a$ live first digits at a prime $p$ with $b$ bare classes, set $B=a/p$ and $S=(p-b)/p$. The total additional pure loss is at most $d=4/[p(p-1)]$. If $x$ of that loss lies in the selected digits, their normalized survivor mass is at least $(B-x)/(S-x)$. This ratio decreases in $x$ for $0\le x\le d$ because $B\le S$. Therefore $(B-d)/(S-d)$ is a simultaneous lower bound for the selected strip on each prime. The conditional law on the three axes is their product.

Any intersecting selected pair has union support $\{11,13,17\}$, since distinct classes of the same numerical modulus are disjoint. A single first-digit cell in that intersection has conditional mass at least $(1/11)(1/13)(3/55)=3/7865$. When all four 187 and four 221 classes share a 17 digit, their overlap is a grid with four live digits on 11 and four on 13. Its mass is at least $(6/11)(11/26)(3/55)=9/715$. The five nontrivial arithmetic checks are as follows.

| Physical restriction with three bare classes at 17 | Coverage upper |
| --- | ---: |
| Three or fewer effective classes at 143 | $710396596160794442268791/715000000000000000000000$ |
| Three or fewer effective classes at 187 | $905572273048063013815159/907500000000000000000000$ |
| Two or fewer effective classes at 221 | $1774343412663413246747843/1787500000000000000000000$ |
| Three effective classes at 221 and any selected pair intersects | $39321709537486001745868877/39325000000000000000000000$ |
| Four each at 187 and 221 on a common 17 digit | $3562313228131155556229797/3575000000000000000000000$ |

The count-only upper when there are three effective classes at 221 and the other three tested moduli are saturated is $893984907733871154740977/893750000000000000000000$, above one. The additional overlap debit is what excludes pairwise intersection, with all 2431 slots allowed.

The disjointness condition has admissible head placements. For example, use 143 classes with 11 digit 0 and 13 digits 0 through 3, 187 classes with 11 digit 1 and 17 digits 0 through 3, and 221 classes with 13 digit 4 and 17 digits 4 through 6. Use 2431 classes with 11 digit 2, 13 digit 5 and 17 digits 7 through 10. Bare classes may occupy the largest four digits at both 11 and 13 and the largest three at 17. Pure higher 17 powers can all be placed under unused digit 11. These choices realize the count and phase conditions on the head, and leave the completion by exterior primes open.

## Pure square and cube classes

With three bare 17 classes and three effective 221 classes, the pure-17 union mass must exceed $217/1156$. That is the cap $3/17+3/289+4/(289\cdot16)$ obtained with at most three effective classes modulo 289. Replaying at this cap and subtracting one missing effective 221 slot gives $5080423700087461273793829/5086250000000000000000000<1$. Thus all four classes modulo 289 are effective in this count branch. This count argument uses the linear slot subtraction and the pure-mass comparison. It does not depend on the continuation-only overlap debit.

The same branch requires at least one class modulo $4913=17^3$ that adds new mass beyond the pure 17 and 289 classes. If every class at 4913 were absent or contained in those lower classes, the pure union would be at most $13/68-4/4913=3741/19652$, even after allowing all pure powers from depth four onward. At that cap, the same missing-221 subtraction gives $1034142996040939936392101683/1034215000000000000000000000<1$. The conclusion is about an actual class at modulus 4913 with effective placement relative to the two lower pure levels.

A separate audit reduced the 221 count inside the two exact early-stage recurrences before every upward round. Its two strict upper values are $9988544998943153155653/10^{22}$ and $9999303781524537319533/10^{22}$ in the 289 and 4913 branches, respectively. [Branch-native audit and receipts](S4-221-branch-native-audit.md)

## Replay

Command from the workspace, exit 0.

```powershell
python -B -I -X utf8 work/check-donor-head-deficit.py outputs/S4-pure17-mass-native.jsonl
```

- [Exact native receipt](S4-head-deficit-native.json), SHA-256 `339d82ab5c8d3f2d0337b1ba3cfd61e21bd9d0748db2152a28276a283d885aa3`
- [Exact checker](../work/check-donor-head-deficit.py), SHA-256 `6c775dfd38f2fd37426b482bc99b93fa42ff626aa8b734805dfaf8ce0b8d98e2`
- [Pinned replay input](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`
- [Exact pure-square replay](S4-effective289-native.json), SHA-256 `4358961189a116d19326c2f5e412df883fa28e204966b4316765a526187e12c1`, with [driver](../work/check-donor-effective289.py) SHA-256 `e725103f860af7e2ed400f04fcff87f975f17b26c3ca8e8f9729be9faa2c8969`. Its command exited 0.
- [Exact pure-cube replay](S4-effective4913-native.json), SHA-256 `7a8083b875d34f1bf60dcd047b933b2aa1c3114859ab1f3a8646cf919ddef49c`, with [driver](../work/check-donor-effective4913.py) SHA-256 `ff2d7fe343a9c4b880c56688fec5d69510555a68e653d772b844fefe45b7b7da`. Its command exited 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-effective289.py work/check-donor-pure17-mass.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json"
python -B -I -X utf8 work/check-donor-effective4913.py work/check-donor-pure17-mass.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json"
```

The checker verifies the signed debit on 512 rational controls and on a literal CRT grid. Its negative control drops the floor $J\ge v_{13}$ and falsifies the stronger bound. The placement implication remains source-conditional. The donor remains open.
