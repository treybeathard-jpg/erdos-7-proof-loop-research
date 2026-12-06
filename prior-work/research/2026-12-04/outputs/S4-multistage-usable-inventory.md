# Eight required candidate labels across primes 19 through 31

Every cap-four donor with moduli greater than one and coprime to 210 must use **at least 18 usable classes on at least five of these eight numerical moduli**, conditional on the archived rolling comparison:

$$209,247,253,299,319,377,341,403.$$

These are the labels $11q,13q$ for $q\in\{19,23,29,31\}$. A row at such a modulus is usable if some point in the row escapes all rows with greatest prime less than $q$ and all pure $q$-power rows. To discard unusable classes, remove them at the largest tested prime first and continue downwards. Each removal leaves a covering, since the rows witnessing redundancy are still present at that step. All prime heights and all other numerical labels remain allowed.

If exactly three bare 17 classes occur, the same bound requires at least **29 usable classes across all eight numerical moduli**. If there are also exactly three effective classes at 221, it requires **all 32 usable slots** across the eight. These conclusions concern actual usable residues and are stronger than knowing that 19, 23, 29 and 31 divide the donor period. A source-aware cross-family audit is pending.

## Propagation of a missing-slot debit

Let $a_q(N)=4(N-1)/(q-5)$ be the padded load. For each tested $q$ the pinned schedule has $1+(q-5)\delta_q/4=2$. If $m_{11q}$ and $m_{13q}$ are missing usable slot counts, the load of the missing slots on the same virtual state is

$$
L_q=\frac{q-1}{q(q-5)}
\bigl(m_{11q}1_{D_{11}\ge2}+m_{13q}1_{D_{13}\ge2}\bigr).
$$

The continuation part of the fixed two-branch comparison is increasing in the load for fixed future columns. The stage charge therefore drops by at least

$$
\beta_q c_q\min\{L_q,(a_q(N)-\delta_q)_+\}.
$$

For $N\ge3$ the minimum is $L_q$. If just one anchor is active then $L_q<4/(q-5)\le a_q(N)-\delta_q$. If both are active, $N\ge4$ and $L_q<8/(q-5)\le a_q(N)-\delta_q$. For $N\le2$ the displayed debit is zero. A deleted row uses 11 or 13, so it belongs to no deterministic no-past baseline used at 13 or later.

Apply the deletions from the largest prime towards the smallest. At the earlier positive stages that propagate each new debit, the current padded loads are still untrimmed. On every history that can carry a debit, one of the factors at 11 or 13 is already at least two. Hence each earlier state $N$ is at least two and $\kappa_p(a_p)=c_p$ at every intervening positive stage. On histories without that anchor the debit is zero for every child. The full normalized reference law therefore propagates these decreases in expectation. The threshold-zero stages at 13 and 17 use that law at every state. This order of subtraction permits the separate lower debits to be added. The exterior tail remains the original scalar upper. [Single-stage debit](S4-stage19-usable-inventory.md) · [Two-branch comparison](https://arxiv.org/html/2611.15110v1#S3.SS2)

If $p$ is an anchor and $q$ is a tested exterior prime, write $\gamma_r/r$ for the reference probability of $D_r\ge2$ and $\gamma_r(r-1)/r^2$ for the probability of $D_r=2$. The resulting weight per missing slot at $pq$ is

$$
w_{pq}=\beta_q c_q\frac{q-1}{q(q-5)}
\left[\frac{\gamma_p}{p}
-\frac{\gamma_p(p-1)}{p^2}\prod_{r<q,\,r\ne p}\left(1-\frac{\gamma_r}{r}\right)\right].
$$

The product runs over processed primes starting at 11. Only the state $D_p=2$ with all other factors one must be removed from the active anchor mass. The checker cross-checks this formula by summing the exact finite three-atom laws $D_r=1,2,\ge3$.

## Strict integer thresholds

With up to four bare classes at 17 and all mixed capacities unrestricted, the initial excess over one is $86034510858107796779/(2500000000000000000000)$. For each group of missing slots, the cheapest deletion uses the smallest individual weights first. For missing labels, it instead uses the smallest four-slot weights. The arm with three bare 17 classes uses its lower physical pure-union cap and its recomputed baselines. The last row also subtracts one 221 slot at the undistorted stage 17.

| Inventory hypothesis | Directed upper |
| --- | ---: |
| At most 17 usable classes over the eight labels | $525096544282930842963856224318824161/525802751624150000000000000000000000$ |
| At most four represented usable labels | $261844499220937752845403072477848643/262901375812075000000000000000000000$ |
| Three bare 17 classes and at most 28 usable classes | $19201144738123304624130802367533/19210915295000000000000000000000$ |
| Three bare 17 classes and at most seven represented usable labels | $19201144738123304624130802367533/19210915295000000000000000000000$ |
| Three bare 17, three effective 221, and any missing usable slot | $383512952655240911522177741479991/384218305900000000000000000000000$ |

## Replay

Native command, exit 0.

```powershell
$schedule = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json'
python -B -I -X utf8 work/check-donor-multistage-slots.py outputs/S4-pure17-mass-native.jsonl $schedule
```

- [Exact native replay](S4-multistage-slots-native.json), SHA-256 `db70563a5173eb553f380001c0ecf92c48dc29d0812ce8da61db99c95bf3cee6`
- [Exact checker](../work/check-donor-multistage-slots.py), SHA-256 `4781e0546cf5e27ce046e2b4aa468b1f8aad0c779dadc1f562c9e3dd6edf29c8`
- [Pinned directed replay input](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`
- [Pinned schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`

A separate finite Bellman control compares the exact upper before and after simultaneous deletions on fifteen model inventories. The lower debit is valid in each case. Its negative control shows why the order matters: after deleting earlier slots at 19, a later-stage reward difference can propagate as $9/1310$, below the original full-kernel value $9/950$. [Control code](../work/check-donor-multistage-controls.py) SHA-256 `97d3e8943e8dc519798049ad901f950639840d2e4e077e79c2e790eeb1100be2` · [Exit-zero native result](S4-multistage-controls-native.json) SHA-256 `6ee7bbc5e4b241914b0e433990574ba0a14aafb8ec213cc6124a6fa0c4274897`.

The inventory comparison leaves the donor and Erdős #7 open.
