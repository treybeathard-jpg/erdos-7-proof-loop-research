# A joint budget for 17-digit overlaps and mixed classes through 31

The coupled phase bound and the later-stage inventory bound restrict the same donor. Consider the branch with two effective classes at 143 and four each at 187 and 221. If $K=\sum_r a_rb_r$ counts the intersecting pairs of 187 and 221 classes on the 17 digits, and $b_{2431}$ counts effective 2431 classes, put $c=K+4-b_{2431}$. This branch must have $c\le4$. It must also have at least 30 of the 32 usable slots at $11q$ or $13q$, for $q=19,23,29,31$. The requirement becomes all 32 when $c=4$.

For the branch with exactly three bare 17 classes and four effective classes at each of 143, 187 and 221, the joint calculation permits $c\le6$ and requires all 32 slots when $c=6$. The class conditions concern the actual physical head and permit arbitrary heights and other primes.

The derivation applies the later-first deletion to the eight mixed labels before taking the exact head union. Each later label contains 11 or 13, so deleting it leaves intact every head-free continuation column used for the $J\ge v_{13}$ floor. The change to the stage-17 expression is only the coupled upper on its physical union. It adds to the later deletion debits without using the same slot twice. [Corrected coupled bound](S4-coupled-slice-audit.md) · [Later-first inventory bound](S4-multistage-usable-inventory.md)

With $B$ the directed excess over one after subtracting the missing 143 slots and $w_{2431}$ the appropriate 17-stage weight, a necessary inequality is

$$
c w_{2431}
+\sum_{q\in\{19,23,29,31\}}\sum_{p\in\{11,13\}}
w_{pq}(4-b_{pq})\le B .
$$

Here $b_{pq}$ counts usable classes. The second branch uses the directed pure-17 cap for three bare classes and its associated weights. Sorting the eight exact slot weights gives the following minima.

| $c=K+4-b_{2431}$ | Two effective 143 classes | Three bare 17, four effective 143 classes |
| ---: | ---: | ---: |
| 0 | 30 | 29 |
| 1 | 30 | 29 |
| 2 | 31 | 30 |
| 3 | 31 | 30 |
| 4 | 32 | 31 |
| 5 | Excluded | 31 |
| 6 | Excluded | 32 |

The separate branch with three bare 17 and three effective 221 classes already needs all 32 usable slots without using an overlap correction. In the first branch, both the greatest still-allowed value of $c$ and the absence of every 2431 class are individually enough to force the complete 32-slot inventory when their associated cap on $K$ is met.

Native command, exit 0.

```powershell
python -B -I -X utf8 work/check-donor-joint-budget.py outputs/S4-pure17-mass-native.jsonl outputs/S4-multistage-slots-native.json
```

- [Exact native table](S4-joint-budget-native.json), SHA-256 `8cda2ca4e7d818d9310c7d3dd52787c724069ebc30e3aa2c147cd64d1be2287b`
- [Exact checker](../work/check-donor-joint-budget.py), SHA-256 `4a1fc2120fa180da90f7a31005374004ee01e97be2623d02622804e62ccbe512`
- [Pinned pure-17 input](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`
- [Pinned mixed-slot input](S4-multistage-slots-native.json), SHA-256 `db70563a5173eb553f380001c0ecf92c48dc29d0812ce8da61db99c95bf3cee6`

The joint implication remains source-conditional. Satisfying the exact slot budget still leaves the covering completion open.
