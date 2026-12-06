# Three effective classes at 289 must share one live digit

Suppose a cap-four donor has four bare classes at 17 and no pair of effective classes at 121 or at 169 sharing a live first digit. If exactly three effective classes at 289 occur, then all three must use one live digit modulo 17 under the fixed rolling comparison. The new exclusion is the arrangement with two effective classes on one live digit and the third on another. Its directed upper is

$$\frac{9998638420493350932519}{10^{22}}<1.$$

Three distinct occupied digits were already excluded by the equal-weight reference. Together with the masked head test, concentration excludes every effective 187 or 221 class on the digit used by the three squares. The same reference law also excludes four squares split among three or four live digits. The remaining phases are three on one digit, four split two and two, four split three and one, and four on one digit. [Equal-weight comparison](S4-root-balanced-global-clustering.md) · [Pure square count test](S4-balanced11-13-effective289.md) · [Masked head test](S4-effective289-masked-head.md)

## One physical 17 reference law

For each of the 13 live digits $r$ at 17, let $s_r$ be the fraction of Haar mass surviving the pure cuts inside that digit. With the three squares split between two live digits, the two affected digits retain $60/68$ and $64/68$ before higher pure cuts. Across all live digits, these higher powers remove at most $4\sum_{e\ge3}17^{-(e-1)}=1/68$ in units of a full first digit. This bound keeps four higher classes at every pure depth. If a deeper class is already shadowed, only its newly deleted mass enters $s_r$.

Set $q_r=\min(64,68s_r)$. The eleven digits with no square class each retain at least $67/68$, so $q_r=64$ for those digits. Across the two affected digits the sum of their capacities is at least $60+64-1$. Therefore $Q=\sum_rq_r\ge827$. Use weight $q_r/Q$ on digit $r$ and normalized Haar within its pure survivors. This single reference law has first-digit cap $64/827$, and at depth $e\ge2$ it gives a cylinder mass at most

$$\frac{q_r}{Q}\frac{17^{1-e}}{s_r}\le\frac{1156}{827}17^{-e}.$$

These nested marginal caps enter the existing positive weighted recurrence, its finite scalar suffix and its analytic tail. The 11 and 13 laws stay balanced. The same pinned zero thresholds at 13 and 17 are used, and the baseline at 13 is recomputed from the changed 17 law. [Arbitrary-cap source derivation](../work/private-root-balance/source-proof.md)

## Extension to other square counts

Let $t_r$ be the number of effective squares in digit $r$. Before higher pure cuts, the capacity in digit $r$ is $\min(64,68-4t_r)=64-4(t_r-1)_+$. The higher pure powers decrease the sum of capacities by at most one, because reducing $68s_r$ by a nonnegative amount reduces $\min(64,68s_r)$ by at most that amount. Consequently

$$Q\ge832-4\sum_r(t_r-1)_+-1.$$

The same physical law and exactly the same certificate apply whenever $\sum_r(t_r-1)_+\le1$. This includes four effective squares on three or four live digits. The cap-four hypotheses leave only the occupancy lists $(3)$, $(2,2)$, $(3,1)$ and $(4)$ after these exclusions. The worksheet checks all 12 distributions of zero through four squares and the displayed inequality on 18,564 rational high-loss allocations. [Finite profile audit](S4-root-balance-289-profile-capacity.json)

## Exact controls and remaining case

| Test | Directed upper |
| --- | ---: |
| Ordinary saturated | $2586034510858107796779/2500000000000000000000$ |
| Equal weight at 17 under at most two squares in a live digit | $5003456714500038810989/5000000000000000000000$ |
| Capacity weights for the two-digit split | $9998638420493350932519/10^{22}$ |

The first two rows matched every directed component of the prior receipts. Six physical rosters gave 401,328 deeper cylinder checks, including higher cuts on the more-affected digit, the less-affected digit, an untouched digit, and pure shadows. Three squares on a single live digit give total capacity only $824$ even with no higher pure powers, so the new law does not extend to that phase. [Uniform max-two test](S4-balanced17-max2.md)

The concentrated phase has a head placement surviving both tests. Put the three 289 residues $0,17,34$ at digit 0. Choose the four 143 rows with 11 digit 0 and 13 digits 0 through 3. Choose the four 187 rows with 11 digit 1 and 17 digits 3, 4, 5 and 10, and the four 221 rows with 13 digit 4 and 17 digits 6, 7, 8 and 9. Choose the four 2431 rows with 11 digit 2, 13 digits 5 through 8 and 17 digit 0. The positive cell count is 68, and its weighted count on the 17 digit with the three squares is 12. The exact masked upper at that count is $182928789294827612293099177/182910000000000000000000000>1$. This placement still needs to be completed by a covering.

## Receipt

```powershell
python -B -I -X utf8 work/private-root-balance/check-root-balance-split289.py outputs/S4-balanced17-max2-native.json outputs/S4-root-balance-split289-native.json
```

- Exit code `0`, native Windows Python `3.13.17`.
- [Exact result](S4-root-balance-split289-native.json), SHA-256 `af96b04de752dcb98b07b43cab8083505bb7a6c0f64df6f881d9f10d7a14d705`.
- [Checker](../work/private-root-balance/check-root-balance-split289.py), SHA-256 `1ab00c565ec39242c82717ea480aeebf5666ff4e91237bcc3e9ea8d5aefa0dbd`.

The same-law profile check exited `0` under `python -B -I -X utf8 work/private-root-balance/check-root-balance-289-profile-capacity.py outputs/S4-root-balance-split289-native.json outputs/S4-root-balance-289-profile-capacity.json`. The [profile checker](../work/private-root-balance/check-root-balance-289-profile-capacity.py) has SHA-256 `2c1440c763e96a9d7170eaacb4b6441374ec9d28d8f8d10fe426d26744f82db5`. The [profile receipt](S4-root-balance-289-profile-capacity.json) has SHA-256 `926a45d1e47018c77a836bb185ba2f26edfb19fb6edcfc93203f74d2fbc85f33`.

The computation confirms the strict exact inequality for this reference law. The physical covering conclusion is source-conditional. Erdős #7 and the general cap-four donor remain open.
