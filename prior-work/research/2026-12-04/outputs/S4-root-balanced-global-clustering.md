# A donor needs a square-class cluster at 11, 13 or 17

The fixed rolling comparison gives a new necessary placement condition on a finite cap-four donor with moduli greater than one and coprime to 210. For at least one $p\in\{11,13,17\}$, two distinct classes modulo $p^2$ must have the same live first digit modulo $p$. A live first digit avoids all bare $p$ classes. The comparison allows arbitrary mixed moduli, other primes and higher powers. Its exact upper under the simultaneous no-cluster hypothesis is

$$
\frac{1996599437347420022183}{2000000000000000000000}<1.
$$

The result is conditional on the archived rolling comparison and the stated physical change to the reference law. The donor existence question and Erdős #7 remain open.

## Physical interpretation and adversarial checks

Inside a live digit, at most one actual square class removes relative mass $1/p$. The total possible relative loss from all pure powers at depths at least three is $4/[p(p-1)]$. This uses the full cap at every depth. Pure classes under a bare-deleted digit have no effect there, and a higher pure class shadowed by an earlier pure class increases no union mass. An actual square with a live first digit counts for the null even if other mixed rows also cover it. 

Choose uniform weight on the live first digits, then conditional Haar on the pure survivors within that digit. Every digit has positive surviving mass by the previous inequality. For at most four bare classes, the first-depth cap is $1/(p-4)$; the deeper cap is $\gamma p^{-e}$ with

$$
\gamma=\frac{p^2(p-1)}{(p-4)(p-3)(p+1)}.
$$

The physical checker enumerates 144 finite rosters through depth four. These include maximally disjoint higher deletions, shadows beneath square classes, shadows inside bare digits, split higher rows, and rosters with fewer bare classes. It verifies 1,516,340 exact deeper cylinder bounds. Two effective square rows in one live digit give counterexamples to the proposed depth cap without the null: at 11, 13 and 17 the exhibited depth-two cylinder masses are $11/665$, $13/1251$ and $17/3263$, respectively, above the claimed caps in all three cases. [Literal native audit](S4-root-balance-physical-native.json)

## Directed comparison

The nested-indicator proof uses the actual decreasing marginal cap profile at each selected axis. For the scalar and joint comparisons, the current load is $4(N-1)\sum_eu_e$ and the density-adjusted nested tails are $\rho u_e$. At the three zero-distortion axes this preserves the original threshold-zero operators. The changed 17 comparison enters the lower baseline at 13. The later baselines start after those axes and are unchanged. The suffix uses the full first and third moments of the changed laws. [Source derivation](../work/private-root-balance/source-proof.md) · [Weighted stage comparison](https://arxiv.org/html/2611.15110v1#S3)

| Reference law | Directed total |
| --- | ---: |
| Ordinary saturated control | $2586034510858107796779/2500000000000000000000$ |
| Balanced at 11, 13 and 17 | $1996599437347420022183/2000000000000000000000$ |
| Balanced also at 19 | $9947803372645720680011/10000000000000000000000$ |

All three tests ran in the distinct private Colab session and reproduced the raw control. The row for 11, 13 and 17 establishes the stated clustering implication.

## Receipts

Hosted command from the isolated package directory.

```sh
python -B -I -X utf8 hosted-root-balance.py --output root-balance-result.json
```

- [Private hosted result](../work/private-root-balance/colab-result.json), SHA-256 `177b0b88684735e7d710293c1bea0d94acd54041a4ccfeaec9b8674dc5f5fbf5`
- [Hosted driver](../work/private-root-balance/hosted-root-balance.py), SHA-256 `3594025c1ecd894b2134aa73cc595d630bb44b5a5664899463f058fd8b77daf3`
- [Native physical audit](S4-root-balance-physical-native.json), SHA-256 `06b5cc056fbff89ab1696c453b11c245ee73b7a17f67250f48f5a59f8b3d99e0`
- [Native finite checker](../work/private-root-balance/check-root-balance-physical.py), SHA-256 `01c8577e48d3944db26633b4db9f1350d0a9cef1b4aca5e0307bef95ef3f5d00`

The native command `python -B -I -X utf8 work/private-root-balance/check-root-balance-physical.py work/private-root-balance/colab-result.json` exited zero. The finite physical controls directly test the local reference law. The general covering implication uses the fixed source comparison with its arbitrary-cap nested step.
