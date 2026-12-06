# The final 35/55 pair under successive S12 expansions

The full computation reached **1.001043317758687** for the pair 35 and 55, about 0.0010433 above the cutoff. These three expansions leave that pair open in the exactly-two case.

The previous S12 comparison left 35 and 55 as the only possible pair if exactly two mixed exterior cofactors repeat anywhere on live ternary fibres. Its background upper bound plus their saturated charge $87/910$ was approximately $1.0037831381$. This run tests whether expanding the occupancy bounds at 31, 37 and 41 in order closes the remaining gap. [Prior S12 comparison](Exactly-two-S12-ladder.md)

## Exact comparison

Keep the same prime order, pure caps, distortion thresholds and analytic tail as the frozen S12 ladder. Start from its 62,208 exact corner values. At each new prime, replace its two retained-bare states $(3,4)$ by $(1,2,3,4)$ while keeping every other set of states unchanged. The lower states are justified by bounding the retained count by $\max(1,\min(N,4))$ rather than $\max(3,\min(N,4))$.

At a newly expanded prime use $q_k=\Pr(N\geq k)$ for $k=2,3,4$ and $e=\mathbb E(N-4)_+$. The marginal region has $1\geq q_2\geq q_3\geq q_4\geq0$, $0\leq e\leq1/27$, and the suffix constraints $q_4+e\leq1/9$, $q_3+q_4+e\leq1/3$, and $q_2+q_3+q_4+e\leq1$. The payment for discarded bare phases is still $c_{p,1}^{\rm sat}e$, included once. Higher-power overflow and the analytic mixed tail are unchanged.

The checker computes every new corner with the same upward-directed hinge and tail recurrence as S12. At each head stage it stores only those put indices that are reachable by clipped products from the initial state 1. For each retained index the next-step indices are exactly the products by $1,\ldots,10$ below the largest hinge cutoff, and outside that cutoff every put vanishes. These structural omissions leave the rounding operations and all retained entries unchanged. Three original point values were cross-checked against the sparse recurrence. Each expansion reuses the previous map and computes every row in its two new states. On the complete enlarged product domain, it recomputes the least adjacent increments, verifies the affine majorant at every corner, and solves the local marginal maxima by exact signed vertex optimization.

The decisive inequality is $B<823/910$, equivalently $B+87/910<1$. A strict result eliminates the last pair from the exactly-two case. Together with the existing result forcing at least two mixed labels, it then forces at least three different labels to repeat somewhere. This prospective conclusion allows the third witness to be on a different ternary fibre.

## Hosted results

| Prime just expanded | Exact corners | Background bound | Bound with 35/55 |
| --- | ---: | ---: | ---: |
| 31 | 124,416 | 0.906887710412467 | 1.002492106016862 |
| 37 | 248,832 | 0.906007965182683 | 1.001612360787078 |
| 41 | 497,664 | 0.905438922154291 | 1.001043317758687 |

At the last stage the exact total was `25374284307543645481192657320430200563404939/25347838457536581086100000000000000000000000`. Every bound in the table is above 1, so the comparison supplies no exclusion of the remaining pair. The earlier exclusions of 65 and 77 still apply.

AGY’s private scout at steps 1962–1963 projected 0.999687434 by combining isolated marginal estimates from selected low corners. A separate LOW-only run at steps 1969–1974 used a different occupancy domain. The present computation evaluates the complete directed-exact corner sets for the specified S12 domains. The three hosted stages took 129.147 seconds on one private Google Colab CPU runtime. They exited successfully, the downloaded corner maps matched their hosted hashes, and every reused row had the same numerical value. Astra independently audited all 870,912 affine inequalities across the three checkpoints. Colab confirmed termination and the scoped session list was empty. Initial invocations stopped at the argument parser because of Jupyter's launcher arguments. The successful invocation used the same private runtime and the frozen mathematical inputs.

[Exact checker](check_third_global_mixed_ladder.py) · [Hosted receipt and exact fractions](Third-global-mixed-Colab.json) · [Three hosted corner maps](Third-global-mixed-checkpoints.zip) · [Frozen S12 input archive](Exactly-two-S12-checkpoints.zip)

Extract stage2-corners.json.gz from the frozen S12 input archive before a local replay.

```powershell
py -B -I -X utf8 outputs/check_third_global_mixed_ladder.py --baseline work/stage2-corners.json.gz --output-dir work/third-global-replay
```
