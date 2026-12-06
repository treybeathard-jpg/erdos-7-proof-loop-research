# Narrowing the exactly-two mixed-cofactor roster

The exact comparison excludes both **(35,77)** and **(35,65)**. Therefore, if an odd distinct cover has exactly two mixed cofactors repeating anywhere on live ternary fibres, the pair is **35 and 55**. That conditional case remains open.

Assume a hypothetical finite distinct odd cover has exactly two mixed exterior cofactors that repeat on live ternary fibres. The earlier exact roster forced one label to be 35 and the other to be 55, 65, or 77. The new comparison uses the same saturated cylinder caps and keeps the same forced original rows and shared ternary digit. [Prior conditional roster](Exactly-two-global-mixed-cofactors.md)

## The fixed S12 comparison

Each repeating label contributes at most its saturated cylinder cap. Any other mixed label contributes no discarded phases. Thus a pair of labels $d,e$ is excluded whenever

$$
B_{\rm S12}+c(d)+c(e)<1.
$$

Here $B_{\rm S12}$ bounds the retained mixed stage charges and all discarded pure phases under the existing fixed-fibre distortion. The pair charges use $c(35)=2/35$, $c(55)=1/26$, $c(65)=176/5265$, and $c(77)=45/1456$. These values follow from the saturated cap schedule, which is unchanged from the earlier roster. [Underlying occupancy comparison](All-height-common-fibre-ladder.md)

The first stage keeps the full retained bare ladders at 7, 11, 13, 17, 19 and 23. It adds the six axes 29, 31, 37, 41, 43 and 47 with the retained bare bound $A=\max(3,\min(N,4))$, where $N$ is the number of active distinct bare phases. Such an axis has one occupancy variable $q_4=\Pr(N\ge4)$, and its discarded bare phases have mean $e=\mathbb E(N-4)_+$. Their marginal constraints are $q_4,e\ge0$, $e\le1/27$, and $q_4+e\le1/9$. The possible maxima of a signed linear objective occur at $(0,0)$, $(1/9,0)$, $(2/27,1/27)$, and $(0,1/27)$. The old fixed bare-overflow charge at each added axis is replaced by $c_{p,1}^{\rm sat}e$. Higher-power overflow remains fixed and uses the saturated cap.

The second stage expands only the retained states at 29, to $1,2,3,4$. Its variables obey the monotonic order $q_2\ge q_3\ge q_4\ge0$ and the full tail constraints $e\le1/27$, $q_4+e\le1/9$, $q_3+q_4+e\le1/3$, and $q_2+q_3+q_4+e\le1$. These follow by bounding each discarded or threshold-counted phase beyond level $k-1$ by active rows at ternary depths at least $k-1$.

## Directed exact computation

The checker evaluates the previously reviewed moment-and-put recurrence through 60,000 with the common analytic tail. For the decreasing nonnegative put corrections, it clips the factors at ten and rounds the remaining positive arithmetic upward. It carries the full positive first and third moments and rounds the subtracted constants downward. All corner arithmetic is in units of $10^{-24}$.

On each axis, the least difference of adjacent directed upper values is a valid slope for an affine majorant based at the saturated corner. Telescoping gives the majorant, and the checker explicitly verifies it on every corner before averaging. Local payment maxima are obtained by exact vertex enumeration that accommodates either sign of a slope. The second stage reuses each old corner unchanged and appends only new values for the two added states of 29. The checkpoints preserve both complete corner maps and the rational payment data.

## Results and hosted replay

| Stage | Exact corners | Background bound | Pair (35,77) | Pair (35,65) | Pair (35,55) |
| --- | ---: | ---: | ---: | ---: | ---: |
| stage1 | 31,104 | 0.909642241392335 | 0.997691691941785 | 1.000213398630159 | 1.005246636996730 |
| stage2 | 62,208 | 0.908178742525426 | 0.996228193074876 | 0.998749899763250 | 1.003783138129821 |

The display rounds the exact values stored in the receipt. Stage one excludes 77. Stage two excludes 65 with exact total `63290377796699272876626551674496824545084733/63369596143841452715250000000000000000000000`. For 55, the better of the two certified comparisons gives `63609332079284609723151551674496824545084733/63369596143841452715250000000000000000000000`, above 1. Whether an exactly-two case exists remains open.

AGY supplied the floating S12 scout in task 1899, with the result observed in step 1901. This directed exact computation fixes that input schedule and separately checks it. A single private Colab CPU runtime finished both stages in 128.240 seconds with exit 0. The runtime was explicitly terminated, and the scoped list was empty. Both compressed maps were downloaded and validated against their hosted hashes. All 31,104 stage-one entries occur numerically unchanged in stage two. Astra reviewed the directed source and independently checked both checkpoint domains, all 93,312 affine inequalities, and the exact endpoint arithmetic.

[Standalone standard-library checker](check_exactly_two_s12_ladder.py) · [Hosted receipt with exact totals and digests](Exactly-two-S12-Colab.json) · [Compressed corner maps](Exactly-two-S12-checkpoints.zip)

```powershell
py -B -I -X utf8 outputs/check_exactly_two_s12_ladder.py --output-dir work/s12-replay
```
