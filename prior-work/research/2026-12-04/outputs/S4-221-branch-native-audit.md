# Independent early-stage replay of the missing 221 slot

Grok questioned applying a one-slot debit to the end of the two pure-17 mass calculations. The branch-native replay recomputes that debit inside stage 17, before the directed rounding at 17, 13 and 11. The archived tail continuation at 19 and the exact pure-union cap of each case stay fixed.

## Same continuation and baselines

Each effective row modulo $221=13\cdot17$ specifies a first digit on each of two axes. On the product law after pure conditioning the mass of one such rectangle is at most $(3/26)(\eta_{17}/17)$, where $\eta_{17}=1/(1-u_{17})$ uses this branch's upper bound on the pure-17 union. The union bound adds this allowance once per eligible row. Three rows therefore give an upper charge of at most $3(3/26)(\eta_{17}/17)$, including when the rectangles overlap or have zero surviving mass.

In the archived nested-indicator comparison each of those at most three rows has earlier exponent vector $(0,1)$ on axes $(11,13)$. Its nonnegative upper allowance on the 17 coordinate is $\eta_{17}/17$. That allowance enters the comparison when $D_{13}\ge2$, an event of probability $3/26$. This accounts separately for both coordinates. Padding the other numerical labels to their usual capacities gives a positive upper sum for the entire retained inventory. The row ends at 17 and appears in none of the later continuation columns.

The no-past lower baseline at 13 starts stage 17 with both earlier coordinates erased. Its state is $n=1$ and the 17-hinge is zero. The missing 221 slot uses 13 and occurs in none of those no-past columns. The lower baseline at 17 begins after the 221 slot's own stage. Thus $v_{13}$ and $v_{17}$ are the same computed values in the original and reduced inventories.

The virtual count has a direct positive construction. Each admissible mixed label at stage 17 has the form $11^i13^j17^e$, with $i+j\ge1$ and $e\ge1$. Each actual row gives a nonnegative term $\eta_{17}17^{-e}$ times its preceding 11 and 13 residue indicators in the current-load bound. The vector comparison replaces all those indicators with the common nested tests at their depths. Let $m(i,j,e)$ count permitted virtual slots, using four on general labels and three at $(0,1,1)$ in the branch being checked. Adding slots up to the restricted counts increases the virtual upper. The resulting positive load is

$$
\sum_{\substack{0\le i<D_{11},\ 0\le j<D_{13}\\ i+j\ge1}}
\sum_{e\ge1} m(i,j,e)\,\eta_{17}17^{-e}.
$$

The classical weighted divisor comparison and its vector form establish the first replacement. The section introducing the vector comparison explicitly allows adding nonnegative admissible modulus terms. The joint bound preserves monotonicity when those weight vectors enter the following continuation. The equality between the positive sum with three 221 slots and the four-slot sum less one virtual term is arithmetic internal to the comparison. The coefficient $\eta_{17}/17$ is the cap assigned to one virtual cylinder. [Dai–Li–Li–Yi, Theorem 2.6, Lemmas 3.1 and 3.2](https://arxiv.org/html/2611.15110v1#S3) · [Archived rolling inventory construction](../../2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S4-saturated-rolling.md)

The replay captures the bounded lower and upper model at the start of 19 directly from the frozen source. Let $L(n)$ and $U(n)$ be the respective tables there. It verifies $0\le L(n)\le U(n)$ on $n=1,2,3$, $L(n)\le U(n)$ on every retained lower state, and monotonicity of $U$ through its finite table and affine continuation. The affine slope is nonnegative. If the 17 factor in the lower recurrence is truncated to $D_{17}\wedge3$, these facts give

$$
L(D_{17}\wedge3)\le U(D_{17}\wedge3)\le U(D_{17})
$$

pointwise under the same virtual law. Averaging gives the lower baseline comparison at 13. The baseline is for the virtual continuation and puts no lower bound on the physical expected reward.

## Early-stage recurrence with the slot absent

For every compared history, the branch-native 17 table is

$$
\left\lceil
E_{D_{17}}\,U(nD_{17})
+ \beta_{17}\left[
\frac{4(n-1)}{16(1-u_{17})}
-\frac{\eta_{17}}{17}\,1_{D_{13}\ge2}
\right]
\right\rceil_{10^{-22}}.
$$

The replay builds separate arrays for $D_{13}=1$ and $D_{13}\ge2$. It sums the exact infinite geometric continuation in each and separately rounds both affine coefficients outward. At stage 13 it integrates the first table on the value 1 and the second on values at least 2. At 11 it integrates the unchanged saturated starter. The archived scalar exterior and analytic tail are recomputed with the same pure-17 cap and added once.

In unrounded arithmetic the difference between the two branches is linear at both early stages. The omitted-slot weight is $\beta_{17}(\eta_{17}/17)\Pr(D_{13}\ge2)=\beta_{17}(\eta_{17}/17)(3/26)$. Subtracting that exact difference from an upward-rounded ordinary upper is valid. The separate branch-native calculation provides a direct control on this reasoning.

## Results and receipt

Both pure-power branches remain strictly below one. The independently reconstructed no-deletion upper reproduced the previous directed result in both cases. It also reproduced each of the pinned $\beta_{13}$ and $\beta_{17}$ values exactly. The rounded branch-native and post-hoc totals differ in the last few units.

| Pure-power branch with one missing 221 slot | Native reduced upper |
| --- | ---: |
| At most three effective 289 classes | $9988544998943153155653/10^{22}$ |
| No 4913 class adds new pure mass | $9999303781524537319533/10^{22}$ |

The pure cap for the first branch is $217/1156$, and the cap for the second is $3741/19652$. The late table has the same 40 retained lower samples in both replays. All are below the upper, which is monotone across its lattice and affine splice. Its affine slope is $45531144590619634533667/(2500000000000000000000)>0$. The numerical values for the three named samples are recorded in the receipt.

Native command, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-221-branch-native.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json" outputs/S4-effective289-native.json outputs/S4-effective4913-native.json
```

- [Branch-native receipt](S4-221-branch-native.jsonl), SHA-256 `01c7f8738eae8616c32adfe5bf62169c0c96946927ac67c8df3e258cc7f00cd5`
- [Branch-native replay driver](../work/check-donor-221-branch-native.py), SHA-256 `97a89e2c04eb69f0942f3dc23290b59ccc291a0efef0df700948f3a1a3b40cd7`
- [Pure-square input](S4-effective289-native.json), SHA-256 `4358961189a116d19326c2f5e412df883fa28e204966b4316765a526187e12c1`
- [Pure-cube input](S4-effective4913-native.json), SHA-256 `7a8083b875d34f1bf60dcd047b933b2aa1c3114859ab1f3a8646cf919ddef49c`

The local literal positive-catalogue control enumerates each eligible earlier word independently. It sums current exponents through four and adds an exact positive geometric remainder. It matches the grouped formula on 4,800 states and checks the three negative controls for omitting the 11 trigger from 2431. Command `python -B -I -X utf8 work/check-positive-221-counts.py` exited zero. [Control source](../work/check-positive-221-counts.py) SHA-256 `c6c9fe5ea3c1351766945c3a3ae3d639151aa1150004c2ae6ee7844d6de891cf` · [Control receipt](S4-positive-221-counts-native.json) SHA-256 `a903dcbf0cabd101eb2a16fa24cd7a9cd30200dc47f7f404092068ec48ac9513`.

This resolves the numerical and linear-slot concerns for the two specified branches within the frozen rolling comparison. The existence of a donor remains open.
