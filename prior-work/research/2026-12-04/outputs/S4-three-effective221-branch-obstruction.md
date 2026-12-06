# A conditional exclusion of three effective classes at 221 when 17 has three bare classes

Consider a finite cap-four donor by moduli greater than one and coprime to 210. On the previously open branch with exactly three bare classes at 17 and exactly three effective classes at 221, the existing inventory comparison forces four effective classes at 187. The physical extraction below yields the candidate directed upper

$$
\frac{5947908333159013692073640081746439}
{5947994927875000000000000000000000}
=0.9999854413601497\ldots<1 .
$$

Conditional on the archived rolling comparison and the analytic extraction argument, this excludes that count branch and forces four effective classes at 221 whenever there are three bare classes at 17. Arbitrary other prime powers and moduli remain allowed. The new analytic bridge is pending independent review. [Prior count comparisons](S4-head-deficit-three-bare17.md) · [Audited 221 slot](S4-221-branch-native-audit.md)

## Selected later labels and the load inequality

Mark squarefree moduli $13q\prod_{r\in I}r$ where $q\in\{23,29,31\}$ and $I$ is a nonempty subset of the primes in $\{19,23,29\}$ less than $q$. These labels include 13 and omit both 11 and 17. At stage $q$, let $a_q$ be the positive load upper from unmarked physical rows, and $b_q$ the nonnegative load upper from marked physical rows. Each load uses the current pure-survivor cylinder cap. Then $a_q+b_q$ bounds the actual load in the original physical measure.

For any fixed remaining comparison columns, the scaled joint operator of the archive can be written

$$
F_q(a)=\beta_qc_q(a-\delta_q)_+
+V_{c_q}-(c_q-\kappa_q(a))\min\{B,\beta_q/c_q\},
$$

where $B\ge0$ is the continuation coefficient, independent of $a$, and $\kappa_q(a)=(1-\min(a,\delta_q))^{-1}$. For $a<\delta_q$, the slope in $a$ is at most $c_q^2\beta_q/c_q=\beta_qc_q$. Above the threshold the slope equals $\beta_qc_q$. The two expressions join continuously. Consequently

$$
F_q(a_q+b_q)\le F_q(a_q)+\beta_qc_q b_q .
$$

The bounded continuation built from the unmarked loads is increasing in its remaining columns, by the same archived comparison. Removing these marked load terms leaves the head-free baseline at every earlier relevant stage unchanged. The labels all use 13, which is already processed when those no-past baselines are evaluated. [Archived rolling recurrence](../../2026-12-03/x20-look-at-obsidian-think-deeply/outputs/S4-saturated-rolling.md) · [Dai–Li–Li–Yi, two-branch operator](https://arxiv.org/html/2611.15110v1#S3.SS2)

## Transport through the actual 17-stage hit

Work throughout with the one physical adaptive measure of the original covering. In backward induction, carry the extracted terms $\beta_qc_q b_q$ as a separate nonnegative conditional expectation. At a stage above 17, the event of an earlier hit could multiply this expectation by an indicator at most one. Dropping that multiplier gives an upper and leaves the positive term transported under the actual conditional law. The rest of the comparison uses the ordinary rolled bound with the marked loads omitted.

At stage 17 retain the multiplier. With $H$ its physical hit indicator and $\Delta$ the remaining conditional expectation of the extracted charges, the union bound uses

$$
H+(1-H)(\Phi+\Delta)\le\Phi+(1-v_{17})H+(1-H)\Delta
$$

for the unmarked comparison $\Phi\ge v_{17}$. The stage 13 compensation uses its original baseline and can drop any further masking of the positive term. Applying the tower property thus charges the extracted rows by $\mathbb E[(1-H)\sum_q\beta_qc_q b_q]$ on the original law. This deduction keeps the actual adaptive kernels and all later scalar-tail estimates.

Let $H_{187}$ indicate the union of the effective 187 rows, which is contained in $H$. It only depends on the 11 and 17 coordinates. The first three axes before stage 19 have their exact product pure-survivor law because $\delta_{13}=\delta_{17}=0$. For a marked row, its early 13 test is independent of $H_{187}$ under this product. For each of its later prior tests at $r\in I$, use the original upper density $c_r$ and cap $\eta_r/r$, uniformly over the actual preceding coordinates. By the tower property its masked charge is bounded by the product of those caps and by $1-\nu(H_{187})$. This uses independence only on the first three axes. Summing with four allowable slots per marked numerical label gives the positive charge upper $(1-\nu(H_{187}))S$, with

$$
S=4\sum_{q\in\{23,29,31\}}\beta_qc_q\frac{\eta_q}{q}\frac{3}{26}
\left[\prod_{19\le r<q}\left(1+\frac{c_r\eta_r}{r}\right)-1\right],
$$

where the product ranges over primes. The factors $c_q\eta_q/q$ and $c_r\eta_r/r$ come respectively from the Lipschitz coefficient with the current cylinder cap, and the previous conditional density caps.

## Exact difference from the padded virtual load

The same $S$ is the difference caused by removing the marked slots from the fully padded virtual comparison. Take the removals from the latest marked stage to the earliest. Whenever a marked slot is active, $D_{13}\ge2$. The earlier virtual product states at 19, 23 and 29 are then at least two. These stages all have load thresholds at state two, and while they propagate a later removal their current loads are still unmodified. Their comparison kernels are therefore the full reference kernels on that difference. Histories lacking the anchor 13 carry zero difference.

At its own marked stage $q$, an active marked slot always leaves the earlier word 13 alone available in the unmarked catalogue. Its four slots at each depth already contribute $4/(q-5)=\delta_q$. Thus both the original and the unmarked loads lie on the linear side of the hinge whenever the difference is nonzero. The difference is exactly $\beta_qc_q$ times the marked virtual cylinder load. Integrating the active words gives the displayed $S$. All earlier 17 and 13 kernels are positive and undistorted. This is an equality between two exact padded comparators. The original directed arithmetic bounds the full one, so its upper minus $S$ bounds the unmarked one.

## Physical mass of four effective 187 rows

There are seven bare-surviving first digits at 11 and fourteen at 17. The four distinct effective 187 classes are distinct edges in their bipartite digit grid. At each prime $p$ the total additional Haar mass removed by higher pure powers is at most $4/[p(p-1)]$. For fixed deletion masses on one axis, the 187 union mass is a linear-fractional function of the deletion masses on the other, with a positive denominator. At a convex combination of deletion-budget vertices its value is a weighted average of their values, with weights proportional to the denominators. A minimum can therefore be taken at vertices on both axes. At each vertex all the additional loss is assigned to one digit or there is no additional loss.

When both axes concentrate their loss, a designated digit has probability $1/11$ at 11 and $3/55$ at 17. Other digits have probabilities $5/33$ and $4/55$. Relative to that ordinary product, the sum over four edges is

$$
4-\frac25 d_{11}-\frac14 d_{17}+\frac1{10}e,
$$

where $d_{11},d_{17}$ are the two designated degrees and $e$ indicates their common edge. Since $d_{11}+d_{17}\le4+e$ and each degree is at most four, this relative sum is at least $9/4$. The three other vertex regimes give respective minima $2/77$, $12/385$ and $2/49$. Hence $\nu(H_{187})\ge3/121$. The bound is attained in the real-valued deletion-budget model when the four rows share one 11 digit, use four distinct 17 digits, and the two designated digits form one of those edges.

## Exact margin

The directed total with one missing 221 slot, before the marked extraction, is

$$
U_0=\frac{893984907733871154740977}{893750000000000000000000}.
$$

The exact virtual extraction removes

$$
S=\frac{549976330814732474511750997167}{49156982875000000000000000000000}.
$$

The physical terms added back have upper $(1-3/121)S$. The resulting $U_0-(3/121)S$ is the strict fraction at the top. The weaker floor $12/605$ from separately minimizing each edge leaves the comparator above one.

Native command, exit 0.

```powershell
$schedule = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json'
python -B -I -X utf8 work/check-donor-physical-extraction.py outputs/S4-pure17-mass-native.jsonl $schedule work/check-donor-multistage-controls.py
```

- [Exact extraction receipt](S4-physical-extraction-native.json), SHA-256 `fad43c528a7036a93efc0b7a7aefc52bfad11f629077ee676774b3d21e6e8ca4`
- [Checker](../work/check-donor-physical-extraction.py), SHA-256 `6add52739f54a1082d22fbe60a5d938176112b5e75277e8d47a56d26e9c4d15a`
- [Fixed pure-17 input](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`
- [Independent finite Bellman control helper](../work/check-donor-multistage-controls.py), SHA-256 `97d3e8943e8dc519798049ad901f950639840d2e4e077e79c2e790eeb1100be2`

The replay includes 12,844 exact rational Lipschitz controls, an exhaustive finite support graph control for the 187 mass, and exact equality of the full-to-extracted change in a finite normalized Bellman model. The donor existence question remains open.

## Robustness with prime 37 and the simpler physical bound

The same construction can also mark the squarefree labels $13\cdot37\prod_{r\in I}r$ for a nonempty subset $I\subseteq\{19,23,29,31\}$. Each such label still contains 13 and omits 11 and 17. The masking and the physical product bound therefore apply with the additional prime.

At 37 the pinned threshold is $\delta_{37}=1/4$, corresponding to virtual product state three. A marked label can be active only when the 13 anchor and an earlier exterior factor both fire. The unmarked catalogue then contains the two distinct singleton earlier words 13 and one active $r\in I$. Each contributes $4/(37-5)=1/8$ after all positive 37 depths are padded. Together they give $a_{37}^{\rm unmarked}\ge1/4$ at the boundary. A single singleton would give only $1/8$. Thus both the full and marked-deleted 37 computations use the linear hinge branch wherever their difference is nonzero. Every earlier positive stage still has threshold at virtual state two and sees the active 13 factor. Descending removal from 37 therefore gives the additional exact virtual weight

$$
S_{37}=4\beta_{37}\frac{c_{37}\eta_{37}}{37}\frac{3}{26}
\left[\prod_{r\in\{19,23,29,31\}}\left(1+\frac{c_r\eta_r}{r}\right)-1\right]
=\frac{199462960647797141274501292101}{38290702450000000000000000000000}.
$$

For the physical union it is enough to minimize each effective 187 rectangle separately. Each 11 first digit has survivor probability at least $1/11$, and each live 17 digit has probability at least $3/55$, by concentrating the respective higher pure losses in that digit. The four distinct rectangles are disjoint. This gives $\nu(H_{187})\ge12/605$ without a joint edge optimization. The resulting exact upper is

$$
U_0-\frac{12}{605}(S+S_{37})
=\frac{550155197559784361983883876873639591}
{550189530828437500000000000000000000}
=0.9999375973792133\ldots<1 .
$$

The sharper joint edge floor gives approximately $0.9998562883$ in the same extension. An independent finite Bellman control included a nonconstant continuation at 41 and matched the exact difference for removing only the 37 block. The physical extraction bridge is the same hypothesis in both computations.

Native command, exit 0.

```powershell
$schedule = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json'
python -B -I -X utf8 work/check-donor-physical-extraction-q37.py outputs/S4-pure17-mass-native.jsonl outputs/S4-physical-extraction-native.json $schedule
```

- [Exact 37-extension receipt](S4-physical-extraction-q37-native.json), SHA-256 `cbecb366d26e328a19996956fa8009dfe0c8940209998eb54a3f3182ba952ddd`
- [37-extension checker](../work/check-donor-physical-extraction-q37.py), SHA-256 `cff3c06b48dd56fe3720b7ae0d24598bbca308d1d3964dbef10aa3afb50e8ce9`

The native Lean module proves the full rational load Lipschitz inequality by clipping the increment at $\delta$ and bounding the resulting difference of inverse density factors. It also checks the exact $q=37$ arithmetic. Both declarations use only `propext`, `Classical.choice` and `Quot.sound`. The module's scope is the algebra and numerical inequality. [Lean source](DonorMaskedExtraction.lean), SHA-256 `ead84f645deee37279d62290a1ec3da3b03cbac459f15bd28a6e1eb2ac00bb83` · [Trust-zero native receipt](DonorMaskedExtraction-native-receipt.json), SHA-256 `8d2f73e757df93e42c89161fdbbbf3352dc8b59087eafcf38a0d799cca6267619df`

## Full positive-inventory replay

The independent directed replay starts with the unchanged continuation after 37. Its early positive stages track the product state, whether the 13 factor is active, and the number of active exterior factors already processed. On an ordinary earlier word it adds every allowed positive current depth. On a marked earlier word it adds only the positive depths at least two. At 17 it builds the load directly from three active 221 slots and the higher 17 powers on the same earlier word. The stage-13 and stage-11 integrations retain the two virtual 13 activity cases.

The no-extraction controls reproduced the ordinary archive value and the exact hosted three-221 value $5001314169140537928621/(5000000000000000000000)$, including the scalar suffix and tail. The replay uses $\beta_{37}=1989135792441469394011/(2000000000000000000000)$. After the positive unmarked prefix is rounded, it adds the common scalar suffix and the positive physical charge $S_{\rm total}(1-12/605)$. This gives

$$
\frac{2200620790239137447935565448311330879}
{2200758123313750000000000000000000000}<1 .
$$

The direct positive recurrence and the algebraic difference differ by about $1.36\times10^{-23}$. Both use the same exact source law. The covering implication additionally uses the Lipschitz split, transport through the actual adaptive law, the physical 17 mask and the product-measure bound on its marked classes.

Native command, exit 0.

```powershell
$archived = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-donor-extraction-positive-prefix.py "$archived/check_s4_saturated_rolling.py" "$archived/s4-k4-late-refined.json" work/check-donor-221-branch-native.py outputs/S4-pure17-mass-native.jsonl outputs/S4-221-75cell-colab.json outputs/S4-physical-extraction-q37-native.json
```

- [Direct positive-inventory receipt](S4-physical-extraction-positive-native.json), SHA-256 `75de6623fc2978ca23fd223a576b4c5272ef05508526c5f2805b6aa671bfe774`
- [Direct positive-inventory checker](../work/check-donor-extraction-positive-prefix.py), SHA-256 `e4b09ed2776cec0b6f0909355182841b3df39086358ee49ac500eeba68b6e741`
