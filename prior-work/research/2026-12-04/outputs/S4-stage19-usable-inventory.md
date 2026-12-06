# Usable mixed classes at the positive prime-19 threshold

This test concerns a cap-four donor with all moduli greater than one and coprime to 210. It uses the same archived thresholds, with zero distortion at 13 and 17 and $\delta_{19}=2/7$. The tested numerical labels, in order, are

$$209,\ 247,\ 2717,\ 3553,\ 4199,\ 46189.$$

Call a class at one of these labels **usable** if some point of that class survives all rows supported on primes up to 17 and all pure 19-power rows. The earlier rows and pure powers stay in the cover. All other tested classes can therefore be deleted simultaneously. This is a stricter physical condition than requiring every first digit to avoid the bare classes.

The fixed-schedule comparison yields these coordinatewise minima for the usable counts.

| Existing head branch | 209 | 247 | 2717 | 3553 | 4199 | 46189 | Retained count profiles |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Three bare 17, three effective 221 | 4 | 4 | 4 | 4 | 4 | 2 | 3 |
| Three bare 17, four effective 221 | 2 | 2 | 0 | 0 | 0 | 0 | 745 |
| Four bare 17, two effective 143 | 3 | 2 | 1 | 0 | 0 | 0 | 315 |
| Four bare 17, three effective 143 | 0 | 0 | 0 | 0 | 0 | 0 | 7,903 |
| Four bare 17, four effective 143 | 0 | 0 | 0 | 0 | 0 | 0 | 15,595 |

Every row represents a necessary relaxation on these six labels. A zero coordinate can still participate in an excluded joint count profile. The first branch retains precisely the count profiles with four usable classes at each of the first five labels and two, three or four at the sixth. All higher mixed and pure powers stay in scope. This is source-conditional and its positive-threshold use of the comparison needs cross-family review.

## Debit through the hinge

Let $D_p$ be the nested factor of the archived comparison on prime $p$, and write $N=D_{11}D_{13}D_{17}$. The padded mixed load at 19 is $a=4(N-1)/14$. A missing slot at one of the six numerical labels subtracts $9/133$ on the virtual states where its earlier support is active. Here $9/133=(18/14)/19$ is the one-cylinder cap at 19, and an earlier prime $p$ is active when $D_p\ge2$. Sum these missing slot contributions to obtain $L$, with $0\le L\le a$.

All six labels use 11 or 13. Their removal changes no head-free deterministic lower baseline used at 13, 17 or 19. It also leaves the following comparison columns at 19, including its continuation law at a given load, intact. For fixed subsequent columns the clipped two-branch continuation has the form

$$
V_c-(c-\kappa(a))\min(B,\beta_{19}/c),\qquad
\kappa(a)=(1-\min(a,\delta_{19}))^{-1}.
$$

It is nondecreasing in $a$. Replacing $a$ by $a-L$ therefore lowers the full stage comparison by at least the corresponding drop of its hinge,

$$
\beta_{19}c_{19}\min\{L,(a-\delta_{19})_+\}.
$$

The zero-threshold comparison stages at 13 and 17 have normalized, linear continuation kernels. They propagate this decrease exactly in expectation under the product nested law at 11, 13 and 17. The stage-19 upper is computed in the same padded comparison before the debit, without making a change to the physical distortion law or to the exterior tail estimate. Earlier missing-slot deductions at 143 and 221 affect only their own linear head-stage charges. [Positive two-branch comparison](https://arxiv.org/html/2611.15110v1#S3.SS2)

## Finite exact computation

Use five factor values $1,2,3,4,\ge5$ at each earlier prime. In any state with a factor of at least five, replacing that factor by five leaves the clipping constraint above the sum of all possible tested active slots. The debit is therefore constant on each resulting tail atom. The exact expectation involves at most 125 cells and collapses to seven nonzero masses in this range. The checker evaluates 15,625 count profiles on the six labels for each branch. It verifies that summing independent slot credits without clipping would overstate the joint comparison on some profiles.

In the branch with three bare 17 and three effective 221 classes, the ordinary excess over one is $234907733871154740977/893750000000000000000000$. The exact single-slot debits force all five earlier-listed labels to be saturated in usable classes. Three missing slots at 46189 also exceed the available excess. For example, every one of the four required usable classes at 2717 must have its 11–13 pair outside the four effective classes at 143. A class with the same pair would already be wholly covered by that 143 class. The same reasoning places the classes at 3553 off the 187 projections and those at 4199 off the 221 projections in this inventory.

## Receipt

Native command, exit 0.

```powershell
$schedule = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json'
python -B -I -X utf8 work/check-donor-stage19-slots.py outputs/S4-pure17-mass-native.jsonl $schedule
```

- [Exact native result](S4-stage19-slots-native.json), SHA-256 `14e1808e5d09f7843d5fc8e8c6bf9c2a457fc5c71dae48268a96454a983995ab`
- [Exact checker](../work/check-donor-stage19-slots.py), SHA-256 `e2a8de831e557df1ecf45b6036723412179ad3adf12d8d44a9d632910d99dbec`
- [Pinned pure-17 receipt](S4-pure17-mass-native.jsonl), SHA-256 `23bf9bdaaf3d3a50ab94d11d84a6f72df07e3cd544de7f1534ba05c33e345794`
- [Pinned schedule](../../2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11/s4-k4-late-refined.json), SHA-256 `1d8b8de62cccaa7de2350efb2b4cd5247d6dfcdf70725b288815f5be1820bd4a`

The remaining count profiles still require an actual covering placement. The cap-four donor and Erdős #7 both remain open.
