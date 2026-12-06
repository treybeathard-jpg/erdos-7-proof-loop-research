# The 21 and 35 multiples must use at least two septenary phases if 45 is absent

In any finite covering with distinct odd moduli greater than one, one of the following must hold.

- Some modulus is divisible by 45.
- The rows with moduli divisible by 21 or by 35 use at least two distinct residue classes modulo 7.

The conclusion allows arbitrary prime heights. It counts actual rows, which may include rows whose moduli are much larger than 21 and 35.

## Deleting a septenary phase

Suppose no modulus is divisible by 45. Fix one residue class modulo 7. On the 7-coordinate use the uniform law after deleting that class and all pure 7-power rows. The deleted fraction is at most 1/7 + 1/6 = 13/42, giving cylinder caps (42/29)7^(-e). Condition away the other pure-power rows as in the actual-divisibility comparison. If all 21 or 35 multiples use the deleted residue, they vanish on the chosen reference space. As before, the permitted initial word count is N = AB − (A−2)_+(B−1)_+ + C−1. Here A and B are the comparison counts at 3 and 5, and the independent C now uses tails (42/29)7^(-e). The mixed head charge remains at most 2/9.

Use the schedule for the actual-divisibility comparison except for δ11=2/9. The exact directed scalar bound through 120,000 with its infinite tail is 11544410209083554458969/11250000000000000000000. The same-schedule joint saving through 3,000 with future rewards through 12,000 is at least 331219421298085927417/10^22. Their difference is

89374306880985662324999/90000000000000000000000 = 0.993047854233174 < 1.

This contradicts coverage on the retained reference space. [Actual-divisibility comparison](Seven-free-actual-45-and-75.md) · [Dai, Li, Li and Yi, Sections 2–3](https://arxiv.org/html/2611.15110v1#S3)

## The disjunction already holds through largest prime one million

Restrict both alternatives to rows whose largest prime factor is at most 1,000,000. If these rows fail both alternatives, the same masked comparison bounds all charges through that prime cutoff. In particular, the entire masked tail beyond 120,000 is an upper bound on the corresponding finite range. Allow every label in subsequent stages, on the same conditioned reference. The unrestricted starter word count is then ABC, with full third moment (3317/48)(1+(42/29)(330/216)). Propagate its cubic moment through 1,000,000 using the frozen threshold schedule. Lemma 2.10 with log-index lower bound 11 and growth coefficient 15 bounds the unrestricted remaining charges by 5935844096921302188841/10^24. Adding this to the masked upper, which already includes all earlier charges, gives the exact conservative upper 8990853284970857952199469/9000000000000000000000000, or 0.9989836983300954. Thus the localized alternatives are necessary as well. [Dai, Li, Li and Yi, Lemma 2.10](https://arxiv.org/html/2611.15110v1#S2.SS3)

## Consequences when only two phases or rows occur

If exactly two septenary phases support all the 21 or 35 multiples and no modulus is divisible by 45, there must be an actual class of modulus 7 using a third phase. Indeed, if the bare 7-row is absent or uses either mixed phase, the two mixed phases together with all pure 7-power rows have mass at most 2/7 + 1/42 = 13/42. Deleting both phases then permits the same comparison.

The same third-phase requirement holds when those hypotheses are imposed only on rows whose largest prime factor is at most 1,000,000. Deleting the two phases still gives the same bound through that cutoff, and the unrestricted tail above it covers any other rows.

If exactly two numerical rows are multiples of 21 or 35 in total and all 45 multiples are absent, those rows use different mod-7 phases. Delete either phase and temporarily omit the other row. Under the resulting distorted law the other row must cover the gap of at least 625693119014337675001/90000000000000000000000. The same-law cylinder cap at modulus m is the reciprocal of m times the corresponding density constants: 2 at 3, 4/3 at 5, 42/29 at 7, and ((p−1)/(p−2))/(1−δ_p) for exterior p. For every p≥11 that constant is at most 20/9, which is less than p^(1/3). Including the small primes bounds every eligible cap cubed by 8/(3m²). Consequently labels m≥2818 cannot individually pay the gap. Checking the remaining labels shows that **each** of the two rows must have modulus in

21, 35, 63, 105, 147, 175, 189, 231, 245, 273, 357, 385, 399, 483, 525.

Those labels have no prime factor above 23. The list is necessary and does not assert that a pair of its labels can be extended to a cover.

Run `python -S -B -I -X utf8 check_no45_septenary_phases.py` in the outputs directory. The checker uses the existing exact masked comparison, joint lower calculation and frozen baseline thresholds.

A separate directed replay caps the factors in the put terms and computes the full moments by writing the initial count as $1+U+(1+\mathbf1_{\{U>0\}})V+W$, for $U=A-1$, $V=B-1$, $W=C-1$. Its independently transformed continuation gives an upper bound of $446871036604836109752181/450000000000000000000000=0.9930467480107469\ldots$. Run `python -S -B -I -X utf8 check_no45_septenary_phases_capped.py`. [Capped-factor replay](check_no45_septenary_phases_capped.py)
