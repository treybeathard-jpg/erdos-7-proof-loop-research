# Modulus 221 after Grok’s review

The disputed implications survive under the archived rolling comparison. With exactly three bare classes modulo 17 and three effective classes modulo 221, a putative covering in this family must have four effective classes modulo 289, four effective classes modulo 2431, and a class modulo 4913 adding coverage beyond those at 17 and 289. An effective class here survives the bare prime exclusions. These are necessary conditions. The existence of such a covering and Erdős #7 remain open.

## Physical and numerical checks

Each class modulo 221 specifies a pair of residues, one modulo 13 and one modulo 17. Their coordinates have a product law at these two zero-distortion stages. If the corresponding marginal upper bounds are $u_{13}$ and $u_{17}$, a union of at most three such rectangles has mass at most $3u_{13}u_{17}$. This argument allows overlaps and empty rectangles. [Native Lean lemma](Physical221Slot.lean) · [Lean replay](../work/physical221-slot-native-r3.log)

Agy ran the recurrence on private Google Colab. It applied the 221 count at the 17 stage, before outward rounding. A separate local program built the admissible inventory with positive terms, used the original stage-19 continuation, summed all depths exactly, and rounded the final prefix upward. Both programs made the same decision on all 75 count cases. The margin was smallest in the disputed 4913 test, whose hosted upper was 0.9999303781524537319533. The 289 test returned 0.9988544998943153155653. [Hosted exact results](S4-221-75cell-colab.json) · [Positive-inventory results](S4-221-positive-inventory.json)

| Assumption on pure powers of 17 | Count cases below 1 | Count cases undecided |
| --- | ---: | ---: |
| Three bare 17 classes, with higher powers unrestricted | 19 | 6 |
| Also at most three effective classes at 289 | 20 | 5 |
| Also no new coverage at 4913 | 20 | 5 |

Each row considers the 25 pairs of effective counts at 221 and 2431 between zero and four. The rows are overlapping hypotheses. With three effective 221 classes, the only count pair left in the unrestricted row is (3, 4). With four effective 221 classes, all five 2431 counts remain undecided in all three rows. With four effective classes at both 187 and 221, grouping by their shared digits modulo 17 additionally excludes some placements. For example, with all four 2431 classes present, 95 of 109 placement patterns remain undecided in the unrestricted row, 87 in the 289 row, and 95 in the 4913 row. The phase comparison uses the archived positive continuation bound. [Phase audit](S4-221-grid-phase-audit.md)

## Reproduction

The hosted IPython subprocess returned exit 0 after 326.141 seconds. Its downloaded JSON has SHA-256 `c813d3217dc2eca0ccf8be7879364c113aacaba63a584c934fcdfe7bda0ef0bd`. The independent local checker verified 75 count decisions, both exact threshold controls, the frozen core and schedule hashes, and all 15 phase thresholds. [Verifier](../work/check-agy-221-colab.py) · [Verification output](../work/agy-221-verified.json)

Run the positive sum with native Windows Python from this project directory.

```powershell
$archive = 'C:/Users/researcher/Documents/Codex/2026-12-03/x20-look-at-obsidian-think-deeply/work/sol_analytic/s4-four-11'
python -B -I -X utf8 work/check-221-positive-inventory.py "$archive/check_s4_saturated_rolling.py" "$archive/s4-k4-late-refined.json" work/check-donor-221-branch-native.py outputs/S4-221-75cell-colab.json outputs/S4-221-positive-inventory.json
```

The positive-inventory run exited 0, passed 1,225 finite inventory controls, and returned 59 strict bounds. Its JSON SHA-256 is `36143fb22e084da64a34b333897345dceb2e94f03be5cfd11e347d3ca40e98dc`. Both computational programs use the same archived continuation and tail bound. The full implication from that certificate to an arbitrary physical covering has no Linux Lean PASS in this review.

## Follow-on comparison on the remaining count pair

The count grid above leaves the pair with three effective 221 and four effective 2431 classes open in the unrestricted three-bare-17 row. A separate physical comparison targets that pair by isolating selected later-stage loads and charging them only outside the earlier 17-stage hit. Its direct native replay rebuilds the unmarked virtual inventory with positive terms and matches the hosted three-221 starting upper exactly before extraction. The recomputed unmarked upper plus the physical masked charge is

$$
\frac{2200620790239137447935565448311330879}
{2200758123313750000000000000000000000}
=0.9999375973792133\ldots<1.
$$

The numerical replay establishes this strict arithmetic bound under its inputs. Applying it to a covering uses a distinct source bridge: the full rolling operator's load Lipschitz bound, conditional transport of positive extracted charges under the original adaptive law, and an upper on those charges outside the actual 187 union. If the bridge is upheld, a donor with three bare classes at 17 must have four effective classes at 221. The earlier pure-square and cube implications then describe conditions within the excluded three-effective-221 branch. [Full source argument and native computation](S4-three-effective221-branch-obstruction.md) · [Exact positive replay](S4-physical-extraction-positive-native.json)
