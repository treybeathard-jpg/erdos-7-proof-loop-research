# A height-three three-label control for the S22 masked-charge allowance

In one legal partial head, the live-fibre average of the **minimum actual masked discarded charge** is $7799675/77028864$, or about **0.101256524**. The frozen S22 background comparison leaves about **0.099813446**. The partial head has three mixed labels that repeat globally and at most two repeating on any one live ternary fibre. Thus the uniform standalone allowance $1-B_{\rm S22}$ fails for this class of partial heads.

AGY’s §3L identified an obstruction using cylinder prices. This test evaluates the actual conditioned, distorted law and minimizes over retained phase choices. A comparison that uses the retained coverage and discarded charge together remains open, as does the problem of forcing three repeats on a common live fibre of a cover.

## Original rows and a hole

Each entry below is an original (modulus, residue) pair.

| Rows | Pairs |
| --- | --- |
| Pure ternary | (3,0), (9,1), (27,4) |
| Pure five | (5,4), (25,3), (125,8) |
| Pure and ternary-shifted exterior powers | (7,6), (21,5), (49,4), (147,11), (11,10), (33,20), (121,8), (363,140), (13,12), (39,37), (169,10), (507,361) |
| Mixed tower 35 | (35,0), (105,50), (315,65), (945,920) |
| Mixed tower 55 | (55,11), (165,56), (495,101), (1485,1136) |
| Mixed tower 65 | (65,52), (195,157), (585,457), (1755,952) |

All 30 moduli are distinct and odd. Their LCM is $3{,}381{,}753{,}375$. The checker verifies uncovered residue $1{,}015{,}027{,}013$ from CRT digits $(2,13,0,0,0)$ modulo $(27,125,49,121,169)$.

## Actual distorted mass

For each of the 14 live ternary leaves, restrict exterior Haar measure to avoid all active pure projections. The checker enumerates the survivors on each prime-power axis. The pure powers of five leave 94 residues modulo 125, including 25 in each of the three quinary digits touched by the mixed towers. The S22 pure caps hold at every leaf and exponent.

For each retained choice, apply the distortion in the exterior prime order 5, 7, 11, 13. A retained mixed row at a stage depends only on the exposed quinary digit and the current exterior digit, so aggregating the prime-power survivors by first digit preserves all required conditional probabilities. The checker normalizes every conditional kernel and the joint law. Within each tower the discarded phases differ from the kept phase on its exterior prime. Across towers the quinary digits differ. The discarded cylinders are therefore pairwise disjoint and disjoint from the retained union.

Conditional on the tower’s target quinary digit and a live leaf supporting a repeat, one discarded exterior digit has mass $7/33$ at prime 7, $99/776$ at 11 and $13/128$ at 13. These are the values stored as discarded cylinders in the receipt. The full exterior masses multiply each by $25/94$. At 11 the retained digit has reference mass $11/97>1/9$, giving multiplier $9/8$ for unretained digits. At 13 the retained digit has reference mass $13/141<2/11$, so unretained digits are renormalized after it is removed. The 35 and 55 towers repeat only on the nine-leaf root and each has 13 extra incidences. The 65 tower repeats only on the five-leaf root and has nine. Hence the mean is

$$
\frac{25}{94}\cdot\frac{13(7/33+99/776)+9(13/128)}{14}
=\frac{7799675}{77028864}.
$$

The checker evaluates all 72 choices across the live leaves. Every leaf’s minimum equals its maximum. The exact comparison uses the pinned official S22 result from task 2006. The exact excess and the per-leaf charges are in the hosted receipt.

## Replay

The private Google Colab CPU check exited 0 in 0.077 seconds. The local isolated replay also passed with the same implementation. Astra independently reviewed the normalization, the 72 choices, the CRT hole, and the comparison with the pinned S22 allowance. Colab confirmed termination, and the scoped session list was empty. [Standalone checker](check_h3_three_label_masked_s22.py) · [Exact hosted receipt](H3-three-label-masked-S22-Colab.json)

```powershell
py -B -I -X utf8 outputs/check_h3_three_label_masked_s22.py
```
