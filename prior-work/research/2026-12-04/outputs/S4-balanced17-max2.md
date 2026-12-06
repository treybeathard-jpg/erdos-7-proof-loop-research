# Uniform weighting at 17 with at most two squares per live digit

The balanced 11 and 13 comparison does not exclude a donor using at most two effective squares at 289 on each live first digit. Giving all live 17 digits equal mass and using conditional Haar inside each digit yields the fixed-comparison upper

$$\frac{5003456714500038810989}{5000000000000000000000}>1.$$

This test allows any total effective square count up to the usual cap of four. The maximum of two concerns each first digit separately, and the usual physical shadow conditions at all depths apply.

## Cylinder caps

At 17 a live first digit loses at most $2/17$ of its relative Haar mass to the two allowed effective square classes. All pure depths $e\ge3$ together remove at most $4/(17\cdot16)$. The remaining relative mass is at least $59/68$. There are at least 13 live first digits, so equal root weighting gives the first-depth cap $1/13$ and the deeper cap $(1156/767)17^{-e}$. The continued comparison is identical to the [three-axis root-balance replay](S4-root-balanced-global-clustering.md) with these new 17 caps.

The literal audit checked 293,264 surviving deeper cylinders in four rosters, including bare shadows, square shadows, disjoint higher deletions, and fewer bare 17 classes. With three effective squares in a single live digit and no further pure rows, an uncut depth-two cylinder in that digit has mass $1/182>4/767$. The proposed cap therefore genuinely depends on the max-two null.

| Test | Directed upper |
| --- | ---: |
| Ordinary saturated control | $2586034510858107796779/2500000000000000000000$ |
| Equal weighting with max one at 11, 13, 17 | $1996599437347420022183/2000000000000000000000$ |
| Equal weighting with max one at 11, 13 and max two at 17 | $5003456714500038810989/5000000000000000000000$ |

The two controls matched the independent private hosted result componentwise in prefix, finite suffix and analytic tail. The max-two upper leaves that branch open as a whole. Donor existence remains open.

## Disjointness with four bare 17 classes

With exactly four bare 17 classes, the first-digit 17 probability is exactly $1/13$ under equal weighting. In particular this applies to the surviving distribution with two squares on each of two live digits. At 11 and 13 there are exactly seven and nine live digits, and the balanced measure gives each pair probability $1/63$. Keep the original padded post-17 comparison $J$ and its earlier-stage lower floor. The earlier hit mask can only reduce the measured union of the selected 17 rows. The 17 charge for one lost cell in this union is exactly $\beta_{17}/(63\cdot13)$ in the padded comparison. A missing effective 143 row loses $\beta_{13}/63$. [Physical mask and continuation bridge](S4-effective289-masked-head.md)

The fixed max-two result has enough slack to rule out either physical loss:

$$U-\frac{\beta_{17}}{63\cdot13}=\frac{2046644457453711049310977}{2047500000000000000000000}<1,$$
$$U-\frac{\beta_{13}}{63}=\frac{17286533773458947483461}{17500000000000000000000}<1.$$

Thus all four rows at each of 143, 187, 221 and 2431 must be effective and every one of their cell incidences must survive the union and earlier mask. The sixteen rows are pairwise disjoint under the fixed source comparison. The arithmetic uses only the pinned max-two result and elementary rational operations. This argument allows both double-occupied digits and imposes no extra weighted-cell bound because its 17 first-digit law is uniform.

## Receipt

```powershell
python -B -I -X utf8 work/private-root-balance/check-root-balance-max2-17.py outputs/S4-balanced17-max2-native.json
```

- Exit code `0`, native Windows Python `3.13.17`.
- [Receipt](S4-balanced17-max2-native.json), SHA-256 `e1f6f24515d41fc576ce2710f60acdece18b26646e2c759958c2814dfe241239`.
- [Checker](../work/private-root-balance/check-root-balance-max2-17.py), SHA-256 `0e602d46228fefe3f989be5c1fc771c859d3b6c04cdee5a6d1504acd52adad6a`.
