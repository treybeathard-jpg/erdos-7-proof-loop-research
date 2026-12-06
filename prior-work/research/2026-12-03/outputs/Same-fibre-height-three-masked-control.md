# The height-three 35/55 control under the actual distorted law

One partial head exceeds the saved slack even after choosing the retained phase at each mixed cofactor to minimize the charge and masking all retained coverage. The mean minimum is $149/2240$. This rules out a uniform separate allowance of $1-B_{\rm occ}$ for the discarded mixed phases on these partial heads. The partial head leaves holes, and the common-fibre conjecture for actual odd distinct covers remains open.

| Rows | Original $(\text{modulus},\text{residue})$ pairs |
| --- | --- |
| Pure ternary | $(3,0),(9,1),(27,4)$ |
| Pure exterior projections | $(5,4),(7,6),(21,5),(11,10),(33,31)$ |
| Exterior cofactor 35 | $(35,0),(105,50),(315,275),(945,815)$ |
| Exterior cofactor 55 | $(55,11),(165,1),(495,376),(1485,1411)$ |

The CRT coordinates are $(t,x_5,x_7,x_{11})$ modulo $(27,5,7,11)$. The period is $10{,}395$ with four distinct primes. Its 14 live ternary leaves split into nine with $t\equiv2\pmod3$ and five with $t\equiv1\pmod3$. Cofactor 35 repeats only in the former and gives 13 discarded phase incidences. Cofactor 55 repeats only in the latter and gives nine. The point $(2,2,0,0)$, which is residue $9317$, survives every row.

## Exact charge under each retained choice

On each leaf, condition independently away from all active pure exterior projections. Retain one active phase at 35 and one at 55. Write $R$ for the retained union and $D$ for the discarded union. Use the distortion kernels in exterior order $5,7,11$ at thresholds $(0,0,1/9)$, with the stage union computed from those actual retained phases. The retained pure projections have zero mass under the conditioned law. [Fixed-fibre distortion and conditional normalization](Fixed-fibre-mixed-charge-review.md)

- On live leaves with $t\equiv2\pmod3$, a discarded 35 phase fixes $x_5=0$ and one available $x_7$ out of five. The retained 55 phase can change only the conditional law at $x_5=1$. Each discarded 35 phase therefore has mass $1/(4\cdot5)=1/20$.
- At $t\equiv1\pmod3$, a discarded 55 phase fixes $x_5=1$ and one of nine available $x_{11}$ digits. The retained 55 phase has conditional mass $1/9$ on that prefix. The kernel at $\delta_{11}=1/9$ removes that digit, leaving a uniform law on the other eight. Each discarded 55 phase therefore has mass $1/(4\cdot8)=1/32$.

The phases within either tower are disjoint on each leaf. The two towers use different $x_5$ digits. Thus $D$ and $R$ are disjoint on the support of the conditioned law, regardless of the retained choices. Both mean minima are

$$
\frac1{14}\left(\frac{13}{20}+\frac9{32}\right)=\frac{149}{2240}
>1-B_{\rm occ}
=\frac{56591094303414705254388176283409}{903526123500000000000000000000000}.
$$

The exact excess is $3509527304397794745611823716591/903526123500000000000000000000000$. A bound which also constrains the background coverage could still close the common-fibre question. [Saved allowance](AGY-task-1242-occupancy-receipt.txt) · [Earlier control using cylinder caps](Same-fibre-height-three-35-55-control.md)

The [checker](check_same_fibre_h3_masked_control.py) derives the original residues by CRT, checks normalization on each prefix, and evaluates both charges for all 36 retained choices, totaling 7,424 surviving exterior cell/choice pairs. Existing local replay exited 0. Checker SHA-256 `6938fc0dee3114165eb5bff26f7b7ce0cb77a9e33740f2859fa7a56fc1d4ae7a`. One exact implementation.

```powershell
python -B -I -X utf8 outputs/check_same_fibre_h3_masked_control.py
```
